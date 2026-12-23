/-
The number of zeros of solutions near a zero of the field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.DiscCount
import Canon.Lemmas.SeibergWitten.VortexEnd.LineChart
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse

/-!
# The degree near a zero of the field

The zeros of solutions for a large field tend to a surface that ends at the zeros of the field. Near
such an end the surface is the product of the time and a ray in flat coordinates. At each time a
small sphere about the zero of the field meets it in one point. The line bundle of the vacuum has
the degree one on this sphere, so the zeros of a solution on a disc across the surface count one.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_discCount_eq_one`
-/

open Complex EmbeddedContact.Ends Filter Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- A function with positive real part does not turn. -/
private theorem hasWinding_of_re_pos {P : ℝ → ℂ} (hP : Continuous P) (hP1 : ∀ t, P (t + 1) = P t)
    (h : ∀ t, 0 < (P t).re) : HasWinding P 1 0 := by
  have h1 := HasWinding.of_isPreconnected isPreconnected_Icc
    (F := fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ) + p.1 * P p.2) (Continuous.continuousOn
      (by fun_prop)) (fun s hs t h7 => ?_) one_pos (fun s _ t => by simp only [hP1])
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (k := 0)
          (by simpa using hasWinding_exp (T := 1) (φ := fun _ => 0) continuous_const rfl)
  · simpa using h1
  · have h8 := congrArg re h7
    rw [add_re, ofReal_re, re_ofReal_mul, zero_re] at h8
    rcases hs.1.eq_or_lt with rfl | h10
    · simp at h8
    · nlinarith [hs.2, h t]

/-- A function on the circle turns once if, up to a positive factor, it is the quotient of a
multiple of the coordinate and a function on the disc without zeros. -/
private theorem eq_one_of_re_pos {w g : ℂ → ℂ} (hw : ContinuousOn w (sphere 0 1))
    (hg : ContinuousOn g (closedBall 0 1)) (h0 : ∀ x ∈ closedBall 0 1, g x ≠ 0) {c : ℂ}
    (h : ∀ x ∈ sphere (0 : ℂ) 1, 0 < (w x * g x * (c * conj x)).re) {k : ℤ}
    (hk : HasWinding (fun t => w (exp (2 * Real.pi * t * I))) 1 k) : k = 1 := by
  set E : ℝ → ℂ := fun t => exp (2 * Real.pi * t * I) with hE
  have hEc : Continuous E := by fun_prop
  have hE1 (t : ℝ) : E t ∈ sphere (0 : ℂ) 1 := by
    have h1 := norm_exp_ofReal_mul_I (2 * Real.pi * t)
    push_cast at h1
    exact mem_sphere_zero_iff_norm.2 h1
  have hEp (t : ℝ) : E (t + 1) = E t := by
    simp only [hE]
    push_cast
    rw [mul_add, add_mul, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have hc : c ≠ 0 := fun hc => by simpa [hc] using h _ (hE1 0)
  have h2 : HasWinding (fun t => g (E t)) 1 0 := by
    have h3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : s * E t ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 (hE1 t), mul_one, norm_real,
        Real.norm_of_nonneg hs.1]
      exact hs.2
    have h4 := HasWinding.of_isPreconnected isPreconnected_Icc
      (F := fun p : ℝ × ℝ => g (p.1 * E p.2)) (hg.comp (by fun_prop) fun p hp => h3 _ hp.1 _)
        (fun s hs t => h0 _ (h3 s hs t)) one_pos (fun s _ t => by simp only [hEp])
          (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (k := 0) (by
            have h5 := hasWinding_exp (T := 1) (φ := fun _ => log (g 0)) continuous_const rfl
            simpa [exp_log (h0 0 (by simp))] using h5)
    simpa using h4
  have h3 : HasWinding (fun t => c * conj (E t)) 1 (-1) := by
    refine HasWinding.const_mul ⟨fun t => ?_, fun t => -t, continuous_neg, fun t => ?_, by simp⟩ hc
    · rw [map_ne_zero]
      exact exp_ne_zero _
    · rw [Complex.norm_conj, mem_sphere_zero_iff_norm.1 (hE1 t), ofReal_one, one_mul, hE,
        ← exp_conj]
      simp [Complex.conj_ofNat]
  have h4 := hasWinding_of_re_pos (P := fun t => w (E t) * g (E t) * (c * conj (E t)))
    (((hw.comp_continuous hEc hE1).mul ((hg.mono sphere_subset_closedBall).comp_continuous
      hEc hE1)).mul (by fun_prop)) (fun t => by simp only [hEp]) fun t => h _ (hE1 t)
  have h5 := ((hk.mul h2).mul h3).unique h4
  omega

/-- Sections of the line bundle `d w = w n` on a disc, in terms of a unit section on the boundary
and of a constant spinor `χ`. -/
private theorem eq_one_of_hasWinding {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {χ : ℍ[ℝ]}
    {d : ℂ → Fin 3 → ℝ} {φ : ℂ → ℍ[ℝ]} (hd : ContinuousOn d (closedBall 0 1))
    (hφ : ContinuousOn φ (closedBall 0 1)) (h1 : ∀ x ∈ closedBall 0 1, d x ⬝ᵥ d x = 1 ∧
      alphaPart (d x) n χ ≠ 0 ∧ alphaPart (d x) n (φ x) ≠ 0) {w : ℂ → ℂ}
    (hw : ContinuousOn w (sphere 0 1)) {c : ℂ} (h2 : ∀ x ∈ sphere (0 : ℂ) 1, ∃ (q : ℍ[ℝ]) (l : ℝ),
      0 < l ∧ ‖q‖ = 1 ∧ imQ (d x) * q = q * imQ n ∧ w x = spinorInner n (φ x) q * l ∧
        0 < (spinorInner n χ q * (c * conj x)).re)
    {k : ℤ} (hk : HasWinding (fun t => w (exp (2 * Real.pi * t * I))) 1 k) : k = 1 := by
  have h3 {x : ℂ} (hx : x ∈ closedBall 0 1) (ψ : ℍ[ℝ]) :=
    imQ_mul_alphaPart (φ := ψ) (h1 x hx).1 hn
  have h4 {x : ℂ} (hx : x ∈ closedBall 0 1) : spinorInner n χ (alphaPart (d x) n (φ x)) =
      spinorInner n (alphaPart (d x) n χ) (alphaPart (d x) n (φ x)) :=
    (spinorInner_alphaPart (h1 x hx).1 hn (h3 hx _) χ).symm
  have h5 : ContinuousOn (fun x => alphaPart (d x) n (φ x)) (closedBall 0 1) :=
    (hφ.sub (((imQCLM.continuous.comp_continuousOn hd).mul hφ).mul (continuousOn_const
      (c := imQ n)))).const_smul (1 / 2 : ℝ)
  refine eq_one_of_re_pos hw (g := fun x =>
    spinorInner n χ (alphaPart (d x) n (φ x))) (c := c) ((Continuous.spinorInner continuous_const
      continuous_const continuous_id).comp_continuousOn h5) (fun x hx => ?_) (fun x hx => ?_) hk
  · rw [h4 hx, ← norm_ne_zero_iff, SpinorFlow.norm_spinorInner_eq hn (h3 hx _) (h3 hx _)]
    exact mul_ne_zero (norm_ne_zero_iff.2 (h1 x hx).2.1) (norm_ne_zero_iff.2 (h1 x hx).2.2)
  · have hx' := sphere_subset_closedBall hx
    obtain ⟨q, l, hl, hq, hqn, hwx, h6⟩ := h2 x hx
    have h7 : spinorInner n (alphaPart (d x) n (φ x)) q ≠ 0 := by
      rw [← norm_ne_zero_iff, SpinorFlow.norm_spinorInner_eq hn (h3 hx' _) hqn, hq, mul_one]
      exact norm_ne_zero_iff.2 (h1 x hx').2.2
    rw [h4 hx', spinorInner_eq_mul hn hq hqn (h3 hx' _) (h3 hx' _), hwx, ← spinorInner_alphaPart
      (h1 x hx').1 hn hqn (φ x), spinorInner_alphaPart (h1 x hx').1 hn hqn χ]
    have h8 : spinorInner n (alphaPart (d x) n (φ x)) q * l * (spinorInner n χ q *
        conj (spinorInner n (alphaPart (d x) n (φ x)) q)) * (c * conj x) =
        ((l * normSq (spinorInner n (alphaPart (d x) n (φ x)) q) : ℝ) : ℂ) *
          (spinorInner n χ q * (c * conj x)) := by
      rw [ofReal_mul, ← mul_conj]
      ring
    rw [h8, re_ofReal_mul]
    exact mul_pos (mul_pos hl (normSq_pos.2 h7)) h6

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)

/-- The product of the spinor of a line with a part of another one. -/
private theorem FlatChart.spinorInner_alphaPart (d : Fin 3 → ℝ) :
    spinorInner Z.spin Z.spinor (alphaPart d Z.spin (imQ Z.side * Z.spinor)) =
      ⟨d ⬝ᵥ (Z.line ⨯₃ Z.side) / 2, d ⬝ᵥ Z.side / 2⟩ := by
  have hf := Z.isFlatLine.isFlatRegion
  have h1 (x : ℍ[ℝ]) : ⟪x * Z.spinor, Z.spinor⟫ = x.re := by
    rw [Quaternion.inner_def, mul_assoc, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, Z.norm_spinor]
    simp
  have h2 : Z.spinor * imQ Z.spin = -(imQ Z.line * Z.spinor) := by
    rw [Z.imQ_mul_spinor, neg_neg]
  have h5 (a b : Fin 3 → ℝ) : (imQ a * imQ b).re = -(a ⬝ᵥ b) := by
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
    ring
  have h3 := imQ_mul_self_of_dotProduct_self hf.dotProduct_line
  have h4 : imQ Z.side * imQ Z.line = -imQ (Z.line ⨯₃ Z.side) := by
    have h7 (y : Fin 3 → ℝ) : imQ y = imQCLM y := rfl
    rw [imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero, ← cross_anticomm, h7, map_neg]
    simp [h7]
  have h6 : alphaPart d Z.spin (imQ Z.side * Z.spinor) =
      ((1 / 2 : ℝ) • (imQ Z.side - imQ d * imQ (Z.line ⨯₃ Z.side))) * Z.spinor := by
    rw [alphaPart, smul_mul_assoc, mul_assoc _ _ (imQ Z.spin), mul_assoc (imQ Z.side), h2, mul_neg,
      ← mul_assoc (imQ Z.side), h4, neg_mul, neg_neg, sub_mul, mul_assoc]
  rw [LargeField.spinorInner_eq_spinorQuotient, spinorQuotient, h6, mul_assoc, h2, mul_neg,
    ← mul_assoc, ← neg_mul, h1, h1]
  have h7 : imQ (Z.line ⨯₃ Z.side) * imQ Z.line = imQ Z.side := by
    rw [← neg_eq_iff_eq_neg.2 h4, neg_mul, mul_assoc, h3, mul_neg_one, neg_neg]
  have h8 : ((1 / 2 : ℝ) • (imQ Z.side - imQ d * imQ (Z.line ⨯₃ Z.side))).re =
      d ⬝ᵥ (Z.line ⨯₃ Z.side) / 2 := by
    rw [Quaternion.re_smul, Quaternion.re_sub, h5, imQ_re, smul_eq_mul]
    ring
  have h9 : (-((1 / 2 : ℝ) • (imQ Z.side - imQ d * imQ (Z.line ⨯₃ Z.side)) * imQ Z.line)).re =
      -(d ⬝ᵥ Z.side / 2) := by
    rw [smul_mul_assoc, sub_mul, mul_assoc, h7, h4, Quaternion.re_neg, Quaternion.re_smul,
      Quaternion.re_sub, h5, Quaternion.re_neg, imQ_re, smul_eq_mul]
    ring
  rw [h8, h9, neg_neg]

/-- Round the line the direction of the field turns once. -/
private theorem FlatChart.re_spinorInner_pos {q : ℝ × ℂ} (hq : q ∈ Z.source) (hq0 : q.2 ≠ 0)
    (hZ : |deriv Z.length q.1| ≤ ‖Z.rate‖) {r : ℝ} (hr : 0 < r) :
    0 < (spinorInner Z.spin Z.spinor (alphaPart (r • F (Z.toFun q)) Z.spin
      (imQ Z.side * Z.spinor)) * (Z.rate * conj q.2)).re := by
  have hf := Z.isFlatLine.isFlatRegion
  have h1 := Z.isFlatLine.field_apply q hq
  have h2 : Z.side ⬝ᵥ Z.line = 0 := by rw [dotProduct_comm, hf.dotProduct_eq_zero]
  have h3 : (Z.line ⨯₃ Z.side) ⬝ᵥ (Z.line ⨯₃ Z.side) = 1 := by
    rw [cross_dot_cross, hf.dotProduct_line, hf.dotProduct_plane, hf.dotProduct_eq_zero, h2]
    norm_num
  have h4 : spinorInner Z.spin Z.spinor (alphaPart (r • F (Z.toFun q)) Z.spin
      (imQ Z.side * Z.spinor)) = r * conj (acrossField Z.length Z.rate q) := by
    rw [Z.spinorInner_alphaPart, h1]
    simp only [add_dotProduct, smul_dotProduct, hf.dotProduct_eq_zero, hf.dotProduct_plane, h3,
      dot_self_cross, dot_cross_self, dotProduct_comm (Z.line ⨯₃ Z.side) Z.side, smul_eq_mul]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  obtain ⟨b, hb⟩ : ∃ b, b = Z.rate * conj q.2 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℂ, ε = I / 2 * (deriv Z.length q.1 * q.2.re : ℝ) := ⟨_, rfl⟩
  have h5 : acrossField Z.length Z.rate q = b + ε := by rw [hb, hε, acrossField]
  have hb0 : 0 < ‖b‖ := by
    rw [hb, norm_pos_iff]
    exact mul_ne_zero Z.isFlatLine.rate_ne_zero ((map_ne_zero _).2 hq0)
  have h6 : ‖ε‖ ≤ ‖b‖ / 2 := by
    have h7 : |deriv Z.length q.1| * |q.2.re| ≤ ‖Z.rate‖ * ‖q.2‖ :=
      mul_le_mul hZ (abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _)
    rw [hb, hε, norm_mul, norm_real, norm_div, norm_I, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_ofNat, norm_mul, Complex.norm_conj]
    linarith
  rw [h4, ← hb, h5, mul_assoc, re_ofReal_mul, map_add, add_mul, add_re, conj_mul', ← ofReal_pow,
    ofReal_re]
  have h7 := (abs_re_le_norm (conj ε * b)).trans_eq (norm_mul _ _)
  rw [Complex.norm_conj] at h7
  have h8 := mul_le_mul_of_nonneg_right h6 hb0.le
  have h9 := (abs_le.1 h7).1
  refine mul_pos hr ?_
  nlinarith

/-- The part of the spinor of a line is not zero where the field has another direction. -/
private theorem FlatChart.alphaPart_direction_ne_zero {q : ℝ × ℂ} (hq : q ∈ Z.source)
    (hZ : |deriv Z.length q.1| ≤ ‖Z.rate‖) (h : q.2 = 0 → Z.length q.1 < 0) :
    F (Z.toFun q) ≠ 0 ∧ alphaPart ((√(F (Z.toFun q) ⬝ᵥ F (Z.toFun q)))⁻¹ • F (Z.toFun q)) Z.spin
      Z.spinor ≠ 0 := by
  have h1 {l : ℝ} (hl : 0 ≤ l) {v : Fin 3 → ℝ} (hF : F (Z.toFun q) = l • v)
      (hv : alphaPart v Z.spin Z.spinor = 0) : False := by
    obtain ⟨h2, h3⟩ := Z.eq_zero_of_alphaPart_eq_zero hq hZ hF hv
    have h4 := congrArg (· ⬝ᵥ Z.line) (hF.symm.trans (Z.isFlatLine.field_apply q hq))
    simp [h2, h3, acrossField, Z.isFlatLine.isFlatRegion.dotProduct_line] at h4
    exact (h h3).not_ge (h4 ▸ hl)
  have h2 : F (Z.toFun q) ≠ 0 := fun h2 => h1 le_rfl (v := Z.line) (by rw [h2, zero_smul]) (by
    rw [alphaPart, Z.imQ_mul_spinor, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self
      Z.isFlatLine.isFlatFrame.spinorDirection]
    simp)
  refine ⟨h2, fun h3 => h1 (Real.sqrt_nonneg _) (smul_inv_smul₀ ?_ _).symm h3⟩
  exact (Real.sqrt_pos.2 (Matrix.dotProduct_self_star_pos_iff.2 h2)).ne'

/-- An open condition on the values of a function on a compact set holds for values nearby. -/
private theorem exists_forall_of_isCompact {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {C : Set X} (hC : IsCompact C) {g : X → E} (hg : ContinuousOn g C)
    {U : Set (X × E)} (hU : IsOpen U) (h : ∀ x ∈ C, (x, g x) ∈ U) :
    ∃ ε > 0, ∀ x ∈ C, ∀ d, ‖d - g x‖ < ε → (x, d) ∈ U := by
  obtain ⟨ε, hε, h1⟩ := (hC.image_of_continuousOn (f := fun x => (x, g x))
    (continuousOn_id.prodMk hg)).exists_thickening_subset_open hU (image_subset_iff.2 h)
  refine ⟨ε, hε, fun x hx d hd => h1 (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx, ?_⟩)⟩
  simpa [Prod.dist_eq, dist_eq_norm] using hd

/-- The other spinor belongs to the direction of the line. -/
private theorem FlatChart.alphaPart_line_ne_zero :
    alphaPart Z.line Z.spin (imQ Z.side * Z.spinor) ≠ 0 := by
  have hf := Z.isFlatLine.isFlatRegion
  have h1 : imQ Z.line * imQ Z.side = -(imQ Z.side * imQ Z.line) := by
    rw [imQ_mul_imQ_eq, imQ_mul_imQ_eq, dotProduct_comm Z.side, hf.dotProduct_eq_zero,
      ← cross_anticomm Z.line]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, -cross_anticomm]
  have h2 := imQ_mul_self_of_dotProduct_self Z.isFlatLine.isFlatFrame.spinorDirection
  have h3 : alphaPart Z.line Z.spin (imQ Z.side * Z.spinor) = imQ Z.side * Z.spinor := by
    rw [alphaPart, ← mul_assoc (imQ Z.line), h1, neg_mul, mul_assoc, Z.imQ_mul_spinor, mul_neg,
      neg_neg, mul_assoc, mul_assoc, h2, mul_neg_one, mul_neg, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul]
    norm_num
  rw [h3, ← norm_ne_zero_iff, norm_mul, norm_imQ hf.dotProduct_plane, Z.norm_spinor, one_mul]
  exact one_ne_zero

variable {J ι : Type*} {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {T : ι → VortexLine.LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {S : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  (h : N.HasSurface v μ T k m m' ν V S a a' σ) {j : J}

include h

/-- Compact sets near a zero of the field have a positive distance to the surface if they do not
meet it. -/
private theorem StillSet.HasSurface.exists_lt_dist [CompactSpace Y] [T2Space Y]
    (hN : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖) {X : Type*} [PseudoMetricSpace X]
    [T2Space X] {κ : Y → X} (hκ : Continuous κ) (hκi : Function.Injective κ) {L : Set (ℝ × ℂ)}
    (hL : IsCompact L) (hLr : L ⊆ (N.chart j).region)
    (hL0 : ∀ q ∈ L, q.2 = 0 → (N.chart j).length q.1 < 0) : ∃ η > 0, ∀ q ∈ L, ∀ t,
      ∀ p ∈ N.surface V S, η < dist (t, κ ((N.chart j).toFun q)) (p.1, κ p.2) := by
  have hf := (N.chart j).isFlatLine.isFlatRegion
  have hrs := subset_closure.trans (N.chart j).closure_subset
  have hfc := hf.contMDiffOn.continuousOn
  let E := ((N.chart j).toFun '' (N.chart j).region)ᶜ ∪ (N.chart j).toFun ''
    (closure (N.chart j).region ∩ {q | q.2 = 0 ∧ 0 ≤ (N.chart j).length q.1})
  have hE : IsClosed E := by
    refine (hf.isOpen_image he (N.chart j).isOpen_region hrs).isClosed_compl.union
      (((N.chart j).isCompact_closure.inter_right ?_).image_of_continuousOn (hfc.mono
        (inter_subset_left.trans (N.chart j).closure_subset))).isClosed
    exact (isClosed_eq continuous_snd continuous_const).inter (isClosed_le continuous_const
      ((N.chart j).isFlatLine.contDiff.continuous.comp continuous_fst))
  obtain ⟨δ, hδ, h1⟩ := ((hL.image_of_continuousOn (hfc.mono (hLr.trans
    hrs))).image hκ).exists_thickening_subset_open (hE.isCompact.image hκ).isClosed.isOpen_compl (by
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨y, hy, h2⟩
      obtain rfl := hκi h2
      rcases hy with hy | ⟨q', ⟨hq', h3, h4⟩, h5⟩
      · exact hy ⟨q, hLr hq, rfl⟩
      · obtain rfl := (N.chart j).isFlatLine.injOn ((N.chart j).closure_subset hq')
          (hrs (hLr hq)) h5
        exact (hL0 _ hq h3).not_ge h4)
  refine ⟨δ / 2, half_pos hδ, fun q hq t p hp => ?_⟩
  by_contra! h2
  refine h1 (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hq), ?_⟩)
    (mem_image_of_mem κ (?_ : p.2 ∈ E))
  · have h3 := (le_max_right _ _).trans h2
    rw [dist_comm] at h3
    linarith
  · by_cases h3 : p.2 ∈ (N.chart j).toFun '' (N.chart j).region
    · obtain ⟨q', hq', h4⟩ := h3
      have h5 := (h.mem_surface_iff hq' (hN _) p.1).1 (by rwa [h4])
      exact .inr ⟨q', ⟨subset_closure hq', h5.1, h5.2.le⟩, h4⟩
    · exact .inl h3

/-- The degree on a small disc round the point `(c, 0)` of the line. -/
private theorem StillSet.HasSurface.exists_discCount_eq_one_of_length [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (hN : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {p : ℕ} {κ : Y → EuclideanSpace ℝ (Fin p)}
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ κ ∧ Function.Injective κ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) κ y))
    {ι' : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {z : ι' → ℕ → ℝ → MonopoleFloer.Field Y}
    (hr : Tendsto r atTop atTop)
    {P : Set Y} (hP : {y ∈ (N.chart j).toFun '' (N.chart j).region | N.field y ≠ 0} ⊆ P)
    (hz : HaveBoundsOver he u r W (N.unitField v) P z) (i : ι') (h0 : ∀ A, IsCompact A → A ⊆ P →
      ∀ η > 0, ∀ᶠ n in atTop, IsNearOver κ A η (zeroSet he u (W n) (z i n)) (N.surface V S))
    {c δ : ℝ} (hδ : ball (0, 0) δ ⊆ (N.chart j).region) (hc : |c| < δ)
    (hl : 0 < (N.chart j).length c) (hl' : (N.chart j).length (-c) < 0) :
    ∃ (K : ℝ) (A : Set Y), IsCompact A ∧ A ⊆ P ∧
      ∀ᶠ n in atTop, ∀ t, ∃ Ψ J' q, Ψ 0 = (t, (N.chart j).toFun (c, 0)) ∧
        MovingPath.IsAxisChart he (N.unitField v) K (N.surface V S) Ψ J' ∧
        MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧ IsUnitSection he u (W n) Ψ q ∧
          discCount he u (r n) (W n) (z i n) Ψ q = 1 := by
  set Z := N.chart j with hZ
  have hf := Z.isFlatLine.isFlatRegion
  have hfc := hf.contMDiffOn.continuousOn
  have hrs : Z.region ⊆ Z.source := subset_closure.trans Z.closure_subset
  have hδ0 : 0 < δ := (abs_nonneg c).trans_lt hc
  have hcr : (c, (0 : ℂ)) ∈ Z.region := hδ (by simpa [Prod.dist_eq] using hc)
  -- the direction of the field
  let U (q : ℝ × ℂ) : Fin 3 → ℝ :=
    (√(N.field (Z.toFun q) ⬝ᵥ N.field (Z.toFun q)))⁻¹ • N.field (Z.toFun q)
  let χ := imQ Z.side * Z.spinor
  have hUc {q : ℝ × ℂ} (hq : q ∈ Z.region) (h1 : N.field (Z.toFun q) ≠ 0) : ContinuousAt U q :=
    (Z.contDiffAt_direction (hrs hq) h1).1.continuousAt
  have hα (φ : ℍ[ℝ]) : Continuous fun d => alphaPart d Z.spin φ :=
    (continuous_const.sub ((imQCLM.continuous.mul continuous_const).mul (continuous_const
      (y := imQ Z.spin)))).const_smul (1 / 2 : ℝ)
  have h1 : ∀ᶠ q in 𝓝 (c, (0 : ℂ)), q ∈ Z.region ∧ N.field (Z.toFun q) ≠ 0 ∧
      alphaPart (U q) Z.spin χ ≠ 0 := by
    have h1 := Z.direction_line (hrs hcr) hl
    have h2 : N.field (Z.toFun (c, 0)) ≠ 0 := fun h2 => by
      have h3 := hf.dotProduct_line
      rw [h2, smul_zero] at h1
      simp [← h1] at h3
    refine (Z.isOpen_region.eventually_mem hcr).and (((Z.contDiffOn_field.continuousOn.continuousAt
      (hf.isOpen.mem_nhds (hrs hcr))).eventually_ne h2).and
        (((hα χ).continuousAt.comp (hUc hcr h2)).eventually_ne ?_))
    change alphaPart (U (c, 0)) Z.spin χ ≠ 0
    rw [show U (c, 0) = Z.line from h1]
    exact Z.alphaPart_line_ne_zero
  obtain ⟨ρ, ⟨⟨K, J', hK⟩, h2⟩, hρ0, hρδ⟩ := (((h.eventually_isAxisChart hcr hl hN).and
    (eventually_forall_line h1 2)).and (Ioo_mem_nhdsGT hδ0)).exists
  let b (ζ : ℂ) : ℝ × ℂ := (c * (2 * ‖ζ‖ ^ 2 - 1), ρ * ζ)
  let m (p : ℂ × ℂ) : ℝ × ℂ := (c + ρ * p.1.im, ρ * p.2)
  have hbc : Continuous b := by fun_prop
  have hmc : Continuous m := by fun_prop
  have hb (ζ : ℂ) (hζ : ζ ∈ closedBall 0 1) : b ζ ∈ Z.region := by
    have h3 := mem_closedBall_zero_iff.1 hζ
    have h4 : |2 * ‖ζ‖ ^ 2 - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [norm_nonneg ζ]
    refine hδ ?_
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, abs_mul,
      norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    exact max_lt ((mul_le_of_le_one_right (abs_nonneg c) h4).trans_lt hc)
      ((mul_le_of_le_one_right hρ0.le h3).trans_lt hρδ)
  have hb0 (ζ : ℂ) (hζ : (b ζ).2 = 0) : Z.length (b ζ).1 < 0 := by
    obtain rfl : ζ = 0 := (mul_eq_zero.1 hζ).resolve_left (ofReal_ne_zero.2 hρ0.ne')
    simpa [b] using hl'
  -- fields nearby
  have hbU (ζ : ℂ) (hζ : ζ ∈ closedBall 0 1) :=
    Z.alphaPart_direction_ne_zero (hrs (hb ζ hζ)) (hN _) (hb0 ζ)
  have hbUc : ContinuousOn (fun ζ => U (b ζ)) (closedBall 0 1) := fun ζ hζ =>
    (ContinuousAt.comp (g := U) (hUc (hb ζ hζ) (hbU ζ hζ).1) hbc.continuousAt).continuousWithinAt
  obtain ⟨ε₁, hε₁, e1⟩ := exists_forall_of_isCompact (isCompact_closedBall (0 : ℂ) 1) hbUc
    (U := {p | alphaPart p.2 Z.spin Z.spinor ≠ 0}) (isOpen_ne_fun ((hα _).comp continuous_snd)
      continuous_const) fun ζ hζ => (hbU ζ hζ).2
  obtain ⟨ε₂, hε₂, e2⟩ := exists_forall_of_isCompact (isCompact_sphere (0 : ℂ) 1)
    (hbUc.mono sphere_subset_closedBall) (U := {p | 0 < (spinorInner Z.spin Z.spinor
      (alphaPart p.2 Z.spin χ) * (Z.rate * conj (b p.1).2)).re}) (isOpen_lt continuous_const
        (continuous_re.comp ((continuous_const.spinorInner continuous_const ((hα χ).comp
          continuous_snd)).mul (continuous_const.mul (continuous_conj.comp (continuous_snd.comp
            (hbc.comp continuous_fst))))))) fun ζ hζ => by
    have h3 := sphere_subset_closedBall hζ
    refine Z.re_spinorInner_pos (hrs (hb ζ h3)) (mul_ne_zero (ofReal_ne_zero.2 hρ0.ne')
      (ne_zero_of_mem_unit_sphere ⟨ζ, hζ⟩)) (hN _) (inv_pos.2 (Real.sqrt_pos.2 ?_))
    exact Matrix.dotProduct_self_star_pos_iff.2 (hbU ζ h3).1
  obtain ⟨ε₃, hε₃, e3⟩ := exists_forall_of_isCompact (isCompact_closedBall (0 : ℂ × ℂ) 2)
    (g := fun p => U (m p)) (fun p hp => (ContinuousAt.comp (g := U) (f := m) (hUc (h2 p hp).1
      (h2 p hp).2.1) hmc.continuousAt).continuousWithinAt) (U := {p | alphaPart p.2 Z.spin χ ≠ 0})
        (isOpen_ne_fun ((hα _).comp continuous_snd) continuous_const) fun p hp => (h2 p hp).2.2
  -- compact sets
  obtain ⟨η, hη, hdist⟩ := h.exists_lt_dist hN hκ.1.continuous hκ.2.1 ((isCompact_closedBall
    (0 : ℂ) 1).image hbc) (image_subset_iff.2 hb) (by rintro _ ⟨ζ, -, rfl⟩; exact hb0 ζ)
  let O := Z.toFun '' (Z.region ∩ (fun q => N.field (Z.toFun q)) ⁻¹' {0}ᶜ)
  have hO : IsOpen O := hf.isOpen_image he ((Z.contDiffOn_field.continuousOn.mono
    hrs).isOpen_inter_preimage Z.isOpen_region isOpen_compl_singleton) (inter_subset_left.trans hrs)
  have hOP : O ⊆ P := by
    rintro _ ⟨q, ⟨hq, h3⟩, rfl⟩
    exact hP ⟨⟨q, hq, rfl⟩, h3⟩
  let A := Z.toFun '' (m '' closedBall 0 2)
  have hAO : A ⊆ O := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨(h2 q hq).1, (h2 q hq).2.1⟩, rfl⟩
  have hA : IsCompact A := ((isCompact_closedBall 0 2).image hmc).image_of_continuousOn
    (hfc.mono (image_subset_iff.2 fun q hq => hrs (h2 q hq).1))
  let B := Z.toFun '' (b '' closedBall 0 1)
  have hBO : B ⊆ O := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨hb q hq, (hbU q hq).1⟩, rfl⟩
  have hB : IsCompact B := ((isCompact_closedBall 0 1).image hbc).image_of_continuousOn
    (hfc.mono (image_subset_iff.2 fun q hq => hrs (hb q hq)))
  refine ⟨K, A, hA, hAO.trans hOP, ?_⟩
  obtain ⟨A₁, C, hA₁, hA₁O, hC, hsm⟩ := HaveBoundsOver.exists_norm_snd_le (O := O) hdir hn hκ hr
    (fun A hA hAO => hz A hA (hAO.trans hOP)) hA hO hAO K
  obtain ⟨D, hD⟩ := hz (A ∪ B) (hA.union hB) (union_subset (hAO.trans hOP) (hBO.trans hOP))
  obtain ⟨ε, hε, hε₁', hε₂', hε₃'⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min ε₁ (min ε₂ ε₃), by positivity, by simp, by simp, by simp⟩
  filter_upwards [hsm, hD, h0 A₁ hA₁ (hA₁O.trans hOP) (1 / (4 * C)) (by positivity),
    h0 B hB (hBO.trans hOP) η hη, hr.eventually_gt_atTop 0, hr.eventually_gt_atTop (D / ε),
    (Real.tendsto_sqrt_atTop.comp hr).eventually_gt_atTop (4 * C)]
    with n hsm ⟨l, v', hv', hz'⟩ h3 h4 hr0 hrD hrC t
  have hnear {q : ℝ × ℂ} (hq : q ∈ Z.region) (hqA : Z.toFun q ∈ A ∪ B) (t : ℝ) :
      ‖v' t (Z.toFun q) - U q‖ < ε := by
    have h5 := (hv' t _ hqA).2.2
    rw [N.unitField_eq (subset_closure hq) v t] at h5
    exact lt_of_mul_lt_mul_left (h5.trans_lt ((div_lt_iff₀ hε).1 hrD)) hr0.le
  have hΨA : MapsTo (Z.lineBox t c ρ) (ball 0 2) (univ ×ˢ A) := fun p hp =>
    ⟨mem_univ _, _, ⟨p, ball_subset_closedBall hp, rfl⟩, rfl⟩
  let q₀ (p : ℂ × ℂ) : ℍ[ℝ] :=
    let α := alphaPart (v' (Z.lineBox t c ρ p).1 (Z.lineBox t c ρ p).2) Z.spin χ
    ‖α‖⁻¹ • α
  have hv1 {p : ℝ × Y} (hp : p.2 ∈ A ∪ B) : v' p.1 p.2 ⬝ᵥ v' p.1 p.2 = 1 ∧
      fieldDirection (W n) p.1 p.2 = v' p.1 p.2 ∧ 0 < fieldLength (r n) (W n) p.1 p.2 := by
    obtain ⟨h5, h6, -⟩ := hv' p.1 p.2 hp
    have h7 := h6.eventually_dotProduct_self.self_of_nhds
    have h8 := h6.length_bounds.2.1
    rw [fieldDirection_eq (mul_pos hr0 h8) h7 h5, fieldLength_eq hr0 h8.le h7 h5]
    exact ⟨h7, rfl, h8⟩
  have hb2 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have h0A := (hΨA (mem_ball_self two_pos)).2
  have hvs := (hv' 0 _ (.inl h0A)).2.1.smooth_direction
  have hq₀ : IsUnitSection he u (W n) (Z.lineBox t c ρ) q₀ := by
    have h5 (p : ℂ × ℂ) (hp : p ∈ ball 0 2) := e3 p (ball_subset_closedBall hp) _
      ((hnear (h2 p (ball_subset_closedBall hp)).1 (.inl (hΨA hp).2) (Z.lineBox t c ρ p).1).trans_le
        hε₃')
    have h6 : ContDiffOn ℝ ∞ (fun p => alphaPart (v' (Z.lineBox t c ρ p).1 (Z.lineBox t c ρ p).2)
        Z.spin χ) (ball 0 2) :=
      (contDiffOn_const.sub (((imQCLM.contDiff.comp_contDiffOn (contDiffOn_family hvs
        (hK t).contMDiffOn)).mul contDiffOn_const).mul (contDiffOn_const
          (c := imQ Z.spin)))).const_smul (1 / 2 : ℝ)
    refine ⟨((h6.norm ℝ h5).inv fun p hp => norm_ne_zero_iff.2 (h5 p hp)).smul h6, fun p hp =>
      ⟨norm_smul_inv_norm (h5 p hp), ?_⟩⟩
    obtain ⟨h7, h8, -⟩ := hv1 (p := Z.lineBox t c ρ p) (.inl (hΨA hp).2)
    rw [h8, show direction he u (Z.lineBox t c ρ p).2 = Z.spin from Z.isFlatLine.direction_eq _
      (hrs (h2 p (ball_subset_closedBall hp)).1), mul_smul_comm, smul_mul_assoc,
        imQ_mul_alphaPart h7 Z.isFlatLine.isFlatFrame.spinorDirection]
  let w := fieldCoordinate he u (fieldLength (r n) (W n))
    (fun t => ((z i n t).1, (√(r n))⁻¹ • (z i n t).2)) (Z.lineBox t c ρ) q₀
  obtain ⟨hwc, hwk⟩ := exists_hasWinding_discCount (D := D) hdir hr0 (fun t y hy =>
    ⟨(hv' t y (.inl hy)).1, (hv' t y (.inl hy)).2.1⟩) (z := z i n)
      ((hz' i).1 0 _ (.inl h0A)).smooth (hK t).contMDiffOn hΨA hq₀
  obtain ⟨k, hk, hkd⟩ := hwk fun x hx => by
    by_contra! h5
    have h6 : ((0 : ℂ), x) ∈ closedBall (0 : ℂ × ℂ) 1 := by simp [hx]
    obtain ⟨h7, h8, h9⟩ := hv1 (p := Z.lineBox t c ρ (0, x)) (.inl (hΨA (hb2 h6)).2)
    rw [norm_fieldCoordinate hn (h8 ▸ h7) (hq₀.2 _ (hb2 h6)).1 (hq₀.2 _ (hb2 h6)).2, div_pow,
      Real.sq_sqrt h9.le, div_lt_iff₀ h9] at h5
    have h10 : C * (1 / (4 * C)) = 1 / 4 := by field_simp
    have h11 := hsm i _ _ _ _ _ (h10.trans_le (by norm_num)) h3 (hK t) hΨA _ h6 h5
    have h12 : C * (1 / √(r n)) < 1 / 4 := by
      rw [Function.comp_apply] at hrC
      rw [mul_one_div, div_lt_iff₀ (lt_trans (by positivity) hrC)]
      linarith
    rw [mul_add, h10] at h11
    change ‖x‖ ≤ _ at h11
    linarith
  refine ⟨Z.lineBox t c ρ, J', q₀, by simp [FlatChart.lineBox], hK t, hΨA, hq₀, ?_⟩
  have hfb : ContinuousOn (fun ζ => Z.toFun (b ζ)) (closedBall 0 1) :=
    hfc.comp hbc.continuousOn fun ζ hζ => hrs (hb ζ hζ)
  have hζ2 (ζ : ℂ) (hζ : ζ ∈ sphere 0 1) : ((0 : ℂ), ζ) ∈ ball (0 : ℂ × ℂ) 2 :=
    hb2 (by simpa using hζ.le)
  have hΨb (ζ : ℂ) (hζ : ζ ∈ sphere 0 1) : Z.lineBox t c ρ (0, ζ) = (t, Z.toFun (b ζ)) := by
    simp only [FlatChart.lineBox, b, mem_sphere_zero_iff_norm.1 hζ]
    norm_num
  have hk1 : k = 1 := by
    refine eq_one_of_hasWinding (w := fun ζ => w (0, ζ)) (n := Z.spin) (χ := Z.spinor)
      (c := Z.rate * ρ) (d := fun ζ => v' t (Z.toFun (b ζ)))
        (φ := fun ζ => (√(r n))⁻¹ • (z i n t).2 (Z.toFun (b ζ)))
        Z.isFlatLine.isFlatFrame.spinorDirection ?_ ?_ (fun ζ hζ => ⟨?_, ?_, ?_⟩) ?_
          (fun ζ hζ => ⟨q₀ (0, ζ), (√(fieldLength (r n) (W n) (Z.lineBox t c ρ (0, ζ)).1
            (Z.lineBox t c ρ (0, ζ)).2))⁻¹, ?_, ?_, ?_, ?_, ?_⟩) hk
    · exact (hvs.continuous.comp (Continuous.prodMk_right t)).comp_continuousOn hfb
    · exact ((((hz' i).1 0 _ (.inl h0A)).smooth.2.continuous.comp
        (Continuous.prodMk_right t)).comp_continuousOn hfb)
    · exact (hv1 (p := (t, Z.toFun (b ζ))) (.inr ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩)).1
    · exact e1 ζ hζ _ ((hnear (hb ζ hζ) (.inr ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩) t).trans_le hε₁')
    · intro h5
      have h6 := (hv1 (p := (t, Z.toFun (b ζ))) (.inr ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩)).2.1
      rw [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm, smul_eq_zero_iff_right
        (inv_ne_zero (Real.sqrt_pos.2 hr0).ne')] at h5
      obtain ⟨q, hq, hqd⟩ := h4 (t, Z.toFun (b ζ)) (by
        rw [zeroSet, mem_ofPred_eq, alphaField, h6, Z.isFlatLine.direction_eq _ (hrs (hb ζ hζ))]
        exact h5) ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      exact (hdist _ ⟨ζ, hζ, rfl⟩ t q hq).not_ge hqd
    · exact hwc.comp (by fun_prop) fun ζ hζ => hb2 (by simpa using hζ.le)
    · exact inv_pos.2 (Real.sqrt_pos.2 (hv1 (.inl (hΨA (hζ2 ζ hζ)).2)).2.2)
    · exact (hq₀.2 _ (hζ2 ζ hζ)).1
    · have h5 := (hq₀.2 _ (hζ2 ζ hζ)).2
      rwa [(hv1 (.inl (hΨA (hζ2 ζ hζ)).2)).2.1, hΨb ζ hζ, Z.isFlatLine.direction_eq _ (hrs
        (hb ζ (sphere_subset_closedBall hζ)))] at h5
    · simp only [w, fieldCoordinate]
      rw [hΨb ζ hζ, Z.isFlatLine.direction_eq _ (hrs (hb ζ (sphere_subset_closedBall hζ))),
        ofReal_inv, ← div_eq_mul_inv]
      rfl
    · have hζ1 := sphere_subset_closedBall hζ
      obtain ⟨α, hα⟩ : ∃ α, α = alphaPart (v' t (Z.toFun (b ζ))) Z.spin χ := ⟨_, rfl⟩
      have h5 : 0 < (spinorInner Z.spin Z.spinor α * (Z.rate * conj (ρ * ζ))).re :=
        hα ▸ e2 ζ hζ _ ((hnear (hb ζ hζ1) (.inr ⟨_, ⟨ζ, hζ1, rfl⟩, rfl⟩) t).trans_le hε₂')
      have h6 : q₀ (0, ζ) = ‖α‖⁻¹ • α := by simp only [q₀, hΨb ζ hζ, hα]
      have h7 : α ≠ 0 := fun h7 => by
        have h8 := (hq₀.2 _ (hζ2 ζ hζ)).1
        rw [h6, h7, smul_zero, norm_zero] at h8
        exact zero_ne_one h8
      rw [map_mul, conj_ofReal, ← mul_assoc Z.rate] at h5
      rw [h6, spinorInner_smul_right, mul_assoc, re_ofReal_mul]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 h7)) h5
  rw [hkd, hk1, Int.cast_one]

/-- **The zeros near a zero of the field** count one across the surface. -/
theorem StillSet.HasSurface.exists_discCount_eq_one [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (hN : N.IsSlow (1 / 10))
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {p : ℕ} {κ : Y → EuclideanSpace ℝ (Fin p)}
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ κ ∧ Function.Injective κ ∧
      ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) κ y))
    {ι' : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {z : ι' → ℕ → ℝ → MonopoleFloer.Field Y}
    (hr : Tendsto r atTop atTop)
    {P : Set Y} (hP : {y ∈ (N.chart j).toFun '' (N.chart j).region | N.field y ≠ 0} ⊆ P)
    (hz : HaveBoundsOver he u r W (N.unitField v) P z) (i : ι') (h0 : ∀ A, IsCompact A → A ⊆ P →
      ∀ η > 0, ∀ᶠ n in atTop, IsNearOver κ A η (zeroSet he u (W n) (z i n)) (N.surface V S))
    (hj : (0, 0) ∈ (N.chart j).region) {s x₀ : ℝ} (hs : s = 1 ∨ s = -1) (hx₀ : 0 < x₀)
    (hx : ∀ x ∈ Ioo 0 x₀, 0 < (N.chart j).length (s * x) ∧ (N.chart j).length (-s * x) < 0) :
    ∃ x ∈ Ioo 0 x₀, ∃ (K : ℝ) (A : Set Y), IsCompact A ∧ A ⊆ P ∧
      ∀ᶠ n in atTop, ∀ t, ∃ Ψ J' q, Ψ 0 = (t, (N.chart j).toFun (s * x, 0)) ∧
        MovingPath.IsAxisChart he (N.unitField v) K (N.surface V S) Ψ J' ∧
        MapsTo Ψ (ball 0 2) (univ ×ˢ A) ∧ IsUnitSection he u (W n) Ψ q ∧
          discCount he u (r n) (W n) (z i n) Ψ q = 1 := by
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (N.chart j).isOpen_region _ hj
  obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hx₀ hδ)
  have hx3 : x ∈ Ioo 0 x₀ := ⟨hx1, hx2.trans_le (min_le_left _ _)⟩
  obtain ⟨hl, hl'⟩ := hx x hx3
  rw [neg_mul] at hl'
  refine ⟨x, hx3, h.exists_discCount_eq_one_of_length (fun t => ?_) hdir hn hκ hr hP hz i h0 h1
    (lt_of_eq_of_lt ?_ (hx2.trans_le (min_le_right _ _))) hl hl'⟩
  · linarith [(hN j).1 t, norm_nonneg (N.chart j).rate]
  · rcases hs with rfl | rfl <;> simp [abs_of_pos hx1]

end SeibergWitten.VortexEnd

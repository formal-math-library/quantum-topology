/-
Attaching links of Morse functions and their gradient-like fields as nodes of the proof.
-/
import Canon.Bridge.Proofs.Morse.Boxes
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Belt
import Canon.Lemmas.Links5.Proofs.Cerf.Normals
import Canon.Lemmas.Links5.Proofs.Cerf.ProofIsotopies
import Canon.Published5.Cerf.MorseLink

/-!
# The attaching links of a gradient-like field are nodes of the proof

A gradient-like field in normal form has rate two at its zeros, and half of it is a pseudo-gradient
of the proof with linear zeros.  The solid torus `|x|² = 2 δ² + |y|²` about the descending circle of
a critical point of index two, by which the attaching circle is framed, and the side `|x| = r` of a
linear box are passed by the same orbits.  So the attaching link of the field is a node of the
proof, up to an isotopy of the tubes in the level.

## Main definitions

* `Links5.Cerf.half X`: half of a field.

## Main results

* `Links5.Cerf.exists_isFieldNode`: an attaching link of a function and its field is a node of the
  proof.
-/

open Set Filter Function Metric HandleCalculus.Cerf Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

/-- An open set of times which contains a segment contains an open interval about it. -/
theorem exists_Ioo_of_uIcc_subset {V : Set ℝ} (hV : IsOpen V) {a b : ℝ} (h : uIcc a b ⊆ V) :
    ∃ l u, a ∈ Ioo l u ∧ b ∈ Ioo l u ∧ Ioo l u ⊆ V := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨l, u, hb, ha, H⟩ := this (uIcc_comm a b ▸ h) (not_le.1 hab).le
    exact ⟨l, u, ha, hb, H⟩
  rw [uIcc_of_le hab] at h
  obtain ⟨l, u, ha, hl⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hV.mem_nhds (h (left_mem_Icc.2 hab)))
  obtain ⟨l', u', hb, hu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 (hV.mem_nhds (h (right_mem_Icc.2 hab)))
  refine ⟨l, u', ⟨ha.1, hab.trans_lt hb.2⟩, ⟨ha.1.trans_le hab, hb.2⟩, fun s hs => ?_⟩
  rcases lt_or_ge s a with h1 | h1
  · exact hl ⟨hs.1, h1.trans ha.2⟩
  · rcases le_or_gt s b with h2 | h2
    exacts [h ⟨h1, h2⟩, hu ⟨hb.1.trans h2, hs.2⟩]

/-- In a chart in which a field is linear the flow is linear as long as the orbit stays in the
chart. -/
theorem flow_symm_of_segment {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {p : M} {i : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (he : IsLinearChart X p i e)
    (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (h : ∀ s ∈ uIcc 0 t, linFlow i s y ∈ e.target) :
    φ t (e.symm y) = e.symm (linFlow i t y) := by
  have hc : Continuous fun s => linFlow i s y :=
    (contDiff_linFlow (i := i)).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨l, u, h0, ht, hsub⟩ := exists_Ioo_of_uIcc_subset (e.open_target.preimage hc) h
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 (hX.of_le (by simp))
    ((hφ.isIntegralCurve _).isMIntegralCurveOn _)
    (fun s hs => (he.hasMFDerivAt_symm_linFlow (hsub hs)).hasMFDerivWithinAt)
    (by simp [hφ.map_zero]) ht

/-- The normal coordinate in which the solid torus `|x|² = 2 + |y|²` is met by the orbits through
the narrow solid torus `|x| = κ`. -/
theorem exists_normal_coordinate {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ k : ℂ → ℝ, ContDiff ℝ ∞ k ∧ 0 < k 0 ∧ Injective (fun w => k w • w) ∧
      (∀ w, Injective (fderiv ℝ (fun w => k w • w) w)) ∧
      ∀ w, ‖k w • w‖ ≤ 1 ∧ √(2 + ‖k w • w‖ ^ 2) • (k w • w) = κ ^ 2 • squash w := by
  set q : ℂ → ℝ := fun w => √(1 + κ ^ 4 * ‖squash w‖ ^ 2)
  have hq0 : ∀ w, 0 < 1 + κ ^ 4 * ‖squash w‖ ^ 2 := fun w => by positivity
  have hq : ContDiff ℝ ∞ q := (contDiff_const.add (contDiff_const.mul
    (contDiff_squash.norm_sq ℝ))).sqrt fun w => (hq0 w).ne'
  have hq1 : ∀ w, 0 < 1 + q w := fun w => by positivity
  set k : ℂ → ℝ := fun w => κ ^ 2 / √(1 + q w) * (√(1 + ‖w‖ ^ 2))⁻¹
  have hk : ContDiff ℝ ∞ k := (contDiff_const.div ((contDiff_const.add hq).sqrt
    fun w => (hq1 w).ne') fun w => (Real.sqrt_pos.2 (hq1 w)).ne').mul
      (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity).inv
        fun w => by positivity)
  have e : ∀ w, k w • w = (κ ^ 2 / √(1 + q w)) • squash w := fun w => by
    simp only [k, squash, smul_smul]
  have hn : ∀ w, ‖k w • w‖ ^ 2 = q w - 1 := fun w => by
    rw [e, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (hq1 w).le, div_mul_eq_mul_div, div_eq_iff (hq1 w).ne']
    have := Real.sq_sqrt (hq0 w).le
    linear_combination -this
  have hmain : ∀ w, √(2 + ‖k w • w‖ ^ 2) • (k w • w) = κ ^ 2 • squash w := fun w => by
    rw [hn, e, smul_smul, show 2 + (q w - 1) = 1 + q w by ring,
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (hq1 w)).ne']
  have hκ2 : κ ^ 2 ≠ 0 := by positivity
  have hinv : ∀ w, (κ ^ 2)⁻¹ • (√(2 + ‖k w • w‖ ^ 2) • (k w • w)) = squash w := fun w => by
    rw [hmain, smul_smul, inv_mul_cancel₀ hκ2, one_smul]
  refine ⟨k, hk, by positivity, fun w w' h => ?_, fun w => ?_, fun w => ⟨?_, hmain w⟩⟩
  · have h1 := hinv w
    simp only at h
    rw [h, hinv] at h1
    rw [← unsquash_squash w, ← h1, unsquash_squash]
  · refine injective_fderiv_of_leftInverse
      (K := fun v => unsquash ((κ ^ 2)⁻¹ • (√(2 + ‖v‖ ^ 2) • v))) ?_
      ((hk.smul contDiff_id).differentiable (by simp) w) (Eventually.of_forall fun w => ?_)
    · have h1 : ContDiff ℝ ∞ fun v : ℂ => (κ ^ 2)⁻¹ • (√(2 + ‖v‖ ^ 2) • v) :=
        (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity).smul
          contDiff_id).const_smul _
      refine ((contDiffAt_unsquash ?_).comp _ h1.contDiffAt).differentiableAt
        (n := (∞ : WithTop ℕ∞)) (by simp)
      rw [hinv]
      exact norm_squash_lt_one w
    · show unsquash _ = w
      rw [hinv, unsquash_squash]
  · have h1 : q w ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by
      have h2 := pow_le_one₀ hκ.le hκ1 (n := 4)
      have h3 := pow_le_one₀ (norm_nonneg _) (norm_squash_lt_one w).le (n := 2)
      have h4 := mul_le_one₀ h2 (by positivity) h3
      linarith⟩
    have := hn w
    nlinarith [norm_nonneg (k w • w)]

/-- An integral curve through two points is an orbit of the flow of half the field. -/
theorem exists_flow_eq_of_isMIntegralCurve {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ fun x => (2⁻¹ : ℝ) • X x) {γ : ℝ → M}
    (hγ : IsMIntegralCurve (I := 𝓡 n) γ fun x => X x) {x y : M} (hx : x ∈ range γ)
    (hy : y ∈ range γ) : ∃ t, φ t x = y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have h := (hγ.comp_add a).comp_mul 2⁻¹
  have hY := Manifold.contMDiff_halfField hX
  have e := isMIntegralCurve_eq_of_contMDiff (fun _ => BoundarylessManifold.isInteriorPoint)
    (hY.of_le (by simp)) (hφ.isIntegralCurve (γ a)) h (t₀ := 0) (by simp [hφ.map_zero])
  refine ⟨(b - a) * 2, (congrFun e _).trans ?_⟩
  simp

/-- The norm of a point of four-space read as a pair of complex numbers. -/
theorem norm_boxCoords_sq (q : ℂ × ℂ) : ‖boxCoords q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp [boxCoords, saddleEquiv_apply]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x}

/-- A field as a map to the model space. -/
def toModel (X : ∀ x : M, TangentSpace (𝓡 4) x) : M → EuclideanSpace ℝ (Fin 4) := X

/-- Half of a field, as a map to the model space. -/
def half (X : ∀ x : M, TangentSpace (𝓡 4) x) (x : M) : EuclideanSpace ℝ (Fin 4) :=
  (2⁻¹ : ℝ) • toModel X x

/-- Half of a pseudo-gradient in normal form is a pseudo-gradient of the proof. -/
theorem isPseudoGradient_half (h : Export.Manifold.IsPseudoGradient 4 f X) :
    IsPseudoGradient f (half X) where
  contMDiff_field := h.contMDiff_field.const_smul_section
  eq_zero p hp := by rw [half, show toModel X p = 0 from h.eq_zero p hp, smul_zero]
  pos x hx := by
    rw [half, map_smul]
    exact mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) (h.pos x hx)

/-- The linear zeros of half a pseudo-gradient in normal form. -/
theorem isLinearZero_half_iff [T2Space M] (h : Export.Manifold.IsPseudoGradient 4 f X) (p : M)
    (i : ℕ) : IsLinearZero (half X) p i ↔
      Manifold.IsCriticalPoint (𝓡 4) f p ∧ Manifold.morseIndexB (𝓡 4) f p = i := by
  have hcrit : ∀ p, toModel X p = 0 → Canon.IsCriticalPoint (𝓡 4) f p := fun p =>
    Manifold.isCriticalPoint_of_eq_zero (X := toModel X) h.pos
  refine (Manifold.isLinearZero_halfField_iff (X := toModel X) h.contMDiff_field h.pos h.eq_zero
    (fun p hp => Manifold.exists_isMorseChart_of_normalForm h (hcrit p hp)) p i).trans
      (and_congr_left' ⟨hcrit p, h.eq_zero p⟩)

omit [IsManifold (𝓡 4) ∞ M] in
/-- A chart in which a field has rate two is a linear chart of half the field. -/
theorem isLinearChart_half {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (hp : p ∈ e.source) (hp0 : e p = 0)
    (h : ∀ x ∈ e.source, mfderiv (𝓡 4) (𝓡 4) e x (X x) =
      !₂[-2 * e x 0, -2 * e x 1, 2 * e x 2, 2 * e x 3]) : IsLinearChart (half X) p 2 e := by
  refine ⟨he, hp, hp0, fun x hx l => ?_⟩
  rw [half, map_smul, PiLp.smul_apply,
    show differential (𝓡 4) (𝓡 4) e x (toModel X x) = _ from h x hx]
  fin_cases l <;> simp [morseSign]

/-- In a linear chart of index two the orbit of `(a u, v)`, with `|u| = 1`, passes `(b u, w)` if
`a v = b w` and both points lie in a ball of the chart. -/
theorem exists_flow_symm_boxCoords [T2Space M] {Y : M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M → M} {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (he : IsLinearChart Y p 2 e) (hφ : IsFlowOf φ Y)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (ht : closedBall 0 ρ ⊆ e.target)
    {u v w : ℂ} (hu : ‖u‖ = 1) (h : a • v = b • w) (hv : a ^ 2 + ‖v‖ ^ 2 ≤ ρ ^ 2)
    (hw : b ^ 2 + ‖w‖ ^ 2 ≤ ρ ^ 2) :
    ∃ t, φ t (e.symm (boxCoords (a • u, v))) = e.symm (boxCoords (b • u, w)) := by
  have hlin : ∀ s, linFlow 2 s (boxCoords (a • u, v)) = boxCoords (boxFlow s (a • u, v)) :=
    fun s => linFlow_saddleEquiv _ s _
  set τ := Real.log (a / b)
  have hτ : Real.exp τ = a / b := Real.exp_log (by positivity)
  have hw' : Real.exp τ • v = w := by
    rw [hτ, div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have hb' : Real.exp (-τ) * a = b := by
    rw [Real.exp_neg, hτ]
    field_simp
  have hconv : ConvexOn ℝ univ fun s : ℝ =>
      a ^ 2 * Real.exp (-2 * s) + ‖v‖ ^ 2 * Real.exp (2 * s) :=
    ((convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (-2))).smul (sq_nonneg a)).add
      ((convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ 2)).smul (sq_nonneg ‖v‖))
  have hn : ∀ s, ‖boxCoords (boxFlow s (a • u, v))‖ ^ 2 =
      a ^ 2 * Real.exp (-2 * s) + ‖v‖ ^ 2 * Real.exp (2 * s) := fun s => by
    rw [norm_boxCoords_sq, boxFlow_apply]
    simp only [norm_smul, Real.norm_eq_abs, Real.abs_exp, hu, mul_one, abs_of_pos ha]
    rw [show -2 * s = -s + -s by ring, show 2 * s = s + s by ring, Real.exp_add, Real.exp_add]
    ring
  refine ⟨τ, ?_⟩
  rw [flow_symm_of_segment he hφ hY fun s hs => ht ?_, hlin, boxFlow_apply]
  · simp only [smul_smul, hb', hw']
  · rw [hlin, mem_closedBall_zero_iff, ← pow_le_pow_iff_left₀ (norm_nonneg _) hρ two_ne_zero, hn]
    refine (hconv.le_max_of_mem_segment (mem_univ 0) (mem_univ τ)
      (segment_eq_uIcc (0 : ℝ) τ ▸ hs)).trans (max_le ?_ ?_)
    · simpa using hv
    · rw [← hn, norm_boxCoords_sq, boxFlow_apply]
      simpa only [smul_smul, hb', hw', norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs] using hw

/-- The orbits through the solid torus `|x| = r` of a linear chart pass the solid torus
`|x|² = 2 δ² + |y|²`. -/
theorem exists_flow_attaching [T2Space M] {Y : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    {p : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} (he : IsLinearChart Y p 2 e)
    (hφ : IsFlowOf φ Y)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    {r δ ρ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hrρ : 2 * r ≤ ρ) (hδρ : 2 * δ ≤ ρ)
    (ht : closedBall 0 ρ ⊆ e.target) (t : ℝ) {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : δ ^ 2 • √(2 + ‖w‖ ^ 2) • w = r ^ 2 • v) :
    ∃ τ, φ τ (e.symm (boxCoords (r • ((Circle.exp t : ℂ), v)))) =
      e.symm (δ • !₂[√(2 + ‖w‖ ^ 2) * Real.cos t, √(2 + ‖w‖ ^ 2) * Real.sin t, w.re, w.im]) := by
  have hv2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hv (n := 2)) (sq_nonneg r)
  have hw2 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw (n := 2)) (sq_nonneg δ)
  have hr2 := pow_le_pow_left₀ (by positivity) hrρ 2
  have hδ2 := pow_le_pow_left₀ (by positivity) hδρ 2
  obtain ⟨τ, hτ⟩ := exists_flow_symm_boxCoords he hφ hY (b := δ * √(2 + ‖w‖ ^ 2)) hr
    (by positivity) (by linarith) ht (v := r • v) (w := δ • w) (Circle.norm_coe (Circle.exp t))
    (by
      rw [smul_smul r r v, ← sq, ← h]
      module)
    (by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith)
    (by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith)
  refine ⟨τ, Eq.trans hτ (congrArg e.symm ?_)⟩
  ext l
  fin_cases l <;> simp [boxCoords, saddleEquiv_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_assoc]

/-- Numbers below finitely many positive bounds. -/
theorem exists_pos_le_one_forall_le {m : ℕ} {b : Fin m → ℝ} (hb : ∀ i, 0 < b i) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ i, κ ≤ b i := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, δ ≤ b i :=
    eventually_all.2 fun i => nhdsWithin_le_nhds (Iic_mem_nhds (hb i))
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  obtain ⟨δ, h1, h2, h3⟩ := (h1.and (h2.and
    (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ)))).exists
  exact ⟨δ, h3, h2, h1⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- Charts centred at distinct points contain cubes with disjoint images. -/
theorem exists_disjoint_coordBox [T2Space M] {m : ℕ} {p : Fin m → M} (hp : Injective p)
    {e : Fin m → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hpe : ∀ i, p i ∈ (e i).source) (hep : ∀ i, e i (p i) = 0) :
    ∃ R : Fin m → ℝ, (∀ i, 0 < R i) ∧ (∀ i, coordBox (R i) ⊆ (e i).target) ∧
      Pairwise fun i j =>
        Disjoint ((e i).symm '' coordBox (R i)) ((e j).symm '' coordBox (R j)) := by
  obtain ⟨U, hU, hdis⟩ := (finite_range p).t2_separation
  have hR : ∀ i, ∃ r, 0 < r ∧ coordBox r ⊆ (e i).target ∩ (e i).symm ⁻¹' U (p i) := fun i => by
    have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ (e i).target := hep i ▸ (e i).map_source (hpe i)
    refine exists_coordBox_subset (inter_mem ((e i).open_target.mem_nhds h0)
      (((e i).continuousAt_symm h0).preimage_mem_nhds ((hU (p i)).2.mem_nhds ?_)))
    rw [← hep i, (e i).left_inv (hpe i)]
    exact (hU _).1
  choose R hR0 hRs using hR
  exact ⟨R, hR0, fun i y hy => (hRs i hy).1, fun i j hij =>
    (hdis (mem_range_self i) (mem_range_self j) (hp.ne hij)).mono
      (image_subset_iff.2 fun y hy => (hRs i hy).2) (image_subset_iff.2 fun y hy => (hRs j hy).2)⟩

variable [CompactSpace M] [T2Space M] {N : Published5.Cerf.AttachingLink M}

/-- **An attaching link of a Morse function and its field is a node of the proof**, for half the
field, up to an isotopy of the tubes in the level. -/
theorem exists_isFieldNode (h : Published5.Cerf.IsAttachingLinkOf f X N) {φ : ℝ → M → M}
    (hφ : IsFlowOf φ (half X)) :
    ∃ A B : Node M, IsFieldNode (half X) φ A ∧ A.cut = N.cut ∧ Shows B N ∧ A.IsTubeIsotopy B := by
  have hpg := isPseudoGradient_half h.isPseudoGradient
  have hY := hpg.contMDiff_field
  have hlin := isLinearZero_half_iff h.isPseudoGradient
  obtain ⟨p, hp⟩ := h.exists_equiv
  choose e he δ hpe hep hform hδ ht hT using hp
  have hec : ∀ i, IsLinearChart (half X) (p i) 2 (e i) := fun i =>
    isLinearChart_half (he i) (hpe i) (hep i) fun x hx => (hform i x hx).2
  -- disjoint boxes in one proportion to the given solid tori
  obtain ⟨R, hR0, hRt, hdis⟩ := exists_disjoint_coordBox
    (Subtype.val_injective.comp p.injective) hpe hep
  obtain ⟨κ, hκ, hκ1, hκR⟩ := exists_pos_le_one_forall_le fun i =>
    div_pos (hR0 i) (mul_pos two_pos (hδ i))
  have hr : ∀ i, 0 < 2 * (κ * δ i) := fun i => mul_pos two_pos (mul_pos hκ (hδ i))
  have hbox : ∀ i, coordBox (2 * (κ * δ i)) ⊆ (coordBox (R i) : Set (EuclideanSpace ℝ (Fin 4))) :=
    fun i y hy l => (hy l).trans (by
      have := (le_div_iff₀ (mul_pos two_pos (hδ i))).1 (hκR i)
      linarith)
  obtain ⟨k, hk, hk0, hkinj, hkd, hkw⟩ := exists_normal_coordinate hκ hκ1
  set c : Fin N.numTubes → ℂ × ℂ → M :=
    fun i q => (e i).symm (boxCoords ((2 * (κ * δ i) / 2) • q)) with hcdef
  have hc0 : ∀ i, c i 0 = p i := fun i => by
    simp only [hcdef, smul_zero, map_zero]
    rw [← hep i, (e i).left_inv (hpe i)]
  have hside : ∀ i s w, ∃ t, φ t (c i ((Circle.exp s : ℂ), squash w)) =
      N.tube i (s, k w • w) := fun i s w => by
    obtain ⟨γ, hγ, h1, h2⟩ := hT i s _ (hkw w).1
    obtain ⟨t₁, ht₁⟩ := exists_flow_attaching (hec i) hφ hY (mul_pos hκ (hδ i)) (hδ i)
      (by nlinarith [hδ i]) le_rfl (ht i) s (norm_squash_lt_one w).le (hkw w).1
      (by rw [(hkw w).2, smul_smul, mul_pow, mul_comm])
    obtain ⟨t₂, ht₂⟩ := exists_flow_eq_of_isMIntegralCurve (X := toModel X)
      h.isPseudoGradient.contMDiff_field hφ hγ h2 h1
    refine ⟨t₂ + t₁, ?_⟩
    rw [hφ.map_add, ← ht₂, ← ht₁]
    simp only [hcdef, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))]
  -- the tubes of the node of the proof
  obtain ⟨B, hB, -⟩ := exists_shows N
  obtain ⟨b, hb⟩ := hB.exists_equiv
  have hiso := areIsotopicTubes_comp_smul (hB.isRegular.isTubeSystem.reindex b) hk hk0 hkinj hkd
  have htube : (fun i (q : ℝ × ℂ) => B.tube (b i) (q.1, k q.2 • q.2)) =
      fun i q => N.tube i (q.1, k q.2 • q.2) :=
    funext fun i => funext fun q => hb i q.1 _ (hkw q.2).1
  rw [htube, hB.level_eq] at hiso
  refine ⟨⟨N.cut, N.numTubes, fun i q => N.tube i (q.1, k q.2 • q.2)⟩, B,
    isFieldNode_of_boxes hY hφ (fun q hq => ⟨_, (hlin q _).2 ⟨?_, rfl⟩⟩) ⟨N.contMDiff_cut,
      fun x hx => ?_⟩ (fun q i hq => ?_) ?_ (fun i => isFlowBox_chart hY hφ (hec i) (hr i)
        fun y hy => hRt i (hbox i hy)) (fun i j hij => ?_) (fun q => ?_) hside, rfl, hB,
    isTubeIsotopy_of_areIsotopicTubes hB.low_eq hB.level_eq (Equiv.refl _) b hiso.symm⟩
  · exact Manifold.isCriticalPoint_of_eq_zero hpg.pos hq
  · rw [half, map_smul]
    exact mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) (h.pos x hx)
  · obtain ⟨hq0, rfl⟩ := (hlin q i).1 hq
    refine ⟨fun hn => ?_, h.neg_of_index_le_one q hq0⟩
    by_contra hgt
    exact (h.pos_of_two_le_index q hq0 (by omega)).not_gt hn
  · obtain ⟨H, -, hH, -, h1⟩ := hiso
    exact h1 ▸ hH 1
  · refine (hdis hij).mono ?_ ?_ <;>
    · rintro _ ⟨q, hq, rfl⟩
      exact mem_image_of_mem _ (hbox _ (boxCoords_smul_mem_coordBox (hr _).le hq))
  · rw [hlin]
    refine ⟨fun hq => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := p.surjective ⟨q, hq⟩
      exact ⟨i, (hc0 i).trans (congrArg _ hi)⟩
    · exact (hc0 i).symm.trans hi ▸ (p i).2

end Links5.Cerf

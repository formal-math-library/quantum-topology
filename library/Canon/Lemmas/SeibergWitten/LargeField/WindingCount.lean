/-
The two-form of the zeros of a path of spinors counts the zeros on discs.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.EmbeddedContact.ThickCurve.Winding
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormCount
import Canon.Lemmas.SeibergWitten.LargeField.DiscSection
import Canon.Lemmas.SeibergWitten.LargeField.LineConnection
import Canon.Lemmas.SeibergWitten.LargeField.LocalSection

/-!
# Zeros on discs

The part `α` of a path of spinors is a section of a complex line bundle over `ℝ × Y`. The integral
of the two-form of its zeros over a disc is its winding number along the boundary, if `α` is long
there. So the two-form counts the zeros of `α` on discs, with signs.

## Main result

* `SeibergWitten.LargeField.IsWindingForm.exists_isDiscCount`
-/

open Complex Set Metric MeasureTheory Manifold FurtherProofs.MonopoleKnot EmbeddedContact
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {W : Set (ℂ × ℂ)} {p : ℂ × ℂ}

include hn hv1 in
/-- The length of the coordinate of `α`. -/
theorem norm_lineCoordinate
    (hq : ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) :
    ‖lineCoordinate he u v z Φ q p‖ = ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ := by
  rw [lineCoordinate, spinorInner_eq_spinorQuotient]
  exact norm_spinorQuotient (hn _) hq.2 (imQ_mul_alphaPart (hv1 _) (hn _)) hq.1

/-- The winding number of a curve in terms of a logarithm. -/
private theorem hasWinding_mul_exp {A : ℝ → ℝ} (hA : ∀ t, 0 < A t) {ψ : ℝ → ℂ} (hψ : Continuous ψ)
    {N : ℝ} {k : ℤ} (h : (ψ N).im - (ψ 0).im = 2 * Real.pi * k) :
    Ends.HasWinding (fun t => A t * exp (ψ t)) N k := by
  refine ⟨fun t => mul_ne_zero (ofReal_ne_zero.2 (hA t).ne') (exp_ne_zero _),
    fun t => (ψ t).im / (2 * Real.pi), by fun_prop, fun t => ?_, ?_⟩
  · beta_reduce
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hA t).le, norm_exp, ofReal_mul, mul_assoc,
      ofReal_exp, ← exp_add]
    congr 2
    conv_lhs => rw [← re_add_im (ψ t)]
    have := Real.pi_ne_zero
    push_cast
    field_simp
  · rw [← sub_div, h]
    field_simp

/-- The product with a spinor of type `α` depends on the part `α` only. -/
theorem spinorInner_alphaPart {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {φ ψ : ℍ[ℝ]}
    (hψ : imQ v * ψ = ψ * imQ n) : spinorInner n ψ (alphaPart v n φ) = spinorInner n ψ φ := by
  have h1 (a : ℍ[ℝ]) : ⟪alphaPart v n a, ψ⟫ = ⟪a, ψ⟫ := by
    have h2 := inner_mul_imQ n (imQ v * a) ψ
    rw [← hψ, inner_imQ_mul, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul,
      inner_neg_right, neg_neg] at h2
    rw [alphaPart, real_inner_smul_left, inner_sub_left, h2]
    ring
  have h3 : alphaPart v n φ * imQ n = alphaPart v n (φ * imQ n) := by
    simp only [alphaPart, smul_mul_assoc, sub_mul, mul_assoc]
  rw [spinorInner_eq_spinorQuotient, spinorInner_eq_spinorQuotient, spinorQuotient, spinorQuotient,
    h3, h1, h1]

variable (hz : MonopoleFloer.IsSmoothFamily z) (hτ : IsWindingForm he u v z τ)

include hdir hn hv in
/-- Unit sections near a point, where `v` is a unit field. -/
theorem exists_line_section_of_forall [T2Space Y] [CompactSpace Y] (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W)
    (h1 : ∀ p ∈ W, v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1) (hp : p ∈ W) :
    ∃ (W' : Set (ℂ × ℂ)) (q : ℂ × ℂ → ℍ[ℝ]), IsOpen W' ∧ p ∈ W' ∧ W' ⊆ W ∧ ContDiffOn ℝ ∞ q W' ∧
      ∀ p ∈ W', ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2) := by
  obtain ⟨s, hs, hs1⟩ := exists_unit_section_where (he := he) (u := u) hdir hn hv (Φ p).2
  obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 hs1
  have hΦ2 := (contMDiff_snd.comp_contMDiffOn hΦ).continuousOn
  exact ⟨_, fun x => s (Φ x).2, hΦ2.isOpen_inter_preimage hW hVo, ⟨hp, hyV⟩, inter_subset_left,
    contDiffOn_family (f := fun _ => s) (isSmoothFunctionFamily_const hs)
      (hΦ.mono inter_subset_left), fun x hx => ⟨(hV _ hx.2).1, (hV _ hx.2).2 (h1 x hx.1)⟩⟩

include hdir hn hv hv1 in
/-- Unit sections near a point. -/
theorem exists_line_section [T2Space Y] [CompactSpace Y] (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) (hp : p ∈ W) :
    ∃ (W' : Set (ℂ × ℂ)) (q : ℂ × ℂ → ℍ[ℝ]), IsOpen W' ∧ p ∈ W' ∧ W' ⊆ W ∧ ContDiffOn ℝ ∞ q W' ∧
      ∀ p ∈ W', ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2) :=
  exists_line_section_of_forall hdir hn hv hW hΦ (fun _ _ => hv1 _) hp

include hdir hn hv hz hτ in
/-- The two-form of the zeros is smooth and closed where `v` is a unit field. -/
theorem IsWindingForm.contDiffOn_boxForm_of_forall [T2Space Y] [CompactSpace Y] (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W)
    (h1 : ∀ p ∈ W, v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1) :
    ContDiffOn ℝ ∞ (boxForm Φ τ) W ∧ ∀ p ∈ W, extDeriv (boxForm Φ τ) p = 0 := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have h (p) (hp : p ∈ W) : ∃ w A W', IsOpen W' ∧ p ∈ W' ∧ ContDiffOn ℝ ∞ w W' ∧
      ContDiffOn ℝ ∞ A W' ∧ boxForm Φ τ =ᶠ[𝓝 p] windingForm w A := by
    obtain ⟨W', q, hW', hp', hWW, hq, hq1⟩ :=
      exists_line_section_of_forall hdir hn hv hW hΦ h1 hp
    exact ⟨_, _, W', hW', hp', contDiffOn_lineCoordinate hdir (hΦ.mono hWW) hq hv hz,
      contDiffOn_lineConnection hdir hW' (hΦ.mono hWW) hq ha,
      Filter.eventually_of_mem (hW'.mem_nhds hp') (hτ Φ q W' hW' (hΦ.mono hWW) hq hq1)⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
  obtain ⟨w, A, W', hW', hp', hw, hA, hτ'⟩ := h p hp
  · exact (((contDiffOn_windingForm hW' hw hA).contDiffAt (hW'.mem_nhds hp')).congr_of_eventuallyEq
      hτ').contDiffWithinAt
  · rw [hτ'.extDeriv_eq, extDeriv_windingForm hW' hw hA hp']

include hdir hn hv hv1 hz hτ in
/-- The two-form of the zeros is smooth and closed. -/
theorem IsWindingForm.contDiffOn_boxForm [T2Space Y] [CompactSpace Y] (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) :
    ContDiffOn ℝ ∞ (boxForm Φ τ) W ∧ ∀ p ∈ W, extDeriv (boxForm Φ τ) p = 0 :=
  hτ.contDiffOn_boxForm_of_forall hdir hn hv hz hW hΦ fun _ _ => hv1 _

include hdir hn hv hz hτ in
/-- The two-form of the zeros vanishes where `α` is long and `v` is a unit field. -/
theorem IsWindingForm.eq_zero_of_eventually [T2Space Y] [CompactSpace Y] {r : ℝ × Y}
    (h1 : ∀ᶠ y in 𝓝 r.2, v y ⬝ᵥ v y = 1) (hr : r ∉ smallSet he u v z) : τ r = 0 := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  obtain ⟨Φ, W, hW, hΦ, p, hp, rfl, hs⟩ := exists_surjective_boxDeriv r
  obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 h1
  obtain ⟨W', q, hW', hp', hWW, hq, hq1⟩ := exists_line_section_of_forall hdir hn hv
    ((contMDiff_snd.comp_contMDiffOn hΦ).continuousOn.isOpen_inter_preimage hW hVo)
    (hΦ.mono inter_subset_left) (fun x hx => hV _ hx.2) ⟨hp, hpV⟩
  have hΦ' := hΦ.mono (hWW.trans inter_subset_left)
  have h2 := (hτ Φ q W' hW' hΦ' hq hq1 p hp').trans (windingForm_eq_zero hW'
    (contDiffOn_lineCoordinate hdir hΦ' hq hv hz) (contDiffOn_lineConnection hdir hW' hΦ' hq ha) hp'
    ((not_lt.1 hr).trans_eq ?_))
  swap
  · rw [lineCoordinate, spinorInner_eq_spinorQuotient]
    exact congrArg (· ^ 2) (norm_spinorQuotient (hn _) (hq1 p hp').2
      (imQ_mul_alphaPart (hV _ hpV) (hn _)) (hq1 p hp').1).symm
  refine ContinuousAlternatingMap.ext fun m => ?_
  choose m' hm' using fun i => hs (m i)
  rw [← funext hm']
  exact congrArg (fun T => T m') h2

include hdir hn hv hv1 hz hτ in
/-- The two-form of the zeros vanishes where `α` is long. -/
theorem IsWindingForm.eq_zero [T2Space Y] [CompactSpace Y] {r : ℝ × Y}
    (hr : r ∉ smallSet he u v z) : τ r = 0 :=
  hτ.eq_zero_of_eventually hdir hn hv hz (.of_forall hv1) hr

include hdir hn hv hz hτ in
/-- The two-form of the zeros on a disc with a unit section, if `v` is a unit field there. -/
theorem IsWindingForm.discDensity_eq {D : ℂ → ℝ × Y}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) {q : ℂ → ℍ[ℝ]} {V : Set ℂ} (hV : IsOpen V)
    (hq : ContDiffOn ℝ ∞ q V) (hv1 : ∀ ζ ∈ V, v (D ζ).2 ⬝ᵥ v (D ζ).2 = 1)
    (hq1 : ∀ ζ ∈ V, ‖q ζ‖ = 1 ∧ imQ (v (D ζ).2) * q ζ = q ζ * imQ (direction he u (D ζ).2))
    (hDZ : ∀ ζ, ‖ζ‖ = 1 → D ζ ∉ smallSet he u v z) (hVb : closedBall 0 1 ⊆ V) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧
      (∀ θ : ℝ, spinorInner (direction he u (D (exp (θ * I))).2)
        (alphaPath he u v z (D (exp (θ * I))).1 (D (exp (θ * I))).2) (q (exp (θ * I))) =
          exp (ψ θ)) ∧
      ψ (2 * Real.pi) - ψ 0 = 2 * Real.pi * I * ∫ ζ in ball 0 1, discDensity τ D ζ := by
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  let Φ : ℂ × ℂ → ℝ × Y := fun p => D p.1
  have hΦ : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ := hD.comp contDiff_fst.contMDiff
  have hW : IsOpen (Prod.fst ⁻¹' V : Set (ℂ × ℂ)) := hV.preimage continuous_fst
  have hq' : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => q p.1) (Prod.fst ⁻¹' V) :=
    hq.comp contDiffOn_fst fun _ h => h
  have hD' : ContDiff ℝ ∞ fun ζ : ℂ => (ζ, (0 : ℂ)) := contDiff_id.prodMk contDiff_const
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_exp_eq_integral_windingForm hW
    (contDiffOn_lineCoordinate (he := he) (v := v) hdir hΦ.contMDiffOn hq' hv hz)
    (contDiffOn_lineConnection (he := he) hdir hW hΦ.contMDiffOn hq' ha) hD' hVb fun ζ hζ => by
      have h1 := hVb (mem_closedBall_zero_iff.2 hζ.le)
      rw [lineCoordinate, spinorInner_eq_spinorQuotient]
      exact (not_lt.1 (hDZ ζ hζ)).trans_eq (congrArg (· ^ 2) (norm_spinorQuotient (hn _)
        (hq1 ζ h1).2 (imQ_mul_alphaPart (hv1 ζ h1) (hn _)) (hq1 ζ h1).1).symm)
  refine ⟨ψ, hψ, h1, h2.trans (congrArg (fun t : ℝ => 2 * Real.pi * I * (t : ℂ))
    (setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_))⟩
  have h3 := hτ Φ _ _ hW hΦ.contMDiffOn hq' (fun p hp => hq1 p.1 hp) (ζ, 0)
    (hVb (ball_subset_closedBall hζ))
  have h4 := discDensity_comp (τ := τ) (Φ := Φ) (Ψ := fun ζ => (ζ, 0)) (z := ζ)
    (hΦ.contMDiffAt.of_le (by simp)) (hD'.differentiable (by simp) ζ)
  rw [h3] at h4
  exact h4.symm

include hdir hn hv hv1 hz hτ in
/-- **The form of the zeros** counts the zeros on discs, with signs. -/
theorem IsWindingForm.exists_isDiscCount [T2Space Y] [CompactSpace Y] :
    ∃ c, IsDiscCount (smallSet he u v z) c ∧ IsCountingForm (smallSet he u v z) c τ ∧
      ∀ (D : ℂ → ℝ × Y) (φ₀ : ℍ[ℝ]), ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
        (∀ ζ, ‖ζ‖ = 1 → D ζ ∉ smallSet he u v z) →
        (∀ ζ, ‖ζ‖ ≤ 1 → alphaPart (v (D ζ).2) (direction he u (D ζ).2) φ₀ ≠ 0) →
          Ends.HasWinding (fun t => spinorInner (direction he u (D (exp (2 * Real.pi * t * I))).2)
            (alphaPath he u v z (D (exp (2 * Real.pi * t * I))).1 (D (exp (2 * Real.pi * t * I))).2)
            φ₀) 1 (c D) := by
  obtain ⟨c, hc, hcτ⟩ := exists_isCountingForm (τ := τ) (Z := smallSet he u v z)
    (fun Φ W hW hΦ => hτ.contDiffOn_boxForm hdir hn hv hv1 hz hW hΦ)
    (fun r hr => hτ.eq_zero hdir hn hv hv1 hz hr) fun D hD hDZ => by
      obtain ⟨q, hq, hq1⟩ := exists_section_of_disc (v := fun ζ => v (D ζ).2)
        (n := fun ζ => direction he u (D ζ).2)
        (hv.comp (contMDiff_snd.comp hD)).contDiff (hdir.comp (contMDiff_snd.comp hD)).contDiff
        (fun ζ => hv1 _) (fun ζ => hn _) 2
      obtain ⟨ψ, -, h1, h2⟩ := hτ.discDensity_eq hdir hn hv hz hD isOpen_ball hq
        (fun _ _ => hv1 _) hq1 hDZ (closedBall_subset_ball one_lt_two)
      obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (show exp (ψ (2 * Real.pi)) = exp (ψ 0) by
        rw [← h1, ← h1]
        simp)
      refine ⟨m, ?_⟩
      rw [hm, add_sub_cancel_left, mul_comm] at h2
      exact_mod_cast (mul_left_cancel₀ two_pi_I_ne_zero h2).symm
  refine ⟨c, hc, hcτ, fun D φ₀ hD hDZ hφ₀ => ?_⟩
  let a (ζ : ℂ) : ℍ[ℝ] := alphaPart (v (D ζ).2) (direction he u (D ζ).2) φ₀
  have ha : ContDiff ℝ ∞ a := by
    have h1 : ContDiff ℝ ∞ fun ζ => imQ (v (D ζ).2) :=
      imQCLM.contDiff.comp (hv.comp (contMDiff_snd.comp hD)).contDiff
    have h2 : ContDiff ℝ ∞ fun ζ => imQ (direction he u (D ζ).2) :=
      imQCLM.contDiff.comp (hdir.comp (contMDiff_snd.comp hD)).contDiff
    unfold a alphaPart
    exact (contDiff_const.sub ((h1.mul contDiff_const).mul h2)).const_smul (1 / 2 : ℝ)
  have hV : IsOpen {ζ | a ζ ≠ 0} := isOpen_ne.preimage ha.continuous
  obtain ⟨ψ, hψ, h1, h2⟩ := hτ.discDensity_eq hdir hn hv hz hD (q := fun ζ => ‖a ζ‖⁻¹ • a ζ) hV
    (((ha.contDiffOn.norm ℝ fun ζ h => h).inv fun ζ h => norm_ne_zero_iff.2 h).smul ha.contDiffOn)
    (fun _ _ => hv1 _) (fun ζ h => ⟨norm_smul_inv_norm h, by
      rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 _) (hn _)]⟩) hDZ
    fun ζ hζ => hφ₀ ζ (mem_closedBall_zero_iff.1 hζ)
  have h3 (t : ℝ) : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
  have h4 (t : ℝ) : spinorInner (direction he u (D (exp (2 * Real.pi * t * I))).2)
      (alphaPath he u v z (D (exp (2 * Real.pi * t * I))).1 (D (exp (2 * Real.pi * t * I))).2) φ₀ =
        ‖a (exp (2 * Real.pi * t * I))‖ * exp (ψ (2 * Real.pi * t)) := by
    have h5 := h1 (2 * Real.pi * t)
    push_cast at h5
    have h6 := h3 t
    generalize exp (2 * Real.pi * t * I) = ζ at h5 h6 ⊢
    have h7 : imQ (v (D ζ).2) * alphaPath he u v z (D ζ).1 (D ζ).2 =
      alphaPath he u v z (D ζ).1 (D ζ).2 * imQ (direction he u (D ζ).2) :=
      imQ_mul_alphaPart (hv1 _) (hn _)
    have h8 : (‖a ζ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφ₀ ζ h6.le))
    rw [spinorInner_smul_right, spinorInner_alphaPart (hv1 _) h7, ofReal_inv] at h5
    rw [← h5, mul_inv_cancel_left₀ h8]
  simp only [h4]
  refine hasWinding_mul_exp (fun t => norm_pos_iff.2 (hφ₀ _ (h3 t).le)) (by fun_prop) ?_
  have h5 := hcτ.eq_integral D hD hDZ
  change (c D : ℝ) = ∫ ζ in ball 0 1, discDensity τ D ζ at h5
  rw [mul_one, mul_zero, ← sub_im, h2, ← h5]
  simp

end SeibergWitten.LargeField

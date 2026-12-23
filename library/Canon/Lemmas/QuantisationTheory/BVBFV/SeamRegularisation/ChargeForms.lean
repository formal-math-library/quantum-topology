/-
The summand of the regularised propagators that is singular on the diagonal.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularPropagator
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.Extension

/-!
# The summand singular on the diagonal

The summand `chargePart A χ ψ η` is the mean of the charge with the weight `χ` plus the form `η`
with the weight `ψ`.  Suppose that pairs of distinct points in the support of `χ` are separated
(the difference of their images is not normal), that `ψ` vanishes near the pairs with a point in
the closed set `Z`, that `χ + ψ = 1` near the diagonal and that off `Z`, at the diagonal points in
the support of `χ`, the form `η` is the mean of the charge up to a smooth form.  Then the summand
is smooth on the blown-up pairs, its differential extends to a closed smooth form and, for the
orientation of the manifold, it is normalised on small spheres if `η` is off `Z`.  If the support
of `χ` is interior it keeps the conditions of `η` on the parts of the boundary.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.isSmoothOnTwoPoints_chargePart`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_chargeDifferential`
* `QuantisationTheory.BVBFV.SeamRegularisation.tendsto_integral_spherePair_chargePart`
* `QuantisationTheory.BVBFV.SeamRegularisation.vanishesOnParts_chargePart`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (angularPullback thomPullback transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Mean

variable {m N : ℕ} {P : PolarisedManifold m} {A : AngularForm.Data (𝓡∂ (m + 1)) P.M N}

/-- Near the diagonal distinct points are separated in both orders. -/
theorem exists_separatedRegion :
    ∃ O : Set (P.M × P.M), IsOpen O ∧ (∀ x, (x, x) ∈ O) ∧ ∀ q ∈ O, q.1 ≠ q.2 →
      A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0 ∧ A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0 := by
  obtain ⟨O, hO, hd, hne⟩ := FieldTheoryResults.BVBFV.exists_diagonalRegion A
  have key : ∀ q ∈ O, q.1 ≠ q.2 → A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0 := fun q hq hqd h0 =>
    hne q hq hqd fun v => (A.inner_proj q.2 v _).symm.trans (by rw [h0, inner_zero_right])
  exact ⟨O ∩ Prod.swap ⁻¹' O, hO.inter (hO.preimage continuous_swap), fun x => ⟨hd x, hd x⟩,
    fun q hq hqd => ⟨key q hq.1 hqd, key q.swap hq.2 fun h => hqd h.symm⟩⟩

/-- A cut-off pull-back of the angular form with separated support is smooth on the blown-up
pairs. -/
theorem isSmoothOnTwoPoints_cutOff_angular {f : P.M × P.M → ℝ}
    (hf : ContMDiff ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) 𝓘(ℝ) ∞ f)
    (hsep : ∀ q ∈ tsupport f, q.1 ≠ q.2 → A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0) :
    IsSmoothOnTwoPoints P (cutOffPullback P A.e f A.angular) := by
  have hΩ : ∀ y u, (¬∀ v, inner ℝ (mvfderiv (𝓡∂ (m + 1)) A.e y v) u = 0) → (y, u) ∈ A.domain :=
    fun y u h h0 => h fun v => (A.inner_proj y v u).symm.trans (by
      rw [show A.proj y u = 0 from h0, inner_zero_right])
  exact isSmoothOnTwoPoints_cutOffPullback P A.contMDiff_e A.injective_mfderiv hf hΩ
    (fun q hq => A.contDiffWithinAt_angular hq) hsep
    fun x₀ => ⟨A.polar x₀, A.contDiffOn_polar x₀, fun p hp hw hr => A.polar_eq x₀ ⟨hp, hw⟩ hr 0⟩

/-- The mean of the charge with a weight of separated support is smooth on the blown-up pairs. -/
theorem isSmoothOnTwoPoints_smul_meanPullback {f : P.M × P.M → ℝ}
    (hf : ContMDiff ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) 𝓘(ℝ) ∞ f)
    (hsep : ∀ q ∈ tsupport f, q.1 ≠ q.2 →
      A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0 ∧ A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0) :
    IsSmoothOnTwoPoints P fun q => f q • meanPullback A A.e A.e q := by
  have h₁ := isSmoothOnTwoPoints_cutOff_angular (A := A) hf fun q hq hne => (hsep q hq hne).1
  have h₂ := isSmoothOnTwoPoints_cutOff_angular (A := A) (f := fun q => f q.swap)
    (hf.comp (contMDiff_snd.prodMk contMDiff_fst)) fun q hq hne => by
      have hq' : q.swap ∈ tsupport f := tsupport_comp_subset_preimage f continuous_swap hq
      exact (hsep q.swap hq' fun h => hne h.symm).2
  refine isSmoothOnTwoPointsIn_univ_iff.1 (((((isSmoothOnTwoPointsIn_univ_iff.2 h₁).add
    ((isSmoothOnTwoPointsIn_univ_iff.2
      (FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm h₂)).smul ((-1 : ℝ) ^ (m + 1)))).smul
        2⁻¹)).congr isOpen_univ fun q _ _ => ContinuousAlternatingMap.ext fun v => ?_)
  simp only [meanPullback, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, transposeForm_apply]
  show f q * (2⁻¹ * (angularPullback A A.e A.e q v + (-1) ^ (m + 1) *
      angularPullback A A.e A.e q.swap fun i => ((v i).2, (v i).1))) =
    2⁻¹ * (f q * angularPullback A A.e A.e q v + (-1) ^ (m + 1) *
      (f q.swap.swap * angularPullback A A.e A.e q.swap fun i => ((v i).2, (v i).1)))
  rw [Prod.swap_swap]
  ring

/-- At a separated pair the differential of the mean of the charge is minus the mean of the
pull-back of the Thom form. -/
theorem extDeriv_meanPullback {q : P.M × P.M} (h₁ : A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0)
    (h₂ : A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0) :
    Manifold.extDeriv ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (meanPullback A A.e A.e) q =
      ((-(2⁻¹ : ℝ)) • (thomPullback A A.e A.e +
        (-1 : ℝ) ^ (m + 1) • transposeForm (thomPullback A A.e A.e))) q := by
  have hL := FieldTheoryResults.BVBFV.contDiffWithinAt_pullback_angular A A.contMDiff_e A.contMDiff_e
    (z := q) h₁
  have hL' := FieldTheoryResults.BVBFV.contDiffWithinAt_pullback_angular A A.contMDiff_e A.contMDiff_e
    (z := q.swap) h₂
  have hT : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) q
      (transposeForm (angularPullback A A.e A.e)))
      (range ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))))
      (extChartAt ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) q q) :=
    Manifold.contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall fun z => FieldTheoryResults.BVBFV.contMDiff_swap z) hL'
  rw [meanPullback, Manifold.extDeriv_smul, Pi.smul_apply,
    Manifold.extDeriv_add_apply (η₁ := angularPullback A A.e A.e)
      (η₂ := (-1 : ℝ) ^ (m + 1) • transposeForm (angularPullback A A.e A.e))
      (hL.differentiableWithinAt (by simp))
      ((hT.const_smul ((-1 : ℝ) ^ (m + 1))).differentiableWithinAt (by simp)),
    Manifold.extDeriv_smul, Pi.smul_apply,
    FieldTheoryResults.BVBFV.extDeriv_transposeForm (η := angularPullback A A.e A.e) hL',
    FieldTheoryResults.BVBFV.extDeriv_angularPullback A A.contMDiff_e A.contMDiff_e h₁]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, transposeForm_apply,
    FieldTheoryResults.BVBFV.extDeriv_angularPullback A A.contMDiff_e A.contMDiff_e (q := q.swap) h₂]
  rw [show ((((-1 : ℝ) • thomPullback A A.e A.e q.swap) fun i => ((v i).2, (v i).1)) : ℝ) =
    -1 * thomPullback A A.e A.e q.swap fun i => ((v i).2, (v i).1) from rfl]
  ring

/-- Small spheres of first points lie in a given neighbourhood of the pair of their centre. -/
theorem eventually_spherePair_mem {y : P.M} {O : Set (P.M × P.M)} (hO : O ∈ 𝓝 (y, y)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u, spherePair P y r u ∈ O := by
  have hc : Tendsto (fun a => ((extChartAt (𝓡∂ (m + 1)) y).symm a, y))
      (𝓝 (extChartAt (𝓡∂ (m + 1)) y y)) (𝓝 (y, y)) := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ (m + 1)) y).tendsto
    rw [extChartAt_to_inv] at this
    exact this.prodMk_nhds tendsto_const_nhds
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually hO)
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr u
  exact hball _ (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere,
      mul_one, Real.norm_of_nonneg hr.1.le]
    exact hr.2)

/-- The normalisation depends on the germ at the diagonal point off the diagonal. -/
theorem tendsto_integral_spherePair_congr {α β : P.PairForm m} {y : P.M}
    (hy : (𝓡∂ (m + 1)).IsInteriorPoint y) {O : Set (P.M × P.M)} (hO : O ∈ 𝓝 (y, y))
    (h : ∀ q ∈ O, q.1 ≠ q.2 → α q = β q) {L : ℝ}
    (hL : Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 m) (Manifold.sphereOrientation m)
        (Manifold.pullback (𝓡 m) ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (spherePair P y r) β))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 m) (Manifold.sphereOrientation m)
        (Manifold.pullback (𝓡 m) ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (spherePair P y r) α))
      (𝓝[>] 0) (𝓝 L) := by
  refine hL.congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy, eventually_spherePair_mem hO] with r hr hm
  refine congrArg (chartSign P y *
    Manifold.integral (𝓡 m) (Manifold.sphereOrientation m) ·) (funext fun u => ?_)
  exact Manifold.BoundaryKernel.pullback_congr_apply (h _ (hm u) (hr.2 u)).symm

/-- A form that near an interior diagonal point is the mean of the charge plus a smooth form is
normalised there. -/
theorem tendsto_integral_spherePair_of_eq_mean_add (hAo : A.orientation = P.orientation)
    {α E : P.PairForm m} {y : P.M} (hy : (𝓡∂ (m + 1)).IsInteriorPoint y)
    {O : Set (P.M × P.M)} (hO : IsOpen O) (hyO : (y, y) ∈ O)
    (hE : Manifold.IsSmoothFormOn ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) O E)
    (h : ∀ q ∈ O, q.1 ≠ q.2 → α q = meanPullback A A.e A.e q + E q) :
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 m) (Manifold.sphereOrientation m)
        (Manifold.pullback (𝓡 m) ((𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))) (spherePair P y r) α))
      (𝓝[>] 0) (𝓝 1) := by
  set II := (𝓡∂ (m + 1)).prod (𝓡∂ (m + 1))
  obtain ⟨O₀, hO₀, hd₀, hsep⟩ := exists_separatedRegion (A := A)
  obtain ⟨β, hβ0, hβ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) II
    (hO.inter hO₀).isClosed_compl (isClosed_singleton (x := (y, y)))
    (disjoint_left.2 fun q hq hq' => hq (hq'.symm ▸ ⟨hyO, hd₀ y⟩))
  have hβO : tsupport (β : P.M × P.M → ℝ) ⊆ O ∩ O₀ := fun q hq => by
    by_contra h'
    exact notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hβ0) q h') hq
  have hone : ∀ᶠ q in 𝓝 (y, y), β q = 1 := (eventually_nhdsSet_iff_forall.1 hβ1) (y, y) rfl
  set γ : P.PairForm m := (2 : ℝ) • fun q => β q • E q with hγdef
  have hγ : Manifold.IsSmoothForm II γ := (Manifold.IsSmoothFormOn.isSmoothForm
    (Manifold.IsSmoothFormOn.fun_smul (W := univ) (hE.mono inter_subset_right) β.contMDiff
      (hβO.trans inter_subset_left))).const_smul 2
  have hcut : IsSmoothOnTwoPoints P (cutOffPullback P A.e β A.angular) :=
    isSmoothOnTwoPoints_cutOff_angular β.contMDiff fun q hq hne => (hsep q (hβO hq).2 hne).1
  have hsum : ∀ {γ' : P.PairForm m}, Manifold.IsSmoothForm II γ' →
      IsSmoothOnTwoPoints P (cutOffPullback P A.e β A.angular + γ') := fun hγ' =>
    isSmoothOnTwoPointsIn_univ_iff.1 ((isSmoothOnTwoPointsIn_univ_iff.2 hcut).add
      (isSmoothOnTwoPointsIn_of_isSmoothFormOn (hγ'.isSmoothFormOn univ)))
  have h0 : Manifold.IsSmoothForm II (0 : P.PairForm m) :=
    Manifold.IsSmoothFormOn.isSmoothForm (Manifold.isSmoothFormOn_zero (U := univ))
  have hlim := FieldTheoryResults.BVBFV.tendsto_integral_spherePair_mean (hsum hγ) (hsum h0) hy
    (FieldTheoryResults.BVBFV.tendsto_integral_spherePair_cutOff_add A hAo isOpen_univ hy hone (mem_univ _)
      hcut (hγ.isSmoothFormOn univ))
    (FieldTheoryResults.BVBFV.tendsto_integral_spherePair_cutOff_add A hAo isOpen_univ hy hone (mem_univ _)
      hcut (h0.isSmoothFormOn univ))
  refine tendsto_integral_spherePair_congr hy
    (inter_mem (inter_mem (hO.mem_nhds hyO) hone)
      ((continuous_swap.tendsto (y, y)).eventually hone))
    (fun q hq hne => ?_) hlim
  obtain ⟨⟨hqO, hq₁⟩, hq₂⟩ := hq
  simp only [mem_ofPred_eq] at hq₁ hq₂
  rw [h q hqO hne]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [meanPullback, Pi.smul_apply, Pi.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul,
    transposeForm_apply, add_zero, hγdef]
  show 2⁻¹ * (angularPullback A A.e A.e q v + (-1) ^ (m + 1) *
      angularPullback A A.e A.e q.swap fun i => ((v i).2, (v i).1)) + E q v =
    2⁻¹ * (β q * angularPullback A A.e A.e q v + 2 * (β q * E q v) + (-1) ^ (m + 1) *
      (β q.swap * angularPullback A A.e A.e q.swap fun i => ((v i).2, (v i).1)))
  rw [hq₁, hq₂]
  ring

end Mean

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {χ ψ : P.M × P.M → ℝ} {η : P.PairForm (n + 1)} {Z : Set P.M}

variable (hZ : IsClosed Z)
  (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ)
  (hsep : ∀ q ∈ tsupport χ, q.1 ≠ q.2 →
    A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0 ∧ A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0)
  (hψ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ ψ)
  (hψZ : ∀ x : P.M × P.M, x.1 ∈ Z ∨ x.2 ∈ Z → ∀ᶠ y in 𝓝 x, ψ y = 0)
  (hsum : ∀ x : P.M, ∀ᶠ y in 𝓝 (x, x), χ y + ψ y = 1)
  (hη : IsSmoothOnTwoPointsIn P (Zᶜ ×ˢ Zᶜ) η)
  (hgerm : ∀ x, x ∉ Z → (x, x) ∈ tsupport χ → ∃ (O : Set (P.M × P.M)) (D : P.PairForm (n + 1)),
    IsOpen O ∧ (x, x) ∈ O ∧ Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O D ∧
      ∀ q ∈ O, q.1 ≠ q.2 → η q = meanPullback A A.e A.e q + D q)

include hZ hχ hsep hψ hψZ hη in
/-- **The summand is smooth on the blown-up pairs.** -/
theorem isSmoothOnTwoPoints_chargePart : IsSmoothOnTwoPoints P (chargePart A χ ψ η) := by
  have hsupp : tsupport ψ ⊆ Zᶜ ×ˢ Zᶜ := fun x hx =>
    ⟨fun h => notMem_tsupport_iff_eventuallyEq.2 (hψZ x (Or.inl h)) hx,
      fun h => notMem_tsupport_iff_eventuallyEq.2 (hψZ x (Or.inr h)) hx⟩
  exact isSmoothOnTwoPointsIn_univ_iff.1
    (((isSmoothOnTwoPointsIn_univ_iff.2 (isSmoothOnTwoPoints_smul_meanPullback hχ hsep)).add
      (hη.fun_smul_of_tsupport (hZ.isOpen_compl.prod hZ.isOpen_compl) hψ hsupp)).congr
        isOpen_univ fun z _ hz => if_neg hz)

include hZ hψ hψZ hsum hgerm in
/-- Near a diagonal point the summand is the mean of the charge plus a smooth form, or else it is
`η`, the point being off `Z`. -/
theorem chargePart_diagonal_cases (x : P.M) :
    (∃ (O : Set (P.M × P.M)) (E : P.PairForm (n + 1)), IsOpen O ∧ (x, x) ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O E ∧
      ∀ q ∈ O, q.1 ≠ q.2 → chargePart A χ ψ η q = meanPullback A A.e A.e q + E q) ∨
    x ∉ Z ∧ ∃ O : Set (P.M × P.M), IsOpen O ∧ (x, x) ∈ O ∧ O ⊆ Zᶜ ×ˢ Zᶜ ∧
      ∀ q ∈ O, q.1 ≠ q.2 → chargePart A χ ψ η q = η q := by
  by_cases hx : x ∈ Z
  · obtain ⟨O, hOs, hO, hxO⟩ := eventually_nhds_iff.1 ((hsum x).and (hψZ (x, x) (Or.inl hx)))
    refine Or.inl ⟨O, 0, hO, hxO, Manifold.isSmoothFormOn_zero, fun q hq hne => ?_⟩
    obtain ⟨h1, h2⟩ := hOs q hq
    rw [chargePart, if_neg hne, h2]
    rw [h2, add_zero] at h1
    rw [h1, one_smul, zero_smul]
    rfl
  obtain ⟨O₁, hO₁s, hO₁, hxO₁⟩ := eventually_nhds_iff.1 (hsum x)
  by_cases hxs : (x, x) ∈ tsupport χ
  · obtain ⟨O, D, hO, hxO, hD, hDη⟩ := hgerm x hx hxs
    refine Or.inl ⟨O ∩ O₁, fun q => ψ q • D q, hO.inter hO₁, ⟨hxO, hxO₁⟩,
      Manifold.IsSmoothFormOn.fun_smul ((hD.mono inter_subset_left).mono inter_subset_left) hψ
        (subset_univ _), fun q hq hne => ?_⟩
    rw [chargePart, if_neg hne, hDη q hq.1 hne, show χ q = 1 - ψ q by linarith [hO₁s q hq.2]]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring
  · refine Or.inr ⟨hx, O₁ ∩ (tsupport χ)ᶜ ∩ Zᶜ ×ˢ Zᶜ,
      (hO₁.inter (isClosed_tsupport _).isOpen_compl).inter
        (hZ.isOpen_compl.prod hZ.isOpen_compl),
      ⟨⟨hxO₁, hxs⟩, hx, hx⟩, inter_subset_right, fun q hq hne => ?_⟩
    have h1 := hO₁s q hq.1.1
    rw [image_eq_zero_of_notMem_tsupport hq.1.2, zero_add] at h1
    rw [chargePart, if_neg hne, image_eq_zero_of_notMem_tsupport hq.1.2, h1, zero_smul, zero_add,
      one_smul]

include hZ hχ hsep hψ hψZ hsum hη hgerm in
/-- **The differential off the diagonal extends to a closed smooth form.**  For open sets `U`, `V`
with both weights zero at their pairs it vanishes there. -/
theorem exists_chargeDifferential {C : P.PairForm (n + 2)}
    (hC : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Zᶜ ×ˢ Zᶜ) C)
    (hdη : ∀ x ∈ Zᶜ ×ˢ Zᶜ, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) η x = C x)
    {U V : Set P.M} (hU : IsOpen U) (hV : IsOpen V)
    (hψV : ∀ a ∈ U, ∀ b ∈ V, χ (a, b) = 0 ∧ χ (b, a) = 0 ∧ ψ (a, b) = 0 ∧ ψ (b, a) = 0) :
    ∃ T : P.PairForm (n + 2), Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T ∧
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T = 0 ∧
      (∀ x, x.1 ≠ x.2 →
        Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (chargePart A χ ψ η) x = T x) ∧
      ∀ a ∈ U, ∀ b ∈ V, T (a, b) = 0 ∧ T (b, a) = 0 := by
  set II := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))
  have hne : IsOpen {z : P.M × P.M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hoff : Manifold.IsSmoothFormOn II {z : P.M × P.M | z.1 ≠ z.2} (chargePart A χ ψ η) :=
    fun z hz =>
      (isSmoothOnTwoPoints_chargePart hZ hχ hsep hψ hψZ hη).contDiffWithinAt z hz
  obtain ⟨O₀, hO₀, hd₀, hsep₀⟩ := exists_separatedRegion (A := A)
  obtain ⟨T, hT, hTd, hTF, -⟩ := exists_closedExtension hoff fun a => by
    suffices h : ∃ (O : Set (P.M × P.M)) (G : P.PairForm (n + 2)), IsOpen O ∧ (a, a) ∈ O ∧
        Manifold.IsSmoothFormOn II O G ∧
        ∀ z ∈ O, z.1 ≠ z.2 → Manifold.extDeriv II (chargePart A χ ψ η) z = G z by
      obtain ⟨O, G, hO, ha, hG, hOG⟩ := h
      refine ⟨O, G, hO, ha, hG, fun z hz => FieldTheoryResults.BV.eq_of_eq_offDiagonal hO (hG.extDeriv hO)
        (η' := 0) Manifold.isSmoothFormOn_zero (fun w hw hwd => ?_) hz, hOG⟩
      rw [Manifold.extDeriv_congr_of_eqOn (η' := Manifold.extDeriv II (chargePart A χ ψ η))
        (hO.inter hne) (fun w' hw' => (hOG w' hw'.1 hw'.2).symm) ⟨hw, hwd⟩]
      exact Manifold.extDeriv_extDeriv_apply hne hoff hwd
    rcases chargePart_diagonal_cases hZ hψ hψZ hsum hgerm a with
      ⟨O, E, hO, haO, hE, hOE⟩ | ⟨-, O, hO, haO, hOZ, hOη⟩
    · refine ⟨O ∩ O₀, (-(2⁻¹ : ℝ)) • (thomPullback A A.e A.e +
          (-1 : ℝ) ^ (n + 1 + 1) • transposeForm (thomPullback A A.e A.e)) +
          Manifold.extDeriv II E, hO.inter hO₀, ⟨haO, hd₀ a⟩, ?_, fun q hq hqd => ?_⟩
      · have hΘ := FieldTheoryResults.BVBFV.isSmoothForm_thomPullback A A.contMDiff_e A.contMDiff_e
        exact (((hΘ.add ((FieldTheoryResults.BVBFV.isSmoothForm_transposeForm hΘ).const_smul _)).const_smul
          _).isSmoothFormOn _).add ((hE.mono inter_subset_left).extDeriv (hO.inter hO₀))
      · obtain ⟨h₁, h₂⟩ := hsep₀ q hq.2 hqd
        rw [Manifold.extDeriv_congr_of_eqOn (η' := meanPullback A A.e A.e + E)
          ((hO.inter hO₀).inter hne) (fun w hw => hOE w hw.1.1 hw.2) ⟨hq, hqd⟩]
        have hm : ∀ w ∈ O ∩ O₀ ∩ {z | z.1 ≠ z.2}, ContDiffWithinAt ℝ ∞
            (Manifold.formInChartB II w (meanPullback A A.e A.e)) (range II)
            (extChartAt II w w) := fun w hw => by
          have hw₁ := FieldTheoryResults.BVBFV.contDiffWithinAt_pullback_angular A A.contMDiff_e
            A.contMDiff_e (z := w) (hsep₀ w hw.1.2 hw.2).1
          have hw₂ := FieldTheoryResults.BVBFV.contDiffWithinAt_pullback_angular A A.contMDiff_e
            A.contMDiff_e (z := w.swap) (hsep₀ w hw.1.2 hw.2).2
          exact (hw₁.add ((Manifold.contDiffWithinAt_formInChart_pullback
            (Eventually.of_forall fun z => FieldTheoryResults.BVBFV.contMDiff_swap z) hw₂).const_smul
              ((-1 : ℝ) ^ (n + 1 + 1)))).const_smul (2⁻¹ : ℝ)
        rw [Manifold.IsSmoothFormOn.extDeriv_add hm
          (hE.mono (inter_subset_left.trans inter_subset_left)) ⟨hq, hqd⟩,
          extDeriv_meanPullback h₁ h₂]
        rfl
    · refine ⟨O, C, hO, haO, hC.mono hOZ, fun q hq hqd => ?_⟩
      rw [Manifold.extDeriv_congr_of_eqOn (η' := η) (hO.inter hne)
        (fun w hw => hOη w hw.1 hw.2) ⟨hq, hqd⟩]
      exact hdη q (hOZ hq) hqd
  refine ⟨T, hT, hTd, hTF, fun a ha b hb => ?_⟩
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨h1, -, h2, -⟩ := hψV a ha a hb
    have := (hsum a).self_of_nhds
    rw [h1, h2] at this
    norm_num at this
  have key : ∀ z : P.M × P.M, z.1 ≠ z.2 → (∀ᶠ w in 𝓝 z, χ w = 0 ∧ ψ w = 0) → T z = 0 := by
    intro z hz hev
    rw [← hTF z hz, Manifold.extDeriv_congr_of_eventuallyEq (η' := 0)]
    · simpa using congrFun (Manifold.extDeriv_smul (I := II) (0 : ℝ) (0 : P.PairForm (n + 1))) z
    · filter_upwards [hev] with w hw
      unfold chargePart
      split_ifs
      · rfl
      · rw [hw.1, hw.2, zero_smul, zero_smul, add_zero]
        rfl
  refine ⟨key (a, b) hab ?_, key (b, a) hab.symm ?_⟩
  · filter_upwards [(hU.prod hV).mem_nhds (x := (a, b)) ⟨ha, hb⟩] with w hw
    exact ⟨(hψV w.1 hw.1 w.2 hw.2).1, (hψV w.1 hw.1 w.2 hw.2).2.2.1⟩
  · filter_upwards [(hV.prod hU).mem_nhds (x := (b, a)) ⟨hb, ha⟩] with w hw
    exact ⟨(hψV w.2 hw.2 w.1 hw.1).2.1, (hψV w.2 hw.2 w.1 hw.1).2.2.2⟩

include hZ hψ hψZ hsum hgerm in
/-- **The summand is normalised on small spheres.** -/
theorem tendsto_integral_spherePair_chargePart (hAo : A.orientation = P.orientation) {y : P.M}
    (hy : (𝓡∂ (n + 2)).IsInteriorPoint y)
    (hsphere : y ∉ Z → Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r) η))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r => chartSign P y *
      Manifold.integral (𝓡 (n + 1)) (Manifold.sphereOrientation (n + 1))
        (Manifold.pullback (𝓡 (n + 1)) ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (spherePair P y r)
          (chargePart A χ ψ η))) (𝓝[>] 0) (𝓝 1) := by
  rcases chargePart_diagonal_cases hZ hψ hψZ hsum hgerm y with
    ⟨O, E, hO, hyO, hE, hOE⟩ | ⟨hyZ, O, hO, hyO, -, hOη⟩
  · exact tendsto_integral_spherePair_of_eq_mean_add hAo hy hO hyO hE hOE
  · exact tendsto_integral_spherePair_congr hy (hO.mem_nhds hyO) hOη (hsphere hyZ)

/-- **The conditions on the parts of the boundary.** -/
theorem vanishesOnParts_chargePart {W : Set P.M}
    (hWi : ∀ x ∈ W, (𝓡∂ (n + 2)).IsInteriorPoint x) (hχW : tsupport χ ⊆ W ×ˢ W)
    (h0 : VanishesOnParts P {q | ψ q ≠ 0} η) : VanishesOnParts P univ (chargePart A χ ψ η) := by
  have hb : ∀ z : P.N, P.incl z ∉ W := fun z hz =>
    ((𝓡∂ (n + 2)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hWi _ hz)
      (isBoundaryPoint_incl P z)
  have heq : ∀ q : P.M × P.M, q.1 ≠ q.2 → χ q = 0 → chargePart A χ ψ η q = ψ q • η q :=
    fun q hne hq => by
      rw [chargePart, if_neg hne, hq, zero_smul, zero_add]
  constructor
  · intro z hz y hne _
    have hχ0 : χ (P.incl z, y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hb z (hχW h).1
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply]
    show chargePart A χ ψ η (P.incl z, y) _ = 0
    rw [heq _ hne hχ0]
    by_cases hψ0 : ψ (P.incl z, y) = 0
    · rw [hψ0]
      simp
    · have := DFunLike.congr_fun (h0.1 z hz y hne hψ0) v
      rw [Manifold.pullback_apply] at this
      exact (congrArg (ψ _ * ·) this).trans (mul_zero _)
  · intro z hz x hne _
    have hχ0 : χ (x, P.incl z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hb z (hχW h).2
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply]
    show chargePart A χ ψ η (x, P.incl z) _ = 0
    rw [heq _ hne hχ0]
    by_cases hψ0 : ψ (x, P.incl z) = 0
    · rw [hψ0]
      simp
    · have := DFunLike.congr_fun (h0.2 z hz x hne hψ0) v
      rw [Manifold.pullback_apply] at this
      exact (congrArg (ψ _ * ·) this).trans (mul_zero _)

end QuantisationTheory.BVBFV.SeamRegularisation

end

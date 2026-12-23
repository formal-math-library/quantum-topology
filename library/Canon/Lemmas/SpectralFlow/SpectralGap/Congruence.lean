/-
Congruences of self-adjoint operators with a gap in the essential spectrum.
-/
import Canon.Lemmas.SpectralFlow.SpectralGap.Fredholm
import Canon.Lemmas.SpectralFlow.SpectralGap.Flow
import Canon.Lemmas.SpectralFlow.CompactResolvent.Congruence
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# Congruences in a gap

An operator with discrete spectrum in `(-g, g)` stays semi-Fredholm under bounded perturbations
of norm less than `g`: off a window about zero of radius above that norm it dominates the
perturbation.  So a congruence `Φ* T Φ` has discrete spectrum in `(-g / κ², g / κ²)` when `Φ⁻¹`
has norm at most `κ`, and along a path of congruences, on which the kernels keep their dimension,
the spectral flow does not change.  A family which commutes with an endomorphism of square `-1`
has even flow, so a family congruent to such a one along a path has even flow.

## Main results

* `SpectralFlow.GapResolvent.weakRegular`: weak solutions are solutions.
* `SpectralFlow.GapResolvent.semiFredholm_add_comp`: perturbations smaller than the gap.
* `SpectralFlow.GapResolvent.congruence`: the gap of a congruence.
* `SpectralFlow.GapResolvent.segmentFlow_congruence_path`: paths of congruences keep the flow.
* `SpectralFlow.GapResolvent.even_segmentFlow`: flows of complex linear families are even.
* `SpectralFlow.GapResolvent.even_segmentFlow_of_congruence`: so are those of congruent families.
-/

open Module Filter Topology Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.GapResolvent

open CompactResolvent (toPMap congruence)

variable {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] {j T : X →L[ℝ] 𝓗} {g : ℝ}

/-- In a gap every weak solution is a solution. -/
theorem weakRegular (h : GapResolvent j T g) (hg : 0 < g) (v k : 𝓗)
    (hv : ∀ b, ⟪v, T b⟫ = ⟪k, j b⟫) : ∃ a, j a = v ∧ T a = k := by
  obtain ⟨c, ⟨hc1, hc2⟩, hinj⟩ :=
    h.exists_injective_Ioo (x := -g) (y := g) le_rfl le_rfl (by linarith)
  have hbij := h.bijective_of_injective c (abs_lt.2 ⟨hc1, hc2⟩) hinj
  obtain ⟨a, ha⟩ := hbij.2 (k - c • v)
  obtain ⟨b, hb⟩ := hbij.2 (v - j a)
  have key : ⟪v - j a, (T - c • j) b⟫ = 0 := by
    rw [inner_sub_left, ← h.symm_sub_smul, ha]
    simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hv]
    ring
  rw [hb, inner_self_eq_zero, sub_eq_zero] at key
  refine ⟨a, key.symm, ?_⟩
  rw [_root_.sub_apply, _root_.smul_apply, ← key] at ha
  exact sub_left_injective ha

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- **Perturbations smaller than the gap** keep the operator semi-Fredholm. -/
theorem semiFredholm_add_comp (h : GapResolvent j T g) (P : 𝓗 →L[ℝ] 𝓗) (hP : ‖P‖ < g) :
    FiniteDimensional ℝ (T + P ∘L j).ker ∧ IsClosed ((T + P ∘L j).range : Set 𝓗) := by
  have hg : 0 < g := (norm_nonneg P).trans_lt hP
  obtain ⟨s, hs, hsg, hx, hy⟩ := h.exists_radius_injective 0 (norm_nonneg P) hP (by simp)
  obtain ⟨η, hη, W, hW⟩ := h.exists_hasWindow (c := 0) ((norm_nonneg P).trans_lt hs)
    (by simpa using hsg) hx hy
  obtain ⟨C, hC, hbound⟩ := h.exists_norm_le hg
  have := hW.finite
  set L : Submodule ℝ 𝓗 := W.map (j : X →ₗ[ℝ] 𝓗) with hL
  set K : X →L[ℝ] L := L.orthogonalProjectionOnto ∘L j with hK
  set R : L →L[ℝ] X := LinearMap.toContinuousLinearMap
    (W.subtype ∘ₗ ((Submodule.equivMapOfInjective (j : X →ₗ[ℝ] 𝓗) h.injective W).symm :
      L →ₗ[ℝ] W)) with hR
  have hjR : ∀ l : L, j (R l) = l := fun l => by
    simp only [hR, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.subtype_apply, LinearEquiv.coe_coe]
    exact congrArg Subtype.val
      ((Submodule.equivMapOfInjective (j : X →ₗ[ℝ] 𝓗) h.injective W).apply_symm_apply l)
  have hKc : IsCompactOperator K :=
    (isCompactOperator_of_locallyCompactSpace_dom (L.orthogonalProjectionOnto)).comp_clm j
  set D := T + P ∘L j with hD
  set A : ℝ := C * (1 + (‖P‖ + 1) / (s - ‖P‖)) with hA
  refine FloerAnalysis.semiFredholm_of_norm_le D K hKc
    (C := A + A * ‖D ∘L R‖ + ‖R‖) fun z => ?_
  set a := z - R (K z) with ha
  have horth : j a ∈ Lᗮ := by
    rw [ha, map_sub, hjR, hK]
    exact Submodule.sub_starProjection_mem_orthogonal (j z)
  have h1 := hW.le_outer a horth
  simp only [zero_smul, sub_zero, ContinuousLinearMap.coe_coe] at h1
  have hPa : ‖P (j a)‖ ≤ ‖P‖ * ‖j a‖ := P.le_opNorm _
  have h2 : ‖T a‖ ≤ ‖D a‖ + ‖P‖ * ‖j a‖ := by
    have e : T a = D a - P (j a) := by simp [hD]
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_right hPa _)
  have hsP : 0 < s - ‖P‖ := sub_pos.2 hs
  have h3 : ‖j a‖ ≤ ‖D a‖ / (s - ‖P‖) := by
    rw [le_div_iff₀ hsP]
    nlinarith [norm_nonneg (j a)]
  have h4 : ‖a‖ ≤ A * ‖D a‖ := by
    refine (hbound a).trans ?_
    rw [hA, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ‖P‖ + 1)
    calc ‖T a‖ + ‖j a‖ ≤ ‖D a‖ + (‖P‖ + 1) * ‖j a‖ := by linarith
      _ ≤ ‖D a‖ + (‖P‖ + 1) * (‖D a‖ / (s - ‖P‖)) := by linarith
      _ = _ := by ring
  have h6 : ‖D a‖ ≤ ‖D z‖ + ‖D ∘L R‖ * ‖K z‖ := by
    rw [ha, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add_right ((D ∘L R).le_opNorm _) _)
  have hA0 : 0 ≤ A := mul_nonneg hC (by positivity)
  have hz : ‖z‖ ≤ ‖a‖ + ‖R (K z)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [ha, sub_add_cancel]
  have h7 := R.le_opNorm (K z)
  nlinarith [mul_le_mul_of_nonneg_left h6 hA0, norm_nonneg (D z), norm_nonneg (K z), norm_nonneg R,
    mul_nonneg hA0 (norm_nonneg (D ∘L R))]

variable [CompleteSpace X'] [CompleteSpace 𝓗']

/-- **The gap of a congruence.** -/
theorem congruence {j : X →L[ℝ] 𝓗} {j' T : X' →L[ℝ] 𝓗'} (h : GapResolvent j' T g) (hg : 0 < g)
    (Φ : 𝓗 ≃L[ℝ] 𝓗') (ΦX : X ≃L[ℝ] X') (hj : ∀ a, j' (ΦX a) = Φ (j a)) {κ : ℝ}
    (hκ : ‖(Φ.symm : 𝓗' →L[ℝ] 𝓗)‖ ≤ κ) :
    GapResolvent j (congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X')) (g / κ ^ 2) := by
  set Ψ : 𝓗 →L[ℝ] 𝓗' := adjoint (Φ.symm : 𝓗' →L[ℝ] 𝓗) with hΨ
  have hΨΦ : ∀ y, adjoint (Φ : 𝓗 →L[ℝ] 𝓗') (Ψ y) = y := fun y => by
    refine ext_inner_right ℝ fun z => ?_
    rw [adjoint_inner_left, hΨ, adjoint_inner_left]
    simp
  have hΦΨ : ∀ y, Ψ (adjoint (Φ : 𝓗 →L[ℝ] 𝓗') y) = y := fun y => by
    refine ext_inner_right ℝ fun z => ?_
    rw [hΨ, adjoint_inner_left, adjoint_inner_left]
    simp
  set e : 𝓗' ≃L[ℝ] 𝓗 :=
    ContinuousLinearEquiv.equivOfInverse (adjoint (Φ : 𝓗 →L[ℝ] 𝓗')) Ψ hΦΨ hΨΦ with he
  refine of_semiFredholm (fun a b hab => ΦX.injective (h.injective (by rw [hj, hj, hab])))
    (fun a b => ?_) (fun v k hv => ?_) fun μ hμ => ?_
  · rw [CompactResolvent.inner_congruence_left, real_inner_comm _ (j a),
      CompactResolvent.inner_congruence_left]
    simp only [ContinuousLinearEquiv.coe_coe, ← hj]
    rw [h.symm, real_inner_comm]
  · obtain ⟨a', ha', hTa'⟩ := h.weakRegular hg (Φ v) (Ψ k) fun b' => by
      obtain ⟨b, rfl⟩ := ΦX.surjective b'
      have h1 := hv b
      rw [real_inner_comm, CompactResolvent.inner_congruence_left, real_inner_comm] at h1
      simp only [ContinuousLinearEquiv.coe_coe] at h1
      rw [h1, hΨ, adjoint_inner_left, hj]
      simp
    refine ⟨ΦX.symm a', Φ.injective ?_, ?_⟩
    · rw [← hj, ΦX.apply_symm_apply, ha']
    · simp [CompactResolvent.congruence, hTa', hΨΦ]
  · have hκ2 : |μ| * κ ^ 2 < g := by
      rcases eq_or_ne (κ ^ 2) 0 with h0 | h0
      · rw [h0, div_zero] at hμ
        exact absurd hμ (not_lt.2 (abs_nonneg μ))
      · rwa [lt_div_iff₀ (lt_of_le_of_ne (sq_nonneg κ) h0.symm)] at hμ
    set P : 𝓗' →L[ℝ] 𝓗' := (-μ) • (Ψ ∘L (Φ.symm : 𝓗' →L[ℝ] 𝓗)) with hP
    have hPn : ‖P‖ < g := by
      refine lt_of_le_of_lt ?_ hκ2
      rw [hP, norm_smul, Real.norm_eq_abs, abs_neg, pow_two]
      refine mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans ?_) (abs_nonneg μ)
      rw [hΨ, LinearIsometryEquiv.norm_map]
      exact mul_le_mul hκ hκ (norm_nonneg _) ((norm_nonneg _).trans hκ)
    obtain ⟨hker, hclosed⟩ := h.semiFredholm_add_comp P hPn
    have heq : ∀ a, (CompactResolvent.congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') - μ • j) a =
        e ((T + P ∘L j') (ΦX a)) := fun a => by
      simp [CompactResolvent.congruence, hP, he, hj, hΨΦ, sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · refine Module.Finite.of_injective (((ΦX : X →L[ℝ] X') : X →ₗ[ℝ] X').restrict
        (p := (CompactResolvent.congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') - μ • j).ker)
        (q := (T + P ∘L j').ker) fun a ha => ?_) fun a b hab => ?_
      · have ha' : (CompactResolvent.congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') - μ • j) a
            = 0 := ha
        rw [heq] at ha'
        exact e.map_eq_zero_iff.1 ha'
      · exact Subtype.ext (ΦX.injective (congrArg Subtype.val hab))
    · have hr : Set.range
          (CompactResolvent.congruence T (Φ : 𝓗 →L[ℝ] 𝓗') (ΦX : X →L[ℝ] X') - μ • j) =
          e '' Set.range (T + P ∘L j' : X' →L[ℝ] 𝓗') := by
        rw [← Set.range_comp, ← ΦX.surjective.range_comp (e ∘ ⇑(T + P ∘L j'))]
        exact congrArg Set.range (funext heq)
      rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe, hr]
      exact e.toHomeomorph.isClosed_image.2 hclosed

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Congruences along a path keep the flow along segments.** -/
theorem segmentFlow_congruence_path {j : X →L[ℝ] 𝓗} {j' : X' →L[ℝ] 𝓗'}
    {S : Y → X' →L[ℝ] 𝓗'} {C : Set Y} (hC : Convex ℝ C) (hS : ContinuousOn S C) (hg : 0 < g)
    (hcr : ∀ p ∈ C, GapResolvent j' (S p) g) (Φ : ℝ → 𝓗 →L[ℝ] 𝓗') (ΦX : ℝ → X →L[ℝ] X')
    (hΦ : ContinuousOn Φ (Icc 0 1)) (hΦX : ContinuousOn ΦX (Icc 0 1))
    (hbij : ∀ θ ∈ Icc (0 : ℝ) 1, Function.Bijective (Φ θ) ∧ Function.Bijective (ΦX θ))
    (hj : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ a, j' (ΦX θ a) = Φ θ (j a)) {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ κ * ‖Φ θ v‖)
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    segmentFlow j (fun p => CompactResolvent.congruence (S p) (Φ 0) (ΦX 0)) x y =
      segmentFlow j (fun p => CompactResolvent.congruence (S p) (Φ 1) (ΦX 1)) x y := by
  have hE : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ (e : 𝓗 ≃L[ℝ] 𝓗') (eX : X ≃L[ℝ] X'),
      (e : 𝓗 →L[ℝ] 𝓗') = Φ θ ∧ (eX : X →L[ℝ] X') = ΦX θ ∧ ∀ a, j' (eX a) = e (j a) := fun θ hθ =>
    ⟨ContinuousLinearEquiv.ofBijective (Φ θ) (LinearMap.ker_eq_bot.2 (hbij θ hθ).1.1)
        (LinearMap.range_eq_top.2 (hbij θ hθ).1.2),
      ContinuousLinearEquiv.ofBijective (ΦX θ) (LinearMap.ker_eq_bot.2 (hbij θ hθ).2.1)
        (LinearMap.range_eq_top.2 (hbij θ hθ).2.2),
      ContinuousLinearMap.ext fun _ => rfl, ContinuousLinearMap.ext fun _ => rfl,
      fun a => hj θ hθ a⟩
  set G : ℝ × Y → X →L[ℝ] 𝓗 :=
    fun q => CompactResolvent.congruence (S q.2) (Φ q.1) (ΦX q.1) with hGdef
  have hC' : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ C) := (convex_Icc 0 1).prod hC
  have hG : ContinuousOn G (Icc 0 1 ×ˢ C) :=
    ContinuousOn.congruence (hS.comp continuousOn_snd fun q hq => hq.2)
      (hΦ.comp continuousOn_fst fun q hq => hq.1) (hΦX.comp continuousOn_fst fun q hq => hq.1)
  have hg' : 0 < g / κ ^ 2 := div_pos hg (pow_pos hκ 2)
  have hgap : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ C, GapResolvent j (G q) (g / κ ^ 2) := fun q hq => by
    obtain ⟨e, eX, h1, h2, h3⟩ := hE q.1 hq.1
    simp only [hGdef, ← h1, ← h2]
    refine (hcr _ hq.2).congruence hg e eX h3 (opNorm_le_bound _ hκ.le fun v => ?_)
    have := hbound q.1 hq.1 (e.symm v)
    rw [← h1] at this
    simpa using this
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrow : ∀ θ : ℝ, segmentFlow j (fun z => G (θ, z)) x y = segmentFlow j G (θ, x) (θ, y) :=
    fun θ => segmentFlow_congr j fun t => congrArg G
      (Prod.ext (by simp [lineMap_apply_module, ← add_mul]) (by simp [lineMap_apply_module]))
  have hedge : ∀ z ∈ C, segmentFlow j G (0, z) (1, z) = 0 := by
    intro z hz
    have key : ∀ θ ∈ Icc (0 : ℝ) 1,
        eigenCount (toPMap j (G (θ, z))) {0} = eigenCount (toPMap j' (S z)) {0} := fun θ hθ => by
      obtain ⟨e, eX, h1, h2, h3⟩ := hE θ hθ
      simp only [hGdef, ← h1, ← h2]
      exact CompactResolvent.eigenCount_congruence_zero e eX h3 (hcr z hz).injective
    refine segmentFlow_eq_zero hC' hG hg' hgap ⟨h0, hz⟩ ⟨h1, hz⟩ fun t ht => ?_
    rw [show lineMap ((0 : ℝ), z) ((1 : ℝ), z) t = (t, z) from
      Prod.ext (by simp [lineMap_apply_module]) (by simp [lineMap_apply_module, ← add_smul])]
    exact (key t ht).trans (key 0 h0).symm
  have ha := segmentFlow_add hC' hG hg' hgap (x := (0, x)) (y := (1, x)) (z := (1, y)) ⟨h0, hx⟩
    ⟨h1, hx⟩ ⟨h1, hy⟩
  have hb := segmentFlow_add hC' hG hg' hgap (x := (0, x)) (y := (0, y)) (z := (1, y)) ⟨h0, hx⟩
    ⟨h0, hy⟩ ⟨h1, hy⟩
  rw [hedge x hx, zero_add] at ha
  rw [hedge y hy, add_zero] at hb
  exact (hrow 0).trans (hb.trans (ha.symm.trans (hrow 1).symm))

/-- **A complex linear family has even flow.** -/
theorem even_segmentFlow {j : X →L[ℝ] 𝓗} {S : Y → X →L[ℝ] 𝓗} {C : Set Y} (hC : Convex ℝ C)
    (hS : ContinuousOn S C) (hg : 0 < g) (hcr : ∀ p ∈ C, GapResolvent j (S p) g) {x y : Y}
    (hx : x ∈ C) (hy : y ∈ C) (R : 𝓗 →ₗ[ℝ] 𝓗) (hR : ∀ v, R (R v) = -v) (RX : X → X)
    (hjR : ∀ a, j (RX a) = R (j a))
    (hcomm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, S (lineMap x y t) (RX a) = R (S (lineMap x y t) a)) :
    Even (segmentFlow j S x y) := by
  have hj := (hcr x hx).injective
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 _ t).2
  refine IsSpectralFlow.even_of_map_le (D := fun t => toPMap j (S (lineMap x y (c t)))) R
    (fun v => by rw [hR, hR, neg_neg])
    (fun t μ => ?_) (fun t t' μ => ?_) (α := 0) (β := 1) ((isSpectralFlow_segmentFlow hC hS hg hcr
      hx hy).congr_family fun t ht => by simp [c, projIcc_of_mem _ ht])
  · rw [CompactResolvent.eigenspace_toPMap hj]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨RX a, ?_, hjR a⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe] at ha ⊢
    rw [hcomm _ (hc t), hjR, ← map_smul, ← map_sub, ha, map_zero]
  · intro v hv
    have h1 : R (R v) = v := sub_eq_zero.1 hv.2
    rw [hR, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h1
    rw [(smul_eq_zero.1 h1).resolve_left two_ne_zero]
    exact Submodule.zero_mem _

/-- **A family congruent to a complex linear one along a path has even flow.** -/
theorem even_segmentFlow_of_congruence {j : X →L[ℝ] 𝓗} {S : Y → X →L[ℝ] 𝓗} {C : Set Y}
    (hC : Convex ℝ C) (hS : ContinuousOn S C) (hg : 0 < g) (hcr : ∀ p ∈ C, GapResolvent j (S p) g)
    (Φ : ℝ → 𝓗 →L[ℝ] 𝓗) (ΦX : ℝ → X →L[ℝ] X)
    (hΦ : ContinuousOn Φ (Icc 0 1)) (hΦX : ContinuousOn ΦX (Icc 0 1))
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ 𝓗) (hΦX0 : ΦX 0 = ContinuousLinearMap.id ℝ X)
    (hbij : ∀ θ ∈ Icc (0 : ℝ) 1, Function.Bijective (Φ θ) ∧ Function.Bijective (ΦX θ))
    (hj : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ a, j (ΦX θ a) = Φ θ (j a)) {κ : ℝ} (hκ : 0 < κ)
    (hbound : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ κ * ‖Φ θ v‖)
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) (R : 𝓗 →ₗ[ℝ] 𝓗) (hR : ∀ v, R (R v) = -v) (RX : X → X)
    (hjR : ∀ a, j (RX a) = R (j a))
    (hcomm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
      CompactResolvent.congruence (S (lineMap x y t)) (Φ 1) (ΦX 1) (RX a) =
        R (CompactResolvent.congruence (S (lineMap x y t)) (Φ 1) (ΦX 1) a)) :
    Even (segmentFlow j S x y) := by
  have h := segmentFlow_congruence_path hC hS hg hcr Φ ΦX hΦ hΦX hbij hj hκ hbound hx hy
  have h0 : ∀ p, CompactResolvent.congruence (S p) (Φ 0) (ΦX 0) = S p := fun p => by
    rw [hΦ0, hΦX0, CompactResolvent.congruence, adjoint_id]
    rfl
  simp only [h0] at h
  rw [h]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine even_segmentFlow hC (ContinuousOn.congruence hS continuousOn_const continuousOn_const)
    (div_pos hg (pow_pos hκ 2)) (fun p hp => ?_) hx hy R hR RX hjR hcomm
  set e : 𝓗 ≃L[ℝ] 𝓗 := ContinuousLinearEquiv.ofBijective (Φ 1)
    (LinearMap.ker_eq_bot.2 (hbij 1 h1).1.1) (LinearMap.range_eq_top.2 (hbij 1 h1).1.2)
  set eX : X ≃L[ℝ] X := ContinuousLinearEquiv.ofBijective (ΦX 1)
    (LinearMap.ker_eq_bot.2 (hbij 1 h1).2.1) (LinearMap.range_eq_top.2 (hbij 1 h1).2.2)
  refine (hcr p hp).congruence hg e eX (hj 1 h1) (opNorm_le_bound _ hκ.le fun v => ?_)
  simpa using (hbound 1 h1 (e.symm v)).trans_eq (congrArg (κ * ‖·‖) (e.apply_symm_apply v))

end SpectralFlow.GapResolvent

end

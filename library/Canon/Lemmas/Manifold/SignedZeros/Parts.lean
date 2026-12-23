/-
The signed number of zeros by parts and in other coordinates.
-/
import Canon.Lemmas.Manifold.SignedZeros.Restrict

/-!
# Zeros in parts and in coordinates

## Main results

* `SignedZeros.IsOrientedAtlas.hasZeroNumber_iUnion`: the numbers of zeros in disjoint sets add up.
* `SignedZeros.IsOrientedAtlas.hasZeroNumber_image`: the number of zeros in the image of a
  parametrisation.
-/

open Function Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {κ : X → OpenPartialHomeomorph X E} {f : X → E} {Φ : F → E} {V : Set F}

/-- Parametrisations are open maps. -/
theorem map_nhds_eq_of_det_ne_zero {φ : OpenPartialHomeomorph X E} (L : F ≃L[ℝ] E) {p : F}
    (hΦ : ContDiffAt ℝ ∞ Φ p) (h : ((fderiv ℝ Φ p).comp (L.symm : E →L[ℝ] F)).det ≠ 0)
    (hp : Φ p ∈ φ.target) : Filter.map (fun p => φ.symm (Φ p)) (𝓝 p) = 𝓝 (φ.symm (Φ p)) := by
  have h1 : (fderiv ℝ Φ p).range = ⊤ := LinearMap.range_eq_top.2
    (Surjective.of_comp (g := L.symm) (LinearMap.equivOfDetNeZero _ h).surjective)
  have h2 := (hΦ.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj h1
  rw [← φ.symm.map_nhds_eq hp, ← h2, Filter.map_map]
  rfl

/-- The image of a parametrisation is open. -/
theorem isOpen_image_of_det_ne_zero {φ : OpenPartialHomeomorph X E} (L : F ≃L[ℝ] E) (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ V)
    (h : ∀ p ∈ V, ((fderiv ℝ Φ p).comp (L.symm : E →L[ℝ] F)).det ≠ 0) (hΦV : MapsTo Φ V φ.target) :
    IsOpen (φ.symm '' (Φ '' V)) := by
  rw [← image_comp]
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [Function.comp_apply, ← map_nhds_eq_of_det_ne_zero L (hΦ.contDiffAt (hV.mem_nhds hp)) (h p hp)
    (hΦV hp)]
  exact Filter.image_mem_map (hV.mem_nhds hp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Near a regular point a parametrisation keeps or reverses the orientation as at that point. -/
theorem eventually_sign_det_eq (L : F ≃L[ℝ] E) {p : F} (hΦ : ContDiffAt ℝ ∞ Φ p)
    (h : ((fderiv ℝ Φ p).comp (L.symm : E →L[ℝ] F)).det ≠ 0) :
    ∀ᶠ w in 𝓝 p, SignType.sign ((fderiv ℝ Φ w).comp (L.symm : E →L[ℝ] F)).det =
      SignType.sign ((fderiv ℝ Φ p).comp (L.symm : E →L[ℝ] F)).det := by
  have h1 : ContinuousAt (fun w => ((fderiv ℝ Φ w).comp (L.symm : E →L[ℝ] F)).det) p :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hΦ.fderiv_right (m := 0) (by simp)).continuousAt.clm_comp continuousAt_const)
  rcases lt_or_gt_of_ne h with h2 | h2
  · filter_upwards [h1.eventually (gt_mem_nhds h2)] with w hw using by rw [sign_neg hw, sign_neg h2]
  · filter_upwards [h1.eventually (lt_mem_nhds h2)] with w hw using by rw [sign_pos hw, sign_pos h2]

variable [T2Space X] (hκ : IsOrientedAtlas κ)
include hκ

/-- The numbers of zeros in disjoint sets add up. -/
theorem IsOrientedAtlas.hasZeroNumber_iUnion {ι : Type*} [Fintype ι] {V : ι → Set X} {n : ι → ℤ}
    (hV : Pairwise (Disjoint on V)) (h : ∀ i, HasZeroNumber κ (V i) f (n i)) :
    HasZeroNumber κ (⋃ i, V i) f (∑ i, n i) := by
  choose K ε hK hKV hKz hε hn using h
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ i, δ ≤ ε i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min ε
      exact ⟨ε i, hε i, hi⟩
  refine ⟨⋃ i, K i, δ, isCompact_iUnion hK, iUnion_mono hKV, fun x hx h0 => ?_, hδ,
    fun g hg hgr hgf => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact interior_mono (subset_iUnion K i) (hKz i x hi h0)
  · have hgK : ∀ i, ∀ x ∈ K i, x ∈ ⋃ i, K i := fun i x hx => mem_iUnion.2 ⟨i, hx⟩
    rw [count, iUnion_inter, finsum_mem_iUnion, finsum_eq_sum_of_fintype]
    · exact Finset.sum_congr rfl fun i _ => hn i g (fun x hx => hg x (hgK i x hx))
        (fun x hx => hgr x (hgK i x hx)) fun x hx => (hgf x (hgK i x hx)).trans_le (hδε i)
    · exact fun i j hij => ((hV hij).mono (hKV i) (hKV j)).mono inter_subset_left inter_subset_left
    · exact fun i => hκ.finite_zeros (hK i) (fun x hx => hg x (hgK i x hx))
        fun x hx => hgr x (hgK i x hx)

/-- The number of zeros does not change along a segment without other zeros. -/
theorem IsOrientedAtlas.hasZeroNumber_of_segment {V : Set X} {g : X → E} {n : ℤ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : ContinuousOn g V) (h : HasZeroNumber κ V f n)
    (hfg : ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f x + t • g x = 0 ↔ f x = 0) :
    HasZeroNumber κ V g n := by
  have h1 := hκ.hasZeroNumber_of_homotopy (F := fun t x => (1 - t) • f x + t • g x) (n := n)
    (Ω := univ ×ˢ V) (isOpen_univ.prod hV) ?_ ?_ (by simpa using h)
  · simpa using h1
  · have hf' : ContinuousOn (fun q : ℝ × X => f q.2) (univ ×ˢ V) :=
      hf.comp continuousOn_snd fun q hq => hq.2
    have hg' : ContinuousOn (fun q : ℝ × X => g q.2) (univ ×ˢ V) :=
      hg.comp continuousOn_snd fun q hq => hq.2
    exact (ContinuousOn.smul (by fun_prop) hf').add (ContinuousOn.smul (by fun_prop) hg')
  · convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (h.isCompact hf) using 1
    ext ⟨t, x⟩
    exact ⟨fun hq => ⟨hq.2.1, hq.1.2, (hfg x hq.1.2 t hq.2.1).1 hq.2.2⟩,
      fun hq => ⟨⟨trivial, hq.2.1⟩, hq.1, (hfg x hq.2.1 t hq.1).2 hq.2.2⟩⟩

omit [T2Space X] in
/-- The number of zeros in the image of a parametrisation `Φ`, composed with the chart at `x₀`. -/
theorem IsOrientedAtlas.hasZeroNumber_image (x₀ : X) (L : F ≃L[ℝ] E) (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ V) (hi : InjOn Φ V) (hΦV : MapsTo Φ V (κ x₀).target) {s : SignType}
    (hs0 : s ≠ 0) (hs : ∀ p ∈ V, SignType.sign ((fderiv ℝ Φ p).comp (L.symm : E →L[ℝ] F)).det = s)
    {G : F → F} (hG : ∀ p ∈ V, f ((κ x₀).symm (Φ p)) = L (G p)) {n : ℤ}
    (h : HasZeroNumber (fun _ => OpenPartialHomeomorph.refl F) V G n) :
    HasZeroNumber κ ((κ x₀).symm '' (Φ '' V)) f (s * n) := by
  obtain ⟨K, ε, hK, hKV, hKz, hε, hn⟩ := h
  have hdet : ∀ p ∈ V, ((fderiv ℝ Φ p).comp (L.symm : E →L[ℝ] F)).det ≠ 0 := fun p hp h0 =>
    hs0 (by rw [← hs p hp, h0, sign_zero])
  have hΦa : ∀ p ∈ V, ContDiffAt ℝ ∞ Φ p := fun p hp => hΦ.contDiffAt (hV.mem_nhds hp)
  set Θ : F → X := fun p => (κ x₀).symm (Φ p)
  have hΘs : ∀ p ∈ V, Θ p ∈ (κ x₀).source := fun p hp => (κ x₀).map_target (hΦV hp)
  have hκΘ : ∀ p ∈ V, κ x₀ (Θ p) = Φ p := fun p hp => (κ x₀).right_inv (hΦV hp)
  have hΘi : InjOn Θ V := fun p hp q hq h => hi hp hq (by rw [← hκΘ p hp, ← hκΘ q hq, h])
  have hΘc : ContinuousOn Θ V := (κ x₀).continuousOn_symm.comp hΦ.continuousOn hΦV
  have hΘo : ∀ p ∈ V, Filter.map Θ (𝓝 p) = 𝓝 (Θ p) := fun p hp =>
    map_nhds_eq_of_det_ne_zero L (hΦa p hp) (hdet p hp) (hΦV hp)
  rw [← image_comp]
  refine ⟨Θ '' K, ε / (‖(L.symm : E →L[ℝ] F)‖ + 1), hK.image_of_continuousOn (hΘc.mono hKV),
    image_mono hKV, ?_, by positivity, fun g hg hgr hgf => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ h0
    have h1 : G p = 0 := (map_eq_zero_iff L L.injective).1 ((hG p hp).symm.trans h0)
    refine mem_interior_iff_mem_nhds.2 (hΘo p hp ▸ Filter.image_mem_map ?_)
    exact mem_interior_iff_mem_nhds.1 (hKz p hp h1)
  let g' : F → F := fun p => L.symm (g (Θ p))
  have hgc : ∀ p ∈ K, ContDiffAt ℝ ∞ (g ∘ (κ x₀).symm) (Φ p) := fun p hp =>
    hκΘ p (hKV hp) ▸ (hκ.smoothAt_iff (hΘs p (hKV hp))).1 (hg _ (mem_image_of_mem Θ hp))
  have hgs : ∀ p ∈ K, SmoothAt (fun _ => OpenPartialHomeomorph.refl F) g' p := fun p hp =>
    L.symm.contDiff.contDiffAt.comp p ((hgc p hp).comp p (hΦa p (hKV hp)))
  have hss : (s : ℤ) * s = 1 := (by decide : ∀ s : SignType, s ≠ 0 → (s : ℤ) * s = 1) s hs0
  have hgj : ∀ p ∈ K, (s : ℤ) * jacobianSign (fun _ => OpenPartialHomeomorph.refl F) g' p =
      jacobianSign κ g (Θ p) := fun p hp => by
    have h1 := ((hgc p hp).differentiableAt (by simp)).hasFDerivAt.comp p
      ((hΦa p (hKV hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((L.symm : E →L[ℝ] F).hasFDerivAt.comp p h1).fderiv
    rw [← hκ.sign_det (hg _ (mem_image_of_mem Θ hp)) (hΘs p (hKV hp)), hκΘ p (hKV hp)]
    have h3 : (fderiv ℝ g' p).det = (fderiv ℝ (g ∘ (κ x₀).symm) (Φ p)).det *
        ((fderiv ℝ Φ p).comp (L.symm : E →L[ℝ] F)).det := by
      refine (congrArg ContinuousLinearMap.det h2).trans ?_
      refine (LinearMap.det_conj _ L.toLinearEquiv).symm.trans (Eq.trans ?_ (map_mul _ _ _))
      congr 1
      ext v
      simp
    have h4 : jacobianSign (fun _ => OpenPartialHomeomorph.refl F) g' p =
        (SignType.sign (fderiv ℝ g' p).det : ℤ) := rfl
    rw [h4, h3, sign_mul, hs p (hKV hp), SignType.coe_mul, mul_left_comm, hss, mul_one]
  have hn' := hn g' hgs (fun p hp h0 => ?_) fun p hp => ?_
  · have h1 : Θ '' K ∩ g ⁻¹' {0} = Θ '' (K ∩ g' ⁻¹' {0}) := by
      rw [← image_inter_preimage]
      congr 2
      ext p
      exact (map_eq_zero_iff L.symm L.symm.injective).symm
    rw [← hn', count, count, h1, finsum_mem_image (hΘi.mono (inter_subset_left.trans hKV)),
      mul_finsum_mem]
    exact finsum_mem_congr rfl fun p hp => (hgj p hp.1).symm
  · have h1 := hgr _ (mem_image_of_mem Θ hp) ((map_eq_zero_iff L.symm L.symm.injective).1 h0)
    rw [← hgj p hp] at h1
    exact right_ne_zero_of_mul h1
  · have h1 : g' p - G p = (L.symm : E →L[ℝ] F) (g (Θ p) - f (Θ p)) := by
      rw [map_sub, hG p (hKV hp)]
      simp [g']
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans_lt ?_
    have h2 := (lt_div_iff₀ (by positivity)).1 (hgf _ (mem_image_of_mem Θ hp))
    have h3 := norm_nonneg (g (Θ p) - f (Θ p))
    nlinarith

end SignedZeros

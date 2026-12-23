/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherTheorems.DottedFoams.FacetPoints
import Canon.Lemmas.WebFoams.Atlas.Seam

/-!
# Points of facets and seams in coordinates

In coordinates in which a set consists of three rays at each time, it is a smooth surface away from
the common end of the rays, and has a seam there.

## Main results

* `WebFoams.mem_seamPoints_iff`: the seam in coordinates in which the set is three half-spaces.
* `WebFoams.eventually_eq_zero_of_mem_seamPoints`: the same for rays that turn with the time.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb

noncomputable section

namespace WebFoams

/-- A set that is carried to `S` by a local diffeomorphism, followed by a linear map, has the local
model `S`. -/
theorem hasLocalModel_of_isLocalDiffeomorphAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X S : Set E} {f : E → E} {x : E} (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x)
    (L : E ≃L[ℝ] E) (h : ∀ᶠ q in 𝓝 x, f q ∈ X ↔ L (q - x) ∈ S) : HasLocalModel X (f x) S := by
  obtain ⟨Φ, hx, he⟩ := hf
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 h
  let T : E ≃ₜ E := (Homeomorph.subRight x).trans L.toHomeomorph
  let e : OpenPartialHomeomorph E E := Φ.toOpenPartialHomeomorph.restrOpen V hVo
  have hs : e.source = Φ.source ∩ V := rfl
  have hef : ∀ q ∈ e.source, e q = f q := fun q hq => (he hq.1).symm
  refine ⟨e.symm.transHomeomorph T, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hef x ⟨hx, hxV⟩]
    exact e.map_source ⟨hx, hxV⟩
  · rw [← hef x ⟨hx, hxV⟩]
    change L (e.symm (e x) - x) = 0
    rw [e.left_inv ⟨hx, hxV⟩, sub_self, map_zero]
  · refine L.contDiff.comp_contDiffOn ((ContDiffOn.sub ?_ contDiffOn_const))
    exact Φ.symm.contMDiffOn.contDiffOn.mono fun y hy => hy.1
  · refine (ContDiffOn.comp (g := Φ) (t := Φ.source) Φ.contMDiffOn.contDiffOn
      (f := fun v => L.symm v + x) ?_ fun v hv => hv.1)
    exact (L.symm.contDiff.add contDiff_const).contDiffOn
  · intro y hy
    have h1 := e.map_target hy
    have h2 := hV _ h1.2
    rw [← hef _ h1, e.right_inv hy] at h2
    exact h2

/-- A plane in space-time is the model of a facet in linear coordinates. -/
theorem exists_equiv_facetModel {x y : SpaceTime} (h : LinearIndependent ℝ ![x, y]) :
    ∃ L : SpaceTime ≃L[ℝ] SpaceTime, ∀ v, L v ∈ facetModel ↔ ∃ a b : ℝ, a • x + b • y = v := by
  have hspan {x y : SpaceTime} (h : LinearIndependent ℝ ![x, y]) :
      Module.finrank ℝ (Submodule.span ℝ {x, y}) = 2 := by
    rw [← Matrix.range_cons_cons_empty x y ![]]
    exact finrank_span_eq_card h
  let x' : SpaceTime := (1, 0)
  let y' : SpaceTime := (0, EuclideanSpace.single 0 1)
  have h' : LinearIndependent ℝ ![x', y'] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg (fun v : SpaceTime => v.2 0) hab
    simpa [x', y'] using And.intro h1 h2
  have hF : ∀ v, v ∈ facetModel ↔ v ∈ Submodule.span ℝ {x', y'} := by
    intro v
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨v.1, v.2 0, Prod.ext (by simp [x', y']) ?_⟩
      ext k
      fin_cases k <;> simp [x', y', h1, h2]
    · rintro ⟨a, b, rfl⟩
      constructor <;> simp [x', y']
  obtain ⟨P', hP'⟩ := (Submodule.span ℝ {x, y}).exists_isCompl
  obtain ⟨F', hF'⟩ := (Submodule.span ℝ {x', y'}).exists_isCompl
  have h1 := Submodule.finrank_add_eq_of_isCompl hP'
  have h2 := Submodule.finrank_add_eq_of_isCompl hF'
  rw [hspan h] at h1
  rw [hspan h'] at h2
  let L := (Submodule.prodEquivOfIsCompl _ P' hP').symm ≪≫ₗ
    ((LinearEquiv.ofFinrankEq _ _ ((hspan h).trans (hspan h').symm)).prodCongr
      (LinearEquiv.ofFinrankEq P' F' (by omega))) ≪≫ₗ Submodule.prodEquivOfIsCompl _ F' hF'
  refine ⟨L.toContinuousLinearEquiv, fun v => ?_⟩
  have h3 := Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ hF' (x := L v)
  have h4 := Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ hP' (x := v)
  rw [hF, ← Submodule.mem_span_pair, ← h4]
  refine h3.symm.trans ?_
  simp [L]

/-- Near a point of one of three rays that turn with the time there are no points of the other two,
and the ray is a line. -/
theorem eventually_mem_rays_iff {m : ℝ → Fin 3 → Space} (hm : ∀ i, Continuous fun s => m s i)
    (h1 : ∀ s i, ‖m s i‖ = 1) {p : SpaceTime} (hne : Function.Injective (m p.1)) {i : Fin 3} {t : ℝ}
    (ht : 0 < t) (hp : p.2 = t • m p.1 i) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ rays (m q.1) ↔ ∃ r : ℝ, q.2 = r • m q.1 i := by
  have hc (k : Fin 3) : Continuous fun q : SpaceTime => m q.1 k := (hm k).comp continuous_fst
  have hn : ‖p.2‖ = t := by rw [hp, norm_smul, h1, mul_one, Real.norm_of_nonneg ht.le]
  have h2 (k : Fin 3) (hk : k ≠ i) : ∀ᶠ q in 𝓝 p, q.2 - ‖q.2‖ • m q.1 k ≠ 0 := by
    have h : Continuous fun q : SpaceTime => q.2 - ‖q.2‖ • m q.1 k :=
      continuous_snd.sub (continuous_snd.norm.smul (hc k))
    refine h.continuousAt.eventually_ne ?_
    rw [hn, hp, ← smul_sub]
    exact smul_ne_zero ht.ne' (sub_ne_zero.2 fun e => hk (hne e).symm)
  have h3 : ∀ᶠ q in 𝓝 p, 0 < ⟪m q.1 i, q.2⟫ := by
    refine ((hc i).inner continuous_snd).continuousAt.eventually_const_lt ?_
    change 0 < ⟪m p.1 i, p.2⟫
    rw [hp, real_inner_smul_right, real_inner_self_eq_norm_sq, h1]
    simpa
  filter_upwards [eventually_all.2 fun k => eventually_imp_distrib_left.2 (h2 k), h3] with q h2 h3
  constructor
  · rintro ⟨k, r, hr, e⟩
    by_cases hk : k = i
    · exact ⟨r, hk ▸ e⟩
    · refine absurd ?_ (h2 k hk)
      rw [e, norm_smul, h1, mul_one, Real.norm_of_nonneg hr, sub_self]
  · rintro ⟨r, e⟩
    rw [e, real_inner_smul_right, real_inner_self_eq_norm_sq, h1] at h3
    exact ⟨i, r, by linarith, e⟩

/-- In coordinates in which a set consists of three rays that turn with the time it is a smooth
surface off their common end. -/
theorem hasLocalModel_facet_of_rays {X : Set SpaceTime} {ψ : SpaceTime → SpaceTime} {p : SpaceTime}
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ p) {m : ℝ → Fin 3 → Space}
    (hm : ContDiff ℝ ∞ m) (h1 : ∀ s i, ‖m s i‖ = 1) (hne : Function.Injective (m p.1))
    (hX : ∀ᶠ q in 𝓝 p, ψ q ∈ X ↔ q.2 ∈ rays (m q.1)) (hp : ψ p ∈ X) (h0 : p.2 ≠ 0) :
    HasLocalModel X (ψ p) facetModel := by
  obtain ⟨i, t, ht, hpt⟩ := hX.self_of_nhds.1 hp
  have ht0 : 0 < t := lt_of_le_of_ne ht fun e => h0 (by rw [hpt, ← e, zero_smul])
  have hmi : ContDiff ℝ ∞ fun s => m s i := contDiff_pi.1 hm i
  set e : Space := m p.1 i with he
  let G : SpaceTime → SpaceTime := fun q => (q.1, q.2 + ⟪e, q.2⟫ • (m q.1 i - e))
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (contDiff_snd.add
    ((contDiff_const.inner ℝ contDiff_snd).smul ((hmi.comp contDiff_fst).sub contDiff_const)))
  have hGp : G p = p := Prod.ext rfl (by simp [G, he])
  -- the map `G` straightens the ray
  have hGd : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ G p := by
    have d1 : HasFDerivAt (fun q : SpaceTime => ⟪e, q.2⟫)
        ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ Space)) p :=
      ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ Space)).hasFDerivAt
    have d2 : HasFDerivAt (fun q : SpaceTime => m q.1 i - e)
        ((fderiv ℝ (fun s => m s i) p.1).comp (ContinuousLinearMap.fst ℝ ℝ Space)) p :=
      (((hmi.differentiable (by simp)).differentiableAt.hasFDerivAt (x := p.1)).comp p
        hasFDerivAt_fst).sub_const e
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun _ => hG.contDiffAt) (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (d1.smul d2)))
      ?_
    have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ Space).prod
        (ContinuousLinearMap.snd ℝ ℝ Space + (⟪e, p.2⟫ • (fderiv ℝ (fun s => m s i) p.1).comp
          (ContinuousLinearMap.fst ℝ ℝ Space) + ((innerSL ℝ e).comp
            (ContinuousLinearMap.snd ℝ ℝ Space)).smulRight (m p.1 i - e)))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h2 : v.1 = 0 := congrArg Prod.fst hv
      have h3 := congrArg Prod.snd hv
      exact Prod.ext h2 (by simpa [h2, he] using h3)
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hlin : LinearIndependent ℝ ![((1 : ℝ), (0 : Space)), (0, e)] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h2 := congrArg Prod.fst hab
    have h3 := congrArg (fun v : SpaceTime => ⟪e, v.2⟫) hab
    simpa [real_inner_smul_right, real_inner_self_eq_norm_sq, he, h1] using And.intro h2 h3
  obtain ⟨L, hL⟩ := exists_equiv_facetModel hlin
  have key := hasLocalModel_of_isLocalDiffeomorphAt (X := X) (S := facetModel)
    (hGd.comp _ _ (hGp.symm ▸ hψ)) L ?_
  · rwa [Function.comp_apply, hGp] at key
  have hGc : Tendsto G (𝓝 p) (𝓝 p) := by
    simpa only [ContinuousAt, hGp] using hG.continuous.continuousAt (x := p)
  have h3 : ∀ᶠ q in 𝓝 p, 0 < ⟪e, m q.1 i⟫ := by
    refine (continuous_const.inner
      (hmi.continuous.comp continuous_fst)).continuousAt.eventually_const_lt ?_
    change 0 < ⟪e, m p.1 i⟫
    rw [← he, real_inner_self_eq_norm_sq, he, h1]
    simp
  filter_upwards [hGc.eventually hX, hGc.eventually (eventually_mem_rays_iff
    (fun k => (contDiff_pi.1 hm k).continuous) h1 hne ht0 hpt), h3] with q h4 h5 h3
  rw [hL, Function.comp_apply, h4, h5]
  have hee : ⟪e, e⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, h1, one_pow]
  constructor
  · rintro ⟨r, hr⟩
    have hr' : q.2 + ⟪e, q.2⟫ • (m q.1 i - e) = r • m q.1 i := hr
    have h6 := congrArg (fun v : Space => ⟪e, v⟫) hr'
    simp only [inner_add_right, real_inner_smul_right, inner_sub_right, hee] at h6
    have h7 : r = ⟪e, q.2⟫ := by
      refine mul_right_cancel₀ h3.ne' ?_
      linear_combination -h6
    refine ⟨q.1 - p.1, r - t, Prod.ext (by simp) ?_⟩
    rw [← h7] at hr'
    have h8 : q.2 = r • e := by
      rw [smul_sub, add_sub, sub_eq_iff_eq_add, add_comm] at hr'
      exact add_left_cancel hr'
    simp [h8, hpt, sub_smul]
  · rintro ⟨a, b, hab⟩
    have h6 := congrArg Prod.snd hab
    have h7 : q.2 = (b + t) • e := by
      have : b • e = q.2 - p.2 := by simpa using h6
      rw [add_smul, this, hpt]
      abel
    refine ⟨b + t, ?_⟩
    change q.2 + ⟪e, q.2⟫ • (m q.1 i - e) = _
    rw [h7, real_inner_smul_right, hee, mul_one, smul_sub]
    abel

/-! ### Points of seams -/

variable {X : Set SpaceTime}

/-- The points of seams of a set lie in it. -/
theorem seamPoints_subset : seamPoints X ⊆ X := by
  rintro z ⟨d, -, -, φ, hz, h0, -, -, hφ⟩
  exact (hφ z hz).2 (h0 ▸ ⟨0, 0, le_rfl, by simp⟩)

/-- A point of a facet lies on no seam. -/
theorem notMem_seamPoints {z : SpaceTime} (h : HasLocalModel X z facetModel) :
    z ∉ seamPoints X := by
  rintro ⟨d, hd, hne, hX⟩
  exact FurtherTheorems.DottedFoams.not_hasLocalModel_facet_of_seam hd hne hX h

/-- In coordinates in which a set consists of three rays that turn with the time the points of seams
lie in the common end of the rays. -/
theorem eventually_eq_zero_of_mem_seamPoints {ψ : SpaceTime → SpaceTime}
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0) {m : ℝ → Fin 3 → Space}
    (hm : ContDiff ℝ ∞ m) (h1 : ∀ s i, ‖m s i‖ = 1) (hne : ∀ s, Function.Injective (m s))
    (hX : ∀ᶠ p in 𝓝 0, ψ p ∈ X ↔ p.2 ∈ rays (m p.1)) :
    ∀ᶠ p in 𝓝 0, ψ p ∈ seamPoints X → p.2 = 0 := by
  obtain ⟨Φ, h0, he⟩ := hψ
  filter_upwards [hX.eventually_nhds, Φ.open_source.mem_nhds h0] with p hp hΦ hs
  by_contra h
  exact notMem_seamPoints (hasLocalModel_facet_of_rays ⟨Φ, hΦ, he⟩ hm h1 (hne _) hp
    (seamPoints_subset hs) h) hs

/-- The rays in the directions of unit vectors are those in the given directions. -/
theorem rays_inv_norm_smul {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0) :
    rays (fun i => ‖d i‖⁻¹ • d i) = rays d := by
  ext x
  constructor
  · rintro ⟨i, t, ht, h⟩
    exact ⟨i, t * ‖d i‖⁻¹, by positivity, by rw [h, smul_smul]⟩
  · rintro ⟨i, t, ht, h⟩
    refine ⟨i, t * ‖d i‖, by positivity, ?_⟩
    rw [h, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hd i)), mul_one]

section

variable {Φ : OpenPartialHomeomorph SpaceTime SpaceTime} {d : Fin 3 → Space} {z : SpaceTime}

/-- In coordinates in which a set consists of three half-spaces it is a smooth surface off their
common boundary. -/
theorem hasLocalModel_facet_of_seamModel (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hd : ∀ i, d i ≠ 0)
    (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j))
    (hX : ∀ x ∈ Φ.source, x ∈ X ↔ Φ x ∈ seamModel d) (hz : z ∈ Φ.source) (hzX : z ∈ X)
    (h0 : (Φ z).2 ≠ 0) : HasLocalModel X z facetModel := by
  have h := hasLocalModel_facet_of_rays (X := X) (p := Φ z)
    (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn Φ.symm hΦ'.contMDiffOn hΦ.contMDiffOn
      (Φ.map_source hz)) (m := fun _ i => ‖d i‖⁻¹ • d i) contDiff_const
    (fun _ i => norm_smul_inv_norm (hd i)) (fun i j e => ?_) ?_ (by rwa [Φ.left_inv hz]) h0
  · rwa [Φ.left_inv hz] at h
  · by_contra hij
    exact hne i j hij ((sameRay_iff_inv_norm_smul_eq_of_ne (hd i) (hd j)).2 e)
  · filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hz)] with q hq
    rw [hX _ (Φ.map_target hq), Φ.right_inv hq, rays_inv_norm_smul hd]
    rfl

/-- In coordinates in which `X` consists of three half-spaces the seam is their common boundary. -/
theorem mem_seamPoints_iff (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦ' : ContDiffOn ℝ ∞ Φ.symm Φ.target) (hd : ∀ i, d i ≠ 0)
    (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j))
    (hX : ∀ x ∈ Φ.source, x ∈ X ↔ Φ x ∈ seamModel d) (hz : z ∈ Φ.source) :
    z ∈ seamPoints X ↔ (Φ z).2 = 0 := by
  constructor
  · intro h
    by_contra h0
    exact notMem_seamPoints
      (hasLocalModel_facet_of_seamModel hΦ hΦ' hd hne hX hz (seamPoints_subset h) h0) h
  · intro h0
    refine ⟨d, hd, hne, ?_⟩
    have h := hasLocalModel_of_isLocalDiffeomorphAt (X := X) (S := seamModel d) (x := Φ z)
      (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn Φ.symm hΦ'.contMDiffOn hΦ.contMDiffOn
        (Φ.map_source hz)) (ContinuousLinearEquiv.refl ℝ SpaceTime) ?_
    · rwa [Φ.left_inv hz] at h
    · filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hz)] with q hq
      rw [hX _ (Φ.map_target hq), Φ.right_inv hq]
      simp [seamModel, h0]

end

end WebFoams

/-
First properties and examples of surgery along a cut.
-/
import Canon.Manifold.CutSurgery
import Canon.Lemmas.Manifold.CutSurgeryModel

/-!
# Surgery along a cut: first properties and examples

## Main results

* `Manifold.isBicollar_id`: the identity of `E × ℝ` is a bicollar of `E`.
* `Manifold.isCutSurgery_refl`: surgery with the identity as gluing map gives `M` itself.
* `Manifold.isCutSurgery_halfTwist`: surgery on the product `E × ℝ` along `E × {0}` with any
  gluing map `f` gives `E × ℝ` again, with the half twist by `f⁻¹` as inclusion.
* `Manifold.IsCutSurgery.exists_diffeomorph_of_refl`: if the gluing map is the identity, the
  inclusion is a diffeomorphism of `M` onto the result.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {EM HM EE HE : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {I : ModelWithCorners ℝ EM HM} {J : ModelWithCorners ℝ EE HE}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]

section MovedSupport

/-- The identity map moves no point: its support is empty. -/
theorem movedSupport_id : movedSupport (id : E → E) = ∅ := by
  simp [movedSupport, fixedPoints_id]

/-- The support of a self-map is a closed set. -/
theorem isClosed_movedSupport (f : E → E) : IsClosed (movedSupport f) := isClosed_closure

/-- The support of the identity diffeomorphism is empty. -/
theorem movedSupport_refl : movedSupport (Diffeomorph.refl J E ∞) = ∅ := by
  rw [Diffeomorph.coe_refl, movedSupport_id]

/-- A diffeomorphism and its inverse have the same fixed points. -/
theorem fixedPoints_diffeomorph_symm (f : Diffeomorph J J E E ∞) :
    fixedPoints f.symm = fixedPoints f := by
  ext x
  simp only [mem_fixedPoints, IsFixedPt]
  constructor
  · intro h
    rw [← h, f.apply_symm_apply, h]
  · intro h
    rw [← h, f.symm_apply_apply, h]

/-- A diffeomorphism and its inverse have the same support. -/
theorem movedSupport_symm (f : Diffeomorph J J E E ∞) : movedSupport f.symm = movedSupport f := by
  rw [movedSupport, movedSupport, fixedPoints_diffeomorph_symm]

/-- The support of the multiplication by two on the real line is the whole line. -/
theorem movedSupport_lineDoubling : movedSupport lineDoubling = univ :=
  closure_compl_fixedPoints_lineDoubling

/-- Outside its support a map fixes every point. -/
theorem apply_eq_of_notMem_movedSupport {f : E → E} {x : E} (hx : x ∉ movedSupport f) :
    f x = x := by
  by_contra h
  exact hx (subset_closure h)

end MovedSupport

section Bicollar

variable {c : E × ℝ → M}

/-- A bicollar is injective on `E × [-1, 1]`. -/
theorem IsBicollar.injOn (h : IsBicollar I J c) : InjOn c ((univ : Set E) ×ˢ Icc (-1 : ℝ) 1) :=
  injOn_iff_injective.2 h.2.2.1.injective

/-- A bicollar maps closed subsets of `E × [-1, 1]` to closed subsets of `M`. -/
theorem IsBicollar.isClosed_image (h : IsBicollar I J c) {S : Set (E × ℝ)} (hS : IsClosed S)
    (hsub : S ⊆ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1) : IsClosed (c '' S) := by
  have h1 := h.2.2.1.isClosedMap _ (hS.preimage continuous_subtype_val)
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, hp, rfl⟩

variable (J E) in
/-- The identity of `E × ℝ` is a bicollar of `E`, placed in `E × ℝ` as `E × {0}`. -/
theorem isBicollar_id : IsBicollar (J.prod 𝓘(ℝ)) J (id : E × ℝ → E × ℝ) :=
  ⟨contMDiffOn_id, fun _ hp => injective_mfderivWithin_id_collar J E (by norm_num) hp,
    isClosedEmbedding_domRestrict_id_collar E (-1) 1,
    (Diffeomorph.refl (J.prod 𝓘(ℝ)) (E × ℝ) ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _⟩

end Bicollar

section Surgery

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [IsManifold J ∞ E]
  {c : E × ℝ → M} {f : Diffeomorph J J E E ∞}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM M'] [IsManifold I ∞ M']
  {ι : M → M'} {φ : E × ℝ → M'}

/-- Surgery with the identity as gluing map does not change the manifold: the identity of `M`
and the bicollar itself are its two charts. -/
theorem isCutSurgery_refl (hc : IsBicollar I J c) :
    IsCutSurgery I J c (Diffeomorph.refl J E ∞) id c := by
  have h0 : c '' (movedSupport (Diffeomorph.refl J E ∞) ×ˢ ({0} : Set ℝ)) = ∅ := by
    rw [movedSupport_refl, empty_prod, image_empty]
  have hsub : J.interior E ×ˢ Ioo (-1 : ℝ) 1 ⊆ (univ : Set E) ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (subset_univ _) Ioo_subset_Icc_self
  refine ⟨hc, Filter.Eventually.of_forall fun _ => rfl, ?_, injOn_id _, hc.2.2.2,
    hc.injOn.mono hsub, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  · exact (Diffeomorph.refl I M ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _
  · rw [h0, compl_empty, image_id]
    exact isCompl_top_bot

/-- If the gluing map is the identity, the inclusion is a diffeomorphism of `M` onto the
result of the surgery. -/
theorem IsCutSurgery.exists_diffeomorph_of_refl
    (h : IsCutSurgery I J c (Diffeomorph.refl J E ∞) ι φ) :
    ∃ Ψ : Diffeomorph I I M M' ∞, ⇑Ψ = ι := by
  obtain ⟨-, -, h1, h2, -, -, -, -, -, h3⟩ := h
  have h0 : c '' (movedSupport (Diffeomorph.refl J E ∞) ×ˢ ({0} : Set ℝ)) = ∅ := by
    rw [movedSupport_refl, empty_prod, image_empty]
  rw [h0, compl_empty] at h1 h2
  rw [h0, compl_empty, movedSupport_refl, empty_prod, image_empty, image_univ] at h3
  have hl : IsLocalDiffeomorph I I ∞ ι := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.2 h1
  have hb : Bijective ι :=
    ⟨injOn_univ.1 h2, range_eq_univ.1 (eq_top_of_isCompl_bot h3)⟩
  exact ⟨hl.diffeomorphOfBijective hb, rfl⟩

/-- The support of the gluing map lies in the interior of `E`. -/
theorem IsCutSurgery.support_subset_interior (h : IsCutSurgery I J c f ι φ) :
    movedSupport f ⊆ J.interior E := by
  obtain ⟨U, hU, hbU, hUf⟩ := mem_nhdsSet_iff_exists.1 h.2.1
  have h1 : movedSupport f ⊆ Uᶜ := by
    refine closure_minimal (fun x hx hxU => hx (hUf hxU)) hU.isClosed_compl
  intro x hx
  by_contra hxi
  exact h1 hx (hbU ((J.isBoundaryPoint_iff_not_isInteriorPoint x).2 hxi))

/-- The copy in `M` of the support of the gluing map is closed. -/
theorem IsCutSurgery.isClosed_image_support (h : IsCutSurgery I J c f ι φ) :
    IsClosed (c '' (movedSupport f ×ˢ ({0} : Set ℝ))) :=
  h.1.isClosed_image ((isClosed_movedSupport f).prod isClosed_singleton)
    (prod_mono (subset_univ _) (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩))

/-- In the result of a surgery, the points `c (x, t)` of the lower side tend to `φ (x, 0)` as
`t` tends to `0`. -/
theorem IsCutSurgery.tendsto_lower (h : IsCutSurgery I J c f ι φ) {x : E}
    (hx : x ∈ J.interior E) :
    Filter.Tendsto (fun t : ℝ => ι (c (x, t))) (𝓝[<] 0) (𝓝 (φ (x, 0))) := by
  have hcont : ContinuousAt φ (x, 0) :=
    (h.2.2.2.2.1 ⟨(x, 0), hx, by norm_num, by norm_num⟩).contMDiffAt.continuousAt
  have h1 : Filter.Tendsto (fun t : ℝ => φ (x, t)) (𝓝[<] 0) (𝓝 (φ (x, 0))) :=
    (hcont.tendsto.comp ((continuous_const.prodMk continuous_id).tendsto 0)).mono_left
      nhdsWithin_le_nhds
  refine h1.congr' ?_
  have h2 : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ Ioo (-1 : ℝ) 0 := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [h2] with t ht
  exact h.2.2.2.2.2.2.1 x hx t ht

/-- In the result of a surgery, the points `c (f x, t)` of the upper side tend to `φ (x, 0)` as
`t` tends to `0`. -/
theorem IsCutSurgery.tendsto_upper (h : IsCutSurgery I J c f ι φ) {x : E}
    (hx : x ∈ J.interior E) :
    Filter.Tendsto (fun t : ℝ => ι (c (f x, t))) (𝓝[>] 0) (𝓝 (φ (x, 0))) := by
  have hcont : ContinuousAt φ (x, 0) :=
    (h.2.2.2.2.1 ⟨(x, 0), hx, by norm_num, by norm_num⟩).contMDiffAt.continuousAt
  have h1 : Filter.Tendsto (fun t : ℝ => φ (x, t)) (𝓝[>] 0) (𝓝 (φ (x, 0))) :=
    (hcont.tendsto.comp ((continuous_const.prodMk continuous_id).tendsto 0)).mono_left
      nhdsWithin_le_nhds
  refine h1.congr' ?_
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [h2] with t ht
  exact h.2.2.2.2.2.2.2.2.1 x hx t ht

end Surgery

section Product

variable [IsManifold J ∞ E] [BoundarylessManifold J E]

/-- Surgery on the product `E × ℝ` along `E × {0}`, with the identity as bicollar and any
diffeomorphism `f` of `E` as gluing map, gives `E × ℝ` again: the inclusion is the half twist by
the inverse of `f` and the collar map is the identity. -/
theorem isCutSurgery_halfTwist (f : Diffeomorph J J E E ∞) :
    IsCutSurgery (J.prod 𝓘(ℝ)) J id f (halfTwist f.symm) id := by
  have hK : closure (fixedPoints f.symm)ᶜ = movedSupport f := movedSupport_symm f
  refine ⟨isBicollar_id J E, ?_, ?_, (halfTwist_injective f.symm.injective).injOn,
    (Diffeomorph.refl (J.prod 𝓘(ℝ)) (E × ℝ) ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _,
    injOn_id _, ?_, ?_, ?_, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, nhdsSet_empty]
    exact Filter.eventually_bot
  · rw [image_id, ← hK]
    exact isLocalDiffeomorphOn_halfTwist f.symm
  · intro x _ t ht
    exact (halfTwist_of_nonpos _ (le_of_lt ht.2)).symm
  · intro x _ _
    exact (halfTwist_of_nonpos _ (le_refl (0 : ℝ))).symm
  · intro x _ t ht
    rw [id, id, halfTwist_of_pos _ (show 0 < (f x, t).2 from ht.1), f.symm_apply_apply]
  · have hs : Surjective (f.symm : E → E) := f.symm.toEquiv.surjective
    rw [image_id, image_halfTwist_compl hs]
    exact isCompl_compl.symm

end Product

end Manifold

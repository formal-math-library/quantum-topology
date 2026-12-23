import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Surgery inside a disjoint union of bordisms

Surgery inside one of two bordisms is surgery inside their disjoint union, read in any bordism
diffeomorphic to it; the other part may change by a diffeomorphism keeping the collars near the
boundary.

## Main results

* `Canon.Bordism.IsSurgeryAlong.sum_right`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

namespace IsSurgeryAlong

variable {X Y X' Y' : ClosedOrientedManifold 2} {W W' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier}
  {ψ : W.carrier → W'.carrier}

/-- Near a point of the zero section of a sum, germs are those of the part holding the point. -/
private theorem eventually_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {P : (A ⊕ B) × EuclideanHalfSpace 1 → Prop} (x : A ⊕ B)
    (hl : ∀ a, x = Sum.inl a → ∀ᶠ q in 𝓝 (a, (0 : EuclideanHalfSpace 1)), P (Sum.inl q.1, q.2))
    (hr : ∀ b, x = Sum.inr b → ∀ᶠ q in 𝓝 (b, (0 : EuclideanHalfSpace 1)), P (Sum.inr q.1, q.2)) :
    ∀ᶠ p in 𝓝 (x, (0 : EuclideanHalfSpace 1)), P p := by
  rcases x with a | b
  · have h := ((IsOpenEmbedding.inl (X := A) (Y := B)).prodMap IsOpenEmbedding.id).map_nhds_eq
      (a, (0 : EuclideanHalfSpace 1))
    simp only [Prod.map_apply, id] at h
    rw [← h]
    exact eventually_map.2 (hl a rfl)
  · have h := ((IsOpenEmbedding.inr (X := A) (Y := B)).prodMap IsOpenEmbedding.id).map_nhds_eq
      (b, (0 : EuclideanHalfSpace 1))
    simp only [Prod.map_apply, id] at h
    rw [← h]
    exact eventually_map.2 (hr b rfl)

/-- Surgery inside one part of a disjoint union is surgery inside the union. -/
theorem sum_right (h : W.IsSurgeryAlong W' τ σ ψ)
    {U : Bordism (X.disjointUnion X') (Y.disjointUnion Y')} {V V' : Bordism X' Y'}
    (Φ : U.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ (W.sum V).carrier)
    (hΦ : IsOrientationPreserving U.orientation (W.sum V).orientation Φ)
    (hΦin : ∀ x, Φ ∘ U.inCollar =ᶠ[𝓝 (x, 0)] (W.sum V).inCollar)
    (hΦout : ∀ y, Φ ∘ U.outCollar =ᶠ[𝓝 (y, 0)] (W.sum V).outCollar)
    (η : V.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ V'.carrier)
    (hη : IsOrientationPreserving V.orientation V'.orientation η)
    (hin : ∀ x, η ∘ V.inCollar =ᶠ[𝓝 (x, 0)] V'.inCollar)
    (hout : ∀ y, η ∘ V.outCollar =ᶠ[𝓝 (y, 0)] V'.outCollar) :
    U.IsSurgeryAlong (W'.sum V') (fun i => Φ.symm ∘ Sum.inl ∘ τ i) (fun i => Sum.inl ∘ σ i)
      (Sum.map ψ η ∘ Φ) := by
  have hg := h.gluing
  let il : W.carrier → (W.sum V).carrier := Sum.inl
  let il' : W'.carrier → (W'.sum V').carrier := Sum.inl
  let ir : V.carrier → (W.sum V).carrier := Sum.inr
  let ir' : V'.carrier → (W'.sum V').carrier := Sum.inr
  have hil : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ il := isLocalDiffeomorph_inl
  have hil' : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ il' := isLocalDiffeomorph_inl
  have hir : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ ir := isLocalDiffeomorph_inr
  have hir' : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ ir' := isLocalDiffeomorph_inr
  have hol : IsOrientationPreserving W.orientation (W.sum V).orientation il :=
    W.orientation.isOrientationPreserving_inl V.orientation
  have hol' : IsOrientationPreserving W'.orientation (W'.sum V').orientation il' :=
    W'.orientation.isOrientationPreserving_inl V'.orientation
  have hor : IsOrientationPreserving V.orientation (W.sum V).orientation ir :=
    W.orientation.isOrientationPreserving_inr V.orientation
  have hor' : IsOrientationPreserving V'.orientation (W'.sum V').orientation ir' :=
    W'.orientation.isOrientationPreserving_inr V'.orientation
  have hτ : ∀ i, coreCircle (Φ.symm ∘ Sum.inl ∘ τ i) =
      Φ.symm '' (Sum.inl '' coreCircle (τ i)) := fun i =>
    (range_comp (Φ.symm ∘ Sum.inl) fun z => τ i (z, 0)).trans (image_comp _ _ _)
  have hσ : ∀ i, coreCircle ((Sum.inl : W'.carrier → (W'.sum V').carrier) ∘ σ i) =
      Sum.inl '' coreCircle (σ i) := fun i => range_comp Sum.inl fun z => σ i (z, 0)
  have hC : ∀ p : U.carrier, p ∈ (⋃ i, coreCircle (Φ.symm ∘ Sum.inl ∘ τ i))ᶜ ↔
      ∀ a, Φ p = Sum.inl a → a ∈ (⋃ i, coreCircle (τ i))ᶜ := fun p => by
    rw [iUnion_congr hτ, ← image_iUnion]
    refine ⟨fun hp a ha hm => hp ⟨Sum.inl a, ?_, ?_⟩, fun hp => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨i, a, hi, rfl⟩
    · rw [← ha, Φ.symm_apply_apply]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, a, hm, rfl⟩ := mem_iUnion.1 hq
      exact hp a (Φ.apply_symm_apply _) (mem_iUnion.2 ⟨i, hm⟩)
  have hsym : IsOrientationPreserving (W.sum V).orientation U.orientation Φ.symm :=
    hΦ.symm_diffeomorph
  have hmap : ∀ q : (W.sum V).carrier, (∀ a, q = Sum.inl a → a ∈ (⋃ i, coreCircle (τ i))ᶜ) →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
        (Sum.map ψ η : (W.sum V).carrier → (W'.sum V').carrier) q ∧
      PreservesOrientationAt (W.sum V).orientation (W'.sum V').orientation
        (Sum.map ψ η : (W.sum V).carrier → (W'.sum V').carrier) q := by
    rintro (a | b) hq
    · have hd := h.isLocalDiffeomorphAt (hq a rfl)
      have hd' : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
          (Sum.map ψ η : (W.sum V).carrier → (W'.sum V').carrier) (il a) :=
        (hil a).of_comp_right (hd.comp _ _ (hil' _))
      have h₁ : PreservesOrientationAt W.orientation W'.orientation ψ a :=
        hg.orientation a fun i hi => hq a rfl (mem_iUnion.2 ⟨i, hi⟩)
      have h₂ : PreservesOrientationAt W.orientation (W'.sum V').orientation
          ((Sum.map ψ η : (W.sum V).carrier → (W'.sum V').carrier) ∘ il) a :=
        PreservesOrientationAt.comp (g := il') (f := ψ) (hol' _) h₁
          ((hil' _).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
      exact ⟨hd', PreservesOrientationAt.of_comp_right (hol a) h₂
        (hd'.mdifferentiableAt (by simp)) ((hil _).mdifferentiableAt (by simp))⟩
    · have hd := η.isLocalDiffeomorph b
      have hd' : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
          (Sum.map ψ η : (W.sum V).carrier → (W'.sum V').carrier) (ir b) :=
        (hir b).of_comp_right (hd.comp _ _ (hir' _))
      have h₂ : PreservesOrientationAt V.orientation (W'.sum V').orientation
          ((Sum.map ψ η : (W.sum V).carrier → (W'.sum V').carrier) ∘ ir) b :=
        PreservesOrientationAt.comp (g := ir') (f := η) (hor' _) (hη b)
          ((hir' _).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
      exact ⟨hd', PreservesOrientationAt.of_comp_right (hor b) h₂
        (hd'.mdifferentiableAt (by simp)) ((hir _).mdifferentiableAt (by simp))⟩
  have hd : ∀ p ∈ (⋃ i, coreCircle (Φ.symm ∘ Sum.inl ∘ τ i))ᶜ,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (Sum.map ψ η ∘ Φ) p := fun p hp =>
    (Φ.isLocalDiffeomorph p).comp _ _ (hmap _ ((hC p).1 hp)).1
  refine ⟨⟨⟨fun i => ?_, fun i j hij => ?_, hg.link.finite⟩, fun i =>
    IsOpenEmbedding.inl.comp (hg.newTube_isOpenEmbedding i),
    fun i q => (hg.newTube_isLocalDiffeomorph i q).comp _ _ (hil' _),
    fun i j hij => ?_, fun p hp => (hd p hp).contMDiffAt.contMDiffWithinAt,
    fun p hp p' hp' e => ?_, ?_, fun p hp => ?_, fun i z w hw => ?_, fun p hp _ => ?_⟩,
    fun i => ?_, fun i => ?_, fun x => ?_, fun y => ?_⟩
  · exact (hg.link.tube i).comp_of_range_subset (subset_univ _)
      (Φ.symm.injective.comp Sum.inl_injective).injOn
      (fun q _ => (hil q).comp _ _ (Φ.symm.isLocalDiffeomorph _))
      fun q _ => PreservesOrientationAt.comp (g := Φ.symm) (f := il) (hsym _) (hol q)
        (Φ.symm.mdifferentiable (by simp) _) ((hil _).mdifferentiableAt (by simp))
  · exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1 (hg.link.disjoint hij)
      ⟨_, rfl⟩ ⟨_, Sum.inl_injective (Φ.symm.injective (hq.trans hp.symm))⟩
  · exact ((disjoint_image_iff Sum.inl_injective).2 (hg.newTube_disjoint hij)).mono
      (hσ i).le (hσ j).le
  · refine Φ.injective ?_
    have hp1 := (hC p).1 hp
    have hp2 := (hC p').1 hp'
    change Sum.map ψ η (Φ p) = Sum.map ψ η (Φ p') at e
    revert hp1 hp2 e
    rcases Φ p with a | b <;> rcases Φ p' with a' | b' <;> intro hp1 hp2 e
    · exact congrArg Sum.inl (hg.injOn (hp1 a rfl) (hp2 a' rfl) (Sum.inl_injective e))
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · exact congrArg Sum.inr (η.injective (Sum.inr_injective e))
  · refine Eq.trans ?_ (congrArg compl ((iUnion_congr hσ).trans (image_iUnion ..).symm)).symm
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩ ⟨c, hc, hce⟩
      have hp1 := (hC p).1 hp
      change Sum.inl c = Sum.map ψ η (Φ p) at hce
      revert hce hp1
      rcases Φ p with a | b <;> intro hp1 hce
      · exact hg.image_compl.subset (mem_image_of_mem ψ (hp1 a rfl))
          (Sum.inl_injective hce ▸ hc)
      · exact absurd hce Sum.inl_ne_inr
    · rcases q with c | b
      · obtain ⟨a, ha, rfl⟩ := hg.image_compl.ge fun hm => hq ⟨c, hm, rfl⟩
        refine ⟨Φ.symm (Sum.inl a), (hC _).2 fun a' h' => ?_, ?_⟩
        · exact Sum.inl_injective ((Φ.apply_symm_apply _).symm.trans h') ▸ ha
        · exact congrArg (Sum.map ψ η) (Φ.apply_symm_apply _)
      · obtain ⟨b', rfl⟩ := η.surjective b
        refine ⟨Φ.symm (Sum.inr b'), (hC _).2 fun a' h' => ?_, ?_⟩
        · exact absurd ((Φ.apply_symm_apply _).symm.trans h') Sum.inr_ne_inl
        · exact congrArg (Sum.map ψ η) (Φ.apply_symm_apply _)
  · have hp' := (hC p).1 fun hm => (mem_iUnion.1 hm).elim hp
    exact (hmap _ hp').2.comp (hΦ p) ((hmap _ hp').1.mdifferentiableAt (by simp))
      (Φ.mdifferentiable (by simp) p)
  · exact (congrArg (Sum.map ψ η) (Φ.apply_symm_apply (il (τ i (z, w))))).trans
      (congrArg Sum.inl (hg.gluing i z w hw))
  · obtain ⟨Ψ, hΨp, hΨ⟩ := hd p fun hm => (mem_iUnion.1 hm).elim hp
    refine ((congrArg 𝓝 (hΨ hΨp)).trans (Ψ.toOpenPartialHomeomorph.map_nhds_eq hΨp).symm).le.trans
      (Filter.map_congr (eventuallyEq_of_mem (Ψ.open_source.mem_nhds hΨp) hΨ.symm)).le
  · rintro _ ⟨q, rfl⟩
    refine ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.range_subset i (mem_range_self q)) ?_
    exact (((hil (τ i q)).comp _ _
      (Φ.symm.isLocalDiffeomorph _)).isBoundaryPoint_iff (by simp)).2 hb
  · rintro _ ⟨q, rfl⟩
    refine ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.range_newTube_subset i (mem_range_self q)) ?_
    exact ((hil' (σ i q)).isBoundaryPoint_iff (by simp)).2 hb
  · refine ((hΦin x).fun_comp (Sum.map ψ η)).trans (eventually_sum x
      (fun a _ => (h.comp_inCollar a).mono fun q hq => ?_)
      fun b _ => (hin b).mono fun q hq => ?_)
    · exact congrArg Sum.inl hq
    · exact congrArg Sum.inr hq
  · refine ((hΦout y).fun_comp (Sum.map ψ η)).trans (eventually_sum y
      (fun a _ => (h.comp_outCollar a).mono fun q hq => ?_)
      fun b _ => (hout b).mono fun q hq => ?_)
    · exact congrArg Sum.inl hq
    · exact congrArg Sum.inr hq

end IsSurgeryAlong

end Canon.Bordism

end

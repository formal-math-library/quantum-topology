/-
The adjoint of the collar action for a separating collar, on framed links.
-/
import Canon.Lemmas.WRT.HeegaardCollar

/-!
# Moving a link of the collar across a separating collar

Let `B : S × ℝ → N` be a two-sided collar separating the open subsets `U₁` and `U₂` of `N`.
The action of a framed link `L` of `S × ℝ` on the skein module of `U₁` adds the copy of `L` in
the collar `(x, t) ↦ B (x, lowerCollar t)` of the end of `U₁`.  For the pairing of the skein
modules of `U₁` and `U₂` in the skein module of `N`, this copy can be moved across to the collar
`(x, t) ↦ B (x, upperCollar t)` of the end of `U₂`.  This file states that adjunction on framed
links: the link on the upper side is pushed away from its end, and the copy of `L` in the upper
collar is added.  With the empty link on the upper side, the pairing of `L · u` with the empty
link is the pairing of `u` with the copy of `L` in the upper collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

noncomputable section

namespace WRT

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S] [CompactSpace S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [BoundarylessManifold I N]
  {oS : Manifold.Orientation J S} {oR : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ))}
  {oN : Manifold.Orientation I N} {B : S × ℝ → N} {U₁ U₂ : TopologicalSpace.Opens N}
  {o₁ : Manifold.Orientation I U₁} {o₂ : Manifold.Orientation I U₂} {i : S × ℝ → U₁}
  {R : Type*} [CommRing R] {A : Rˣ}

namespace IsSplittingCollar

omit [BoundarylessManifold I N] in
/-- A framed link of the thickened surface has a copy in the collar of the end of the upper
side of a separating collar. -/
theorem exists_coe_eq_upperCollar_image (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → N)) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ∃ K : FramedLink I U₂, Subtype.val '' (K : Set U₂) =
      (fun q : S × ℝ => B (q.1, upperCollar q.2)) '' (L : Set (S × ℝ)) := by
  obtain ⟨j, sh, hj, -, hjs, hji, hjo, -, -, -, -⟩ := h.exists_upper (o₂ := o₂) hU₂
  refine ⟨L.map j, ?_⟩
  rw [FramedLink.coe_map hjs hji hjo L, image_image]
  simp only [hj]

/-- **The adjoint of the collar action on framed links.**  For a separating collar, the pairing
of `L · u` with the class of a framed link `L₂` of the upper side is the pairing of `u` with the
class of the framed link of the upper side made of the copy of `L` in the upper collar and of
`L₂` pushed away from the end. -/
theorem isCollarAction_adjoint_mk (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2))
    {act : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A →ₗ[R]
      SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A}
    (hact : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act)
    {P : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule oN R A}
    (hP : IsUnionPairing o₁ o₂ oN (Subtype.val : U₁ → N) (Subtype.val : U₂ → N) R A P)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {L₂ K : FramedLink I U₂}
    (hK : Subtype.val '' (K : Set U₂) =
      (fun q : S × ℝ => B (q.1, upperCollar q.2)) '' (L : Set (S × ℝ)) ∪
        Manifold.bicollarMap B pushUp '' (Subtype.val '' (L₂ : Set U₂)))
    (u : SkeinModule o₁ R A) :
    P (act (SkeinModule.mk _ R A L) u) (SkeinModule.mk o₂ R A L₂) =
      P u (SkeinModule.mk o₂ R A K) := by
  have hvd : Disjoint (range (Subtype.val : U₁ → N)) (range (Subtype.val : U₂ → N)) := by
    rw [Subtype.range_coe, Subtype.range_coe]
    exact h.disjoint
  have key : (P.flip (SkeinModule.mk o₂ R A L₂)).comp (act (SkeinModule.mk _ R A L)) =
      P.flip (SkeinModule.mk o₂ R A K) := by
    refine SkeinModule.hom_ext o₁ R A fun L₁ => ?_
    obtain ⟨L₁', hiso, hoff⟩ := h.exists_isotopic_disjoint_collar hU₁ hi L₁
    obtain ⟨K₁, hK₁⟩ := h.exists_coe_eq_collar_union hU₁ hi L hoff
    obtain ⟨M, hM⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective hU₁ contMDiff_subtype_val Subtype.val_injective hU₂ hvd K₁ L₂
    obtain ⟨M', hM'⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective hU₁ contMDiff_subtype_val Subtype.val_injective hU₂ hvd L₁' K
    rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
      SkeinModule.mk_eq_of_isotopic o₁ R A hiso, hact L L₁' K₁ hoff hK₁, hP K₁ L₂ M hM,
      hP L₁' K M' hM']
    refine SkeinModule.mk_eq_of_isotopic oN R A (FramedLink.BandIsotopic.isotopic ?_)
    refine h.bandIsotopic_balance (L := L) (L₁ := L₁') (L₂ := L₂)
      (fun p t hm => h.le_neg_one_of_disjoint hi hoff hm) ?_ ?_
    · rw [hM, hK₁]
      simp only [image_union, image_image, hi]
    · rw [hM', hK, union_left_comm, union_assoc]
  exact LinearMap.congr_fun key u

/-- **A link of the collar moves across to the upper side.**  For a separating collar, the
pairing of `L · u` with the class of the empty link of the upper side is the pairing of `u` with
the class of the copy of `L` in the collar of the end of the upper side. -/
theorem isCollarAction_adjoint_empty (h : IsSplittingCollar oS oR oN B U₁ U₂)
    (hU₁ : o₁.Preserves oN (Subtype.val : U₁ → N))
    (hU₂ : o₂.Preserves oN (Subtype.val : U₂ → N))
    (hi : ∀ q, (i q : N) = B (q.1, lowerCollar q.2))
    {act : SkeinModule (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) R A →ₗ[R]
      SkeinModule o₁ R A →ₗ[R] SkeinModule o₁ R A}
    (hact : IsCollarAction (oS.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) oR)) o₁ i R A act)
    {P : SkeinModule o₁ R A →ₗ[R] SkeinModule o₂ R A →ₗ[R] SkeinModule oN R A}
    (hP : IsUnionPairing o₁ o₂ oN (Subtype.val : U₁ → N) (Subtype.val : U₂ → N) R A P)
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {K : FramedLink I U₂}
    (hK : Subtype.val '' (K : Set U₂) =
      (fun q : S × ℝ => B (q.1, upperCollar q.2)) '' (L : Set (S × ℝ)))
    (u : SkeinModule o₁ R A) :
    P (act (SkeinModule.mk _ R A L) u) (SkeinModule.mk o₂ R A ∅) =
      P u (SkeinModule.mk o₂ R A K) :=
  h.isCollarAction_adjoint_mk hU₁ hU₂ hi hact hP
    (by rw [hK, FramedLink.coe_empty, image_empty, image_empty, union_empty]) u

end IsSplittingCollar

end WRT

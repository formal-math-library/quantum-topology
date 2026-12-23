import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveScalars

/-!
# The links of a third move have degree zero

At every state of the common retract of a third move, the links of the two inclusions, or of the
two projections in the second configuration, are entries of matrices of degree zero. A nonzero
surface has only one degree, so the surfaces that the links span have degree zero.

## Main results

* `LinkHomology.degree_spanned_eq_of_mem`: the degree of the surface of some links;
* `LinkHomology.ReidemeisterThreeData.degree_spanned_leftLink`,
  `LinkHomology.ReidemeisterThreeData.degree_spanned_rightLink` and the same for a mirror image.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram.IsTriangleMove

open BarNatan CategoryTheory Triangle

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4} {F : D.Place ≃ D'.Place}
  {ρ : Fin D.numCrossings ≃ Fin D'.numCrossings} {ε : Bool} {k : Type*} [CommRing k]
  (hm : IsTriangleMove ε o o' v base v' base' F ρ) (hD : D.IsPlanar)

/-- The inclusion of the middle state and the projection onto it have degree zero. -/
theorem isHomogeneousMatrix_square :
    IsHomogeneousMatrix 0 (hm.squareInclusion hD k) ∧
      IsHomogeneousMatrix 0 (hm.squareProjection hD k) := by
  have hV := isHomogeneousMatrix_sigmaBicone
    (fun a => blockStates o k hD (triangleState v base false a))
  have hbl := fun a a' => isHomogeneousMatrix_blockEntry (o := o) (k := k) hD
    (triangleState v base false a) (triangleState v base false a')
  exact ⟨(hV _).2.sub ((hbl _ _).comp_eq
      ((LocalMatch.isHomogeneousMatrix_cupBlock _ hD _).comp_eq (c := 1) (hV _).2)),
    (hV _).1.sub ((hV _).1.comp_eq
      ((LocalMatch.isHomogeneousMatrix_capBlock _ hD _).comp_eq (c := 0) (hbl _ _)))⟩

end Canon.UnorientedVirtualTangleDiagram.IsTriangleMove

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}

/-- If the morphism of some links has degree `d`, so has the surface that they span. -/
theorem degree_spanned_eq_of_mem {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop} {d : ℤ}
    (h : pointSurface ℤ hD hD' B B' R ∈ UndottedCob.homDegree ℤ d _ _) :
    (Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' B')
      (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
      fun _ => 0).degree = d := by
  set g := Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' B')
    (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
    fun _ => 0 with hgdef
  have hg : pointSurface ℤ hD hD' B B' R =
      UndottedCob.ofCobordism g (Cobordism.isUndotted_spanned _ _) := by
    simp only [pointSurface, hgdef]
    congr 2
    funext a
    rcases a with a | a | a <;> simp
    exact Finset.eq_empty_of_forall_notMem fun q hq =>
      absurd (Finset.mem_filter.1 hq).1 (Finset.notMem_empty _)
  rw [hg] at h
  by_contra hne
  have key : ∀ x ∈ UndottedCob.homDegree ℤ d (⟨stateSmoothing hD B⟩ : UndottedCob ℤ 0)
      ⟨stateSmoothing hD' B'⟩,
      degreePart g.degree _ _ (localToDotted (k := ℤ) (stateSmoothing hD B) (stateSmoothing hD' B')
        x.1) = 0 := fun x hx => by
    refine Submodule.span_induction ?_ ?_ (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hx
    · rintro _ ⟨f, hf, rfl, rfl⟩
      exact (degreePart_localClass _ f).trans (if_neg (Ne.symm hne))
    · exact (congrArg _ (map_zero _)).trans (map_zero _)
    · exact (congrArg _ (map_add _ x.1 y.1)).trans
        ((map_add _ _ _).trans (by rw [hx, hy, add_zero]))
    · exact (congrArg _ (map_smul _ c x.1)).trans ((map_smul _ c _).trans (by rw [hx, smul_zero]))
  -- a surface of genus zero without closed component survives among dotted cobordisms
  have h0 : localClass (dottedRelations ℤ) g = 0 :=
    ((degreePart_localClass (k := ℤ) _ g).trans (if_pos rfl)).symm.trans (key _ h)
  obtain ⟨x, y, hxy⟩ := exists_cobordismCoeff_eq_one (k := ℤ) g (Cobordism.isUndotted_spanned _ _)
    (fun p hp => by
      obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
      exact ⟨a, (Cobordism.mem_linkClass _).2 (.refl a)⟩)
    (fun p hp => by
      obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hp
      simp [ComponentData.genus])
  have hm := congrArg (fun L => L (Pi.single x 1) y)
    ((dottedHomMap_localClass ℤ g).symm.trans
      ((congrArg (dottedHomMap ℤ _ _) h0).trans (map_zero _)))
  simp [cobordismMap, hxy] at hm

namespace ReidemeisterThreeData

section

variable (k : Type*) [CommRing k] (M : ReidemeisterThreeData D D')

/-- The entries of both inclusions of the common retract have degree zero. -/
theorem linkEntry_mem_homDegree {S : Finset (Fin D.numCrossings)} (hS : M.InSummand S) :
    (∀ A, linkEntry k hD hD S A (M.leftLink S A) ∈ UndottedCob.homDegree k 0 _ _) ∧
      ∀ A, linkEntry k hD hD' S A (M.rightLink S A) ∈ UndottedCob.homDegree k 0 _ _ := by
  have hm := M.isTriangleMove
  have hι := fun i => (isHomogeneousMatrix_layeredSplitting (k := k) hD
    (L := fun j => triangleState M.cornerEmb M.triangleBase j)
    (hm.bijective_triangleState (Equiv.refl Bool)) i).2
  have hι' := fun i => (isHomogeneousMatrix_layeredSplitting (k := k) hD'
    (L := fun j => triangleState M.slidCornerEmb M.slidBase j)
    (hm.symm.bijective_triangleState (Equiv.refl Bool)) i).2
  obtain ⟨i, q, B, hi | ⟨hi, hq⟩, rfl⟩ := M.exists_blockState_eq hS
  · subst hi
    refine ⟨fun A => ?_, fun A => ?_⟩
    · rw [M.linkEntry_left_layer k hD q B A]
      exact ((isHomogeneousMatrix_sigmaBicone _ q).2.comp_eq (c := 0) (hι true)) B A
    · rw [M.linkEntry_right_layer k hD hD' q B A]
      exact (((hm.layerEquiv q).localMatch.isHomogeneousMatrix_signedIso hD hD' _).1.comp_eq
        (c := 0)
        ((isHomogeneousMatrix_sigmaBicone _ q.swap).2.comp_eq (c := 0) (hι' true))) B A
  · subst hi hq
    refine ⟨fun A => ?_, fun A => ?_⟩
    · rw [M.linkEntry_left_middle k hD B A]
      exact ((hm.isHomogeneousMatrix_square hD).1.comp_eq (c := 0) (hι false)) B A
    · rw [M.linkEntry_right_middle k hD hD' B A]
      exact ((hm.middleEquiv.localMatch.isHomogeneousMatrix_signedIso hD hD' _).1.comp_eq (c := 0)
        ((hm.symm.isHomogeneousMatrix_square hD').1.comp_eq (c := 0) (hι' false))) B A

variable (N : ReidemeisterThreeData D.mirror D'.mirror)

/-- In the second configuration the entries of both projections onto the common retract have
degree zero. -/
theorem mirrorEntry_mem_homDegree {J : Finset (Fin D.numCrossings)}
    (hJ : N.InSummand (Jᶜ : Finset (Fin D.numCrossings))) :
    (∀ A, mirrorEntry k hD hD A J (N.leftLink (Jᶜ : Finset (Fin D.numCrossings))
        (Aᶜ : Finset (Fin D.numCrossings))) ∈ UndottedCob.homDegree k 0 _ _) ∧
      ∀ A, mirrorEntry k hD' hD A J (N.rightLink (Jᶜ : Finset (Fin D.numCrossings))
        (Aᶜ : Finset (Fin D'.numCrossings))) ∈ UndottedCob.homDegree k 0 _ _ := by
  have hm := N.isTriangleMove_mirror
  have hπ := fun i => (isHomogeneousMatrix_layeredSplitting (k := k) hD
    (L := fun j => triangleState N.mirrorCornerEmb N.mirrorBase (Equiv.swap false true j))
    (hm.bijective_triangleState (Equiv.swap false true)) i).1
  have hπ' := fun i => (isHomogeneousMatrix_layeredSplitting (k := k) hD'
    (L := fun j => triangleState N.mirrorSlidCornerEmb N.mirrorSlidBase (Equiv.swap false true j))
    (hm.symm.bijective_triangleState (Equiv.swap false true)) i).1
  obtain ⟨i, q, B, hi | ⟨hi, hq⟩, rfl⟩ := N.exists_mirrorBlock_eq hJ
  · subst hi
    refine ⟨fun A => ?_, fun A => ?_⟩
    · rw [N.mirrorEntry_left_layer k hD q B A]
      exact ((hπ false).comp_eq (c := 0) (isHomogeneousMatrix_sigmaBicone _ q).1) A B
    · rw [N.mirrorEntry_right_layer k hD hD' q B A]
      exact ((hπ' false).comp_eq (c := 0)
        ((isHomogeneousMatrix_sigmaBicone _ q.swap).1.comp_eq (c := 0)
        ((hm.layerEquiv q).localMatch.isHomogeneousMatrix_signedIso hD hD' _).2)) A B
  · subst hi hq
    refine ⟨fun A => ?_, fun A => ?_⟩
    · rw [N.mirrorEntry_left_middle k hD B A]
      exact ((hπ true).comp_eq (c := 0) (hm.isHomogeneousMatrix_square hD).2) A B
    · rw [N.mirrorEntry_right_middle k hD hD' B A]
      exact ((hπ' true).comp_eq (c := 0)
        ((hm.symm.isHomogeneousMatrix_square hD').2.comp_eq (c := 0)
        (hm.middleEquiv.localMatch.isHomogeneousMatrix_signedIso hD hD' _).2)) A B

end

variable (M : ReidemeisterThreeData D D') {S : Finset (Fin D.numCrossings)}

/-- The links of the inclusion before the slide span a surface of degree zero. -/
theorem degree_spanned_leftLink (hD' : (ofLinkDiagram D').IsPlanar) (hS : M.InSummand S)
    {A : Finset (Fin D.numCrossings)}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D.toUnorientedDiagram → Prop}
    (hR : M.leftLink S A = some R) :
    (Cobordism.spanned (S := stateSmoothing hD S) (T := stateSmoothing hD A)
      (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD S p = C ∧ closedCircleOf hD A q = C')
      fun _ => 0).degree = 0 := by
  refine degree_spanned_eq_of_mem ?_
  have h := (linkEntry_mem_homDegree (hD := hD) (hD' := hD') ℤ M hS).1 A
  rwa [hR] at h

/-- The links of the inclusion after the slide span a surface of degree zero. -/
theorem degree_spanned_rightLink (hS : M.InSummand S) {A : Finset (Fin D'.numCrossings)}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hR : M.rightLink S A = some R) :
    (Cobordism.spanned (S := stateSmoothing hD S) (T := stateSmoothing hD' A)
      (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD S p = C ∧ closedCircleOf hD' A q = C')
      fun _ => 0).degree = 0 := by
  refine degree_spanned_eq_of_mem ?_
  have h := (linkEntry_mem_homDegree (hD := hD) (hD' := hD') ℤ M hS).2 A
  rwa [hR] at h

variable (N : ReidemeisterThreeData D.mirror D'.mirror) {J : Finset (Fin D.numCrossings)}

/-- A sign does not change the degree. -/
private theorem degree_spanned_of_mirrorEntry {E E' : LinkDiagram}
    {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
    {A : Finset (Fin E.numCrossings)} {J : Finset (Fin E'.numCrossings)}
    {R : MarkedPoint E'.mirror.toUnorientedDiagram →
      MarkedPoint E.mirror.toUnorientedDiagram → Prop}
    (h : mirrorEntry ℤ hE hE' A J (some R) ∈ UndottedCob.homDegree ℤ 0 _ _) :
    (Cobordism.spanned (S := stateSmoothing hE A) (T := stateSmoothing hE' J)
      (fun C C' => ∃ p q, (∃ q' p', R q' p' ∧ mirrorPoint E' q' = q ∧ mirrorPoint E p' = p) ∧
        closedCircleOf hE A p = C ∧ closedCircleOf hE' J q = C')
      fun _ => 0).degree = 0 := by
  refine degree_spanned_eq_of_mem ?_
  have h' := Submodule.smul_mem _
    ((-1 : ℤ) ^ ((∑ c ∈ (Aᶜ : Finset (Fin E.numCrossings)), (c : ℕ)) +
      ∑ c ∈ (Jᶜ : Finset (Fin E'.numCrossings)), (c : ℕ))) h
  rwa [mirrorEntry, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h'

/-- The links of the projection before the slide span a surface of degree zero. -/
theorem degree_spanned_mirrorLeftLink (hD' : (ofLinkDiagram D').IsPlanar)
    (hJ : N.InSummand (Jᶜ : Finset (Fin D.numCrossings)))
    {A : Finset (Fin D.numCrossings)}
    {R : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D.mirror.toUnorientedDiagram →
      Prop}
    (hR : N.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D.numCrossings)) =
      some R) :
    (Cobordism.spanned (S := stateSmoothing hD A) (T := stateSmoothing hD J)
      (fun C C' => ∃ p q, (∃ q' p', R q' p' ∧ mirrorPoint D q' = q ∧ mirrorPoint D p' = p) ∧
        closedCircleOf hD A p = C ∧ closedCircleOf hD J q = C')
      fun _ => 0).degree = 0 :=
  degree_spanned_of_mirrorEntry
    (hR ▸ (mirrorEntry_mem_homDegree (hD := hD) (hD' := hD') ℤ N hJ).1 A)

/-- The links of the projection after the slide span a surface of degree zero. -/
theorem degree_spanned_mirrorRightLink (hJ : N.InSummand (Jᶜ : Finset (Fin D.numCrossings)))
    {A : Finset (Fin D'.numCrossings)}
    {R : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram →
      Prop}
    (hR : N.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D'.numCrossings)) =
      some R) :
    (Cobordism.spanned (S := stateSmoothing hD' A) (T := stateSmoothing hD J)
      (fun C C' => ∃ p q, (∃ q' p', R q' p' ∧ mirrorPoint D q' = q ∧ mirrorPoint D' p' = p) ∧
        closedCircleOf hD' A p = C ∧ closedCircleOf hD J q = C')
      fun _ => 0).degree = 0 :=
  degree_spanned_of_mirrorEntry
    (hR ▸ (mirrorEntry_mem_homDegree (hD := hD) (hD' := hD') ℤ N hJ).2 A)

end ReidemeisterThreeData

end Canon.LinkHomology

end

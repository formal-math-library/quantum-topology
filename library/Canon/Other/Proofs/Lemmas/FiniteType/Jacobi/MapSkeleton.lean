import Canon.Other.Proofs.FiniteType.Jacobi.MapSkeleton
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Rotation

/-!
# Changing the type of components and the relations

Moving a diagram to another skeleton along a bijection of components commutes with the moves; on
a skeleton with one component the choice of the first vertex changes a class by link relations.
-/

namespace Canon.FiniteType

open JacobiDiagram

namespace JacobiDiagram

variable {X Y : Skeleton} {C : Type*} (D : JacobiDiagram X C) (e : X.Component ≃ Y.Component)

theorem mate_mapSkeleton (a : D.Ends) :
    (D.mapSkeleton e).mate (Sum.map id (mapSkeletonEnd D.numPoints e) a) =
      Sum.map id (mapSkeletonEnd D.numPoints e) (D.mate a) :=
  D.mate_reboundary _ _ (mapSkeletonEnd_bijective D.numPoints e) a

theorem mapSkeleton_rewire (g : Equiv.Perm D.Ends) (g' : Equiv.Perm (D.mapSkeleton e).Ends)
    (h : ∀ a, Sum.map id (mapSkeletonEnd D.numPoints e) (g a) =
      g' (Sum.map id (mapSkeletonEnd D.numPoints e) a)) :
    (D.rewire g).mapSkeleton e = (D.mapSkeleton e).rewire g' :=
  D.reboundary_rewire D.colour _ (mapSkeletonEnd_bijective D.numPoints e) g g' h

theorem mapSkeleton_swap (a b : D.Ends) :
    (D.rewire (Equiv.swap a b)).mapSkeleton e = (D.mapSkeleton e).rewire
      (Equiv.swap (Sum.map id (mapSkeletonEnd D.numPoints e) a)
        (Sum.map id (mapSkeletonEnd D.numPoints e) b)) :=
  D.mapSkeleton_rewire e _ _ fun x =>
    ((Function.bijective_id.sumMap (mapSkeletonEnd_bijective D.numPoints
        e)).1.swap_apply a b x).symm

theorem mapSkeleton_flipVertex (w : Fin D.numVertices) :
    (D.flipVertex w).mapSkeleton e = (D.mapSkeleton e).flipVertex w :=
  D.mapSkeleton_swap e (vertexEnd w 1) (vertexEnd w 2)

theorem mapSkeleton_ihxCycle (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices)
    (j : Fin 3) :
    (D.rewire (D.ihxCycle u i w j)).mapSkeleton e =
      (D.mapSkeleton e).rewire ((D.mapSkeleton e).ihxCycle u i w j) :=
  D.mapSkeleton_rewire e _ _ fun a => by
    have h := (Function.bijective_id (α := Fin D.numVertices × Fin 3)).sumMap
      (mapSkeletonEnd_bijective (L := D.numLegs) D.numPoints e)
    exact (h.1.swap_apply (vertexEnd u (i + 1)) (vertexEnd u (i + 2)) _).symm.trans
      (congrArg _ (h.1.swap_apply (vertexEnd u (i + 2)) (vertexEnd w (j + 1)) a).symm)

theorem mapSkeleton_ihxCycle_sq (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices)
    (j : Fin 3) :
    (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)).mapSkeleton e =
      (D.mapSkeleton e).rewire
        ((D.mapSkeleton e).ihxCycle u i w j * (D.mapSkeleton e).ihxCycle u i w j) := by
  refine D.mapSkeleton_rewire e _ _ fun a => ?_
  have h := (Function.bijective_id (α := Fin D.numVertices × Fin 3)).sumMap
    (mapSkeletonEnd_bijective (L := D.numLegs) D.numPoints e)
  have one : ∀ a : D.Ends, Sum.map id (mapSkeletonEnd D.numPoints e) (D.ihxCycle u i w j a) =
      (D.mapSkeleton e).ihxCycle u i w j (Sum.map id (mapSkeletonEnd D.numPoints e) a) := fun a =>
    (h.1.swap_apply (vertexEnd u (i + 1)) (vertexEnd u (i + 2)) _).symm.trans
      (congrArg _ (h.1.swap_apply (vertexEnd u (i + 2)) (vertexEnd w (j + 1)) a).symm)
  exact (one _).trans (congrArg _ (one a))

theorem mapSkeleton_numPoints (x : X.Component) :
    (D.mapSkeleton e).numPoints (e x) = D.numPoints x :=
  congrArg D.numPoints (e.symm_apply_apply x)

theorem mapSkeleton_swapPoints (x : X.Component) (p : ℕ) (hp : p + 1 < D.numPoints x) :
    (D.swapPoints x p hp).mapSkeleton e = (D.mapSkeleton e).swapPoints (e x) p
      (hp.trans_eq (D.mapSkeleton_numPoints e x).symm) :=
  D.mapSkeleton_swap e _ _

set_option backward.isDefEq.respectTransparency false in
theorem exists_iso_mapSkeleton_mergePoints (x : X.Component) (p : ℕ)
    (hp : p + 1 < D.numPoints x) :
    ∃ j : ((D.mergePoints x p hp).mapSkeleton e).Iso ((D.mapSkeleton e).mergePoints (e x) p
      (hp.trans_eq (D.mapSkeleton_numPoints e x).symm)), j.pointPerm = fun _ => 1 := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin (D.numVertices + 1))) ?_ (Equiv.refl (Fin D.numLegs))
    (fun _ => rfl) (Sum.map D.mate Fin.rev)
    (Sum.map id (mapSkeletonEnd (D.mergePoints x p hp).numPoints e) ∘ D.mergeEnd x p hp) ?_
    (fun a => (D.mapSkeleton e).mergeEnd (e x) p
      (hp.trans_eq (D.mapSkeleton_numPoints e x).symm)
      (Sum.map (Sum.map id (mapSkeletonEnd D.numPoints e)) id a))
    (fun a => ?_) (fun a => ?_) (fun a => ?_), rfl⟩
  · funext y
    obtain ⟨z, rfl⟩ := e.surjective y
    show (if e.symm (e z) = x then D.numPoints (e.symm (e z)) - 1 else D.numPoints (e.symm (e z))) =
      if e z = e x then D.numPoints (e.symm (e z)) - 1 else D.numPoints (e.symm (e z))
    simp
  · exact (Function.bijective_id.sumMap (mapSkeletonEnd_bijective _ e)).2.comp
      (D.mergeEnd_bijective x p hp).2
  · exact ((D.mergePoints x p hp).mate_mapSkeleton e _).trans
      (congrArg (Sum.map id _) (D.mate_mergePoints x p hp a))
  · refine ((D.mapSkeleton e).mate_mergePoints _ _ _ _).trans (congrArg _ ?_)
    rcases a with a | i
    · exact congrArg Sum.inl (D.mate_mapSkeleton e a)
    · rfl
  · apply endVal_injective
    rcases a with (⟨w, i⟩ | ⟨y, j⟩ | j) | i
    · simp [mergeEnd, mapSkeletonEnd, relabelEnd, endVal]
      rfl
    · rcases eq_or_ne y x with rfl | hy
      · rcases eq_or_ne (j : ℕ) p with h | h
        · simp [mergeEnd, mapSkeletonEnd, relabelEnd, endVal, h]
          rfl
        rcases eq_or_ne (j : ℕ) (p + 1) with h' | h'
        · simp [mergeEnd, mapSkeletonEnd, relabelEnd, endVal, h']
          rfl
        · simp [mergeEnd, mapSkeletonEnd, relabelEnd, endVal, h, h']
      · simp [mergeEnd, mapSkeletonEnd, relabelEnd, endVal, hy]
    · simp [mergeEnd, mapSkeletonEnd, relabelEnd, endVal]
      rfl
    · fin_cases i <;> simp [mergeEnd, mapSkeletonEnd, relabelEnd, endVal]
      rfl

theorem mapSkeleton_mergePoints (x : X.Component) (p : ℕ) (hp : p + 1 < D.numPoints x) :
    Nonempty (((D.mergePoints x p hp).mapSkeleton e).Iso ((D.mapSkeleton e).mergePoints (e x) p
      (hp.trans_eq (D.mapSkeleton_numPoints e x).symm))) :=
  (D.exists_iso_mapSkeleton_mergePoints e x p hp).nonempty

set_option backward.isDefEq.respectTransparency false in
theorem mapSkeleton_graft (a b : Fin D.numLegs) (hab : b ≠ a) :
    Nonempty (((D.graft a b hab).mapSkeleton e).Iso ((D.mapSkeleton e).graft a b hab)) := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin (D.numVertices + 1))) rfl
    (Equiv.refl (Fin (D.numLegs - 1))) (fun _ => rfl) (Sum.map D.mate Fin.rev)
    (Sum.map id (mapSkeletonEnd D.numPoints e) ∘ D.graftEnd a b hab)
    ((Function.bijective_id.sumMap (mapSkeletonEnd_bijective D.numPoints e)).2.comp
      (D.graftEnd_bijective a b hab).2)
    (fun x => (D.mapSkeleton e).graftEnd a b hab
      (Sum.map (Sum.map id (mapSkeletonEnd D.numPoints e)) id x))
    (fun x => ((D.graft a b hab).mate_mapSkeleton e _).trans
      (congrArg (Sum.map id _) (D.mate_graft a b hab x))) (fun x => ?_) (fun x => ?_)⟩
  · refine ((D.mapSkeleton e).mate_graft _ _ _ _).trans (congrArg _ ?_)
    rcases x with x | i
    · exact congrArg Sum.inl (D.mate_mapSkeleton e x)
    · rfl
  · apply endVal_injective
    rcases x with (⟨w, i⟩ | ⟨y, j⟩ | j) | i
    · simp [graftEnd, mapSkeletonEnd, relabelEnd, endVal]
      rfl
    · simp [graftEnd, mapSkeletonEnd, relabelEnd, endVal]
    · rcases eq_or_ne j a with rfl | hja
      · simp [graftEnd, mapSkeletonEnd, relabelEnd, endVal]
        rfl
      rcases eq_or_ne j b with rfl | hjb
      · simp [graftEnd, mapSkeletonEnd, relabelEnd, endVal, hja]
        rfl
      · simp [graftEnd, mapSkeletonEnd, relabelEnd, endVal, hja, hjb]
        rfl
    · fin_cases i <;> simp [graftEnd, mapSkeletonEnd, relabelEnd, endVal] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism is carried to the new skeleton if its renumberings may be. -/
theorem Iso.mapSkeleton {D D' : JacobiDiagram X C} (i : D.Iso D') (e : X.Component ≃ Y.Component)
    (π : ∀ y, Equiv.Perm (Fin ((D.mapSkeleton e).numPoints y))) (hπ : Y.IsRenumbering π)
    (hval : ∀ x (p : Fin (D.numPoints x)),
      (π (e x) (Fin.cast (D.mapSkeleton_numPoints e x).symm p) : ℕ) = i.pointPerm x p) :
    ∃ j : (D.mapSkeleton e).Iso (D'.mapSkeleton e), j.pointPerm = π := by
  refine ⟨{ vertexEquiv := i.vertexEquiv
            rotation := i.rotation
            numPoints_eq := congrArg (fun k => fun y => k (e.symm y)) i.numPoints_eq
            pointPerm := π
            isRenumbering := hπ
            legEquiv := i.legEquiv
            colour_comp := i.colour_comp
            mate_comm := fun a => ?_ }, rfl⟩
  obtain ⟨a, rfl⟩ := (Function.bijective_id.sumMap (mapSkeletonEnd_bijective D.numPoints e)).2 a
  have key : ∀ a : D.Ends, relabelEnd i.vertexEquiv i.rotation
      (congrArg (fun k => fun y => k (e.symm y)) i.numPoints_eq) (fun y => π y) i.legEquiv
      (Sum.map id (mapSkeletonEnd D.numPoints e) a) =
      Sum.map id (mapSkeletonEnd D'.numPoints e)
        (relabelEnd i.vertexEquiv i.rotation i.numPoints_eq (fun x => i.pointPerm x)
            i.legEquiv a) := by
    intro a
    apply endVal_injective
    rcases a with ⟨w, t⟩ | ⟨x, p⟩ | j
    · simp [mapSkeletonEnd, relabelEnd, endVal]
    · simp [mapSkeletonEnd, relabelEnd, endVal]
      exact hval x p
    · simp [mapSkeletonEnd, relabelEnd, endVal]
  refine (congrArg _ (D.mate_mapSkeleton e a)).trans ((key _).trans ?_)
  rw [i.mate_comm]
  exact (D'.mate_mapSkeleton e _).symm.trans (congrArg _ (key a).symm)

set_option backward.isDefEq.respectTransparency false in
theorem exists_iso_mapSkeleton_symm :
    ∃ j : ((D.mapSkeleton e).mapSkeleton e.symm).Iso D, j.pointPerm = fun _ => 1 := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin D.numVertices))
    (funext fun x => congrArg D.numPoints (e.symm_apply_apply x)) (Equiv.refl (Fin D.numLegs))
    (fun _ => rfl) D.mate
    (Sum.map id (mapSkeletonEnd (D.mapSkeleton e).numPoints e.symm) ∘
      Sum.map id (mapSkeletonEnd D.numPoints e))
    ((Function.bijective_id.sumMap (mapSkeletonEnd_bijective _ e.symm)).2.comp
      (Function.bijective_id.sumMap (mapSkeletonEnd_bijective D.numPoints e)).2)
    id (fun a => ((D.mapSkeleton e).mate_mapSkeleton e.symm _).trans
      (congrArg (Sum.map id _) (D.mate_mapSkeleton e a))) (fun _ => rfl) fun a => ?_, rfl⟩
  apply endVal_injective
  rcases a with ⟨w, t⟩ | ⟨x, p⟩ | j
  · simp [mapSkeletonEnd, relabelEnd, endVal]
    rfl
  · simp [mapSkeletonEnd, relabelEnd, endVal]
  · simp [mapSkeletonEnd, relabelEnd, endVal]
    rfl

theorem isoMapSkeletonSymm : Nonempty (((D.mapSkeleton e).mapSkeleton e.symm).Iso D) :=
  (D.exists_iso_mapSkeleton_symm e).nonempty

end JacobiDiagram

end Canon.FiniteType

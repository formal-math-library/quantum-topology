import Canon.Other.Proofs.Lemmas.Category.Mat.Additive
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelIso
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleBracket
import Canon.Other.Proofs.LinkHomology.BarNatan.Bracket
import Canon.Other.Proofs.LinkHomology.BarNatan.ToDotted

/-!
# The bracket of a tangle without ends and the formal bracket of its link diagram

Read among dotted cobordisms, the bracket of a planar tangle code without end points is isomorphic
to the formal bracket of the link diagram that it is: the circles of each state correspond, and
this carries each signed edge of one cube to that of the other.
-/

namespace CategoryTheory.Mat_

variable {A B : Type*} [Category A] [Preadditive A] [Category B] [Preadditive B] (F : A ⥤ B)
  [F.Additive]

/-- Applying a functor entry by entry to a complex of columns gives the complex of the image
entries. -/
theorem nonempty_mapMat_of {ι : ℤ → Type} [∀ r, Fintype (ι r)] (X : ∀ r, ι r → A)
    (d : ∀ r, (⟨ι r, X r⟩ : Mat_ A) ⟶ ⟨ι (r + 1), X (r + 1)⟩)
    (hd : ∀ r, d r ≫ d (r + 1) = 0)
    (d' : ∀ r, (⟨ι r, fun i => F.obj (X r i)⟩ : Mat_ B) ⟶
      ⟨ι (r + 1), fun i => F.obj (X (r + 1) i)⟩)
    (h : ∀ r i j, d' r i j = F.map (d r i j)) (hd' : ∀ r, d' r ≫ d' (r + 1) = 0) :
    Nonempty (CochainComplex.of (fun r => (⟨ι r, fun i => F.obj (X r i)⟩ : Mat_ B)) d' hd' ≅
      (F.mapMat_.mapHomologicalComplex _).obj
        (CochainComplex.of (fun r => (⟨ι r, X r⟩ : Mat_ A)) d hd)) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun r => Iso.refl _) ?_⟩
  rintro r _ (rfl : r + 1 = _)
  simp only [Iso.refl_hom, Functor.mapHomologicalComplex_obj_d, CochainComplex.of_d]
  refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
  exact hom_ext _ _ fun i j => (h r i j).symm

end CategoryTheory.Mat_

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {C : UnorientedVirtualTangleDiagram 0}

/-- The circles of a state of a code without end points correspond to those of its diagram. -/
noncomputable def closedCircleEquiv (hC : C.IsPlanar) (B : Finset (Fin C.numCrossings)) :
    C.toUnorientedDiagram.Circle B ≃ (stateSmoothing hC B).Circle :=
  Equiv.ofBijective
    (fun c => closedCircleOf hC B
      (Function.surjInv (C.toUnorientedDiagram.circleOf_surjective B) c))
    ⟨fun c c' e => by
      have h := (closedCircleOf_eq_iff hC _ _).1 e
      exact ((Function.surjInv_eq (C.toUnorientedDiagram.circleOf_surjective B) c).symm.trans
        h).trans (Function.surjInv_eq (C.toUnorientedDiagram.circleOf_surjective B) c'),
    fun d => by
      obtain ⟨z, rfl⟩ := closedCircleOf_surjective hC d
      exact ⟨C.toUnorientedDiagram.circleOf B z, (closedCircleOf_eq_iff hC _ _).2
        (Function.surjInv_eq (C.toUnorientedDiagram.circleOf_surjective B) _)⟩⟩

theorem closedCircleEquiv_circleOf (hC : C.IsPlanar) (B : Finset (Fin C.numCrossings))
    (z : (Fin C.numCrossings × Fin 4) ⊕ Fin C.numFreeCircles) :
    closedCircleEquiv hC B (C.toUnorientedDiagram.circleOf B z) = closedCircleOf hC B z :=
  (closedCircleOf_eq_iff hC _ _).2
    (Function.surjInv_eq (C.toUnorientedDiagram.circleOf_surjective B) _)

/-- Smoothings without end points have the same, empty, matching. -/
theorem stateSmoothing_matching_closed (hC : C.IsPlanar) (B : Finset (Fin C.numCrossings)) :
    (stateSmoothing hC B).matching = (C.toUnorientedDiagram.stateSmoothing B).matching :=
  PlanarMatching.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)

variable (k : Type*) [CommRing k]

/-- The renaming cylinders from a state of a link diagram to that of its code. -/
noncomputable def closedStateIso (hC : C.IsPlanar) (B : Finset (Fin C.numCrossings)) :
    (⟨C.toUnorientedDiagram.stateSmoothing B⟩ : DottedCob k 0) ≅
      ⟨stateSmoothing hC B⟩ :=
  (UndottedCob.toDotted k 0).mapIso
    (UndottedCob.relabelIso (S := C.toUnorientedDiagram.stateSmoothing B)
      (closedCircleEquiv hC B) (stateSmoothing_matching_closed hC B))

/-- The renaming cylinders carry the signed edges of one cube to those of the other. -/
theorem closedStateIso_comp_edgeEntry (hC : C.IsPlanar) (B B' : Finset (Fin C.numCrossings)) :
    (closedStateIso k hC B).hom ≫ (UndottedCob.toDotted k 0).map (edgeEntry k hC B B') =
      C.toUnorientedDiagram.formalDifferentialEntry B B' k ≫ (closedStateIso k hC B').hom := by
  classical
  by_cases h : B ⋖ B'
  · obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    have hsum : C.toUnorientedDiagram.formalDifferentialEntry B (insert a B) k =
        ((-1) ^ (B.filter fun c => c < a).card : k) •
          DottedCob.ofCobordism (C.toUnorientedDiagram.stateCobordism B (insert a B)) := by
      exact (Finset.sum_eq_single a
        (fun b _ hb => if_neg fun e => hb ((Finset.insert_inj ha).1 e.2).symm)
        fun e => absurd (Finset.mem_univ a) e).trans (if_pos ⟨ha, rfl⟩)
    obtain ⟨e, e', he, he', hc⟩ := stateSaddle_closed hC h
    obtain rfl : e = closedCircleEquiv hC B := Equiv.ext fun c => by
      obtain ⟨z, rfl⟩ := C.toUnorientedDiagram.circleOf_surjective B c
      exact (he z).trans (closedCircleEquiv_circleOf hC B z).symm
    obtain rfl : e' = closedCircleEquiv hC (insert a B) := Equiv.ext fun c => by
      obtain ⟨z, rfl⟩ := C.toUnorientedDiagram.circleOf_surjective (insert a B) c
      exact (he' z).trans (closedCircleEquiv_circleOf hC _ z).symm
    have hcob := Cobordism.relabel_comp_eq (S := C.toUnorientedDiagram.stateSmoothing B)
      (T := C.toUnorientedDiagram.stateSmoothing (insert a B))
      (closedCircleEquiv hC B) (stateSmoothing_matching_closed hC B)
      (closedCircleEquiv hC (insert a B)) (stateSmoothing_matching_closed hC _)
      (C.toUnorientedDiagram.stateCobordism B (insert a B)) (stateSaddle hC h) hc
    refine (congrArg ((closedStateIso k hC B).hom ≫ ·) ((congrArg ((UndottedCob.toDotted k 0).map ·)
      (edgeEntry_eq hC h (Finset.insert_sdiff_cancel ha))).trans
        ((UndottedCob.toDotted k 0).map_smul _ _))).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ (closedStateIso k hC (insert a B)).hom) hsum).symm
    refine (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg _ ?_).trans
      (Linear.smul_comp _ _ _ _ _ _).symm)
    exact (localComp_localClass _ _).trans
      ((congrArg (localClass _) hcob).trans (localComp_localClass _ _).symm)
  · have h0 : C.toUnorientedDiagram.formalDifferentialEntry B B' k = 0 :=
      Finset.sum_eq_zero fun a _ => if_neg fun hab =>
        h (Finset.covBy_iff_exists_insert.2 ⟨a, hab.1, hab.2.symm⟩)
    refine (congrArg ((closedStateIso k hC B).hom ≫ ·) ((congrArg ((UndottedCob.toDotted k 0).map ·)
      (edgeEntry_of_not_covBy h)).trans ((UndottedCob.toDotted k 0).map_zero _ _))).trans ?_
    exact Limits.comp_zero.trans (Limits.zero_comp.symm.trans
      (congrArg (· ≫ (closedStateIso k hC B').hom) h0.symm))

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

universe u

variable (k : Type u) [CommRing k]

/-- Among dotted cobordisms the bracket of a planar code without end points is isomorphic to the
formal bracket of its link diagram. -/
theorem nonempty_formalBracket_iso (C : VirtualTangleDiagram 0) (hC : C.IsPlanar)
    (hC' : C.toLinkDiagram.IsPlanar) :
    Nonempty (formalBracket k C.toLinkDiagram hC' ≅
      ((UndottedCob.toDotted k 0).mapMat_.mapHomologicalComplex _).obj (C.bracket k hC)) := by
  classical
  let d : ∀ r : ℤ, (⟨C.Layer r, fun i =>
      (UndottedCob.toDotted k 0).obj ⟨stateSmoothing hC i.1⟩⟩ : Mat_ (DottedCob k 0)) ⟶
      ⟨C.Layer (r + 1), fun i => (UndottedCob.toDotted k 0).obj ⟨stateSmoothing hC i.1⟩⟩ :=
    fun r i j => (UndottedCob.toDotted k 0).map (edgeEntry k hC i.1 j.1)
  have hd : ∀ r, d r ≫ d (r + 1) = 0 := fun r => Mat_.hom_ext _ _ fun i j =>
    (Mat_.comp_apply _ _ i j).trans ((Finset.sum_congr rfl fun l _ =>
      ((UndottedCob.toDotted k 0).map_comp _ _).symm).trans
        (((UndottedCob.toDotted k 0).map_sum _ _).symm.trans
          ((congrArg ((UndottedCob.toDotted k 0).map ·)
            (sum_edgeEntry_comp hC (fun _ => Equiv.refl _) i j)).trans
              ((UndottedCob.toDotted k 0).map_zero _ _))))
  obtain ⟨f⟩ := Mat_.nonempty_of_iso (ι := fun r => C.Layer r)
    (fun r i => (⟨C.toLinkDiagram.stateSmoothing i.1⟩ : DottedCob k 0))
    (fun r i => (UndottedCob.toDotted k 0).obj ⟨stateSmoothing hC i.1⟩)
    (fun r => bracketHom k C.toLinkDiagram r) d (bracketHom_comp k C.toLinkDiagram hC') hd
    (fun r i => closedStateIso k hC i.1) fun r i j => closedStateIso_comp_edgeEntry k hC i.1 j.1
  obtain ⟨g⟩ := Mat_.nonempty_mapMat_of (UndottedCob.toDotted k 0) (ι := fun r => C.Layer r)
    (fun r i => (⟨stateSmoothing hC i.1⟩ : UndottedCob k 0))
    (fun r i j => edgeEntry k hC i.1 j.1)
    (fun r => Mat_.hom_ext _ _ fun i j => (Mat_.comp_apply _ _ i j).trans
      (sum_edgeEntry_comp hC (fun _ => Equiv.refl _) i j))
    d (fun _ _ _ => rfl) hd
  exact ⟨f ≪≫ g⟩

end VirtualTangleDiagram

end Canon

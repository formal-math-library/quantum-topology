import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleBracket
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Change of the ring of coefficients of cobordisms

A ring homomorphism acts on combinations of cobordisms through their coefficients. It carries the
relations S, T and 4Tu to themselves, so it gives a functor between the categories `Cob³/l`, and
this carries the formal bracket to the formal bracket.

## Main definitions

* `Canon.BarNatan.UndottedCob.changeRing`: the functor;
* `Canon.VirtualTangleDiagram.changeRingHom`: a map of brackets with its coefficients changed.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory Cobordism

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}

/-- The coefficients of a combination changed by `f`. -/
def changeCoefficients (α : Type*) : (α →₀ R) →ₛₗ[f] α →₀ S :=
  Finsupp.mapRange.linearMap f.toSemilinearMap

@[simp]
theorem changeCoefficients_single {α : Type*} (a : α) (c : R) :
    changeCoefficients f α (Finsupp.single a c) = Finsupp.single a (f c) :=
  Finsupp.mapRange_single (hf := map_zero f)

/-- A changed relation is the relation over the other ring. -/
theorem changeCoefficients_mem_localRelations {r : LocalPicture R} (hr : r ∈ localRelations R) :
    (⟨r.1, changeCoefficients f _ r.2⟩ : LocalPicture S) ∈ localRelations S := by
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
  rcases hr with rfl | rfl | rfl
  · left
    simp [map_one]
  · right; left
    simp [map_sub, map_one, map_ofNat]
  · right; right
    simp [map_sub, map_add, map_one]

/-- Changed combinations of glued relations are combinations of glued relations. -/
theorem localSubmodule_le_comap_changeCoefficients (U V : Smoothing n) :
    localSubmodule (localRelations R) U V ≤
      (localSubmodule (localRelations S) U V).comap (changeCoefficients f _) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, hr, X, rfl⟩
  show changeCoefficients f _ (glueLocal X r.2) ∈ localSubmodule (localRelations S) U V
  have e : changeCoefficients f _ (glueLocal X r.2) = glueLocal X (changeCoefficients f _ r.2) :=
    (Finsupp.mapDomain_mapRange _ r.2 f f.map_zero (fun a b => f.map_add a b)).symm
  rw [e]
  exact glueLocal_mem (changeCoefficients_mem_localRelations f hr) X

/-- Classes modulo S, T and 4Tu with their coefficients changed. -/
def changeLocalHom (U V : Smoothing n) :
    LocalHom (localRelations R) U V →ₛₗ[f] LocalHom (localRelations S) U V :=
  Submodule.mapQ _ _ (changeCoefficients f _) (localSubmodule_le_comap_changeCoefficients f U V)

@[simp]
theorem changeLocalHom_localClass {U V : Smoothing n} (g : Cobordism U V) :
    changeLocalHom f U V (localClass (localRelations R) g) = localClass (localRelations S) g := by
  show Submodule.Quotient.mk (changeCoefficients f _ (Finsupp.single g 1)) = _
  rw [changeCoefficients_single, map_one]
  rfl

/-- The change of coefficients carries the span of undotted cobordisms into theirs. -/
theorem changeLocalHom_mem {U V : Smoothing n} {x : LocalHom (localRelations R) U V}
    (hx : x ∈ undottedHom R U V) : changeLocalHom f U V x ∈ undottedHom S U V := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun c a _ ha => by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha) hx
  rintro _ ⟨g, hg, rfl⟩
  rw [changeLocalHom_localClass]
  exact localClass_mem_undottedHom hg

/-- The change of coefficients respects stacking. -/
theorem changeLocalHom_localComp {U V W : Smoothing n} (x : LocalHom (localRelations R) U V)
    (y : LocalHom (localRelations R) V W) :
    changeLocalHom f U W (localComp x y) =
      localComp (changeLocalHom f U V x) (changeLocalHom f V W y) := by
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction y using Submodule.Quotient.induction_on with | _ y => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => simp [h, h']
  | single g a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp [h, h']
    | single g' b =>
      simp [localComp, changeLocalHom]

namespace UndottedCob

variable (n)

/-- The functor that changes the coefficients of morphisms of `Cob³/l`. -/
def changeRing : UndottedCob R n ⥤ UndottedCob S n where
  obj X := ⟨X.smoothing⟩
  map x := ⟨changeLocalHom f _ _ x.1, changeLocalHom_mem f x.2⟩
  map_id _ := Subtype.ext (changeLocalHom_localClass f _)
  map_comp x y := Subtype.ext (changeLocalHom_localComp f x.1 y.1)

instance : (changeRing f n).Additive where
  map_add {_ _ x y} := Subtype.ext (map_add (changeLocalHom f _ _) x.1 y.1)

variable {n}

/-- Changing coefficients changes the scalar. -/
theorem changeRing_map_smul {X Y : UndottedCob R n} (c : R) (x : X ⟶ Y) :
    (changeRing f n).map (c • x) = f c • (changeRing f n).map x :=
  Subtype.ext (map_smulₛₗ (changeLocalHom f _ _) c x.1)

/-- A cobordism stays itself. -/
@[simp]
theorem changeRing_map_ofCobordism {X Y : UndottedCob R n}
    (g : Cobordism X.smoothing Y.smoothing) (hg : g.IsUndotted) :
    (changeRing f n).map (ofCobordism g hg : X ⟶ Y) =
      (ofCobordism g hg : (changeRing f n).obj X ⟶ (changeRing f n).obj Y) :=
  Subtype.ext (changeLocalHom_localClass f g)

variable (n)

/-- The functor on formal sums that changes the coefficients of every entry. -/
def changeRingMat : Mat_ (UndottedCob R n) ⥤ Mat_ (UndottedCob S n) where
  obj M := ⟨M.ι, fun i => (changeRing f n).obj (M.X i)⟩
  map φ i j := (changeRing f n).map (φ i j)
  map_id M := Mat_.hom_ext _ _ fun i j => by
    classical
    by_cases h : i = j
    · subst h
      exact (congrArg (changeRing f n).map (Mat_.id_apply_self M i)).trans
        (((changeRing f n).map_id _).trans (Mat_.id_apply_self ⟨M.ι, _⟩ i).symm)
    · exact (congrArg (changeRing f n).map (Mat_.id_apply_of_ne M _ _ h)).trans
        (((changeRing f n).map_zero _ _).trans (Mat_.id_apply_of_ne ⟨M.ι, _⟩ _ _ h).symm)
  map_comp φ ψ := Mat_.hom_ext _ _ fun i j => by
    refine (congrArg (changeRing f n).map (Mat_.comp_apply φ ψ i j)).trans
      (((changeRing f n).map_sum _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ i j).symm))
    exact Finset.sum_congr rfl fun _ _ => (changeRing f n).map_comp _ _

instance : (changeRingMat f n).Additive where
  map_add {_ _ φ ψ} := Mat_.hom_ext _ _ fun i j => by
    show (changeRing f n).map ((φ + ψ) i j) = _
    exact (changeRing f n).map_add

end UndottedCob

end Canon.BarNatan

namespace Canon

open BarNatan CategoryTheory

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {b : ℕ}

/-- The edges of the cube keep their form. -/
theorem UnorientedVirtualTangleDiagram.changeRing_edgeEntry
    {D : UnorientedVirtualTangleDiagram b} (hD : D.IsPlanar)
    (B B' : Finset (Fin D.numCrossings)) :
    (UndottedCob.changeRing f b).map (edgeEntry R hD B B') = edgeEntry S hD B B' := by
  by_cases h : B ⋖ B'
  · rw [edgeEntry, dif_pos h]
    refine ((UndottedCob.changeRing_map_smul f _ _).trans ?_).trans (dif_pos h).symm
    exact congrArg₂ (· • ·) (by rw [map_pow, map_neg, map_one])
      (UndottedCob.changeRing_map_ofCobordism f (stateSaddle hD h) _)
  · rw [edgeEntry_of_not_covBy h, Functor.map_zero, edgeEntry_of_not_covBy h]
    rfl

namespace VirtualTangleDiagram

variable (D : VirtualTangleDiagram b)

/-- The entries of the differential of a bracket are the edges of the cube. -/
theorem bracket_d_apply (T : Type*) [CommRing T] (hD : D.IsPlanar) (r : ℤ) (B : D.Layer r)
    (C : D.Layer (r + 1)) :
    (D.bracket T hD).d r (r + 1) B C =
      UnorientedVirtualTangleDiagram.edgeEntry T hD B.1 C.1 := by
  let X : ℤ → Mat_ (UndottedCob T b) := fun r =>
    ⟨D.Layer r, fun i => ⟨UnorientedVirtualTangleDiagram.stateSmoothing hD i.1⟩⟩
  let d : ∀ r, X r ⟶ X (r + 1) := fun r i j =>
    UnorientedVirtualTangleDiagram.edgeEntry T hD i.1 j.1
  have h : CochainComplex.of.d X d r (r + 1) = d r := by
    rw [CochainComplex.of.d, dif_pos rfl, eqToHom_refl, Category.comp_id]
  exact congr_fun (congr_fun h B) C

/-- The bracket with changed coefficients is the bracket. -/
def changeRingIso (hD : D.IsPlanar) :
    ((UndottedCob.changeRingMat f b).mapHomologicalComplex _).obj (D.bracket R hD) ≅
      D.bracket S hD :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    rintro r _ (rfl : r + 1 = _)
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine Mat_.hom_ext _ _ fun B C => ?_
    show ((D.bracket S hD).d r (r + 1)) B C =
      (UndottedCob.changeRing f b).map ((D.bracket R hD).d r (r + 1) B C)
    exact (D.bracket_d_apply S hD r B C).trans
      ((congrArg (UndottedCob.changeRing f b).map (D.bracket_d_apply R hD r B C)).trans
        (UnorientedVirtualTangleDiagram.changeRing_edgeEntry f hD _ _)).symm)

variable {D} {D' D'' : VirtualTangleDiagram b} {hD : D.IsPlanar} {hD' : D'.IsPlanar}
  {hD'' : D''.IsPlanar}

/-- A chain map of brackets with its coefficients changed. -/
def changeRingHom (φ : D.bracket R hD ⟶ D'.bracket R hD') : D.bracket S hD ⟶ D'.bracket S hD' :=
  (D.changeRingIso f hD).inv ≫
    ((UndottedCob.changeRingMat f b).mapHomologicalComplex _).map φ ≫
      (D'.changeRingIso f hD').hom

/-- Its entries are those of the map, changed. -/
theorem changeRingHom_apply (φ : D.bracket R hD ⟶ D'.bracket R hD') (r : ℤ) (B : D.Layer r)
    (B' : D'.Layer r) :
    (changeRingHom f φ).f r B B' = (UndottedCob.changeRing f b).map (φ.f r B B') := by
  exact congrFun (congrFun ((Category.id_comp _).trans (Category.comp_id
    ((UndottedCob.changeRingMat f b).map (φ.f r)))) B) B'

/-- The identity stays the identity. -/
theorem changeRingHom_id : changeRingHom f (𝟙 (D.bracket R hD)) = 𝟙 _ := by
  simp [changeRingHom]

/-- Composites go to composites. -/
theorem changeRingHom_comp (φ : D.bracket R hD ⟶ D'.bracket R hD')
    (ψ : D'.bracket R hD' ⟶ D''.bracket R hD'') :
    changeRingHom f (φ ≫ ψ) = changeRingHom f φ ≫ changeRingHom f ψ := by
  simp [changeRingHom]

/-- Opposite maps go to opposite maps. -/
theorem changeRingHom_neg (φ : D.bracket R hD ⟶ D'.bracket R hD') :
    changeRingHom f (-φ) = -changeRingHom f φ := by
  simp [changeRingHom]

/-- Homotopic maps go to homotopic maps. -/
def changeRingHomotopy {φ ψ : D.bracket R hD ⟶ D'.bracket R hD'} (h : Homotopy φ ψ) :
    Homotopy (changeRingHom f φ) (changeRingHom f ψ) :=
  (((UndottedCob.changeRingMat f b).mapHomotopy h).compRight _).compLeft _

end VirtualTangleDiagram

end Canon

end

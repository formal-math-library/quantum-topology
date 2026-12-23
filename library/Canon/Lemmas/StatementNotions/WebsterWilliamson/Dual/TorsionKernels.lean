import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedDegreeTwo
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Restriction

/-!
# Maps with a torsion kernel

Let a ring element kill all maps from the first object of a distinguished triangle to a shift of an
object `L`. Then it kills the kernel of the map that the second map of the triangle induces between
the sheaves of maps to `L`.

## Main definitions and results

* `WebsterWilliamson.EmbedsUpTo r X Y`: there is a map `X ⟶ Y` whose kernel is killed by `r`.
* `WebsterWilliamson.embedsUpTo_mapsSheaf`, `WebsterWilliamson.embedsUpTo_sheafMaps`
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated

noncomputable section

namespace WebsterWilliamson

section

variable {A R : Type*} [Category* A] [Preadditive A] [Ring R] [Linear R A]

/-- There is a map `X ⟶ Y` whose kernel is killed by `r`. -/
def EmbedsUpTo (r : R) (X Y : A) : Prop :=
  ∃ f : X ⟶ Y, ∀ ⦃Z : A⦄ (g : Z ⟶ X), g ≫ f = 0 → r • g = 0

variable {r : R} {X Y : A}

/-- The relation only depends on the objects up to isomorphism. -/
theorem EmbedsUpTo.of_iso (h : EmbedsUpTo r X Y) {X' Y' : A} (i : X' ≅ X) (j : Y ≅ Y') :
    EmbedsUpTo r X' Y' := by
  obtain ⟨f, h⟩ := h
  refine ⟨i.hom ≫ f ≫ j.hom, fun Z g hg ↦ ?_⟩
  have h := h (g ≫ i.hom) (by
    rw [← cancel_mono j.hom, zero_comp, Category.assoc, Category.assoc, hg])
  rwa [← Linear.smul_comp, Preadditive.IsIso.comp_right_eq_zero] at h

end

section

variable {A R : Type*} [Category* A] [Abelian A] [Ring R] [Linear R A] {r : R}

/-- If an element kills the first term of an exact sequence, then it kills the kernel of the second
map. -/
theorem _root_.CategoryTheory.ShortComplex.Exact.embedsUpTo {T : ShortComplex A} (hT : T.Exact)
    (h : r • 𝟙 T.X₁ = 0) : EmbedsUpTo r T.X₂ T.X₃ := by
  refine ⟨T.g, fun Z g hg ↦ ?_⟩
  have : Epi (kernel.lift T.g T.f T.zero) := hT.epi_kernelLift
  have h' : r • kernel.ι T.g = 0 := by
    rw [← cancel_epi (kernel.lift T.g T.f T.zero), comp_zero, Linear.comp_smul, kernel.lift_ι,
      ← Category.id_comp T.f, ← Linear.smul_comp, h, zero_comp]
  rw [← kernel.lift_ι T.g g hg, ← Linear.comp_smul, h', comp_zero]

/-- The image under an exact functor. -/
theorem EmbedsUpTo.map {X Y : A} (h : EmbedsUpTo r X Y) {B : Type*} [Category* B] [Abelian B]
    [Linear R B] (T : A ⥤ B) [T.Additive] [T.Linear R] [PreservesFiniteLimits T] :
    EmbedsUpTo r (T.obj X) (T.obj Y) := by
  obtain ⟨f, h⟩ := h
  refine ⟨T.map f, fun Z g hg ↦ ?_⟩
  rw [← kernel.lift_ι (T.map f) g hg, ← PreservesKernel.iso_inv_ι, ← Linear.comp_smul,
    ← Linear.comp_smul, ← T.map_smul, h _ (kernel.condition f), T.map_zero, comp_zero, comp_zero]

end

section

variable {D R : Type*} [Category* D] [Preadditive D] [Ring R] [Linear R D] {r : R} {K L : D}

/-- An element kills a map if it kills the composite with an isomorphism. -/
theorem smul_eq_zero_of_comp {K' : D} (e : K ≅ K') {f : K' ⟶ L} (h : r • (e.hom ≫ f) = 0) :
    r • f = 0 :=
  (cancel_epi e.hom).1 ((Linear.comp_smul ..).trans (h.trans comp_zero.symm))

/-- If an element kills the maps from an object to the shift of another one, then it kills the maps
from the opposite shift of the object. -/
theorem smul_eq_zero_of_shift [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Linear R] (h : ∀ f : K ⟶ L⟦(-1 : ℤ)⟧, r • f = 0)
    (f : K⟦(1 : ℤ)⟧ ⟶ L) : r • f = 0 := by
  have h := smul_eq_zero_of_comp (shiftShiftNeg K (1 : ℤ)).symm
    (h (_ ≫ (shiftFunctor D (-1 : ℤ)).map f))
  exact (shiftFunctor D (-1 : ℤ)).map_injective
    ((Functor.map_smul ..).trans (h.trans (Functor.map_zero _ _ _).symm))

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  {R : Type} [CommRing R]

section

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D] [LocallySmall.{0} D]
  {F : C ⥤ D ⥤ D} {L : D} {r : R}

/-- If a ring element kills all maps from the objects `F X K` to `L`, then it kills the sheaf of
maps. -/
theorem smul_mapsSheaf_eq_zero {K : D} (h : ∀ X (f : (F.obj X).obj K ⟶ L), r • f = 0) :
    r • 𝟙 (((mapsSheaf J R F).obj L).obj (op K)) = 0 := by
  have h' : r • 𝟙 (((mapsPresheaf R F).obj L).obj (op K)) = 0 := NatTrans.ext (funext fun X ↦
    mapsTo_ext R fun x ↦ ((mapsToEquiv R).map_smul r x).symm.trans
      ((congrArg (mapsToEquiv R) (h X.unop x)).trans (map_zero _)))
  have h₁ := (presheafToSheaf J (ModuleCat.{0} R)).map_smul r
    (𝟙 (((mapsPresheaf R F).obj L).obj (op K)))
  rw [h', Functor.map_zero, CategoryTheory.Functor.map_id] at h₁
  exact h₁.symm

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear R] [Pretriangulated D] [∀ X, (F.obj X).CommShift ℤ]
  [∀ X, (F.obj X).IsTriangulated]

/-- Let an element kill the maps from the first object of a triangle to a shift of `L`. Then it
kills the kernel of the map that the second map of the triangle induces. -/
theorem embedsUpTo_mapsSheaf {X Y Z L' : D} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang D) (e : L⟦(-1 : ℤ)⟧ ≅ L')
    (h : ∀ (U : C) (x : (F.obj U).obj X ⟶ L'), r • x = 0) :
    EmbedsUpTo r (((mapsSheaf J R F).obj L).obj (op Z)) (((mapsSheaf J R F).obj L).obj (op Y)) := by
  refine (exact_mapsSheaf R J F L (rot_of_distTriang _ hT)).embedsUpTo
    (smul_mapsSheaf_eq_zero J fun U x ↦ ?_)
  exact smul_eq_zero_of_comp (((F.obj U).commShiftIso (1 : ℤ)).symm.app X)
    (smul_eq_zero_of_shift (fun x ↦ (cancel_mono e.hom).1 ((Linear.smul_comp ..).trans
      ((h U (x ≫ e.hom)).trans zero_comp.symm))) (_ ≫ x))

end

/-- An exact sequence of objects in degree zero, as a distinguished triangle. -/
theorem exists_distTriang_single {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0} (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ δ, Triangle.mk ((Plus.singleFunctor A 0).map f) ((Plus.singleFunctor A 0).map g) δ ∈
      distTriang (Plus A) :=
  ⟨_, plusTriangle_distinguished h⟩

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]

/-- Let an element kill the maps from the first sheaf of an exact sequence to a shift of a complex.
Then it kills the kernel of the map that the second map of the sequence induces. -/
theorem embedsUpTo_sheafMaps {X Y Z : Sheaf J (ModuleCat.{0} R)} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    {L L' : Plus (Sheaf J (ModuleCat.{0} R))} (e : L⟦(-1 : ℤ)⟧ ≅ L') {r : R}
    (h : ∀ (U : C) (x : ((derivedRestriction J R).obj U).obj ((Plus.singleFunctor _ 0).obj X) ⟶ L'),
      r • x = 0) :
    EmbedsUpTo r (((sheafMaps J R).obj L).obj (op ((Plus.singleFunctor _ 0).obj Z)))
      (((sheafMaps J R).obj L).obj (op ((Plus.singleFunctor _ 0).obj Y))) :=
  embedsUpTo_mapsSheaf J (F := derivedRestriction J R)
    (exists_distTriang_single hS).choose_spec e h

end WebsterWilliamson

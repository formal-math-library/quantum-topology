import Canon.Lemmas.MainEquivalence.Deformations.ShiftedFunctionals
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.LinearClasses
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ModuleScalars

/-!
# Graded maps of modules as maps of inverse images

Let modules over a differential graded algebra be sheaves on an affine derived scheme, and let a
monoidal functor on sheaves carry one module to an object with a universal functional.  The graded
maps to this module are maps of the images, linearly, and classes of degree two act on them.

## Main results

* `SatakeTheory.MainEquivalence.exists_shiftedFunctional_equiv`: the maps of the images.
* `SatakeTheory.MainEquivalence.comp_shiftedFunctional_homComp`: classes of degree two.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.DGModule DerivedGeometry.Prestack LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- A map with coefficients, on an isomorphic object and with multiples of coefficients. -/
theorem comp_comp_whiskerRight_smul {k C : Type*} [Semiring k] [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {X X' L L' J J' : C} (t : X ≅ X') (f : X ⟶ X ⊗ L) (s : X' ⟶ J) (c : k) (a : L ≅ L')
    (r : J ⊗ L' ≅ J') :
    t.hom ≫ (t.inv ≫ f ≫ t.hom ▷ L) ≫ s ▷ L ≫ J ◁ (c • a.hom) ≫ r.hom =
      c • (f ≫ (t.hom ≫ s) ▷ L ≫ (whiskerLeftIso J a ≪≫ r).hom) := by
  simp

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours linearColours

section

variable {k : Type u} [Field k] [CharZero k]

/-- **Classes of degree two on graded maps of modules**, from those on the second module. -/
theorem comp_shiftedFunctional_homComp {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {B C : Type*} [Category* B] [HasShift B ℤ] [MonoidalCategory B] [Category* C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {E : StableHomotopy (isStableCategory_moduleCategory R) ⥤ B} [E.CommShift ℤ] {F : B ⥤ C}
    [F.Monoidal] {P : B} {j : shiftFunctor B (1 : ℤ) ≅ tensorLeft P} {M N : SemifreeModule R.1.obj}
    {κ : F.obj (E.obj (stableObject N)) ⟶ 𝟙_ C} {X L : C} {t : X ≅ F.obj (E.obj (stableObject M))}
    {f : X ⟶ X ⊗ L} {ξ : homHomology (differentials R.1) (DGModule.self R.1.obj) (-1)} {c : k}
    {a : L ≅ F.obj (P ⊗ P)} (hf : ∀ {n : ℕ} (h : (2 : ℤ) + n = (n + 2 : ℕ))
      (z : ShiftedHom (E.obj (stableObject M)) (E.obj (stableObject N)) (n : ℤ)),
        shiftedFunctional j F κ (z.comp ((shiftedClass 2 (contractAtiyah N ξ)).map E) h) =
          (t.inv ≫ f ≫ t.hom ▷ L) ≫ shiftedFunctional j F κ z ▷ L ≫ _ ◁ (c • a.hom) ≫ μ F _ _ ≫
            F.map (α_ (tensorPowers _ n) _ _).inv) (n : ℕ) (h : -2 + -n = -((n + 2 : ℕ) : ℤ))
    (z : homHomology M.toDGModule N.toDGModule (-n)) :
    t.hom ≫ shiftedFunctional j F κ
        ((shiftedClass (n + 2) (homComp h z (contractAtiyah M ξ))).map E) =
      c • (f ≫ (t.hom ≫ shiftedFunctional j F κ ((shiftedClass n z).map E)) ▷ L ≫
        (whiskerLeftIso _ a ≪≫ Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (α_ _ _ _).symm).hom) := by
  have h' : -(n : ℤ) + -2 = -((n + 2 : ℕ) : ℤ) := by omega
  have h₁ := shiftedClass_homComp (n := n) (m := 2) rfl (contractAtiyah N ξ) z h' (by omega)
  rw [← contractAtiyah_natural h' h ξ z]
  refine (congrArg (fun z => t.hom ≫ shiftedFunctional j F κ (ShiftedHom.map z E)) h₁).trans ?_
  rw [ShiftedHom.map_comp, hf]
  exact comp_comp_whiskerRight_smul t f _ c a
    (Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (α_ _ _ _).symm)

end

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k}
  {v : (dgPoints O : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {hR : (dgPoints.algebra O).app _ v = algebraVertex R}
  {E : StableHomotopy (isStableCategory_moduleCategory R) ⥤ ColoursQCoh hm O} [E.CommShift ℤ]
  [E.IsEquivalence] [E.Additive] (e : toColours hm O ≅ stableValue hR ⋙ E)

include hv e in
/-- **Graded maps of modules as maps of inverse images**, linearly. -/
theorem exists_shiftedFunctional_equiv {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] {F : ColoursQCoh hm O ⥤ C} [F.Monoidal] [F.Additive] [F.Linear k]
    {P : ColoursQCoh hm O} (j : shiftFunctor (ColoursQCoh hm O) (1 : ℤ) ≅ tensorLeft P)
    {M N : SemifreeModule R.1.obj} {κ : F.obj (E.obj (stableObject N)) ⟶ 𝟙_ C}
    (hκ : ∀ M W, Function.Bijective (functionalOf F κ (M := M) (W := W))) {X : C}
    (t : X ≅ F.obj (E.obj (stableObject M))) :
    ∃ Φ : ∀ n : ℕ, homHomology M.toDGModule N.toDGModule (-n) ≃+ (X ⟶ F.obj (tensorPowers P n)),
      (∀ n z, Φ n z = t.hom ≫ shiftedFunctional j F κ ((shiftedClass n z).map E)) ∧
        ∀ n (c : k) z, Φ n (algebraMap k (CommDGAlgCat.zeroHomology R.1) c • z) = c • Φ n z := by
  have hE (n : ℕ) : Function.Bijective
      fun z : ShiftedHom (stableObject M) (stableObject N) (n : ℤ) => z.map E :=
    ((E.commShiftIso (n : ℤ)).app _).homToEquiv.bijective.comp
      ⟨E.map_injective, E.map_surjective⟩
  have hΦ (n : ℕ) : Function.Bijective fun z : homHomology M.toDGModule N.toDGModule (-n) =>
      t.hom ≫ shiftedFunctional j F κ ((shiftedClass n z).map E) :=
    t.symm.homFromEquiv.bijective.comp ((bijective_shiftedFunctional j (hκ _) n).comp
      ((hE n).comp (shiftedClass_bijective n)))
  refine ⟨fun n => AddEquiv.ofBijective (AddMonoidHom.mk' (fun z => t.hom ≫ shiftedFunctional j F κ
    ((shiftedClass n z).map E)) fun z z' => ?_) (hΦ n), fun _ _ => rfl, fun n c z => ?_⟩
  · rw [shiftedClass_add, ShiftedHom.map_add]
    simp [shiftedFunctional, functionalOf, Preadditive.add_comp]
  · have h : (algebraMap k (CommDGAlgCat.zeroHomology R.1) c • shiftedClass n z).map E =
        c • (shiftedClass n z).map E := by
      rw [ShiftedHom.map, map_algebraMap_smul hv e, Linear.smul_comp]
      rfl
    change t.hom ≫ shiftedFunctional j F κ ((shiftedClass n _).map E) = c • (t.hom ≫ _)
    rw [shiftedClass_smul, h]
    simp [shiftedFunctional, functionalOf]

end SatakeTheory.MainEquivalence

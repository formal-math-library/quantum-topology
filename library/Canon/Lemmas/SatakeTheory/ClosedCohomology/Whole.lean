import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedProducts
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal

/-!
# The constant sheaf on the whole variety and on the empty subset

On the whole variety the constant sheaf is the structure sheaf, so that the cohomology is the ring
of self-extensions of the structure sheaf; on the empty subset it is zero.

## Main results

* `SatakeTheory.isConstantComplex_id`, `SatakeTheory.isZero_constantComplex`
* `SatakeTheory.exists_equiv_ext`: the cohomology of the whole variety.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

/-- Conjugation by an isomorphism commutes with the composition of maps of a degree. -/
theorem CategoryTheory.ShiftedHom.conj_comp {C : Type*} [Category C] [HasShift C ℤ] {O K : C}
    (t : O ≅ K) {a b c : ℤ} (x : ShiftedHom K K a) (y : ShiftedHom K K b) (h : b + a = c) :
    t.hom ≫ x.comp y h ≫ t.inv⟦c⟧' =
      ShiftedHom.comp (t.hom ≫ x ≫ t.inv⟦a⟧' ) (t.hom ≫ y ≫ t.inv⟦b⟧' ) h := by
  have h₁ := (shiftFunctorAdd' C b a c h).inv.naturality t.inv
  have h₂ : t.inv⟦a⟧' ≫ t.hom⟦a⟧' = 𝟙 _ := by rw [← Functor.map_comp, t.inv_hom_id, Functor.map_id]
  simp only [Functor.comp_map] at h₁
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₂, h₁]

/-- The maps of all degrees from an object of the derived category to itself, for an object that is
isomorphic to a single object of the abelian category. -/
theorem CategoryTheory.Abelian.exists_equiv_ext_of_iso {k : Type*} [Ring k] {A : Type*} [Category A]
    [Abelian A] [Linear k A] [HasExt A] [HasDerivedCategory A] {O : A} {K : DerivedCategory A}
    (t : (singleFunctor A 0).obj O ≅ K) :
    ∃ e : ∀ a : ℕ, ShiftedHom K K (a : ℤ) ≃ₗ[k] Ext O O a,
      (∀ (a : ℕ) (x : ShiftedHom K K (a : ℤ)), t.hom ≫ x = (e a x).hom ≫ t.hom⟦(a : ℤ)⟧' ) ∧
      ∀ (a b c : ℕ) (h : a + b = c) (x : ShiftedHom K K (a : ℤ)) (y : ShiftedHom K K (b : ℤ)),
        e c (x.comp y (by omega)) = (e a x).comp (e b y) h := by
  have key : ∀ (n : ℕ) (z : ShiftedHom K K (n : ℤ)), Ext.hom (((Linear.homCongr k t.symm
      ((shiftFunctor _ (n : ℤ)).mapIso t.symm)).trans (Ext.homLinearEquiv (R := k)).symm) z) =
        t.hom ≫ z ≫ t.inv⟦(n : ℤ)⟧' := fun n z =>
    (Ext.homEquiv.apply_symm_apply _).trans (Category.assoc _ _ _)
  refine ⟨fun a => (Linear.homCongr k t.symm ((shiftFunctor _ (a : ℤ)).mapIso t.symm)).trans
    (Ext.homLinearEquiv (R := k)).symm, fun a x => ?_, fun a b c h x y =>
      Ext.homEquiv.injective ?_⟩
  · rw [key, Category.assoc, Category.assoc, ← Functor.map_comp, t.inv_hom_id, Functor.map_id,
      Category.comp_id]
  exact (key c _).trans ((ShiftedHom.conj_comp t x y _).trans
    ((congrArg₂ (fun f g => ShiftedHom.comp f g (by omega)) (key a x) (key b y)).symm.trans
      (Ext.comp_hom _ _ h).symm))

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z)

omit [IsProper X.hom] in
/-- **On the whole variety the structure sheaf is the constant sheaf.** -/
theorem isConstantComplex_id (hZu : Z = Set.univ) :
    IsConstantComplex ⟨Z, hZ⟩ (𝟙 ((singleFunctor _ 0).obj (structureModule X))) :=
  ⟨⟨holonomicComplexes_structureModule X,
    supportOutside_single_of_isZero_stalkAb (R := differentialOperatorSheaf X)
      (M := structureModule X) fun x hx => (hx (hZu ▸ Set.mem_univ x)).elim⟩,
    fun _ _ f => ⟨f, Category.id_comp f, fun _ h => (Category.id_comp _).symm.trans h⟩⟩

/-- On the whole variety restriction is an isomorphism. -/
theorem isIso_toConstantComplex (hZu : Z = Set.univ) : IsIso (toConstantComplex X hZ) := by
  obtain ⟨e, he, -⟩ := (isConstantComplex_id X hZ hZu).existsUnique_iso
    (isConstantComplex_toConstantComplex X hZ)
  exact ((Category.id_comp e.hom).symm.trans he) ▸ inferInstance

/-- **The constant sheaf on the empty subset is zero.** -/
theorem isZero_constantComplex (hZe : Z = ∅) : IsZero (constantComplex X hZ) :=
  isZero_of_isZero_homology fun i => SheafOfModules.isZero_of_stalkAb _ fun x =>
    isZero_stalkAb_homology_of_mem (supportOutside_constantComplex X hZ) i
      (show x ∉ Z from hZe ▸ id)

/-- **The cohomology of the whole variety** is the ring of self-extensions of its structure
sheaf. -/
theorem exists_equiv_ext (hZu : Z = Set.univ) :
    ∃ e : ∀ a : ℕ, closedCohomology X hZ a ≃ₗ[k] Ext (structureModule X) (structureModule X) a,
      (∀ (a : ℕ) (x : closedCohomology X hZ a), toConstantComplex X hZ ≫ x =
        (e a x).hom ≫ (toConstantComplex X hZ)⟦(a : ℤ)⟧' ) ∧
      ∀ (a b c : ℕ) (h : a + b = c) (x : closedCohomology X hZ a) (y : closedCohomology X hZ b),
        e c (closedCup x y c (by omega)) = (e a x).comp (e b y) h := by
  have := isIso_toConstantComplex X hZ hZu
  exact exists_equiv_ext_of_iso (asIso (toConstantComplex X hZ))

end SatakeTheory

end

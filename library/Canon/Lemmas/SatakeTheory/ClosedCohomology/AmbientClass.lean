import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.ClosedCohomology.IntegerDegrees
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal

/-!
# The classes of a module on a closed subset come from the closed subset

Let `Z` be a closed subset of a smooth proper variety. Maps from the constant sheaf on `Z` to a
holonomic complex on `Z` are determined by the parts of the structure sheaf in each dimension, and
every class of a holonomic module on `Z` comes from a class on `Z`.

## Main results

* `SatakeTheory.hom_ext_parts`, `SatakeTheory.bijective_parts`: the parts of each dimension.
* `SatakeTheory.exists_ambientClass`: the classes of a holonomic module on `Z` come from `Z`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsSatake DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

/-- A surjective map to a product is surjective on each factor. -/
theorem exists_apply_eq_of_surjective {ι A : Type*} {B : ι → Type*} [∀ i, Nonempty (B i)]
    {f : A → ∀ i, B i} (hf : Function.Surjective f) (i : ι) (b : B i) : ∃ a, f a i = b := by
  classical
  obtain ⟨a, ha⟩ := hf (Function.update (fun i => Classical.arbitrary (B i)) i b)
  exact ⟨a, by rw [ha, Function.update_self]⟩

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [CharZero k] in
/-- Maps out of the structure sheaf are determined by the parts of each dimension. -/
theorem hom_ext_parts [QuasiCompact X.hom]
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {f g : (singleFunctor _ 0).obj (structureModule X) ⟶ N}
    (h : ∀ n, (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
      (dimensionLocus X n)) ≫ f = (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
      (dimensionLocus X n)) ≫ g) : f = g := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  have key : ∀ u : (singleFunctor _ 0).obj (structureModule X) ⟶ N, u =
      ∑ n ∈ s, (singleFunctor _ 0).map (structureModuleRetraction X n) ≫
        (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
          (dimensionLocus X n)) ≫ u := fun u => by
    simp only [← Functor.map_comp_assoc, structureModuleRetraction_sectionsSupportedInι]
    rw [← Preadditive.sum_comp, ← Functor.map_sum, sum_dimensionProjection X hs,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [key f, key g]
  simp only [h]

variable [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}

/-- Maps from the constant sheaf on `Z` to a holonomic complex there, by the parts of each
dimension. -/
theorem bijective_parts {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N)
    (hN' : supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X) N) :
    Function.Bijective fun (x : constantComplex X hZ ⟶ N) (n : ℕ) =>
      (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
        toConstantComplex X hZ ≫ x := by
  refine ⟨fun x y h => (bijective_toConstantComplex_comp hN hN').1
    (hom_ext_parts fun n => congrFun h n), fun y => ?_⟩
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  obtain ⟨x, hx⟩ := (bijective_toConstantComplex_comp hN hN').2
    (∑ n ∈ s, (singleFunctor _ 0).map (structureModuleRetraction X n) ≫ y n)
  refine ⟨x, funext fun n => ?_⟩
  dsimp only at hx ⊢
  rw [hx, Preadditive.comp_sum]
  have hne : ∀ m, m ≠ n → (singleFunctor _ 0).map (sectionsSupportedInι (structureModule X)
      (dimensionLocus X n)) ≫ (singleFunctor _ 0).map (structureModuleRetraction X m) ≫ y m = 0 :=
    fun m hm => by
      rw [← Functor.map_comp_assoc, sectionsSupportedInι_retraction_of_ne hm.symm,
        Functor.map_zero, zero_comp]
  rw [Finset.sum_eq_single n (fun m _ hm => hne m hm) fun hn => ?_]
  · rw [← Functor.map_comp_assoc, sectionsSupportedInι_retraction_self,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · exact ((singleFunctor _ 0).map_isZero
      (isZero_sectionsSupportedIn (structureModule X) (hs n hn))).eq_of_src _ _

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [CharZero k] [Smooth X.hom] [IsProper X.hom] in
/-- A module that is zero off `Z` as a complex that vanishes off `Z`. -/
theorem supportOutside_of_isZeroOn (hZ : IsClosed Z)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) :
    supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
      ((singleFunctor _ 0).obj M) :=
  supportOutside_single_of_isZero_stalkAb (R := differentialOperatorSheaf X) (M := M)
    fun x hx => Semipurity.isZero_stalkAb_of_isZeroOn
    (hsupp ⟨Zᶜ, hZ.isOpen_compl⟩ disjoint_compl_left) (x := x) hx

/-- Every class of a holonomic module on `Z` comes from `Z`. -/
theorem exists_ambientClass (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) (n : ℕ) {i : ℤ}
    (h : IntExt (structureModuleOfDim X n) M i) :
    ∃ g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i,
      ambientClass n g = h := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  obtain ⟨φ, rfl⟩ := (bijective_extOfHom (k := k) _ _ i).2 h
  have hN : holonomicComplexes X (((singleFunctor _ 0).obj M)⟦i⟧) :=
    (holonomicComplexes X).le_shift i _ (LanglandsStatement.holonomicComplexes_single (X := X) hM)
  have hN' : supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
      (((singleFunctor _ 0).obj M)⟦i⟧) :=
    (supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift i _
      (supportOutside_of_isZeroOn hZ hsupp)
  obtain ⟨g, hg⟩ := exists_apply_eq_of_surjective (bijective_parts hN hN').2 n φ
  exact ⟨g, congrArg (extOfHom k _ M i) hg⟩

end SatakeTheory

end

import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Universal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.IntegerDegrees
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateExtension

/-!
# Maps from the constant sheaf on a closed subset to the structure sheaf

Let `O_n` be the part of the structure sheaf of a smooth proper variety in dimension `n`. The maps
from the constant sheaf on a closed subset `Z` to the shifts of `O_n` are the extensions with
supports in `Z` of `O_n` by itself.

## Main results

* `SatakeTheory.bijective_ι_comp`
* `SatakeTheory.exists_closedPart`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry

open ClassicalLanglands LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

section Generic

/-- An injective linear map kills nothing else. -/
theorem eq_zero_of_injective {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (L : M →ₗ[R] N) (h : Function.Injective L) {x : M} (hx : L x = 0) :
    x = 0 :=
  h (hx.trans (map_zero L).symm)

variable {D C : Type*} [Category* D] [Preadditive D] [Category* C] [Preadditive C] (G : D ⥤ C)
  [G.Additive] {S : D} {A : ℕ → D} {i : ∀ n, A n ⟶ S} {r : ∀ n, S ⟶ A n} {s : Finset ℕ}

/-- Maps out of the image of a finite sum are determined by the parts. -/
theorem hom_ext_of_sum_eq_id (hs : ∑ n ∈ s, r n ≫ i n = 𝟙 S) {N : C} {f g : G.obj S ⟶ N}
    (h : ∀ n, G.map (i n) ≫ f = G.map (i n) ≫ g) : f = g := by
  have key (u : G.obj S ⟶ N) : u = ∑ n ∈ s, G.map (r n) ≫ G.map (i n) ≫ u := by
    simp only [← G.map_comp_assoc]
    rw [← Preadditive.sum_comp, ← G.map_sum, hs, G.map_id, Category.id_comp]
  rw [key f, key g]
  simp only [h]

/-- Maps out of the image of a finite sum to an object that only sees one part. -/
theorem bijective_map_comp_of_sum_eq_id (hs : ∑ n ∈ s, r n ≫ i n = 𝟙 S) {n : ℕ}
    (hn : i n ≫ r n = 𝟙 (A n)) {N : C} (hN : ∀ m, m ≠ n → ∀ f : G.obj (A m) ⟶ N, f = 0) :
    Function.Bijective fun f : G.obj S ⟶ N => G.map (i n) ≫ f := by
  refine ⟨fun f g h => hom_ext_of_sum_eq_id G hs fun m => ?_, fun f => ⟨G.map (r n) ≫ f, ?_⟩⟩
  · by_cases hm : m = n
    · exact hm ▸ h
    · exact (hN m hm _).trans (hN m hm _).symm
  · dsimp only
    rw [← G.map_comp_assoc, hn, G.map_id, Category.id_comp]

/-- Maps out of the image of a finite sum may be given on the parts. -/
theorem exists_forall_map_comp_eq (hi : ∀ n, i n ≫ r n = 𝟙 (A n))
    (hi' : ∀ m n, m ≠ n → i m ≫ r n = 0) (hs : ∀ n, n ∉ s → IsZero (A n)) {N : C}
    (y : ∀ n, G.obj (A n) ⟶ N) : ∃ f : G.obj S ⟶ N, ∀ n, G.map (i n) ≫ f = y n := by
  refine ⟨∑ n ∈ s, G.map (r n) ≫ y n, fun n => ?_⟩
  rw [Preadditive.comp_sum, Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_]
  · rw [← G.map_comp_assoc, hi, G.map_id, Category.id_comp]
  · rw [← G.map_comp_assoc, hi' _ _ hm.symm, G.map_zero, zero_comp]
  · exact (G.map_isZero (hs n hn)).eq_of_src _ _

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

section

variable [QuasiCompact X.hom]

omit [CharZero k] in
/-- The structure sheaf is the finite sum of its parts. -/
theorem exists_sum_parts_eq_id (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [QuasiCompact X.hom] : ∃ s : Finset ℕ, ∑ n ∈ s, structureModuleRetraction X n ≫
      sectionsSupportedInι (structureModule X) (dimensionLocus X n) = 𝟙 (structureModule X) := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  exact ⟨s, (Finset.sum_congr rfl fun n _ =>
    structureModuleRetraction_sectionsSupportedInι n).trans (sum_dimensionProjection X hs)⟩

omit [CharZero k] in
/-- Maps out of the structure sheaf are determined by the parts of each dimension. -/
theorem hom_ext_parts {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {f g : (singleFunctor _ 0).obj (structureModule X) ⟶ N}
    (h : ∀ n, (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X)
      (dimensionLocus X n)) ≫ f = (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X))
        0).map (sectionsSupportedInι (structureModule X)
      (dimensionLocus X n)) ≫ g) : f = g :=
  (exists_sum_parts_eq_id X).elim fun _ hs => hom_ext_of_sum_eq_id _ hs h

omit [CharZero k] in
/-- Maps out of the structure sheaf to a complex that only sees one part. -/
theorem bijective_ι_comp (n : ℕ)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : ∀ m, m ≠ n → ∀ f : (singleFunctor _ 0).obj (structureModuleOfDim X m) ⟶ N, f = 0) :
    Function.Bijective fun f : (singleFunctor _ 0).obj (structureModule X) ⟶ N =>
      (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X)
        (dimensionLocus X n)) ≫ f :=
  (exists_sum_parts_eq_id X).elim fun _ hs => bijective_map_comp_of_sum_eq_id _ hs
    (sectionsSupportedInι_retraction_self n) hN

end

variable {Z : Set X.left} (hZ : IsClosed Z)

omit [CharZero k] [Smooth X.hom] in
/-- The extension by zero of a module from `Z` vanishes off `Z`. -/
theorem supportOutside_extendByZero (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
      ((singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M)) :=
  supportOutside_single_of_isZero_stalkAb (R := differentialOperatorSheaf X)
    (M := (extendByZero hZ.isLocallyClosed).obj M) fun _ hx => isZero_stalkAb_extendByZero _ M hx

omit [CharZero k] in
/-- The restriction to `Z` of one part has no extensions by another. -/
theorem eq_zero_of_parts_ne {m n : ℕ} (h : m ≠ n) (j : ℤ)
    (f : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj (structureModuleOfDim X m))
      ⟶ ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦j⟧) : f = 0 := by
  obtain ⟨U, hd, hc⟩ := Semipurity.exists_opens_compl_dimensionLocus (X := X) n
  refine eq_zero_of_injective _ (bijective_extOfHom (k := k) _ _ j).1 ?_
  refine funext fun l => ext_eq_zero_of_disjoint_stalks hd hc (fun x hx => ?_) l.1 _
    (fun x hx => isZero_stalkAb_sectionsSupportedIn _ hx) _
  by_cases hxZ : x ∈ Z
  · exact (isZero_stalkAb_sectionsSupportedIn _ fun hx' => h (dimensionLocus_unique hx' hx)).of_iso
      (stalkExtendByZeroIso hZ.isLocallyClosed _ hxZ)
  · exact isZero_stalkAb_extendByZero _ _ hxZ

variable [IsProper X.hom]

/-- The restriction to `Z` of a part of the structure sheaf maps to the constant sheaf. -/
theorem exists_closedPart (n : ℕ) :
    ∃ κ : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj
        (structureModuleOfDim X n)) ⟶ constantComplex X hZ,
      (singleFunctor _ 0).map (restrictToClosed (structureModuleOfDim X n) hZ) ≫ κ =
        (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
          (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
          toConstantComplex X hZ :=
  (bijective_map_restrictToClosed_comp hZ (U := Closeds.compl ⟨Z, hZ⟩) rfl _
    (supportOutside_constantComplex X hZ)).2 _

/-- **Maps from the constant sheaf to `O_n`** are maps from the restriction of `O_n` to `Z`. -/
theorem bijective_closedPart_comp {n : ℕ}
    {κ : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj
        (structureModuleOfDim X n)) ⟶ constantComplex X hZ}
    (hκ : (singleFunctor _ 0).map (restrictToClosed (structureModuleOfDim X n) hZ) ≫ κ =
      (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) ≫
        toConstantComplex X hZ) (j : ℤ) :
    Function.Bijective fun β : constantComplex X hZ ⟶
      ((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦j⟧ => κ ≫ β := by
  obtain ⟨G, ε, hG, hG', hε⟩ := exists_holonomicSupportedPart hZ
    (holonomicComplexes_shift_structureModuleOfDim X n j)
  have hr := fun M => bijective_map_restrictToClosed_comp hZ (U := Closeds.compl ⟨Z, hZ⟩) rfl M hG'
  have h₁ := hε _ (supportOutside_constantComplex X hZ)
  have h₂ := hε _ (supportOutside_extendByZero hZ (structureModuleOfDim X n))
  have h₃ := (bijective_ι_comp n fun m hm f => by
    obtain ⟨g, rfl⟩ := (hr (structureModuleOfDim X m)).2 f
    rw [(hε _ (supportOutside_extendByZero hZ (structureModuleOfDim X m))).1 (a₁ := g) (a₂ := 0)
      ((eq_zero_of_parts_ne hZ hm j _).trans zero_comp.symm)]
    exact comp_zero).comp
    (bijective_toConstantComplex_comp hG hG')
  have h₄ : Function.Bijective fun g : constantComplex X hZ ⟶ G => κ ≫ g := by
    refine (Function.Bijective.of_comp_iff' (hr (structureModuleOfDim X n)) _).1 ?_
    convert h₃ using 1
    funext g
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hκ).trans (Category.assoc _ _ _))
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  convert h₂.comp h₄ using 1
  funext g
  exact (Category.assoc _ _ _).symm

end SatakePackage.SatakeTheory

end

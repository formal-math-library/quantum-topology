import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.IndProper.DeRhamDuality
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.ClassValues

/-!
# Classes of closed subsets along a closed immersion

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties with a fundamental class `γ`,
carrying the closed `Z` into the closed `Z'`. A class `x'` of `Z'` restricts to a class `x` of `Z`
when on the extensions pushed from `Z` its values are those of `x` pushed. Every `x'` restricts to
exactly one `x`, and every `x` is such a restriction when pushing extensions is injective.

## Main results

* `SatakeTheory.CupTransfer.isGysin_pushforward`: the components of `γ` are Gysin classes.
* `SatakeTheory.CupTransfer.exists_restricts`, `SatakeTheory.CupTransfer.exists_extends`.
-/

noncomputable section

universe w v u u₀

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  SatakePackage.LanglandsStatement DerivedCategory

namespace SatakePackage.SatakeTheory.CupTransfer

open _root_.SatakeTheory.CupTransfer

/-- A natural duality in the derived category gives duality on the objects all of whose shifts it
concerns. -/
theorem exists_isPerfect_of_hasNatDuality {k : Type u} [Field k] {C : Type u₀} [Category.{v} C]
    [Abelian C] [Linear k C] [HasExt.{u} C] [HasDerivedCategory.{w} C] {O : C} {N : ℕ}
    {P : ObjectProperty (DerivedCategory C)} {Q : ObjectProperty C}
    (hQ : ∀ M, Q M → ∀ a : ℤ, P (((singleFunctor C 0).obj M)⟦a⟧)) (hO : Q O)
    (hO' : P ((singleFunctor C 0).obj O))
    (h : HasNatDuality P k ((singleFunctor C 0).obj O) (((singleFunctor C 0).obj O)⟦(N : ℤ)⟧)) :
    ∃ tr, IsPerfect k Q O N tr := by
  obtain ⟨Φ, hbij, hnat⟩ := h
  obtain ⟨tr, htr⟩ := bijective_ext_comp_of_natBijective O N hO' Φ hbij hnat
  exact ⟨tr, (finrank_ext_self_eq_of_natBijective O N hO' (hQ O hO) Φ hbij hnat (add_zero N)).1,
    fun M hM => htr M (hQ M hM),
    fun M hM i hi => (subsingleton_ext_of_natBijective O N Φ hbij M (hQ M hM) hi).1,
    fun M hM i hi => (subsingleton_ext_of_natBijective O N Φ hbij M (hQ M hM) hi).2⟩

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] {Z : Set X.left}
  {Z' : Set Y.left} (hZ : IsClosed Z) (hZ' : IsClosed Z') (hsub : ∀ x ∈ Z, g.left x ∈ Z')

omit [Smooth X.hom] in
include hsub in
/-- The image of a module living on `Z` lives on `Z'`. -/
theorem isZero_stalkAb_pushforward [Smooth X.hom]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj N))
    (hZ' : IsClosed Z') {y : Y.left} (hy : y ∉ Z') :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj
      ((pushforwardDModule g).obj N)) :=
  Semipurity.isZero_stalkAb_of_isZeroOn
    ((isZeroOn_pushforwardDModule_iff g N (W := ⟨Z'ᶜ, hZ'.isOpen_compl⟩)).2
      (LanglandsSatake.isZeroOn_of_isZero_stalkAb fun x hx => hN x fun h => hx (hsub x h))) hy

/-- The image of an extension by zero from `Z` is that of its restriction to `Z'`. -/
theorem isIso_restrict_pushforward_extendByZero
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (hsub : ∀ x ∈ Z, g.left x ∈ Z') :
    IsIso (restrictToClosed ((pushforwardDModule g).obj
      ((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).obj M)) hZ') :=
  isIso_restrictToClosed hZ' fun _ hy => isZero_stalkAb_pushforward g hsub
    (fun _ hx => isZero_stalkAb_extendByZero hZ.isLocallyClosed M hx) hZ' hy

/-- The comparison of restricting to `Z'` an image with the image of a restriction to `Z`. -/
def supportComparison :
    pushforwardDModule g ⋙ extendByZero (R := differentialOperatorSheaf Y) hZ'.isLocallyClosed ⟶
      extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed ⋙
        pushforwardDModule g :=
  comparison (pushforwardDModule g) (restrictionTo hZ) (restrictionTo hZ')
    fun M => isIso_restrict_pushforward_extendByZero g hZ hZ' M hsub

/-- The comparison after a restriction is the image of the restriction. -/
theorem map_restrictToClosed_eq (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (pushforwardDModule g).map (restrictToClosed M hZ) =
      restrictToClosed ((pushforwardDModule g).obj M) hZ' ≫
        (supportComparison g hZ hZ' hsub).app M :=
  map_restriction (pushforwardDModule g) (restrictionTo hZ) (restrictionTo hZ') _ M

variable [IsProper X.hom] [IsProper Y.hom] [IsAlgClosed k]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {d : ℕ} (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d)

/-- A class `x` of `Z` is the restriction of a class `x'` of `Z'`: on the extensions pushed from
`Z` the values of `x'` are those of `x` pushed. -/
def Restricts {a : ℕ} (x : Paired.closedCohomology X hZ a)
    (x' : Paired.closedCohomology Y hZ' a) : Prop :=
  RestrictsAlong (F := pushforwardDModule g) (fun n => gysinClassPart γ (n + d) n)
    (supportComparison g hZ hZ' hsub) x x'

omit [IsProper Y.hom] in
/-- **Duality on a smooth proper variety**: the part of the structure module of dimension `n` has
duality of degree `2 * n` on the holonomic modules. -/
theorem exists_isPerfect (V : Over (Spec (CommRingCat.of k))) [Smooth V.hom] [IsProper V.hom]
    (n : ℕ) : ∃ tr, IsPerfect k IsHolonomicDModule (structureModuleOfDim V n) (2 * n) tr := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  exact exists_isPerfect_of_hasNatDuality (P := holonomicComplexes V)
    (fun M hM a => (holonomicComplexes V).le_shift a _ (holonomicComplexes_single hM))
    (isHolonomicDModule_structureModuleOfDim n)
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n))
    (LanglandsSatake.hasNatDuality_structureModuleOfDim V n)

omit [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- The image of a holonomic module is holonomic. -/
theorem isHolonomic_image {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) : IsHolonomicDModule ((pushforwardDModule g).obj M) := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let X' : SmoothVariety k := ⟨X, ‹_›, inferInstance, inferInstance⟩
  let Y' : SmoothVariety k := ⟨Y, ‹_›, inferInstance, inferInstance⟩
  let g' : X' ⟶ Y' := ObjectProperty.homMk g
  have : IsClosedImmersion (toSchemeHom g') := ‹IsClosedImmersion g.left›
  exact LanglandsSatake.isHolonomicDModule_pushforward g' hM

variable {γ} (hγ : IsFundamentalClass γ)

include hγ in
/-- **The components of a fundamental class are Gysin classes.** -/
theorem isGysin_pushforward (n : ℕ) :
    IsGysin k (pushforwardDModule g) IsHolonomicDModule IsHolonomicDModule
      (structureModuleOfDim X n) (structureModuleOfDim Y (n + d)) (2 * n) (2 * (n + d))
      (gysinClassPart γ (n + d) n) where
  perfect := exists_isPerfect X n
  perfect' := exists_isPerfect Y (n + d)
  source := isHolonomicDModule_structureModuleOfDim n
  target := isHolonomicDModule_structureModuleOfDim (n + d)
  map _ hM := isHolonomic_image g hM
  bijective M _ := LanglandsSatake.bijective_parts_of_isFundamentalClass g hγ n M rfl

include hγ in
/-- **Every class of `Z'` restricts to exactly one of `Z`.** -/
theorem exists_restricts {a : ℕ} (x' : Paired.closedCohomology Y hZ' a) :
    ∃! x, Restricts g hZ hZ' hsub γ x x' :=
  existsUnique_restrictsAlong (isGysin_pushforward g hγ) x'

include hγ in
/-- **Every class of `Z` is a restriction** when pushing extensions is injective. -/
theorem exists_extends {a : ℕ} (x : Paired.closedCohomology X hZ a)
    (hinj : IsPushInjectiveAlong (k := k) (F := pushforwardDModule g)
      (fun n => gysinClassPart γ (n + d) n) (supportComparison g hZ hZ' hsub)
        IsHolonomicDModule a) :
    ∃ x', Restricts g hZ hZ' hsub γ x x' :=
  exists_restrictsAlong (isGysin_pushforward g hγ) hinj x

end SatakePackage.SatakeTheory.CupTransfer

end

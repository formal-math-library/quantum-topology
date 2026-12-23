import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.DeRhamPoints
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ElementPoints
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChartLevels
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ContractingCharts

/-!
# Spaces of maps of crystals from one chart

Let a functor of elements on a prestack in groupoids have elements smooth locally, and let the
points with an element be those of a smooth affine scheme.  If the elements at these points are the
points of an affine scheme that contracts to a smooth one, the prestack has an atlas all whose
levels are such schemes.  So the space of maps between two crystals is contractible as soon as it is
so on them.

## Main definitions and results

* `SatakeTheory.chartDeRham`: the affine scheme as a chart of the prestack;
* `SatakeTheory.exists_powerElements`, `SatakeTheory.exists_level`: the levels of the atlas;
* `SatakeTheory.trivialFibrations_toUnit_mapSpace_of_chart`: the spaces of maps.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement (schemeDeRham)
open LanglandsSpectral (coyonedaIsoSchemePoints coyonedaIsoSchemePoints_naturality)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap schemePointsPrestack)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- The points of the spectrum of an algebra as maps out of it. -/
@[reducible] def algebraPoints (A : CommAlgCat.{u} k) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver A)).Elements ⥤
      (coyoneda.obj (op A)).Elements :=
  CategoryOfElements.map (coyonedaIsoSchemePoints A).inv

omit [CharZero k] in
instance isEquivalence_algebraPoints (A : CommAlgCat.{u} k) : (algebraPoints A).IsEquivalence :=
  isEquivalence_elementsMap _

/-- A commutative square of maps of functors gives one on elements. -/
theorem elementsMap_square {E : Type*} [Category* E] {F G G' L : E ⥤ Type u} {α : F ⟶ G}
    {β : G ⟶ L} {α' : F ⟶ G'} {β' : G' ⟶ L} (h : α ≫ β = α' ≫ β') :
    CategoryOfElements.map α ⋙ CategoryOfElements.map β =
      CategoryOfElements.map α' ⋙ CategoryOfElements.map β' :=
  congrArg CategoryOfElements.map h

omit [CharZero k] in
/-- A map of points that is a composite of functors, on de Rham prestacks. -/
theorem deRhamMap_eq_comp {W Y Z : ClassicalPrestack k} {Q : W.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (q : W.toBasedCategory ⥤ᵇ Y.toBasedCategory) (r : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (h : Q.toFunctor = q.toFunctor ⋙ r.toFunctor) : ClassicalPrestack.deRhamMap Q =
      ClassicalPrestack.deRhamMap q ≫ ClassicalPrestack.deRhamMap r := by
  have h : Q = q.comp r := by
    obtain ⟨Q, _⟩ := Q
    cases h
    rfl
  subst h
  rfl

omit [CharZero k] in
theorem algebraPoints_naturality {A C : CommAlgCat.{u} k} (f : A ⟶ C) :
    algebraPoints C ⋙ basePoint f = CategoryOfElements.map ((Scheme.schemePoints
      (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map f.op)) ⋙ algebraPoints A := by
  have h : (coyonedaIsoSchemePoints C).inv ≫ coyoneda.map f.op = (Scheme.schemePoints
      (CommRingCat.of k)).map ((algSpec (CommRingCat.of k)).map f.op) ≫
        (coyonedaIsoSchemePoints A).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, coyonedaIsoSchemePoints_naturality]
  exact elementsMap_square h

section Levels

variable {X : ClassicalPrestack k} {F : X.obj ⥤ Type (u + 1)} {A : CommAlgCat.{u} k}
  (T : (coyoneda.obj (op A)).Elements ⥤ F.Elements)
  (hT : (T ⋙ CategoryOfElements.π F) ⋙ X.p = CategoryOfElements.π _)

/-- The points of the chart. -/
def chartPoints : (schemePointsPrestack (specOver A)).toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := algebraPoints A ⋙ T ⋙ CategoryOfElements.π F
  w := congrArg (algebraPoints A ⋙ ·) hT

/-- The chart. -/
def chartDeRham : schemeDeRham (specOver A) ⟶ X.deRham :=
  ClassicalPrestack.deRhamMap (chartPoints T hT)

omit [CharZero k] in
/-- A morphism from the points of an affine scheme over the chart. -/
theorem deRhamMap_eq_comp_chartDeRham {C : CommAlgCat.{u} k} {c₀ : A ⟶ C}
    {Q : (schemePointsPrestack (specOver C)).toBasedCategory ⥤ᵇ X.toBasedCategory}
    (hQ : Q.toFunctor = algebraPoints C ⋙ basePoint c₀ ⋙ T ⋙ CategoryOfElements.π F) :
    ClassicalPrestack.deRhamMap Q = specDeRhamMap c₀ ≫ chartDeRham T hT :=
  deRhamMap_eq_comp (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map
    ((algSpec (CommRingCat.of k)).map c₀.op))) (chartPoints T hT) (hQ.trans
      (congrArg (· ⋙ T ⋙ CategoryOfElements.π F) (algebraPoints_naturality c₀)))

omit [CharZero k] in
/-- The families of elements over the chart as points of an affine scheme. -/
theorem exists_level {C : CommAlgCat.{u} k} {m : ℕ} {c₀ : A ⟶ C}
    (P : (coyoneda.obj (op C)).Elements ⥤ (elementFamilies F (Fin (m + 1))).Elements)
    [P.IsEquivalence]
    (hP : P ⋙ CategoryOfElements.π _ = basePoint c₀ ⋙ T ⋙ CategoryOfElements.π F) :
    ∃ (Φ : (elementFamilies F (Fin (m + 1))).Elements ⥤
        ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver C)).Elements)
      (hΦ : Φ ⋙ CategoryOfElements.π _ = CategoryOfElements.π _ ⋙ X.p)
      (T' : ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver C)).Elements ⥤
        (elementFamilies F (Fin (m + 1))).Elements) (hT' : T' ⋙ Φ = 𝟭 _), Φ.Full ∧ Φ.Faithful ∧
      elementDeRham hΦ hT' = specDeRhamMap c₀ ≫ chartDeRham T hT := by
  have hw : ((algebraPoints C ⋙ P) ⋙ CategoryOfElements.π _) ⋙ X.p = CategoryOfElements.π _ :=
    (congrArg (fun t => (algebraPoints C ⋙ t) ⋙ X.p) hP).trans
      (congrArg (fun t => algebraPoints C ⋙ basePoint c₀ ⋙ t) hT)
  obtain ⟨Φ, hΦ, hT', h₁, h₂⟩ := exists_classifying (algebraPoints C ⋙ P) hw
  exact ⟨Φ, hΦ, _, hT', h₁, h₂, deRhamMap_eq_comp_chartDeRham T hT
    (Q := elementPoints hΦ hT') (congrArg (algebraPoints C ⋙ ·) hP)⟩

end Levels

omit [CharZero k] in
/-- Let the elements at the points under those of `Spec A` be the points of an affine scheme that
contracts to a smooth one over `A`.  Then so are the families of elements. -/
theorem exists_powerElements {X : ClassicalPrestack k} {F : X.obj ⥤ Type (u + 1)}
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (hB : ContractsToSmooth A B)
    (T : (coyoneda.obj (op (CommAlgCat.of k A))).Elements ⥤ F.Elements) [T.IsEquivalence]
    (κ : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
      {β : CommAlgCat.of k B ⟶ z.1 // CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β = z.2} →
        F.obj (T.obj z).1) (hκ : ∀ z, Function.Bijective (κ z))
    (hκ' : ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) β γ,
      β.1 ≫ g.1 = γ.1 → F.map (T.map g).1 (κ z β) = κ w γ) (m : ℕ) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra A C) (_ : IsScalarTower k A C)
      (_ : ContractsToSmooth A C) (P : (coyoneda.obj (op (CommAlgCat.of k C))).Elements ⥤
        (elementFamilies F (Fin (m + 1))).Elements), P.IsEquivalence ∧ P ⋙ CategoryOfElements.π _ =
          basePoint (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C)) ⋙
            T ⋙ CategoryOfElements.π F := by
  obtain ⟨C, _, _, hC, c, hc⟩ := hB.exists_power m
  let _ : Algebra k C := Algebra.compHom C (algebraMap k A)
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, hC, powerElements T
    (fun z => (Equiv.ofBijective _ (hκ z)).symm) (fun {z w} g f => ?_)
    (c₀ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C))
    (c := fun j => CommAlgCat.ofHom ((c j).restrictScalars k))
    (fun j => CommAlgCat.hom_ext (AlgHom.ext fun x => (c j).commutes x)),
      isEquivalence_powerElements _ _ _ _ fun {R} s β hβ => ?_, rfl⟩
  · obtain ⟨β, rfl⟩ := (hκ z).2 f
    rw [hκ' g β ⟨β.1 ≫ g.1, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.1) β.2).trans g.2)⟩ rfl]
    refine (congrArg Subtype.val ((Equiv.ofBijective _ (hκ w)).symm_apply_apply _)).trans ?_
    exact congrArg (fun t => Subtype.val t ≫ g.1)
      ((Equiv.ofBijective _ (hκ z)).symm_apply_apply β).symm
  · let _ : Algebra A R := s.hom.toRingHom.toAlgebra
    obtain ⟨γ, hγ, hu⟩ := hc R fun j =>
      { (β j).hom.toRingHom with
        commutes' := fun x => congrArg (fun t => t.hom x) (hβ j) }
    have : IsScalarTower k A R := .of_algebraMap_eq fun x => (s.hom.commutes x).symm
    refine ⟨CommAlgCat.ofHom (γ.restrictScalars k), ⟨CommAlgCat.hom_ext (AlgHom.ext fun x =>
      γ.commutes x), fun j => CommAlgCat.hom_ext (AlgHom.ext fun x =>
        AlgHom.congr_fun (hγ j) x)⟩, fun δ hδ => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)⟩
    exact AlgHom.congr_fun (hu { δ.hom.toRingHom with
      commutes' := fun x => congrArg (fun t => t.hom x) hδ.1 } fun j =>
        AlgHom.ext fun x => congrArg (fun t => t.hom x) (hδ.2 j)) x

/-- **Spaces of maps of crystals from one chart.**  Let `F` have elements smooth locally at every
reduced point of a prestack in groupoids, let its elements be the points of an affine scheme
`Spec A`, and its elements at the points under those of `Spec A` the points of an affine scheme that
contracts to a smooth one over `A`.  Then the space of maps between two crystals is contractible if
the spaces of maps between their pullbacks to smooth affine schemes over `A` are. -/
theorem trivialFibrations_toUnit_mapSpace_of_chart {X : ClassicalPrestack k}
    {F : X.obj ⥤ Type (u + 1)}
    (hF : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (b : X.obj) (m : x ⟶ b), Nonempty (F.obj b) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (hB : ContractsToSmooth A B)
    (T : (coyoneda.obj (op (CommAlgCat.of k A))).Elements ⥤ F.Elements)
    (hT : (T ⋙ CategoryOfElements.π F) ⋙ X.p = CategoryOfElements.π _) [T.IsEquivalence]
    (κ : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
      {β : CommAlgCat.of k B ⟶ z.1 // CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β = z.2} →
        F.obj (T.obj z).1) (hκ : ∀ z, Function.Bijective (κ z))
    (hκ' : ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) β γ,
      β.1 ≫ g.1 = γ.1 → F.map (T.map g).1 (κ z β) = κ w γ)
    {a b : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hab : HasContractibleMaps ((underlyingPullback (chartDeRham T hT)).app _ a)
      ((underlyingPullback (chartDeRham T hT)).app _ b)) :
    SSet.trivialFibrations (toUnit ((QCoh X.deRham : SSet.{u + 1}).mapSpace a b)) := by
  have key (m : ℕ) : ∃ (C : CommAlgCat.{u} k) (Φ : (elementFamilies F (Fin (m + 1))).Elements ⥤
        ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver C)).Elements)
      (hΦ : Φ ⋙ CategoryOfElements.π _ = CategoryOfElements.π _ ⋙ X.p)
      (T' : ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver C)).Elements ⥤
        (elementFamilies F (Fin (m + 1))).Elements) (hT' : T' ⋙ Φ = 𝟭 _), Φ.Full ∧ Φ.Faithful ∧
      SSet.trivialFibrations (toUnit ((QCoh (schemeDeRham (specOver C)) : SSet.{u + 1}).mapSpace
        ((underlyingPullback (elementDeRham hΦ hT')).app _ a)
        ((underlyingPullback (elementDeRham hΦ hT')).app _ b))) := by
    obtain ⟨C, _, _, _, _, hC, P, _, hP⟩ := exists_powerElements hB T κ hκ hκ' m
    obtain ⟨Φ, hΦ, T', hT', h₁, h₂, h⟩ := exists_level T hT P hP
    refine ⟨_, Φ, hΦ, T', hT', h₁, h₂, ?_⟩
    rw [h, underlyingPullback_comp]
    exact hab.trivialFibrations hC
  choose C Φ hΦ T' hT' _ _ h using key
  exact trivialFibrations_toUnit_mapSpace_of_levels X hF hΦ hT' a b h

end SatakeTheory

end

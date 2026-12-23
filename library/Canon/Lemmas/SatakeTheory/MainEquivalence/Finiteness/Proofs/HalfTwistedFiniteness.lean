import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ChartFiniteness

/-!
# Finitely generated cohomology of half-twisted crystals

Let `e` be left adjoint to a functor from half-twisted crystals on the stack of bundles to sheaves
on a quasi-smooth stack `Y` that preserves colimits, and let `S` be an affine scheme with
noetherian functions `R`.  The values of `e` at compact sheaves are compact on the charts of the
gerbe of square roots.  If `e` is bounded above, then the values at direct images of noetherian
sheaves on `S × Y` have cohomology modules that are finitely generated over the operators and `R`.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_chartRestriction`: compact half-twisted crystals.
* `SatakeTheory.MainEquivalence.finite_chartCohomology_sheafCrystals`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne TensorProduct
  CategoryTheory.Triangulated.CompactThick LanglandsStatement ClassicalLanglands
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped ModuleCat
open AlgebraicGeometry (Spec IsSmoothProjectiveCurve)
open SatakeTheory.CoarseFunctor.Joint (chartCohomology chartRestriction chartAction)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor LanglandsTheory

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  linear_pullbackColourMap TensorProduct.Algebra.module

section Adjoint

variable {k D Q C : Type*} [Field k] [Category* D] [Category* Q] [Preadditive Q] [Linear k Q]
  [Category* C] [Preadditive C] [Linear k C] {e : Q ⥤ D} {c : D ⥤ Q} (adj : e ⊣ c) (J : D ⥤ C)
  [J.Full]

include adj in
/-- The left adjoint of a functor that keeps scalars is linear. -/
theorem linear_comp_of_keepsScalars
    (h : ∀ (N : D) (κ : N ⟶ N) (r : k), J.map κ = r • 𝟙 _ → c.map κ = r • 𝟙 _) :
    (e ⋙ J).Linear k where
  map_smul {X Y} f r := by
    obtain ⟨κ, hκ⟩ := J.map_surjective (r • 𝟙 (J.obj (e.obj X)))
    have h' : e.map (r • 𝟙 X) = κ := (adj.homEquiv _ _).injective (by
      rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.unit_naturality, h _ κ r hκ]
      simp)
    have h₁ : r • f = (r • 𝟙 X) ≫ f := by simp
    rw [h₁, Functor.map_comp]
    exact (congrArg (· ≫ _) ((congrArg J.map h').trans hκ)).trans (by simp)

end Adjoint

variable {k : Type u} [Field k] [CharZero k]

section General

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {W : ClassicalPrestack k} {L : StackLine W} {Y : Prestack k}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh Y} (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_halfTwisted L)}
  (a : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh Y) c)

variable (hm e) in
/-- The values of a functor from sheaves to half-twisted crystals, as crystals on the gerbe. -/
abbrev sheafCrystals :
    ColoursQCoh hm Y ⥤ StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) :=
  (toColours hm Y).inv ⋙ e ⋙ StableHomotopy.map _ _ (halfTwisted L).ι

include hc a in
/-- Left adjoints are exact and preserve coproducts. -/
theorem exists_isTriangulated_sheafCrystals :
    (∃ _ : (sheafCrystals hm e).CommShift ℤ, (sheafCrystals hm e).IsTriangulated) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (sheafCrystals hm e) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_inv_toColours (hm := hm) (Y := Y)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh Y) hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)
    (preservesSmallColimits_halfTwisted_ι L)
  let := a.leftAdjointCommShift ℤ
  have := a.commShift_of_rightAdjoint ℤ
  have := a.isTriangulated_leftAdjoint
  refine ⟨⟨inferInstance, inferInstance⟩, fun J => ?_⟩
  have := a.leftAdjoint_preservesColimits
  have := FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_halfTwisted L)
    (hD := isStableCategory_qcoh (squareRootGerbe L).deRham) (hC := isStableCategory_halfTwisted L)
    (preservesSmallColimits_halfTwisted_ι L) J
  infer_instance

end General

variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {L : StackLine (bunStack C (hopfGroup k H))} {w : (squareRootGerbe L).obj}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]
  (hw : (squareRootGerbe L).HasInfinitesimalLifting w)

include hG hw in
/-- **Compact half-twisted crystals are compact on charts.** -/
theorem factorsFiniteSums_chartRestriction {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : factorsFiniteSums.{u} (StableHomotopy (isStableCategory_halfTwisted L)) N) :
    factorsFiniteSums.{u} _ ((chartRestriction w).obj ((StableHomotopy.map _
      (isStableCategory_qcoh (squareRootGerbe L).deRham) (halfTwisted L).ι).obj N)) := by
  obtain ⟨Λ, t, h, ht⟩ := Vanishing.exists_coordinateAtlas hG L
  have (l : Λ) := (h l).2.1
  refine (Vanishing.factorsFiniteSums_iff_isCardinalCompact (isCocomplete_qcoh _) _).2
    (Vanishing.isCardinalCompact_pointRestriction _ t w (fun i => ?_) (fun x _ p => ?_)
      (isCardinalCompact_of_halfTwisted ((Vanishing.factorsFiniteSums_iff_isCardinalCompact
        (isCocomplete_halfTwisted L) N).1 hN)))
  · obtain ⟨c, n, m, hu, hm, -⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L hw (t i)
    exact ⟨c, m, n, hm, fun f g => by simpa only [and_comm] using hu g f⟩
  · obtain ⟨b, m, hm, hp, l, hl⟩ := ht x p
    exact ⟨l, b, m, hl, hm, hp⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {S Y : Prestack k} {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]
  {ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))} {z : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
  (hz : IsStronglyInitial z)
  (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
  (hρ : Function.Surjective ρ) {P : ColoursQCoh hm (prod S Y) ⥤ ColoursQCoh hm Y} [P.Additive]
  [P.Linear k] (adj : pullbackColourMap hm (prod.snd S Y) ⊣ P)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh Y} (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_halfTwisted L)}
  (a : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh Y) c)
  [(sheafCrystals hm e).Linear k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {n : ℕ} (t : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)) (i : ℤ)

include hz hO hρ adj hc a hG hw in
/-- **Finitely generated cohomology** of the values at direct images of noetherian sheaves. -/
theorem finite_chartCohomology_sheafCrystals {ι : Type} [Finite ι] {y : ι → Y.points _⦋0⦌}
    (hY : IsPerfectArtinStack Y) (hYq : IsQuasiSmoothStack Y) (hy : ∀ i, IsSmoothPoint Y (y i))
    (hg : IsGenerating hm fun i => pointSlice.toBase Y (y i))
    {b : ℤ} (hb : ∀ N, connectiveColours hm Y N → ∀ m > b,
      IsZero ((chartCohomology w m).obj ((sheafCrystals hm e).obj N)))
    {E : ColoursQCoh hm (prod S Y)}
    (hE : ∀ i, noetherianSheaves hm (prod S (pointSlice Y (y i)))
      ((pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y (y i)))).obj E))
    (hE' : ∀ i, ∃ l : ℤ, ∀ m < l, ∀ f : (𝟙_ (ColoursQCoh hm (prod S (pointSlice Y (y i)))))⟦m⟧ ⟶
      (pullbackColourMap hm (prod.map (𝟙 S) (pointSlice.toBase Y (y i)))).obj E, f = 0)
    {F : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)} (α : R →ₐ[k] End F)
    (j : (sheafCrystals hm e).obj (P.obj E) ≅ F) (hj : letI := linearProd Y ρ
      ∀ r : R, (sheafCrystals hm e).map (P.map (r • 𝟙 E)) ≫ j.hom = j.hom ≫ α r) :
    letI := ModuleCat.actionModule (chartAction α t i)
    haveI := ModuleCat.isScalarTower_actionModule (chartAction α t i)
    haveI := ModuleCat.smulCommClass_actionModule (chartAction α t i)
    Module.Finite (R ⊗[k] differentialOperators k ((squareRootGerbe L).p.obj w))
      ((chartCohomology w i).obj F) := by
  obtain ⟨⟨_, _⟩, _⟩ := exists_isTriangulated_sheafCrystals (hm := hm) hc a
  refine finite_chartCohomology hz hO hρ adj t i hY hYq hy hg (fun K hK => ?_) hb hE hE' α j hj
  have := FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_halfTwisted L)
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh Y) hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh Y) hc
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Y)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : (toColours hm Y).asEquivalence.symm.inverse.Additive :=
    inferInstanceAs (toColours hm Y).Additive
  exact factorsFiniteSums_chartRestriction hG hw (factorsFiniteSums_obj a
    (factorsFiniteSums_obj (toColours hm Y).asEquivalence.symm.toAdjunction hK))

end SatakeTheory.MainEquivalence

end

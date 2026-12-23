import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LineSummand
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# Crystals of D-modules on affine schemes are connective

On a smooth affine scheme the point given by the whole scheme has maps to all points.  So a crystal
is connective as soon as its value there is, and the crystals of D-modules in degree zero are.

## Main result

* `SatakeTheory.IsCrystalComparison.isConnectiveSheaf`
-/

universe u w

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- The point given by a chart onto the whole scheme has maps to all points. -/
theorem nonempty_chart_hom {X : Over (Spec (CommRingCat.of k))} (c : ReductionPoint X)
    [IsOpenImmersion c.2.left] (hc : Set.range c.2.left = Set.univ) (y : (schemePrestack X).obj) :
    Nonempty (((ofReductionPoint X).obj c).pt ⟶ y) := by
  have : (algSpec (.of k)).Full := algSpec.instFull
  have : IsIso ((Over.forget _).map c.2) := (isIso_iff_isOpenImmersion_and_surjective c.2.left).2
    ⟨inferInstance, ⟨Set.range_eq_univ.1 hc⟩⟩
  have := isIso_of_reflects_iso c.2 (Over.forget _)
  let i : (algSpec (.of k)).obj (op ((resolvedReduction k).obj c.1.obj)) ⟶ X :=
    (algSpec (.of k)).map ((resolvedReductionIso k).inv.app c.1.obj).op ≫ c.2
  have : IsIso i := IsIso.comp_isIso
  obtain ⟨B, q⟩ := y
  let q' : (algSpec (.of k)).obj (op B) ⟶ X := q
  refine ⟨CategoryOfElements.homMk _ _ ((algSpec (.of k)).preimage (q' ≫ inv i)).unop ?_⟩
  exact (congrArg (· ≫ i) (Functor.map_preimage _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (q' ≫ ·) (IsIso.inv_hom_id i)).trans (Category.comp_id _)))

variable {X : (smoothSeparatedFiniteType k).FullSubcategory} [IsAffine X.obj.left]
  [HasDerivedCategory.{w} (DModule X.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

/-- **The crystals of D-modules in degree zero on a smooth affine scheme are connective.** -/
theorem IsCrystalComparison.isConnectiveSheaf (hE : IsCrystalComparison X E) {M : DModule X.obj}
    {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : E.obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅ hoObj F) :
    IsConnectiveSheaf _ F := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hW := isAffineOpen_top X.obj.left
  obtain ⟨c, hs, hc, hr⟩ := exists_chart_of_isAffineOpen X hW
  have hred : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  let z := dgPoint ((ofReductionPoint X.obj).obj c)
  have hz : ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple _ F z).obj a).toDGModule.HomologyVanishes n :=
    fun a n hn => (hE.homologyVanishes_iff e hs hc hW hr n).2 ((SmoothCrystals.openSections
      hW).map_isZero (DerivedCategory.isZero_of_isLE _ 0 (-n) (by omega))) a
  intro y
  obtain ⟨m⟩ := nonempty_chart_hom c hr (ClassicalPrestack.classicalPointAt y)
  obtain ⟨y₁, ⟨e₁⟩, ⟨e₂⟩⟩ := Tori.exists_edges_of_smooth c.1.obj (z := z) (y := y)
    (algebra_dgPoint ((ofReductionPoint X.obj).obj c))
    (eqToHom (congrArg nerveEquiv (classicalPoints_dgPoint ((ofReductionPoint X.obj).obj c))) ≫ m)
  exact connective_valueTuple_of_edge F hM e₂ (connective_valueTuple_of_edge F hM e₁ hz)

end SatakeTheory

end

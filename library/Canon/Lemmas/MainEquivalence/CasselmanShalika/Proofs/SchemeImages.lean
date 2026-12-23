import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekGerbe
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.BoundedConvolution

/-!
# Images of crystals in smooth separated schemes

The affine opens of a smooth separated scheme are charts with smooth fibre products.  So crystals
with unit values on smooth affine schemes have universal arrows to inverse image along maps to the
scheme: their `!` images.

## Main results

* `SatakeTheory.MainEquivalence.OpenPoint.exists_smooth`: affine opens are charts.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrow_deRhamMap_scheme`: `!` images.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh sheafPullback underlyingPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SSet (hoObj)
open SSet.Truncated (HomotopyCategory)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

section Charts

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}

variable (Y) in
/-- The points of a scheme that are affine opens. -/
abbrev OpenPoint : Type (u + 1) :=
  {a : (schemePointsPrestack Y).obj // IsOpenImmersion a.2.left}

/-- **Affine opens are charts**: affine schemes over a scheme map to them near each point. -/
theorem OpenPoint.exists_smooth (x : (schemePointsPrestack Y).obj)
    (p : PrimeSpectrum ((schemePointsPrestack Y).p.obj x)) :
    ∃ (a : OpenPoint Y) (b : (schemePointsPrestack Y).obj) (m : x ⟶ b), Nonempty (a.1 ⟶ b) ∧
      ((schemePointsPrestack Y).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((schemePointsPrestack Y).p.map m).hom.toRingHom) := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  obtain ⟨A, j, hj, hp⟩ := ClassicalLanglands.exists_algSpec_openImmersion Y (x.2.left p)
  obtain ⟨_, ⟨g, rfl⟩, hg, hU⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens
    (R := (schemePointsPrestack Y).p.obj x)).exists_subset_of_mem_open
      (u := x.2.left ⁻¹' Set.range j.left) hp (hj.isOpen_range.preimage x.2.left.continuous)
  obtain ⟨b, m, e, hm, hs, hp⟩ := CoarseFunctor.Joint.exists_away x hg
  have hu : IsUnit (((schemePointsPrestack Y).p.map m).hom g) := by
    rw [hm]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map e.hom.hom
  obtain ⟨t, ht⟩ := exists_factor_of_isOpenImmersion j b.2 (by
    rintro _ ⟨q, rfl⟩
    rw [← show (algSpec (CommRingCat.of k)).map m.1.op ≫ x.2 = b.2 from m.2]
    exact hU fun h => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu))
  obtain ⟨t, rfl⟩ := (algSpec (CommRingCat.of k)).map_surjective t
  exact ⟨⟨⟨A, j⟩, hj⟩, b, m, ⟨⟨t.unop, ht⟩⟩, hs, hp⟩

/-- Affine opens of smooth schemes are smooth. -/
theorem OpenPoint.smooth [Smooth Y.hom] (a : OpenPoint Y) :
    Algebra.Smooth k ((schemePointsPrestack Y).p.obj a.1) := by
  obtain ⟨⟨A, j⟩, hj⟩ := a
  exact smooth_of_isOpenImmersion (A := A) j

/-- Affine opens of a smooth separated scheme have smooth coproducts with smooth points. -/
theorem OpenPoint.exists_coproduct [Smooth Y.hom] [IsSeparated Y.hom] (a : OpenPoint Y)
    (b : (schemePointsPrestack Y).obj) (hb : Algebra.Smooth k ((schemePointsPrestack Y).p.obj b)) :
    ∃ (c : (schemePointsPrestack Y).obj) (m : a.1 ⟶ c) (n : b ⟶ c),
      Algebra.Smooth k ((schemePointsPrestack Y).p.obj c) ∧
        ((schemePointsPrestack Y).p.map n).hom.toRingHom.Smooth ∧
        ∀ {y : (schemePointsPrestack Y).obj} (f : a.1 ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y,
          m ≫ t = f ∧ n ≫ t = g := by
  have := a.smooth
  obtain ⟨c, m, n, h, hc⟩ := hasAffineDiagonal_scheme a.1 b
  have := hc inferInstance inferInstance
  have ha : (schemePointsPrestack Y).HasInfinitesimalLifting a.1 := by
    obtain ⟨⟨A, j⟩, hj⟩ := a
    exact hasInfinitesimalLifting_of_isOpenImmersion (A := A) j
  have hn : ((schemePointsPrestack Y).p.map n).hom.toRingHom.Smooth :=
    CoarseFunctor.smooth_of_coproduct ha fun f g => (existsUnique_congr fun _ => and_comm).1 (h g f)
  exact ⟨c, m, n, smooth_of_smooth_map hn, hn, h⟩

end Charts

variable {k : Type u} [Field k] [CharZero k]

/-- Universal edges after an isomorphism of the source give universal arrows. -/
theorem exists_isUniversalArrowTo_of_isIso {P P' Q : Prestack k} {j : P' ⟶ P} [IsIso j] {f : P ⟶ Q}
    {f' : P' ⟶ Q} (hf : j ≫ f = f') {M : (QCoh P : SSet.{u + 1}) _⦋0⦌}
    (h : ∃ (B : (QCoh Q : SSet.{u + 1}) _⦋0⦌) (u : SSet.Edge ((underlyingPullback j).app _ M)
      ((underlyingPullback f').app _ B)), InfinityCat.IsUniversalArrow (underlyingPullback f') u) :
    ∃ (N : Prestack.qcohHo.obj (op Q)) (η : hoObj M ⟶ (sheafPullback f).obj N),
      (sheafPullback f).IsUniversalArrowTo η := by
  subst hf
  obtain ⟨B, u, hu⟩ := h
  have := (Prestack.isStableCategory_qcoh P').quasicategory
  have := (Prestack.isStableCategory_qcoh Q).quasicategory
  have hu' : (sheafPullback (j ≫ f)).IsUniversalArrowTo
      (M := (hoObj ((underlyingPullback j).app _ M) : Prestack.qcohHo.obj (op P'))) (N := hoObj B)
      (HomotopyCategory.homMk u.toTruncated) := fun W => by
    obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective W
    exact InfinityCat.IsUniversalArrow.bijective_homMk hu v
  have := Prestack.isEquivalence_sheafPullback_of_isIso j
  let e : sheafPullback f ⋙ sheafPullback j ≅ 𝟭 _ ⋙ sheafPullback (j ≫ f) :=
    eqToIso (Prestack.sheafPullback_comp _ _).symm
  exact ⟨_, Functor.IsUniversalArrowTo.exists_of_equivalence
    (G := sheafPullback f) (K := sheafPullback j) (U := 𝟭 _) (M := hoObj M) e (Iso.refl _) hu'⟩

/-- **Crystals with unit values on smooth affine schemes have `!` images** in smooth separated
schemes. -/
theorem exists_isUniversalArrow_deRhamMap_scheme {Y : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] [IsSeparated Y.hom] {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    (h : (ofFunctor (coyoneda.obj (op A))).toBasedCategory ⥤ᵇ
      (schemePointsPrestack Y).toBasedCategory)
    {M : (QCoh (ofFunctor (coyoneda.obj (op A))).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : HasUnitValues M) :
    ∃ (N : Prestack.qcohHo.obj (op (schemePointsPrestack Y).deRham))
      (η : hoObj M ⟶ (sheafPullback (deRhamMap h)).obj N),
      (sheafPullback (deRhamMap h)).IsUniversalArrowTo η :=
  let j := ofFunctorMap (k := k) (coyonedaIsoSchemePoints A).inv
  have : IsIso (deRhamMap (k := k) j) :=
    inferInstanceAs (IsIso ((functorDeRham k).map (coyonedaIsoSchemePoints A).inv))
  exists_isUniversalArrowTo_of_isIso (k := k)
    (LanglandsTheory.Hecke.deRhamMap_comp (k := k) j h).symm
    (exists_isUniversalArrow_deRhamMap_of_charts (k := k) (schemePointsPrestack Y)
      (Λ := OpenPoint Y) Subtype.val OpenPoint.exists_smooth OpenPoint.smooth
      OpenPoint.exists_coproduct
      (𝟙 ((algSpec (CommRingCat.of k)).obj (op A))) (j.comp h)
      (hasUnitValues_underlyingPullback (deRhamMap (k := k) j) hM))

end SatakeTheory.MainEquivalence

end

import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.InverseExponential
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.NaturalChartArrows
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.NaturalCoefficients
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.NaturalSliceArrows
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceCoordinates

/-!
# Coefficients on charts, naturally

The coefficient of half-twisted crystals on the bundles with fixed torus bundle, twisted by an
exponential crystal, may be corepresented by an object.  On a chart of the gerbe around an atlas of
these bundles on which the character is linear, the arrows from this object to a crystal are those
from a Koszul complex to the complex of the crystal, naturally in the crystal.

## Main results

* `SatakeTheory.Transforms.haveSameArrows_translate`: translates of crystals on a chart.
* `SatakeTheory.CoarseFunctor.haveSameArrows_inverseExponential`: arrows from the inverse of an
  exponential crystal.
* `SatakeTheory.CoarseFunctor.haveSameArrows_chart`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement Simplicial SSet BunUnipotent
  SatakeTheory.CoarseFunctor
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (QCoh structureSheaf underlyingPullback isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)
open SatakeTheory.CoarseFunctor.Joint (derivedPullback chartComplex chartRestriction toComplex)
open SatakeTheory.MainEquivalence (onGerbe)
open scoped ModuleCat

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj}
  [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w)

/-- **Arrows to translates on a chart.** -/
theorem haveSameArrows_translate {C : Type*} [Category* C] [HasShift C ℤ]
    {O : C ⥤ StableHomotopy (isStableCategory_qcoh Y.deRham)} [O.CommShift ℤ] {y : C}
    {x : StableHomotopy (isStableCategory_qcoh X.deRham)} {a : ℤ}
    (h : HaveSameArrows (𝟭 C) y (O ⋙ StableHomotopy.map (isStableCategory_qcoh _)
      (isStableCategory_qcoh _) (underlyingPullback (deRhamMap f)) ⋙ chartRestriction w)
        (((chartRestriction w).obj x)⟦a⟧)) (j : ℤ) :
    HaveSameArrows (shiftFunctor C j) y (O ⋙ chartComplex b ⋙ derivedPullback (imageMap f m).hom)
      (((chartComplex w).obj x)⟦a - j⟧) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh X.deRham)
    (preservesSmallColimits_underlyingPullback_field (deRhamMap f))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨s⟩ := Joint.nonempty_toComplex_shift_iso w ((chartRestriction w).obj x) (a - j)
  exact (h.translate j).trans (((haveSameArrows_chartComplex f m _).precomp O).trans
    (.of_iso (.refl _) ((toComplex w).mapIso ((shiftFunctorAdd' _ a (-j) (a - j) rfl).symm.app _) ≪≫
      s)))

end SatakeTheory.Transforms

namespace SatakeTheory.CoarseFunctor

/-- The derivative of a linear form. -/
private theorem deriv_neg_sum {k A : Type*} [Field k] [CommRing A] [Algebra k A] {m n : ℕ}
    (c' : CoordinateSystem k A (Fin m)) {i : Fin m} {s : Fin n} {y : Fin n → A}
    (h : ∀ j, c'.deriv i (y j) = if j = s then 1 else 0) (c : Fin n → k) :
    c'.deriv i (-∑ j, c j • y j) = -algebraMap k A (c s) := by
  rw [map_neg, map_sum, Algebra.algebraMap_eq_smul_one]
  refine congrArg Neg.neg ((Finset.sum_congr rfl fun j _ => ((c'.deriv i).map_smul _ _).trans
    (congrArg (c j • ·) (h j))).trans ?_)
  simp

section Slice

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {b : Y.obj} {n : ℕ}
  (S : SliceChart Y b n) {c : Fin n → k}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Arrows on a chart around an affine space.** -/
theorem haveSameArrows_sliceChart {A : Type u} [CommRing A] [Algebra k A] {m : ℕ}
    {σ : Fin m ↪o Fin n} (hσ : ∀ i, i ∈ Set.range σ ↔ 0 < S.weight i)
    {f : Y.p.obj S.point →ₐ[k] A} (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span (S.coordinates.coord '' {i | S.weight i ≤ 0}))
    {c' : CoordinateSystem k A (Fin m)} (hc' : ∀ i, c'.coord i = f (S.coordinates.coord (σ i)))
    {E : ModuleCat.{u} (differentialOperators k A)} {g : E}
    (hg : ∀ x : E, ∃! r : A, mulOperator (k := k) r • g = x)
    (hE : ∀ i, c'.derivOperator i • g = algebraMap k (differentialOperators k A) (c (σ i)) • g)
    {j q : ℤ} (hq : q + n = j + (Finset.univ.filter fun l => 0 < S.weight l).card) :
    haveI := S.smooth
    HaveSameArrows (derivedPullback f) (((singleFunctor _ 0).obj E)⟦j⟧) (𝟭 _)
      ((Koszul.freeObject (sliceOperator S.coordinates {l | 0 < S.weight l} c)
        (commute_sliceOperator _ c))⟦q⟧) := by
  have := S.smooth
  have hσ' : Set.range σ = {l | 0 < S.weight l} := Set.ext hσ
  have hm : (Finset.univ.filter fun l => 0 < S.weight l).card = m := by
    rw [← Finset.card_fin m, ← Finset.card_map σ.toEmbedding]
    congr 1
    ext i
    simpa using (hσ i).symm
  rw [← hσ', show q = j + m - n by omega]
  refine haveSameArrows_derivedPullback S.coordinates hf (hker.trans ?_) hc' hg hE j
  rw [hσ']
  congr 2
  exact Set.ext fun i => (not_lt (a := 0) (b := S.weight i)).symm

variable {X : ClassicalPrestack k} {Φ : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {a : X.obj}
  (S : SliceChart Y (Φ.obj a) n) {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e) {ψ : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  (hψ : lineValue ψ a =
    -∑ j, c j • algebraIso Φ a ((Y.p.map S.slice).hom (S.coordinates.coord j)))
  {x : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
  (hx : IsTensorWith x (SSet.const ((underlyingPullback (deRhamMap ψ)).app _ e) :
      Δ[0] ⟶ QCoh X.deRham) (SSet.const (structureSheaf X.deRham)))

include he hψ hx in
/-- **Arrows from the inverse of an exponential crystal** on a chart. -/
theorem haveSameArrows_inverseExponential [Algebra.Smooth k (X.p.obj a)] {j q : ℤ}
    (hq : q + n = j + (Finset.univ.filter fun l => 0 < S.weight l).card) :
    haveI := S.smooth
    HaveSameArrows (derivedPullback (imageMap Φ S.slice).hom) (((chartComplex a).obj (hoObj x))⟦j⟧)
      (𝟭 _) ((Koszul.freeObject (sliceOperator S.coordinates {l | 0 < S.weight l} c)
        (commute_sliceOperator _ c))⟦q⟧) := by
  have := S.smooth
  obtain ⟨m, σ, e₀, hσ, he₀⟩ := S.exists_sliceCoordinates
  let c' := CoordinateSystem.ofMvPolynomial (e₀.trans (algebraIso Φ a))
  obtain ⟨E, g, ⟨ε⟩, hg, hE⟩ := Joint.exists_inverseExponentialModule he ψ hx a c'
  refine (HaveSameArrows.of_iso (.refl _) ((shiftFunctor _ j).mapIso ε)).trans
    (haveSameArrows_sliceChart S hσ (c' := c') ?_ ?_ (fun i => ?_) hg (fun i => ?_) hq)
  · exact (algebraIso Φ a).surjective.comp S.surjective_slice
  · exact (RingHom.ker_comp_of_injective (Y.p.map S.slice).hom.toRingHom
      (f := (algebraIso Φ a).toRingEquiv.toRingHom) (algebraIso Φ a).injective).trans S.ker_slice
  · exact congrArg (algebraIso Φ a) (he₀ i)
  · have h1 (j : Fin n) : c'.deriv i (algebraIso Φ a ((Y.p.map S.slice).hom
        (S.coordinates.coord j))) = if j = σ i then 1 else 0 := by
      by_cases hj : j ∈ Set.range σ
      · obtain ⟨j, rfl⟩ := hj
        refine (congrArg (c'.deriv i ∘ algebraIso Φ a) (he₀ j).symm).trans
          ((c'.deriv_coord i j).trans ?_)
        simp only [σ.injective.eq_iff, eq_comm]
      · have h2 : (Y.p.map S.slice).hom (S.coordinates.coord j) = 0 :=
          S.ker_slice.ge (Ideal.subset_span ⟨j, not_lt.1 (mt (hσ j).2 hj), rfl⟩)
        rw [if_neg (by rintro rfl; exact hj ⟨i, rfl⟩), h2, map_zero, map_zero]
    have h2 : c'.deriv i (lineValue ψ a) = -algebraMap k _ (c (σ i)) :=
      (congrArg (c'.deriv i) hψ).trans (deriv_neg_sum c' h1 c)
    rw [hE, h2, map_neg, neg_smul, neg_neg]
    exact congrArg (· • g) (mulOperator.commutes (c (σ i)))

end Slice

section Chart

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {L : StackLine (bunStack X (hopfGroup k H))}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F)))
  {ψ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e) {m : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
      (deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i)))
    ((underlyingPullback (deRhamMap ψ)).app _ e) m coeff)
  {N n : ℕ} {a₀ : BunUnipotentPoint P X F}
  (ha₀ : ∀ a : BunUnipotentPoint P X F, ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
    (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
      ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
        ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
  (S : SliceChart (squareRootGerbe L)
    ((rootSection (bunUnipotentToBunGroup P X F) i).obj a₀) n) {c : Fin n → k}
  (hψ : lineValue ψ a₀ =
    -∑ j, c j • ((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord j))

include hG he hcoeff ha₀ hψ

/-- **The coefficient on a chart around an atlas**, naturally in the crystal. -/
theorem haveSameArrows_chart {y : HoHalfTwisted L}
    (hy : Nonempty (coyoneda.obj (.op y) ≅ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff ⋙
          coyoneda.obj (.op (unitObject (Prestack.point k))))) {j q : ℤ}
    (hq : q + j + m + n = (Finset.univ.filter fun l => 0 < S.weight l).card) :
    haveI := S.smooth
    HaveSameArrows (shiftFunctor (HoHalfTwisted L) j) y (onGerbe L ⋙ chartComplex S.point)
      ((Koszul.freeObject (sliceOperator S.coordinates {l | 0 < S.weight l} c)
        (commute_sliceOperator _ c))⟦q⟧) := by
  have := S.smooth
  let Φ := rootSection (bunUnipotentToBunGroup P X F) i
  obtain ⟨m', σ, e₀, -⟩ := S.exists_sliceCoordinates
  let τ : MvPolynomial (Fin m') k ≃ₐ[k] (bunUnipotentStack P X F).p.obj a₀ :=
    e₀.trans (algebraIso Φ a₀)
  have : Algebra.Smooth k (MvPolynomial (Fin m') k) := {}
  have : Algebra.Smooth k ((bunUnipotentStack P X F).p.obj a₀) := .of_equiv τ
  obtain ⟨x, hx, h⟩ := exists_haveSameArrows_coefficient hG (deRhamMap Φ) he
    (deRhamMap ψ) hcoeff (CommAlgCat.isoMk τ.symm) ha₀
  let : (onGerbe L).CommShift ℤ := (StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (squareRootGerbe L).deRham)
      (preservesSmallColimits_halfTwisted_ι L)).choose
  have h1 := Transforms.haveSameArrows_translate Φ S.slice (O := onGerbe L)
    ((HaveSameArrows.of_coyoneda hy.some).trans h) j
  have h2 := (haveSameArrows_inverseExponential S he hψ hx (j := -m - j) (q := q)
    (by omega)).precomp (onGerbe L ⋙ chartComplex S.point)
  exact (h1.trans (.of_iso (Functor.associator _ _ _).symm (.refl _))).trans
    (h2.trans (.of_iso (Functor.rightUnitor _) (.refl _)))

end Chart

end SatakeTheory.CoarseFunctor

end

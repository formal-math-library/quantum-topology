import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.DeRhamProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ProductDimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RetractProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SliceProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValueBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalBasis

/-!
# Bounds of the values of kernels at charts of the stack of bundles

Let `F` and `G` be maps from a stack `W` to the gerbe of square roots over the stack of bundles,
where smooth coverings of the points have a property over which `F` becomes a product with `Y`, and
let kernels on `W` come from crystals on `Y` with one bound at smooth charts.  Then their values on
a summand of the value of the left adjoint of restriction to a chart have one bound at each chart.

## Main results

* `SatakeTheory.CoarseFunctor.exists_forall_chartsVanish_of_coordinates`: charts with coordinates are
  enough;
* `SatakeTheory.CoarseFunctor.exists_forall_chartsVanish_kernels`: the bound.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsTheory
open DerivedGeometry.Prestack (QCoh sheafPullback sheafClass pullbackClass)
open LanglandsSpectral (sliceMap sliceTotal)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)
open SatakeTheory.CoarseFunctor.Presentation (exists_finset_coordinates)

namespace SatakeTheory.CoarseFunctor

/-- Maps out of a summand of the value of a left adjoint are seen on its argument. -/
theorem injective_of_retract {C D : Type*} [Category* C] [Category* D] {S : C ⥤ D} {M : D} {P Q : C}
    {w : M ⟶ S.obj Q} (hw : S.IsUniversalArrowTo w) (σ : Retract P Q) (X : C) :
    Function.Injective fun φ : P ⟶ X => (w ≫ S.map σ.r) ≫ S.map φ := fun φ ψ h => by
  have h' : σ.r ≫ φ = σ.r ≫ ψ := (hw X).1 (by simpa using h)
  simpa using congrArg (σ.i ≫ ·) h'

/-- A family of crystals has one bound at a chart if it has one at each localisation of the chart
with coordinates. -/
theorem exists_forall_chartsVanish_of_coordinates {k : Type u} [Field k] [CharZero k]
    {V : ClassicalPrestack k} {t : V.obj} [Algebra.Smooth k (V.p.obj t)]
    (ht : V.HasInfinitesimalLifting t) {Q : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌ → Prop}
    (h : ∀ t' : V.obj, Algebra.Smooth k (V.p.obj t') →
      (∃ n, Nonempty (CoordinateSystem k (V.p.obj t') (Fin n))) → V.HasInfinitesimalLifting t' →
        ∃ c : ℤ, ∀ N, Q N → ∀ n, c < n →
          ChartsVanish (X := pointSpec t') ((pointRestriction V t').app _ N) n) :
    ∃ c : ℤ, ∀ N, Q N → ∀ n, c < n →
      ChartsVanish (X := pointSpec t) ((pointRestriction V t).app _ N) n := by
  obtain ⟨s, hs, hcoord⟩ := exists_finset_coordinates (k := k) (A := V.p.obj t) (V.p.obj t)
  choose t' m e hm using fun f : V.p.obj t => V.exists_lift_iso t
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (V.p.obj t) (Localization.Away f)))
  have hc (f : s) : ∃ c : ℤ, ∀ N, Q N → ∀ n, c < n →
      ChartsVanish (X := pointSpec (t' f)) ((pointRestriction V (t' f)).app _ N) n := by
    have : Algebra.Smooth (V.p.obj t) (Localization.Away f.1) := inferInstance
    have : Algebra.Smooth k (Localization.Away f.1) := .comp k (V.p.obj t) _
    obtain ⟨⟨n, ⟨x⟩⟩, -⟩ := hcoord f f.2 (Localization.Away f.1)
    exact h (t' f) (.of_equiv (CommAlgCat.algEquivOfIso (e f)))
      ⟨n, x.nonempty_of_algEquiv (CommAlgCat.algEquivOfIso (e f))⟩ (ht.away (m f) f.1 (e f) (hm f))
  choose c hc using hc
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, fun N hN n hn => chartsVanish_pointRestriction_of_away hs fun f hf =>
    ⟨t' f, m f, e f, hm f, hc ⟨f, hf⟩ N hN n ((hb ⟨⟨f, hf⟩, rfl⟩).trans_lt hn)⟩⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {W Y : ClassicalPrestack k} (hY : HasIsomorphismAlgebras Y)
  {F G : W.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  (hZ : ∀ s t : (squareRootGerbe L).obj, Algebra.FiniteType k ((squareRootGerbe L).p.obj s) →
    Algebra.FiniteType k ((squareRootGerbe L).p.obj t) → Nonempty (AffineStages (sliceTotal
      ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) t)))
  {D : ObjectProperty (squareRootGerbe L).obj}
  (hD : ∀ {s s' : (squareRootGerbe L).obj}, (s ⟶ s') → D s → D s')
  (hcov : ∀ s : (squareRootGerbe L).obj, ∃ (s' : (squareRootGerbe L).obj) (m : s ⟶ s'),
    ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
        D s')
  {J : Type*} {K : J → (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
  {S : J → (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} {a : ℤ} (hS : ∀ v, HasChartBound Y a (S v))
  (hT : ∀ s, D s → ∃ T : (sliceTotal F s).toBasedCategory ⥤ᵇ Y.toBasedCategory,
    IsPointEquivalence (prodLift (sliceMap F s) T) ∧
      ∀ v, pullbackClass (deRhamMap (elementsProj W _)) (sheafClass (K v)) =
        pullbackClass (deRhamMap T) (sheafClass (S v)))

include hG hY hZ hD hcov hS hT in
/-- **Values of kernels with one bound on summands from one chart** have one bound on each chart. -/
theorem exists_forall_chartsVanish_kernels {s t : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj s)]
    {M : (QCoh (schemeDeRham (pointSpec s)) : SSet.{u + 1}) _⦋0⦌}
    (hM : SSet.IsCardinalCompact.{u} Cardinal.aleph0 M)
    {B : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {e : SSet.Edge M ((pointRestriction (squareRootGerbe L) s).app _ B)}
    (he : IsUniversalArrow (pointRestriction (squareRootGerbe L) s) e)
    {A : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (ρ : Retract (hoObj A) (hoObj B)) [Algebra.Smooth k ((squareRootGerbe L).p.obj t)]
    (ht : (squareRootGerbe L).HasInfinitesimalLifting t) :
    ∃ c : ℤ, ∀ N, (∃ v P, ∃ η : hoObj P ⟶ (sheafPullback (deRhamMap G)).obj (hoObj N),
      (sheafPullback (deRhamMap G)).IsUniversalArrowTo η ∧
        sheafClass P = sheafClass (K v) * pullbackClass (deRhamMap F) (sheafClass A)) →
      ∀ n, c < n → ChartsVanish (X := pointSpec t)
        ((pointRestriction (squareRootGerbe L) t).app _ N) n := by
  obtain ⟨Λ, b, R, hR, hRD, hb, hpair, hsm⟩ := exists_charts_of_cover hG L hD hcov
  obtain ⟨s', m, hm, hm', hs'⟩ := hcov s
  have := smooth_of_hom m hm
  obtain ⟨T, hT₁, hT₂⟩ := hT s' hs'
  obtain ⟨r, hr⟩ := exists_slicePoint_of_product hT₁
  refine exists_forall_chartsVanish_of_coordinates ht fun t _ ⟨n, ⟨x⟩⟩ ht => ?_
  have ht' := exists_smooth_coproduct_of_lifting hG L ht
  obtain ⟨Z⟩ := hZ s t inferInstance inferInstance
  obtain ⟨Z'⟩ := hZ s' t inferInstance inferInstance
  obtain ⟨d, hd⟩ := exists_forall_hasChartBound_of_cover F hY G ht' m hm hm' Z' T
    fun b w hb hb' _ => hr b w hb hb'
  obtain ⟨c, hc⟩ := exists_forall_chartsVanish_value F G x ht' Z hM
  refine ⟨a + d + c, fun N ⟨v, P, η, hη, hP⟩ n hn => ?_⟩
  obtain ⟨M', Q, w, hw, hM', hQ⟩ := exists_universal_sliceProduct F b (fun x _ => hb x) s hR hpair
    hsm (fun b hb => by
      obtain ⟨T, h₁, h₂⟩ := hT b (hRD _ hb)
      exact ⟨deRhamMap T, h₁.isPointwiseEquivalence_lift, h₂ v⟩) he
  rw [Prestack.pullbackClass_sheafClass] at hP hQ
  obtain ⟨σ⟩ := nonempty_retract_of_sheafClass_eq_mul hP hQ (ρ.map (sheafPullback (deRhamMap F)))
  exact hc (hd (hS v) (hT₂ v)) hM' (injective_of_retract hw σ) hη n (by lia)

end SatakeTheory.CoarseFunctor

end

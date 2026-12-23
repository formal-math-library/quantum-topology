import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.StageCovers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.TensorBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.UnionVanishing

/-!
# Bounds of values on charts

Let `F` and `G` be the maps of a Hecke stack `W` to the stack of bundles `V`, and let `N` be the
value of a kernel `K` on `W` on a crystal on `V` that comes from a compact crystal on a smooth chart
`s`.  Let the fibre product of `s` with a smooth chart `t` be an increasing union of affine parts.
Then the restriction of `N` to `t` has no homology in high degrees, and how high depends only on the
bound of `K` at the smooth charts of the fibre product.

## Main results

* `SatakeTheory.CoarseFunctor.exists_forall_chartsVanish_value`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsTheory
open DerivedGeometry.Prestack (QCoh sheafPullback underlyingPullback sheafClass pullbackClass)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)
open LanglandsSpectral (sliceMap sliceTotal)

namespace SatakeTheory.CoarseFunctor

/-- The spectrum of a smooth algebra. -/
abbrev smoothSpec {k : Type u} [Field k] (R : CommAlgCat.{u} k) [Algebra.Smooth k R] :
    (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨specOver R, HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R)))),
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {V W : ClassicalPrestack k}
  (F G : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {s t : V.obj}

/-- The slice of `G` at `t` on the slice of `F` at `s`, mapped to the latter. -/
abbrev fromDoubleSlice (s t : V.obj) :
    (sliceTotal ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) t).toBasedCategory ⥤ᵇ
      (sliceTotal F s).toBasedCategory :=
  elementsProj (sliceTotal F s) _

variable [Algebra.Smooth k (V.p.obj s)] [Algebra.Smooth k (V.p.obj t)] {n : ℕ}
  (c : CoordinateSystem k (V.p.obj t) (Fin n))
  (ht : ∀ q : V.obj, ∃ (c : V.obj) (m : q ⟶ c) (n : t ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : V.obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g)
  (Z : AffineStages (sliceTotal ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) t))
  {M : (QCoh (schemePointsPrestack (pointSpec s)).deRham : SSet.{u + 1}) _⦋0⦌}
  (hM : SSet.IsCardinalCompact.{u} Cardinal.aleph0 M)

include ht hM c Z in
/-- **Values of kernels with one bound have one bound on charts.** -/
theorem exists_forall_chartsVanish_value :
    ∃ m : ℤ, ∀ {a : ℤ} {K P : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
      {M' : (QCoh (sliceTotal F s).deRham : SSet.{u + 1}) _⦋0⦌}
      {N : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
      {w : hoObj M' ⟶ (sheafPullback (deRhamMap (elementsProj W _))).obj (hoObj P)}
      {η : hoObj P ⟶ (sheafPullback (deRhamMap G)).obj (hoObj N)},
      HasChartBound _ a ((underlyingPullback
        (deRhamMap (fromDoubleSlice F G s t) ≫ deRhamMap (elementsProj W _))).app _ K) →
      sheafClass M' = pullbackClass (deRhamMap (elementsProj W _)) (sheafClass K) *
        pullbackClass (deRhamMap ((sliceMap F s).comp (chartToScheme V s))) (sheafClass M) →
      (∀ X, Function.Injective fun φ : hoObj P ⟶ X =>
        w ≫ (sheafPullback (deRhamMap (elementsProj W _))).map φ) →
      (sheafPullback (deRhamMap G)).IsUniversalArrowTo η →
      ∀ i, a + m ≤ i → ChartsVanish (X := pointSpec t) ((pointRestriction V t).app _ N) i := by
  obtain ⟨m, hm⟩ := exists_hasChartBound_mul (X := smoothSpec (V.p.obj s)) hM
  choose Φ hΦ hff using Z.exists_cover
  have := Z.finiteType_point
  refine ⟨m + 3, fun {a K P M' N w η} hK hM' hw hη i hi =>
    chartsVanish_of_subsingleton_hom (X := smoothSpec (V.p.obj t)) (b := a + m + 3)
      (fun I hI => subsingleton_hom_pointRestriction ht _ G hw hη ?_) (by lia)⟩
  let e := deRhamMap (fromDoubleSlice F G s t)
  refine subsingleton_hom_of_pieces hff Z.cutOut hΦ Z.exists_mem_part Z.part_subset Z.off_subset c _
    (K := (underlyingPullback e).app _ M') (hm (e ≫ deRhamMap ((sliceMap F s).comp
      (chartToScheme V s))) hK ?_) hI (by lia)
  rw [← Prestack.pullbackClass_sheafClass, hM', map_mul, ← Prestack.pullbackClass_sheafClass,
    ← Prestack.pullbackClass_pullbackClass, ← Prestack.pullbackClass_pullbackClass]

end SatakeTheory.CoarseFunctor

end

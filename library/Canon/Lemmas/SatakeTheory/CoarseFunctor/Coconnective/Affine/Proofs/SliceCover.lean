import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.AffineStages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SliceBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.TupleLevels
import Canon.Lemmas.SatakeTheory.Values.Proofs.SmoothLifts
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Slices over a cover of a chart

Let `F` be a map of prestacks in groupoids to `V`, and `m : s ⟶ s'` a smooth cover of a point of
`V`.  The slice of `F` at `s'` covers the slice at `s` smooth locally, so bounds at smooth charts
can be checked on it.  This serves for kernels `K` on the source of `F` that come from a prestack
`Y` only over `s'`: their inverse images on the fibre product of `s` with a further chart have the
bounds at smooth charts of a crystal on `Y`, up to a constant.

## Main definitions and results

* `SatakeTheory.sliceSource`: the map of slices along a map of points.
* `SatakeTheory.liftsSmoothLocally_sliceSource`
* `SatakeTheory.exists_forall_hasChartBound_of_cover`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (elementsProj deRhamMap)
open LanglandsSpectral (sliceTotal)
open scoped TensorProduct

namespace SatakeTheory

/-- Smooth maps have smooth base changes, which reach the primes over those reached. -/
theorem exists_smooth_square {k : Type u} [CommRing k] {R A B : CommAlgCat.{u} k} (f : R ⟶ A)
    (g : R ⟶ B) (hg : g.hom.toRingHom.Smooth) {p : PrimeSpectrum A}
    (hp : PrimeSpectrum.comap f.hom.toRingHom p ∈
      Set.range (PrimeSpectrum.comap g.hom.toRingHom)) :
    ∃ (C : CommAlgCat.{u} k) (i : A ⟶ C) (j : B ⟶ C), f ≫ i = g ≫ j ∧
      i.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap i.hom.toRingHom) := by
  let := f.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun r => (g.hom.commutes r).symm
  have : Algebra.Smooth R B := RingHom.smooth_algebraMap.1 hg
  obtain ⟨q, hq⟩ := hp
  obtain ⟨z, hz, -⟩ := AlgebraicGeometry.exists_prime_tensorProduct (R := R) p q hq.symm
  refine ⟨CommAlgCat.of k (A ⊗[R] B), CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft),
    CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k), ?_, ?_, z, hz⟩
  · ext r
    exact ((Algebra.TensorProduct.includeLeft (R := R) (S := R)).commutes r).trans
      (Algebra.TensorProduct.includeRight.commutes r).symm
  · exact RingHom.smooth_algebraMap.2 (inferInstanceAs (Algebra.Smooth A (A ⊗[R] B)))

variable {k : Type u} [Field k] {W' W V : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- Slices at the target of a map of points map to those at its source. -/
def sliceSource {s s' : V.obj} (m : s ⟶ s') :
    (sliceTotal F s').toBasedCategory ⥤ᵇ (sliceTotal F s).toBasedCategory where
  toFunctor := CategoryOfElements.map (Functor.whiskerLeft F.toFunctor (coyoneda.map m.op))
  w := rfl

/-- Points lift smooth locally to the slice at a smooth cover. -/
theorem liftsSmoothLocally_sliceSource {s s' : V.obj} (m : s ⟶ s')
    (hm : (V.p.map m).hom.toRingHom.Smooth)
    (hs : Function.Surjective (PrimeSpectrum.comap (V.p.map m).hom.toRingHom)) :
    LiftsSmoothLocally (sliceSource F m) := by
  rintro ⟨w, f⟩ - (p : PrimeSpectrum (W.p.obj w))
  change s ⟶ F.obj w at f
  obtain ⟨C, i, j, hij, hi, hp⟩ := exists_smooth_square (V.p.map f ≫ eqToHom (F.w_obj w))
    (V.p.map m) hm (p := p) (hs _)
  obtain ⟨w', n, e, hn⟩ := exists_pushforward w i
  have hn' : W.p.map n = i ≫ e.inv := (Iso.eq_comp_inv _).2 hn
  have hF : V.p.map (F.map n) = eqToHom (F.w_obj w) ≫ W.p.map n ≫ eqToHom (F.w_obj w').symm :=
    Functor.congr_hom F.w n
  obtain ⟨χ, ⟨-, hχ⟩, -⟩ := V.existsUnique_factor m (f ≫ F.map n)
    (j ≫ e.inv ≫ eqToHom (F.w_obj w').symm) (by
      rw [V.p.map_comp, hF, hn', ← reassoc_of% hij]
      simp)
  refine ⟨⟨w', χ⟩, CategoryOfElements.homMk _ _ n hχ.symm, ?_, ?_⟩
  · change (W.p.map n).hom.toRingHom.Smooth
    rw [hn']
    exact hi.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e.symm).bijective)
  · obtain ⟨q, rfl⟩ := hp
    refine ⟨PrimeSpectrum.comap e.hom.hom.toRingHom q, ?_⟩
    change PrimeSpectrum.comap (W.p.map n).hom.toRingHom _ = _
    rw [← hn]
    rfl

/-- Points lift smooth locally on slices if they do on the sources. -/
theorem LiftsSmoothLocally.sliceChange {T : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (h : LiftsSmoothLocally T) (b : V.obj) :
    LiftsSmoothLocally (CoarseFunctor.sliceChange F T b) := by
  rintro ⟨w, f⟩ hw p
  obtain ⟨w', m, hm, hp⟩ := h w hw p
  exact ⟨⟨w', f ≫ F.map m⟩, CategoryOfElements.homMk _ _ m rfl, hm, hp⟩

variable [CharZero k] [IsAlgClosed k] {Y : ClassicalPrestack k} (hY : HasIsomorphismAlgebras Y)
  (G : W.toBasedCategory ⥤ᵇ V.toBasedCategory) {s s' t : V.obj} [Algebra.FiniteType k (V.p.obj t)]
  (ht : ∀ q : V.obj, ∃ (c : V.obj) (m : q ⟶ c) (n : t ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
    ∀ {y : V.obj} (f : q ⟶ y) (g : t ⟶ y), ∃! s : c ⟶ y, m ≫ s = f ∧ n ≫ s = g)
  (m : s ⟶ s') (hm : (V.p.map m).hom.toRingHom.Smooth)
  (hs : Function.Surjective (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))
  (Z : CoarseFunctor.AffineStages
    (sliceTotal ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s'))).comp G) t))
  (T : (sliceTotal F s').toBasedCategory ⥤ᵇ Y.toBasedCategory) {r : ℕ}
  (hT : ∀ (b : Y.obj) (w : (sliceTotal F s').obj), IsDomain (Y.p.obj b) →
    Algebra.FiniteType k (Y.p.obj b) → IsField ((sliceTotal F s').p.obj w) →
      Nonempty (b ⟶ T.obj w) → ∃ w' : (sliceTotal F s').obj,
        Algebra.FiniteType k ((sliceTotal F s').p.obj w') ∧
          ringKrullDim ((sliceTotal F s').p.obj w') ≤ ringKrullDim (Y.p.obj b) + r ∧
            Nonempty (w' ⟶ w))

include hY ht hm hs Z hT in
/-- **Chart bounds of kernels on the fibre product of two charts**, when the kernels come from a
prestack `Y` over a smooth cover of one of the charts. -/
theorem exists_forall_hasChartBound_of_cover :
    ∃ d : ℕ, ∀ {a : ℤ} {S : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
      {K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}, HasChartBound Y a S →
      Prestack.pullbackClass (deRhamMap (elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s'))))
          (Prestack.sheafClass K) =
        Prestack.pullbackClass (deRhamMap T) (Prestack.sheafClass S) →
      HasChartBound (sliceTotal ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) t)
        (a + d) ((Prestack.underlyingPullback (deRhamMap (elementsProj (sliceTotal F s) _) ≫
          deRhamMap (elementsProj W _))).app _ K) := by
  have hred {R : Type u} [CommRing R] (h : IsDomain R) : IsReduced R := inferInstance
  have hfield {R : Type u} [CommRing R] (h : IsField R) : IsReduced R := hred h.isDomain
  obtain ⟨d, hd⟩ := exists_forall_hasChartBound_slice hY
    ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s'))).comp G) ht T hT
    fun φ χ ha _ hb _ hz _ _ => Z.exists_common_source φ χ (hred ha) (hred hb) (hfield hz)
  refine ⟨d, fun {a S K} hS hK e z hz n hn => ?_⟩
  let Φ := CoarseFunctor.sliceChange
    ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) (sliceSource F m) t
  let e₀ := elementsProj (sliceTotal F s')
    (((elementsProj W _).comp G).toFunctor ⋙ coyoneda.obj (op t))
  have hL : HasChartBound _ (a + d)
      ((Prestack.underlyingPullback (deRhamMap e₀ ≫ deRhamMap (elementsProj W _))).app _ K) := by
    have h := congrArg (Prestack.pullbackClass (deRhamMap e₀)) hK
    rw [Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass,
      Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass] at h
    obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 h
    exact (hd a S hS).of_retract (Retract.ofIso i)
  refine ((liftsSmoothLocally_sliceSource F m hm hs).sliceChange
    ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) t).valueVanishes (s := a + d)
      ?_ hz hn
  rw [Prestack.underlyingPullback_underlyingPullback]
  exact hL

end SatakeTheory

end

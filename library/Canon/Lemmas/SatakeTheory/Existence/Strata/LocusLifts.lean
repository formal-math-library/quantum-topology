import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube
import Canon.Lemmas.SatakeTheory.OneLabel.FibreEquivalence

/-!
# Equivalences onto a part of a prestack lift to left fibrations

Let a map of prestacks be covered by a map of left fibrations over its source and its target that is
a weak equivalence on fibres.  Then the second map is equivalent to the base change of the first.
If the first is an equivalence onto the part over a set of points, the base change is an equivalence
onto the part over the preimage of the set.

## Main results

* `SatakeTheory.exists_pullback_of_fibres`: equivalences to the base change.
* `SatakeTheory.exists_isPointwiseEquivalence_of_isPullback`: equivalences onto a part.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A B A' B' : Prestack k} {S : Set (B.points _⦋0⦌)}
  (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S) {h : A ⟶ B} {w : A ⟶ subprestack B hS}
  {v : B' ⟶ B} {u : A' ⟶ A} {h' : A' ⟶ B'} {P : SSet.{u + 1}} {d : P ⟶ A.points}
  {m : P ⟶ B'.points} {c : A'.points ⟶ P}

/-- A map of left fibrations that is a weak equivalence on fibres is an equivalence to the base
change. -/
theorem exists_pullback_of_fibres (hv : leftFibrations (Hom.points v))
    (hu : leftFibrations (Hom.points u)) (sq : IsPullback d m (Hom.points h) (Hom.points v))
    (hcd : c ≫ d = Hom.points u) (hcm : c ≫ m = Hom.points h')
    (hc : ∀ y, HigherCat.IsWeakEquivalence (pullbackFibreMap c hcd (SSet.const (X := Δ[0]) y))) :
    ∃ (D : Prestack k) (d' : D ⟶ A) (m' : D ⟶ B') (c' : A' ⟶ D),
      IsPullback (Hom.points d') (Hom.points m') (Hom.points h) (Hom.points v) ∧
        IsPointwiseEquivalence c' ∧ c' ≫ d' = u ∧ c' ≫ m' = h' := by
  have hd : leftFibrations d :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq.flip hv
  let D : Prestack k := ⟨Over.mk (d ≫ A.proj), leftHornInclusions.rlp.comp_mem _ _ hd A.2⟩
  have hm : m ≫ B'.proj = d ≫ A.proj := by
    rw [← Hom.points_proj v, ← Hom.points_proj h, ← Category.assoc, ← sq.w, Category.assoc]
  let c' : A' ⟶ D := ObjectProperty.homMk (Over.homMk c (by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.proj) hcd).trans
      (Hom.points_proj u))))
  exact ⟨D, ObjectProperty.homMk (Over.homMk d rfl), ObjectProperty.homMk (Over.homMk m hm), c', sq,
    OneLabel.isWeakEquivalence_fibre_comp hu hd hcd hc (Hom.points_proj u).symm rfl
      (Hom.points_proj c'), ObjectProperty.hom_ext _ (Over.OverMorphism.ext hcd),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hcm)⟩

/-- **Equivalences onto a part lift to base changes** along left fibrations. -/
theorem exists_isPointwiseEquivalence_of_isPullback (hw : IsPointwiseEquivalence w)
    (hwh : w ≫ subprestackMap B hS = h) (hv : leftFibrations (Hom.points v)) {D : Prestack k}
    {d : D ⟶ A} {m : D ⟶ B'}
    (sq : IsPullback (Hom.points d) (Hom.points m) (Hom.points h) (Hom.points v)) :
    ∃ φ : D ⟶ subprestack B' (subprestack.preimage_closed hS v), IsPointwiseEquivalence φ ∧
      φ ≫ subprestackMap _ _ = m := by
  have sq' := subprestack.isPullback_map hS v
  have hdm : (Hom.points d ≫ w.hom.left) ≫ (subprestackMap B hS).hom.left =
      Hom.points m ≫ v.hom.left :=
    (Category.assoc _ _ _).trans
      ((congrArg (Hom.points d ≫ ·) (fibreProduct.left_congr hwh)).trans sq.w)
  let φ : D ⟶ subprestack B' (subprestack.preimage_closed hS v) :=
    ObjectProperty.homMk (Over.homMk (sq'.lift _ _ hdm) (by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ B'.proj) (sq'.lift_snd _ _ _)).trans (Hom.points_proj m))))
  refine ⟨φ, ?_, ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq'.lift_snd _ _ _))⟩
  refine isPointwiseEquivalence_baseChange hw (a := d) (b := subprestack.map hS v _ _)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq'.flip hv) ?_
  refine IsPullback.of_bot ?_ (sq'.lift_fst _ _ _).symm sq'
  rw [show φ.hom.left ≫ (subprestackMap B' _).hom.left = m.hom.left from sq'.lift_snd _ _ _,
    show w.hom.left ≫ (subprestackMap B hS).hom.left = h.hom.left from fibreProduct.left_congr hwh]
  exact sq

end SatakeTheory

end

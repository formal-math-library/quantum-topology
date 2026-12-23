import Canon.Lemmas.CategoryTheory.PositivitySpan
import Canon.Lemmas.StableHomotopy.EquivariantColimit
import Canon.Lemmas.StableHomotopy.SignLoopFunctor

/-!
# Colimits of sequences of spans of spectra

A sequence of spans `X k` of `ℤ/2`-spectra and a compatible family of maps from their positive
spectra to a spectrum `P` have a colimit: the span with positive spectrum `P` whose other two
spectra are the colimits. It is functorial.

## Main definitions

* `GSpectrum.colimitMap`: the map of the colimits of a map of sequences of naive `G`-spectra.
* `GSpectrum.colimitSpan`: the colimit of a sequence of spans.
* `GSpectrum.toColimitSpan`: the map from the first span.
* `GSpectrum.colimitSpanMap`: the map of the colimits of a map of sequences of spans.

## Main statements

* `GSpectrum.toColimitSpan_comp_map`: the map from the first span is natural.
-/

open CategoryTheory

noncomputable section

namespace GSpectrum

section

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  {F F' : ℕ → GSpectrum.{u} G} {f : ∀ m, F m ⟶ F (m + 1)} {f' : ∀ m, F' m ⟶ F' (m + 1)}

/-- The map of the colimits of a map of sequences. -/
def colimitMap (u : ∀ m, F m ⟶ F' m) (hu : ∀ m, f m ≫ u (m + 1) = u m ≫ f' m) :
    colimit F f ⟶ colimit F' f' :=
  colimitDesc F f (fun m => u m ≫ colimitIncl F' f' m) fun m => by
    rw [← Category.assoc, hu, Category.assoc, colimitIncl_comp]

/-- A square of maps out of colimits commutes when it does on the sequences. -/
theorem comp_eq_colimitMap_comp {Y Y' : GSpectrum.{u} G} {ψ : colimit F f ⟶ Y} {φ : Y ⟶ Y'}
    {ψ' : colimit F' f' ⟶ Y'} {u : ∀ m, F m ⟶ F' m} {hu : ∀ m, f m ≫ u (m + 1) = u m ≫ f' m}
    (h : ∀ m, (colimitIncl F f m ≫ ψ) ≫ φ = u m ≫ colimitIncl F' f' m ≫ ψ') :
    ψ ≫ φ = colimitMap u hu ≫ ψ' :=
  colimit_hom_ext F f fun m => by
    rw [← Category.assoc, h, ← Category.assoc, ← Category.assoc]
    rfl

end

section

variable (X : ℕ → PositivitySpan signLoopFunctor) (f : ∀ k, X k ⟶ X (k + 1))
  {P : SequentialSpectrum.{0}} (j : ∀ k, (X k).positive ⟶ P)
  (hj : ∀ k, (f k).boundary ≫ (X (k + 1)).proj ≫ signLoopFunctor.map (j (k + 1)) =
    (X k).proj ≫ signLoopFunctor.map (j k))

/-- The colimit of a sequence of spans, with a given positive spectrum. -/
def colimitSpan : PositivitySpan signLoopFunctor where
  bulk := colimit (fun k => (X k).bulk) fun k => (f k).bulk
  boundary := colimit (fun k => (X k).boundary) fun k => (f k).boundary
  positive := P
  incl := colimitMap (fun k => (X k).incl) fun k => (f k).incl_comm.symm
  proj := colimitDesc _ _ (fun k => (X k).proj ≫ signLoopFunctor.map (j k)) hj

/-- The map from the first span to the colimit. -/
def toColimitSpan : X 0 ⟶ colimitSpan X f j hj where
  bulk := colimitIncl (fun k => (X k).bulk) (fun k => (f k).bulk) 0
  boundary := colimitIncl (fun k => (X k).boundary) (fun k => (f k).boundary) 0
  positive := j 0
  incl_comm := rfl
  proj_comm := rfl

end

variable {X X' : ℕ → PositivitySpan signLoopFunctor} {f : ∀ k, X k ⟶ X (k + 1)}
  {f' : ∀ k, X' k ⟶ X' (k + 1)} {P P' : SequentialSpectrum.{0}} {j : ∀ k, (X k).positive ⟶ P}
  {j' : ∀ k, (X' k).positive ⟶ P'}
  (hj : ∀ k, (f k).boundary ≫ (X (k + 1)).proj ≫ signLoopFunctor.map (j (k + 1)) =
    (X k).proj ≫ signLoopFunctor.map (j k))
  (hj' : ∀ k, (f' k).boundary ≫ (X' (k + 1)).proj ≫ signLoopFunctor.map (j' (k + 1)) =
    (X' k).proj ≫ signLoopFunctor.map (j' k))
  (u : ∀ k, X k ⟶ X' k) (hu : ∀ k, f k ≫ u (k + 1) = u k ≫ f' k) (p : P ⟶ P')
  (hp : ∀ k, j k ≫ p = (u k).positive ≫ j' k)

/-- The map of the colimits of a map of sequences of spans. -/
def colimitSpanMap : colimitSpan X f j hj ⟶ colimitSpan X' f' j' hj' where
  bulk := colimitMap (fun k => (u k).bulk) fun k => congrArg PositivitySpan.Hom.bulk (hu k)
  boundary := colimitMap (fun k => (u k).boundary) fun k =>
    congrArg PositivitySpan.Hom.boundary (hu k)
  positive := p
  incl_comm := comp_eq_colimitMap_comp fun k =>
    congrArg (· ≫ colimitIncl _ (fun k => (f' k).bulk) k) (u k).incl_comm
  proj_comm := comp_eq_colimitMap_comp fun k => by
    have h : (X k).proj ≫ signLoopFunctor.map (j k) ≫ signLoopFunctor.map p =
        (u k).boundary ≫ (X' k).proj ≫ signLoopFunctor.map (j' k) := by
      rw [← Functor.map_comp, hp, Functor.map_comp, PositivitySpan.Hom.proj_comm_assoc]
    exact (Category.assoc _ _ _).trans h

/-- The map from the first span is natural. -/
theorem toColimitSpan_comp_map : toColimitSpan X f j hj ≫ colimitSpanMap hj hj' u hu p hp =
    u 0 ≫ toColimitSpan X' f' j' hj' :=
  PositivitySpan.Hom.ext rfl rfl (hp 0)

end GSpectrum

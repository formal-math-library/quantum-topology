import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SliceCentre
import Canon.MainEquivalence.TorsorPoint

/-!
# Charts whose slice is a disjoint union of translates

Let `T` be a map of prestacks in groupoids that forgets a central group, with translations over the
target. A chart `c` is split if the points with a map from `T c` to their value are covered by the
translates of `c`, these are disjoint, and each is a pseudo-torsor point: a torsor over the points
that it reaches.

## Main definitions

* `SatakeTheory.MainEquivalence.translatedPoint`: the translates of a point.
* `SatakeTheory.MainEquivalence.IsSplitChart`: split charts.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open LanglandsSpectral (sliceTotal)
open ComplementaryLemmas

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W V : ClassicalPrestack k}
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {Γ : Type*} [Group Γ] {ρ : Γ →* W.baseCenter}
  (hρ : ∀ z b, T.map ((ρ z).1.app b) = 𝟙 (T.obj b)) {Ξ : Type*}
  {t : Ξ → W.toBasedCategory ⥤ᵇ W.toBasedCategory} (θ : ∀ ξ, T ⟶ (t ξ).comp T)

/-- The translate of a point, as a point of the slice. -/
def translatedPoint (c : W.obj) (ξ : Ξ) : (sliceTotal T (T.obj c)).obj :=
  ⟨(t ξ).obj c, (θ ξ).toNatTrans.app c⟩

/-- The slice at the value of `c` is the disjoint union of the translates of `c`. -/
structure IsSplitChart (c : W.obj) : Prop where
  hasSmoothElements : HasSmoothElements (coyoneda.obj (op (T.obj c)))
  isPseudoTorsorPoint (ξ : Ξ) :
    IsPseudoTorsorPoint (sliceCentre T ρ hρ (T.obj c)) (translatedPoint θ c ξ)
  subsingleton {ξ ξ' : Ξ} (h : ξ ≠ ξ') {x : (sliceTotal T (T.obj c)).obj} :
    (translatedPoint θ c ξ ⟶ x) → (translatedPoint θ c ξ' ⟶ x) →
      Subsingleton ((sliceTotal T (T.obj c)).p.obj x)
  exists_smooth (x : (sliceTotal T (T.obj c)).obj) :
    IsReduced ((sliceTotal T (T.obj c)).p.obj x) →
    ∀ p : PrimeSpectrum ((sliceTotal T (T.obj c)).p.obj x), ∃ (ξ : Ξ)
      (y : (sliceTotal T (T.obj c)).obj) (m : x ⟶ y), Nonempty (translatedPoint θ c ξ ⟶ y) ∧
        ((sliceTotal T (T.obj c)).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((sliceTotal T (T.obj c)).p.map m).hom.toRingHom)

end SatakeTheory.MainEquivalence

end

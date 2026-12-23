import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements

/-!
# Crystals on an affine line that vanish off the zero section

The affine line over a prestack in groupoids consists of its points with an element of their
algebras.  By Kashiwara's theorem a crystal on it that vanishes where the element is a unit is
determined by its pullback to the zero section.

## Main definitions and results

* `SatakeTheory.MainEquivalence.offZeroSection`: the points at which the coordinate is a unit.
* `SatakeTheory.MainEquivalence.nonempty_iso_of_zeroSection`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (T : ClassicalPrestack k)

/-- The points of the affine line over a prestack in groupoids at which the coordinate is a unit. -/
def offZeroSection : Set (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))).obj :=
  {a | IsUnit (M := T.p.obj a.1) a.2}

/-- The zero section of the affine line over a prestack in groupoids is cut out. -/
theorem cutOut_zeroSection :
    CutOut (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k)))
      {a | a.2 = (0 : T.p.obj a.1)} (offZeroSection T) := fun a _ => by
  let x : T.p.obj a.1 := a.2
  refine ⟨({x} : Finset (T.p.obj a.1)), fun b φ _ => ?_⟩
  let y : T.p.obj b.1 := b.2
  have h : (T.p.map φ.1).hom x = y := φ.2
  change (y = 0 ↔ ∀ z ∈ ({x} : Finset (T.p.obj a.1)), (T.p.map φ.1).hom z = 0) ∧
    (IsUnit y ↔ Ideal.span ((T.p.map φ.1).hom '' ({x} : Finset (T.p.obj a.1))) = ⊤)
  simp [h, Ideal.span_singleton_eq_top]

variable [CharZero k]

/-- **Crystals on an affine line that vanish off the zero section** are determined by their
pullbacks to it. -/
theorem nonempty_iso_of_zeroSection
    {M N : StableHomotopy (isStableCategory_qcoh
      (elementsPrestack T (T.p ⋙ forget (CommAlgCat.{u} k))).deRham)}
    (hM : ZeroOver (offZeroSection T) M) (hN : ZeroOver (offZeroSection T) N)
    (e : (pullbackCrystals (elementsConstant T 0)).obj M ≅
      (pullbackCrystals (elementsConstant T 0)).obj N) : Nonempty (M ≅ N) := by
  have h₀ (z : T.obj) : algebraMap k (T.p.obj z) 0 = 0 := map_zero _
  exact (cutOut_zeroSection T).nonempty_iso_of_zeroValues (elementsConstant T 0) (fun z _ => h₀ z)
    (fun z z' _ => ⟨fun f g h => congrArg Subtype.val h, fun g => ⟨g.1, rfl⟩⟩)
    (fun b hb _ => ⟨b.1, ⟨⟨𝟙 b.1, ((T.p.map (𝟙 b.1)).hom.commutes 0).trans
      ((h₀ b.1).trans hb.symm)⟩⟩⟩)
    (OneLabel.mem_zeroCrystals_iff.2 hM) (OneLabel.mem_zeroCrystals_iff.2 hN) e

end SatakeTheory.MainEquivalence

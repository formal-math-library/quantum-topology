/-
The coloured homology of the mirror image is dual, for the other direction of the differentials.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Lemmas.Diagram.Iso
import Canon.Models.FurtherTheory.CutCable.Mirror
import Canon.Models.FurtherNotions.ColouredMirror.DualHomology

/-!
# The coloured homology of the mirror image

With falling differentials the coloured complex has Cooper and Krushkal's projector in the boxes and
with rising ones Rozansky's.  Over a field the coloured homology of a diagram with rising
differentials is the dual of that of the mirror image with falling ones, in the opposite degrees.

## Main results

* `FurtherNotions.ColouredMirror.nonempty_colouredHomology_mirror`: this duality.
-/

namespace FurtherNotions

namespace ColouredMirror

open BarNatan CategoryTheory Diagram Diagram.PD FurtherTheory.CobordismDual FurtherTheory.CutCable
  Limits

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The crossings of the cable of the mirror image have the other signs. -/
theorem cableNum_mirror (m : P.Component → ℕ) :
    cableNumPositive P.mirror (mirrorOrientation o) m = cableNumNegative P o m ∧
      cableNumNegative P.mirror (mirrorOrientation o) m = cableNumPositive P o m := by
  have h : ∀ x : (P.cable m).Crossing,
      P.mirror.sign (mirrorOrientation o) (P.cableTriple m x).1 =
        -P.sign o (P.cableTriple m x).1 := fun x => mirror_sign P o _ rfl _
  constructor
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    exact (congrArg (· = 1) (h x)).to_iff.trans (neg_eq_iff_eq_neg)
  · refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    exact (congrArg (· = -1) (h x)).to_iff.trans neg_inj

/-- Every crossing of the cable is positive or negative. -/
theorem cableNum_add_eq (m : P.Component → ℕ) :
    cableNumPositive P o m + cableNumNegative P o m = (P.cable m).numCrossings := by
  have h : cableNumNegative P o m = (Finset.univ.filter fun x : (P.cable m).Crossing =>
      ¬ P.sign o (P.cableTriple m x).1 = 1).card :=
    congrArg Finset.card (Finset.filter_congr fun x _ => by
      rcases P.sign_eq_one_or o (P.cableTriple m x).1 with h | h <;> rw [h] <;> decide)
  rw [h, cableNumPositive, Finset.card_filter_add_card_filter_not]
  exact Fintype.card_fin _

/-- The homology of a complex of circles in equal degrees. -/
theorem nonempty_homology_fieldPart_congr {K : Type} [Field K] {c : ComplexShape ℤ}
    (L : HomologicalComplex (Mat_ (ShiftedDotted K 0)) c) {q q' r r' : ℤ} (hq : q = q')
    (hr : r = r') :
    Nonempty ((((fieldPart K q).mapHomologicalComplex c).obj L).homology r ≃ₗ[K]
      (((fieldPart K q').mapHomologicalComplex c).obj L).homology r') := by
  subst hq hr
  exact ⟨LinearEquiv.refl K _⟩

/-- **The two directions of the differentials**: over a field the coloured homology with rising
differentials, which has Rozansky's projectors, is the dual of that of the mirror image with falling
ones, which has Cooper and Krushkal's, in the opposite degrees. -/
theorem nonempty_colouredHomology_mirror (K : Type) [Field K]
    (hu : StepsByOne (ComplexShape.up ℤ)) (hd : StepsByOne (ComplexShape.down ℤ)) (i j : ℤ) :
    Nonempty (colouredHomology K e n hn cut hu i j ≃ₗ[K] Module.Dual K
      (colouredHomology (P := P.mirror) K e n hn (mirrorCut cut) hd (-i) (-j))) := by
  have : HasFiniteBiproducts (ModuleCat.{0} K) := Abelian.hasFiniteBiproducts
  let m := colourMult e n
  let p : ℤ := cableNumPositive P o m
  let q : ℤ := cableNumNegative P o m
  let N : ℤ := (P.cable m).numCrossings
  have hN : N = p + q :=
    (congrArg Nat.cast (cableNum_add_eq (o := o) m).symm).trans (Nat.cast_add _ _)
  have hup : (ComplexShape.up ℤ).next 0 = 1 := (ComplexShape.up ℤ).next_eq' (by simp)
  have hdown : (ComplexShape.down ℤ).next 0 = -1 := (ComplexShape.down ℤ).next_eq' (by simp)
  obtain ⟨E⟩ := nonempty_homotopyEquiv_dualComplex_mirror (R := K) e n hn cut hd hu
  obtain ⟨e₁⟩ := ShiftedDotted.nonempty_homology_lift_tqftPart_shiftedComplex (-N) (-N)
    (j - p + 2 * q - N) (colouredComplex K e n hn cut hu) (i + q - N)
  obtain ⟨e₂⟩ := nonempty_homology_dualComplex K
    (colouredComplex (P := P.mirror) K e n hn (mirrorCut cut) hd) (j - p + 2 * q - N) (i + q - N)
  obtain ⟨e₃⟩ := nonempty_homology_fieldPart_congr (colouredComplex K e n hn cut hu)
    (q := j - p + 2 * q) (q' := j - p + 2 * q - N - -N) (r := (ComplexShape.up ℤ).next 0 * (i + q))
    (r' := i + q - N - -N) (by ring) (by rw [hup]; ring)
  obtain ⟨e₄⟩ := nonempty_homology_fieldPart_congr
    (colouredComplex (P := P.mirror) K e n hn (mirrorCut cut) hd)
    (q := -(j - p + 2 * q - N)) (r := i + q - N)
    (q' := -j - (cableNumPositive P.mirror (mirrorOrientation o) m : ℤ) +
      2 * cableNumNegative P.mirror (mirrorOrientation o) m)
    (r' := (ComplexShape.down ℤ).next 0 *
      (-i + cableNumNegative P.mirror (mirrorOrientation o) m))
    (by rw [(cableNum_mirror (o := o) m).1, (cableNum_mirror (o := o) m).2]; linarith)
    (by rw [(cableNum_mirror (o := o) m).2, hdown]; linarith)
  exact ⟨e₃.trans (e₁.symm.toLinearEquiv.trans
    ((((fieldPart K (j - p + 2 * q - N)).mapHomotopyEquiv E).toHomologyIso
      (i + q - N)).symm.toLinearEquiv.trans (e₂.toLinearEquiv.trans e₄.symm.dualMap)))⟩

end ColouredMirror

end FurtherNotions

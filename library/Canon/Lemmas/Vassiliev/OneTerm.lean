/-
The one-term relation for curves: an isotopy invariant of order at most `k` vanishes on the
`k`-singular curves with an isolated chord.
-/
import Canon.Lemmas.Vassiliev.Split
import Canon.Lemmas.Vassiliev.SplitHeight

/-!
# The one-term relation for singular curves

Let `w` be a function of closed curves in `ℝ³` that is constant along smooth families of embedded
curves and whose alternating sums over unfoldings with more than `k` double points vanish.  If a
singular curve with `k` double points has an isolated chord, then the alternating sum of `w`
over the corners of every positive unfolding of the curve is zero:
`Vassiliev.cornerSum_eq_zero_of_isIsolatedChord`.

The proof: the value of `w` on the singular curve does not depend on the unfolding
(`Vassiliev.cornerSum_eq_singVal`) and not on the heights of the points of the curve over a regular
projection (`Vassiliev.singVal_add_height_eq`); for an isolated chord there is a height function
that puts the two lobes of the curve on the two sides of the horizontal plane through the double
point (`Vassiliev.exists_split_height`), and in that position the two resolutions of the double
point are isotopic (`Vassiliev.singVal_eq_zero_of_split`).
-/

open scoped ContDiff

namespace Vassiliev

variable {k : ℕ} {A : Type*}

/-- **The one-term relation for curves.**  An isotopy invariant of order at most `k` has
vanishing alternating sum over the corners of every positive unfolding of a singular curve with
`k` double points one of whose chords is isolated. -/
theorem cornerSum_eq_zero_of_isIsolatedChord [AddCommGroup A]
    {w : (ℝ → EuclideanSpace ℝ (Fin 3)) → A} (hw : IsIsotopyInvariant w) (hord : HasOrderLE k w)
    {a b : Fin k → ℝ} (hab : IsChordParams a b)
    {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {δ η : ℝ} (hX : IsPosUnfOn δ X a b)
    {j₀ : Fin k} (hj : IsIsolatedChord a b j₀) (hη : 0 < η) (hηδ : η < δ) :
    cornerSum w X η = 0 := by
  have hκ := hX.isSingCurve (hη.trans hηδ)
  rw [cornerSum_eq_singVal hw hX hη hηδ]
  obtain ⟨e, he1, he⟩ := exists_isRegularDir hκ
  obtain ⟨C, -, hC⟩ := exists_finset_crossings hκ he
  obtain ⟨ζ, hζ, hz, hda, hdb⟩ := exists_split_height hab hκ he1 he hj
  rw [← singVal_add_height_eq hw hord hab hκ he C hC hζ]
  exact singVal_eq_zero_of_split hw hab (hζ.isSingCurve hκ he) j₀ he1 hz hda hdb

end Vassiliev

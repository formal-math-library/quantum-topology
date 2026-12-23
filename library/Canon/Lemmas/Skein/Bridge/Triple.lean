/-
A skein triple of tangles from three tangles which differ in a box.
-/
import Canon.Skein.TangleRelations

/-!
# A skein triple of tangles from its sets

Three stated boundary tangles form a skein triple for an oriented ball `ψ` as soon as, for some
set `Q` containing the image of the standard ball, the first meets `Q` in the standard crossing
of ribbons of `ψ`, and the other two are the first with its part in `Q` replaced by the two
standard smoothings of `ψ`.  The set `Q` is a box of another chart in the application: the
comparison of the skein relation of flat bands with the skein relation of upright ribbons.

## Main statement

* `Skein.StatedTangle.isSkeinTriple_of_box`: the criterion.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {L : Type*}

/-- **A skein triple from its sets.**  Let `ψ` be an oriented ball of the thickened surface and
`Q` a set containing the image of the standard ball.  If the two ribbons of the standard
crossing of `ψ` are pieces of bands of the tangle `Tp` run through lengthwise, `Tp` meets `Q` in
the standard crossing of ribbons of `ψ`, the tangles `TA` and `TB` are `Tp` with its part in `Q`
replaced by the standard `A`-smoothing and by the standard `B`-smoothing of `ψ`, and the three
tangles have the same ends with the same labels, then they form a skein triple. -/
theorem StatedTangle.isSkeinTriple_of_box {o : Manifold.Orientation I S}
    {Tp TA TB : StatedTangle I X L} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψ : IsOrientedBall (thickenedOrientation o) ψ) {Q : Set (S × ℝ)}
    (hQ : ψ '' standardBall ⊆ Q)
    (hstrips : ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a ∧ Tp.1.1 = bandSystemSet c a ∧
      (IsCrossStrip c ψ overRibbon ∨ IsArcCrossStrip a ψ overRibbon) ∧
      (IsCrossStrip c ψ underRibbon ∨ IsArcCrossStrip a ψ underRibbon))
    (hp : Tp.1.1 ∩ Q = ψ '' (ribbonCrossing ∩ standardBall))
    (hA : TA.1.1 = Tp.1.1 \ Q ∪ ψ '' (ribbonASmoothing ∩ standardBall))
    (hB : TB.1.1 = Tp.1.1 \ Q ∪ ψ '' (ribbonBSmoothing ∩ standardBall))
    (hsA : Tp.1.2 = TA.1.2) (hsB : Tp.1.2 = TB.1.2) : StatedTangle.IsSkeinTriple o Tp TA TB := by
  have hsub : ∀ C : Set (EuclideanSpace ℝ (Fin 3)), ψ '' (C ∩ standardBall) ⊆ ψ '' standardBall :=
    fun C => image_mono inter_subset_right
  -- the part of a smoothing in the ball
  have hinter : ∀ (T : Set (S × ℝ)) (C : Set (EuclideanSpace ℝ (Fin 3))),
      T = Tp.1.1 \ Q ∪ ψ '' (C ∩ standardBall) →
      T ∩ ψ '' standardBall = ψ '' (C ∩ standardBall) := by
    intro T C hT
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      rw [hT] at hx
      rcases hx with hx | hx
      · exact absurd (hQ hxb) hx.2
      · exact hx
    · intro hx
      exact ⟨hT ▸ Or.inr hx, hsub C hx⟩
  -- the part of a smoothing off the ball
  have hdiff : ∀ (T : Set (S × ℝ)) (C : Set (EuclideanSpace ℝ (Fin 3))),
      T = Tp.1.1 \ Q ∪ ψ '' (C ∩ standardBall) →
      Tp.1.1 \ ψ '' standardBall = T \ ψ '' standardBall := by
    intro T C hT
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      refine ⟨hT ▸ Or.inl ⟨hx, fun hxQ => hxb ?_⟩, hxb⟩
      have h1 : x ∈ Tp.1.1 ∩ Q := ⟨hx, hxQ⟩
      rw [hp] at h1
      exact hsub _ h1
    · rintro ⟨hx, hxb⟩
      rw [hT] at hx
      rcases hx with hx | hx
      · exact ⟨hx.1, hxb⟩
      · exact absurd (hsub C hx) hxb
  refine ⟨ψ, hψ, hstrips, ?_, hinter _ _ hA, hinter _ _ hB, hdiff _ _ hA, hdiff _ _ hB, hsA, hsB⟩
  ext x
  constructor
  · rintro ⟨hx, hxb⟩
    have h1 : x ∈ Tp.1.1 ∩ Q := ⟨hx, hQ hxb⟩
    rwa [hp] at h1
  · intro hx
    have h1 : x ∈ Tp.1.1 ∩ Q := hp ▸ hx
    exact ⟨h1.1, hsub _ hx⟩

end Skein

import Canon.Skein.Module

/-!
# A crossing and its smoothings form a skein triple

* `Skein.Fibred.isSkeinTriple_of_smoothings`: the three framed links of a crossing in standard
  position and of its two smoothings form a skein triple.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The three framed links of a crossing in standard position and of its two smoothings form a
skein triple. -/
theorem isSkeinTriple_of_smoothings {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hover : IsCrossStrip b φ overStrip)
    (hunder : IsCrossStrip b φ underStrip)
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {Lp L0 Li : FramedLink I M} (hLp : (Lp : Set M) = bandSet b)
    (h0 : (L0 : Set M) = (bandSet b \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall))
    (hi : (Li : Set M) = (bandSet b \ φ '' standardBall) ∪ φ '' (inftySmoothing ∩ standardBall)) :
    IsSkeinTriple o Lp L0 Li := by
  have hsub : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), φ '' (T ∩ standardBall) ⊆ φ '' standardBall :=
    fun T => image_mono inter_subset_right
  refine ⟨φ, hφ, ⟨n, b, hb, hLp, hover, hunder⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLp, hinter]
  · rw [h0, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 (hsub _)]
  · rw [hi, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 (hsub _)]
  · rw [hLp, h0, union_sdiff_distrib, sdiff_sdiff, union_self, sdiff_eq_empty.2 (hsub _),
      union_empty]
  · rw [hLp, hi, union_sdiff_distrib, sdiff_sdiff, union_self, sdiff_eq_empty.2 (hsub _),
      union_empty]

end Skein.Fibred

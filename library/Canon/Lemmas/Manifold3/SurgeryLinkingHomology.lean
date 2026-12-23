/-
The first homology of a surgery on a knot of the 3-sphere, through the linking number of the
knot with the parallel of the tube.
-/
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The first homology of a surgery on a knot, by the linking number

For a tube `T` of a knot of the 3-sphere that preserves the standard orientation, the framing of
the tube is the linking number `f` of the knot with the parallel of the tube.  So the first
homology of the manifold obtained by the surgery with coefficient `p / q` along `T` is cyclic of
order `|p + q f|`.  For the coefficient `0 / 1`, the surgery on the knot framed by the parallel,
the order is `|f|`.

## Main results

* `Manifold3.IsOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber`:
  the abelianised fundamental group of the surgery with coefficient `p / q` is cyclic of order
  `|p + q f|`.
* `Manifold3.IsSurgeryMap.nonempty_abelianization_mulEquiv_zmod`: for a surgery map with
  coefficient `0 / 1` it is cyclic of order `|f|`.
* `Manifold3.IsSurgeryMap.eq_one_or_eq_neg_one_of_simplyConnectedSpace`: if the result is simply
  connected, then `f = ± 1`.
-/

open scoped Manifold ContDiff
open Metric

universe u

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}

/-- **The first homology of a surgery on a knot of the 3-sphere, by the linking number.**  Let
`M` be obtained from the 3-sphere, with its standard orientation, by oriented Dehn surgery with
coefficient `p / q` along a tube `T` of a knot, and let `f` be the linking number of the knot
with the parallel of the tube.  Then the abelianised fundamental group of `M`, at any base
point, is cyclic of order `|p + q f|`, and infinite cyclic when `p + q f = 0`. -/
theorem IsOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod (p 0 + q 0 * (T.corePair 0).sphereLinkingNumber 0 1).natAbs)) := by
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := hs.2.1
  have hk : T.HasFraming 0 ((T.corePair 0).sphereLinkingNumber 0 1) :=
    (T.abelianization_eq_meridian_zpow_iff_of_frameDet_pos 0
      ((Knot.Tube.preservesOrientation_sphere_iff T).1 hT 0 (0, 0)) (T.parallelLoop 0)
      (T.meridianLoop 0) (fun _ => rfl) (fun _ => rfl) _).2 rfl
  exact hs.nonempty_abelianization_mulEquiv_zmod hk x

/-- **The first homology of the surgery on a framed knot.**  Let the map `g` exhibit `M` as the
result of the surgery on the 3-sphere along the tube `T` of a knot with coefficient `0 / 1`, the
surgery on the knot framed by the parallel of the tube, and let `f` be the linking number of the
knot with this parallel.  Then the abelianised fundamental group of `M`, at any base point, is
cyclic of order `|f|`, and infinite cyclic when `f = 0`. -/
theorem IsSurgeryMap.nonempty_abelianization_mulEquiv_zmod
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oM g) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs)) := by
  have h := hg.isOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
  have e : (0 : Fin 1 → ℤ) 0 + (1 : Fin 1 → ℤ) 0 * (T.corePair 0).sphereLinkingNumber 0 1 =
      (T.corePair 0).sphereLinkingNumber 0 1 := by
    simp
  rw [e] at h
  exact h

/-- **A surgery on a framed knot that gives a simply connected manifold has framing `± 1`.**
If the map `g` exhibits a simply connected manifold as the result of the surgery on the 3-sphere
along the tube `T` of a knot with coefficient `0 / 1`, then the linking number of the knot with
the parallel of the tube is `1` or `-1`. -/
theorem IsSurgeryMap.eq_one_or_eq_neg_one_of_simplyConnectedSpace [SimplyConnectedSpace M]
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oM g) :
    (T.corePair 0).sphereLinkingNumber 0 1 = 1 ∨ (T.corePair 0).sphereLinkingNumber 0 1 = -1 := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨E⟩ := hg.nonempty_abelianization_mulEquiv_zmod x
  have : Subsingleton (Abelianization (FundamentalGroup M x)) :=
    (QuotientGroup.mk_surjective (s := commutator (FundamentalGroup M x))).subsingleton
  have h1 : Subsingleton (ZMod ((T.corePair 0).sphereLinkingNumber 0 1).natAbs) :=
    (E.toEquiv.trans Multiplicative.toAdd).symm.subsingleton
  rw [ZMod.subsingleton_iff, Int.natAbs_eq_iff] at h1
  exact h1

end Manifold3

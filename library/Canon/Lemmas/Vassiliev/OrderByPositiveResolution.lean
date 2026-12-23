/-
The modules of Vassiliev invariants of links in Euclidean 3-space, by positive resolutions.
-/
import Canon.Vassiliev.Symbol
import Canon.Lemmas.Vassiliev.SignedResolution

/-!
# Vassiliev invariants by positive resolutions

The module `Vassiliev.invariantsOfOrderLE` is defined with all complete resolutions of singular
links, whichever of the two crossings at a double point is called the first. In `ℝ³` the positive
resolutions are enough: a complete resolution is a positive one with the two crossings exchanged
at some double points, and this changes the alternating sum by a sign.

## Main results

* `Vassiliev.mem_invariantsOfOrderLE_iff_forall_isPositiveResolution`: the elements of the module
  of invariants of order at most `d`, in terms of positive resolutions.
-/

open scoped Manifold

namespace Vassiliev

open Knot

/-- A function of links with `n` components in `ℝ³` lies in the module of the Vassiliev
invariants of order at most `d` exactly when it takes the same value on isotopic links and its
alternating sum vanishes over every positive complete resolution of every singular link with more
than `d` double points. -/
theorem mem_invariantsOfOrderLE_iff_forall_isPositiveResolution {R : Type*} [CommRing R]
    {n d : ℕ} {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R} :
    v ∈ invariantsOfOrderLE R n d ↔
      (∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' → v L = v L') ∧
      ∀ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) n k)
        (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        d < k → K.IsPositiveResolution T →
        ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  refine (Link.isVassilievOfOrderLE_iff_forall_pos d v).trans ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k K T hk ⟨F, hF, hpos, hT⟩ => h2 k K F T hk hF hpos hT⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k K F T hk hF hpos hT => h2 k K T hk ⟨F, hF, hpos, hT⟩⟩

end Vassiliev

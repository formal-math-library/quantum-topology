/-
The alternating sum of an isotopy invariant over a complete resolution of a singular knot.
-/
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.SingularValue
import Canon.Lemmas.Vassiliev.SignedResolution

/-!
# The alternating sum over a resolution does not depend on the resolution

For a function `v` of knots in `ℝ³` that is invariant under isotopy and a singular knot `K`,

* two positive complete resolutions of `K` give the same alternating sum of `v`
  (`Vassiliev.sum_eq_of_isPositiveResolution`): both are the alternating sum over the corners of
  a positive unfolding of the singular curve of `K`, which depends on the curve only;
* the alternating sums of `v` over two complete resolutions of `K`, positive or not, vanish
  together (`Vassiliev.sum_resolution_eq_zero_of_sum_resolution_eq_zero`): a complete resolution
  becomes positive after exchanging the names of the two resolutions at some double points,
  which changes the alternating sum by a sign.

So the extension of an isotopy invariant to singular knots by the Vassiliev skein relation is
well defined, and up to sign it may be computed on any complete resolution.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot

variable {A : Type*} [AddCommGroup A] {k : ℕ}

/-- Two positive complete resolutions of a singular knot in `ℝ³` give the same alternating sum
of every function of knots that is invariant under isotopy. -/
theorem sum_eq_of_isPositiveResolution
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    {T T' : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (hT' : K.IsPositiveResolution T')
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L') :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      ∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T' ε) := by
  obtain ⟨X, hX, hX0, hXT⟩ := exists_isPosUnfOn_of_isPositiveResolution K T hT 2
  obtain ⟨X', hX', hX0', hXT'⟩ := exists_isPosUnfOn_of_isPositiveResolution K T' hT' 2
  rw [sum_eq_cornerSum_curveVal v T hXT, sum_eq_cornerSum_curveVal v T' hXT']
  exact cornerSum_eq_of_isPosUnfOn (isIsotopyInvariant_curveVal hv) hX hX'
    (hX0.trans hX0'.symm) one_pos one_lt_two one_pos one_lt_two

/-- The alternating sums of a function of knots that is invariant under isotopy over two
complete resolutions of a singular knot in `ℝ³` vanish together. -/
theorem sum_resolution_eq_zero_of_sum_resolution_eq_zero
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    {T T' : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsUnsignedResolution T) (hT' : K.IsUnsignedResolution T')
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L')
    (h : ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0) :
    ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T' ε) = 0 := by
  obtain ⟨σ, F, hF, hpos, hc⟩ := hT.exists_xor_pos
  have hσ : K.IsPositiveResolution fun ε => T fun j => xor (σ j) (ε j) := ⟨F, hF, hpos, hc⟩
  have h0 : ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      v (T fun j => xor (σ j) (ε j)) = 0 := by
    rw [Cube.sum_xor (fun ε => v (T ε)) σ, h, smul_zero]
  refine hT'.sum_eq_zero_of_forall_pos v fun F' T'' hF' hpos' hc' => ?_
  rw [← h0]
  exact sum_eq_of_isPositiveResolution K ⟨F', hF', hpos', hc'⟩ hσ v hv

end Vassiliev

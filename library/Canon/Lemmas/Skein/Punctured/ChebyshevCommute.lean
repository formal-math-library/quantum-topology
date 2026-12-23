/-
Chebyshev-threaded curves of the once-punctured torus commute, up to a sign, with the curves
crossing them once.
-/
import Canon.Lemmas.Skein.Punctured.ChebyshevProduct
import Canon.Lemmas.Algebra.CyclicTripleCommute

/-!
# Transparency of Chebyshev-threaded curves of the once-punctured torus

Let the inclusion of the once-punctured torus into the torus carry the orientation to the
standard one, let `u`, `v` be two slopes with `det (u, v) = 1`, and write `a`, `b`, `c` for the
classes of the curves of slopes `u`, `v`, `u + v` in the skein algebra at the parameter `ξ`.  If
`ξ⁴` is a primitive `N`-th root of unity, `N ≥ 1`, then `ξ^(2N)` is a sign and
`T_N (a) b = ξ^(2N) b T_N (a)`, `T_N (a) c = ξ^(2N) c T_N (a)`: the curve `a` threaded with the
Chebyshev polynomial `T_N` passes through the curves that cross it once at the cost of this sign,
and commutes with them when `ξ^(2N) = 1`.

## Main results

* `Skein.Punctured.chebyshev_slopeClass_mul_comm`: `T_N (a) b = ξ^(2N) b T_N (a)` and
  `T_N (a) c = ξ^(2N) c T_N (a)`.
* `Skein.Punctured.commute_chebyshev_slopeClass`: `T_N (a)` commutes with `b` and with `c` when
  `ξ^(2N) = 1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Polynomial

variable {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}

/-- **A Chebyshev-threaded curve of the once-punctured torus passes through the curves crossing
it once, up to a sign.**  Let `ξ ^ 4` be a primitive `N`-th root of unity, `N ≥ 1`, let the
inclusion of the once-punctured torus into the torus carry the orientation to the standard one,
and let `det (u, v) = 1`.  In the skein algebra at the parameter `ξ`, the classes `a`, `b`, `c` of
the curves of slopes `u`, `v`, `u + v` satisfy `T_N (a) b = ξ ^ (2N) b T_N (a)` and
`T_N (a) c = ξ ^ (2N) c T_N (a)`. -/
theorem chebyshev_slopeClass_mul_comm
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    aeval (slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N) * slopeClass o' ℂ ξ v =
        (ξ : ℂ) ^ (2 * N) •
          (slopeClass o' ℂ ξ v * aeval (slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N)) ∧
      aeval (slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N) * slopeClass o' ℂ ξ (u + v) =
        (ξ : ℂ) ^ (2 * N) •
          (slopeClass o' ℂ ξ (u + v) * aeval (slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N)) := by
  obtain ⟨h₁, h₂, h₃⟩ := cyclic_slopeClass ℂ ξ hp h
  exact CyclicRelations.chebyshev_mul_comm_of_cyclicTriple ξ hN hξ h₁ h₂ h₃

/-- **A Chebyshev-threaded curve of the once-punctured torus commutes with the curves crossing
it once** when `ξ ^ (2N) = 1`: with `ξ ^ 4` a primitive `N`-th root of unity, `N ≥ 1`, and
`det (u, v) = 1`, the element `T_N (a)` of the skein algebra at `ξ` commutes with the classes `b`
and `c` of the curves of slopes `v` and `u + v`. -/
theorem commute_chebyshev_slopeClass
    (hp : o'.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N)
    (h2N : (ξ : ℂ) ^ (2 * N) = 1) {u v : ℤ × ℤ} (h : u.1 * v.2 - u.2 * v.1 = 1) :
    Commute (aeval (slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N)) (slopeClass o' ℂ ξ v) ∧
      Commute (aeval (slopeClass o' ℂ ξ u) (Chebyshev.C ℂ N)) (slopeClass o' ℂ ξ (u + v)) := by
  obtain ⟨h₁, h₂, h₃⟩ := cyclic_slopeClass ℂ ξ hp h
  exact CyclicRelations.commute_chebyshev_of_cyclicTriple ξ hN hξ h2N h₁ h₂ h₃

end Skein.Punctured

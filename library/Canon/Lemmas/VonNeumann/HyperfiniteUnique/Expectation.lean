/-
The trace-preserving expectation onto a finite-dimensional star-subalgebra of operators.
-/
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The expectation onto a finite-dimensional star-subalgebra

Let `M` be a von Neumann algebra with a trace vector `Ξ` and `D` a finite-dimensional unital
star-subalgebra of operators contained in `M`.  Every `x` of `M` has a best approximation `y` in
`D` for the trace norm `a ↦ ‖ampApply Ξ a‖`; it is the element of `D` with the same trace as `x`
against every element of `D`, and its operator norm is at most that of `x`.

## Main statements

* `Subfactor.IsExpectation.star_mul_self_le`: the Schwarz inequality `E(x)⋆ E(x) ≤ E(x⋆ x)` of a
  conditional expectation.
* `Subfactor.IsExpectation.norm_map_le`: a conditional expectation does not increase the
  operator norm.
* `VonNeumannAlgebra.centralizer_centralizer_of_finiteDimensional`,
  `VonNeumannAlgebra.exists_toStarSubalgebra_eq_of_finiteDimensional`: a finite-dimensional
  unital star-subalgebra of operators is its own bicommutant, hence a von Neumann algebra.
* `VonNeumannAlgebra.IsTraceSeq.exists_expectation`: the expectation onto a finite-dimensional
  star-subalgebra, with its three properties.
-/

open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Subfactor.IsExpectation

variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- **The Schwarz inequality of a conditional expectation**: `E(x)⋆ E(x) ≤ E(x⋆ x)` for `x` in
`M`.  It follows from the positivity of `E` at `(x - E x)⋆ (x - E x)` and the bimodule law. -/
theorem star_mul_self_le (hE : IsExpectation N M E) {x : H →L[ℂ] H} (hx : x ∈ M) :
    star (E x) * E x ≤ E (star x * x) := by
  have hyN : E x ∈ N := hE.map_mem hx
  have hyM : E x ∈ M := hE.map_mem' hx
  have hsxM : star x ∈ M := star_mem hx
  have hsyN : star (E x) ∈ N := star_mem hyN
  have hsyM : star (E x) ∈ M := star_mem hyM
  have hzM : x - E x ∈ M := sub_mem hx hyM
  have h0 : 0 ≤ E (star (x - E x) * (x - E x)) :=
    hE.map_nonneg (mul_mem (star_mem hzM) hzM) (star_mul_self_nonneg _)
  have hexp : star (x - E x) * (x - E x) =
      star x * x - star x * E x - star (E x) * x + star (E x) * E x := by
    rw [star_sub, sub_mul, mul_sub, mul_sub, ← sub_add]
  have h1 : E (star x * E x) = star (E x) * E x := by
    rw [hE.map_mul_right hsxM hyN, hE.map_star hx]
  have h2 : E (star (E x) * x) = star (E x) * E x := hE.map_mul_left hsyN hx
  have h3 : E (star (E x) * E x) = star (E x) * E x := hE.map_of_mem (mul_mem hsyN hyN)
  rw [hexp, hE.map_add (sub_mem (sub_mem (mul_mem hsxM hx) (mul_mem hsxM hyM)) (mul_mem hsyM hx))
    (mul_mem hsyM hyM), hE.map_sub (sub_mem (mul_mem hsxM hx) (mul_mem hsxM hyM))
    (mul_mem hsyM hx), hE.map_sub (mul_mem hsxM hx) (mul_mem hsxM hyM), h1, h2, h3] at h0
  have h4 : E (star x * x) - star (E x) * E x - star (E x) * E x + star (E x) * E x =
      E (star x * x) - star (E x) * E x := sub_add_cancel _ _
  rw [h4] at h0
  exact sub_nonneg.1 h0

/-- **A conditional expectation does not increase the operator norm**: `‖E x‖ ≤ ‖x‖` for `x` in
`M`. -/
theorem norm_map_le (hE : IsExpectation N M E) {x : H →L[ℂ] H} (hx : x ∈ M) : ‖E x‖ ≤ ‖x‖ := by
  have hrN : algebraMap ℝ (H →L[ℂ] H) (‖x‖ ^ 2) ∈ N := by
    have h : algebraMap ℝ (H →L[ℂ] H) (‖x‖ ^ 2) = ((‖x‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (Complex.coe_smul (‖x‖ ^ 2) 1).symm
    rw [h]
    exact smul_mem_vonNeumann N _ (one_mem N)
  have hsM : star x * x ∈ M := mul_mem (star_mem hx) hx
  have h1 : E (star x * x) ≤ algebraMap ℝ (H →L[ℂ] H) (‖x‖ ^ 2) := by
    have h := hE.map_nonneg (sub_mem (hE.le hrN) hsM)
      (sub_nonneg.2 CStarAlgebra.star_mul_le_algebraMap_norm_sq)
    rw [hE.map_sub (hE.le hrN) hsM, hE.map_of_mem hrN] at h
    exact sub_nonneg.1 h
  have h2 : star (E x) * E x ≤ algebraMap ℝ (H →L[ℂ] H) (‖x‖ ^ 2) :=
    (hE.star_mul_self_le hx).trans h1
  have h3 : ‖star (E x) * E x‖ ≤ ‖x‖ ^ 2 :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg _)).2 h2
  rw [CStarRing.norm_star_mul_self, ← sq] at h3
  exact le_of_sq_le_sq h3 (norm_nonneg x)

end Subfactor.IsExpectation

namespace VonNeumannAlgebra

variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- **A finite-dimensional unital star-subalgebra of operators is its own bicommutant.**  By the
bicommutant theorem the bicommutant is the closure in the weak operator topology, and a subspace
of finite dimension is closed. -/
theorem centralizer_centralizer_of_finiteDimensional (D : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ D] :
    Set.centralizer (Set.centralizer (D : Set (H →L[ℂ] H))) = (D : Set (H →L[ℂ] H)) := by
  let L : (H →L[ℂ] H) ≃ₗ[ℂ] (H →WOT[ℂ] H) := (ContinuousLinearMapWOT.linearEquiv ℂ).symm
  let S : Submodule ℂ (H →WOT[ℂ] H) := D.toSubalgebra.toSubmodule.map (L : _ →ₗ[ℂ] _)
  have hfin : FiniteDimensional ℂ D.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ D›
  have hS : FiniteDimensional ℂ S :=
    (L.submoduleMap D.toSubalgebra.toSubmodule).finiteDimensional
  have hSc : IsClosed (S : Set (H →WOT[ℂ] H)) := S.closed_of_finiteDimensional
  have hcoe : (S : Set (H →WOT[ℂ] H)) =
      ContinuousLinearMapWOT.ofCLM '' (D : Set (H →L[ℂ] H)) := rfl
  have h := Bicommutant.image_ofCLM_centralizer_centralizer D
  rw [← hcoe, hSc.closure_eq, hcoe] at h
  exact ContinuousLinearMapWOT.ofCLM_injective.image_injective h

/-- A finite-dimensional unital star-subalgebra of operators is a von Neumann algebra. -/
theorem exists_toStarSubalgebra_eq_of_finiteDimensional (D : StarSubalgebra ℂ (H →L[ℂ] H))
    [FiniteDimensional ℂ D] : ∃ N : VonNeumannAlgebra H, N.toStarSubalgebra = D :=
  ⟨{ D with centralizer_centralizer' := centralizer_centralizer_of_finiteDimensional D }, rfl⟩

/-- **The expectation onto a finite-dimensional star-subalgebra.**  Let `Ξ` be a trace vector of
`M` and `D` a finite-dimensional unital star-subalgebra of operators contained in `M`.  For every
`x` in `M` there is `y` in `D` of operator norm at most `‖x‖`, with the same trace as `x` against
every element of `D`, and nearest to `x` in the trace norm among the elements of `D`. -/
theorem IsTraceSeq.exists_expectation (hΞ : M.IsTraceSeq Ξ)
    (D : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ D] (hD : ∀ a ∈ D, a ∈ M)
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ y ∈ D, ‖y‖ ≤ ‖x‖ ∧ (∀ a ∈ D, vecSum Ξ (y * a) = vecSum Ξ (x * a)) ∧
      ∀ a ∈ D, ‖ampApply Ξ (x - y)‖ ≤ ‖ampApply Ξ (x - a)‖ := by
  obtain ⟨N, hN⟩ := exists_toStarSubalgebra_eq_of_finiteDimensional D
  have hmem : ∀ a : H →L[ℂ] H, a ∈ N ↔ a ∈ D := fun a => by
    rw [← hN]
    exact Iff.rfl
  have hNM : N ≤ M := fun a ha => hD a ((hmem a).1 ha)
  have hτ := hΞ.isTrace
  have hE := hτ.isExpectation_traceExpectation hNM
  set y := traceExpectation N (vecSum Ξ) x with hy
  have hyN : y ∈ N := hτ.traceExpectation_mem hNM hx
  have hyD : y ∈ D := (hmem y).1 hyN
  have hyM : y ∈ M := hNM hyN
  have htr : ∀ a ∈ D, vecSum Ξ (y * a) = vecSum Ξ (x * a) := fun a ha =>
    hτ.traceExpectation_mul hNM hx ((hmem a).2 ha)
  refine ⟨y, hyD, hE.norm_map_le hx, htr, fun a ha => ?_⟩
  -- `x - y` is orthogonal to `D` for the trace inner product
  have hb : y - a ∈ D := sub_mem hyD ha
  have horth : ⟪ampApply Ξ (y - a), ampApply Ξ (x - y)⟫_ℂ = 0 := by
    have h1 := htr (star (y - a)) (star_mem hb)
    rw [inner_ampApply, hΞ.mul_comm _ (hD _ (star_mem hb)) _ (sub_mem hx hyM), sub_mul,
      vecSum_sub, h1, sub_self]
  have hsum : ampApply Ξ (x - a) = ampApply Ξ (x - y) + ampApply Ξ (y - a) := by
    rw [← ampApply_add, sub_add_sub_cancel]
  have hpyth : ‖ampApply Ξ (x - a)‖ ^ 2 =
      ‖ampApply Ξ (x - y)‖ ^ 2 + ‖ampApply Ξ (y - a)‖ ^ 2 := by
    have h2 : ⟪ampApply Ξ (x - y), ampApply Ξ (y - a)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [hsum, @norm_add_sq ℂ, h2]
    simp
  have hle : ‖ampApply Ξ (x - y)‖ ^ 2 ≤ ‖ampApply Ξ (x - a)‖ ^ 2 := by
    rw [hpyth]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq hle (norm_nonneg _)

end VonNeumannAlgebra

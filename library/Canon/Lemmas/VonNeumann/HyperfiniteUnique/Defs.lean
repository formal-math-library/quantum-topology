import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# Trace sequences, matrix units and dyadic towers

Shared vocabulary for the proof that two hyperfinite factors of type II₁ are isomorphic
(Murray and von Neumann).

## Main definitions

* `VonNeumannAlgebra.IsTraceSeq M Ξ`: the square-summable sequence `Ξ` of vectors gives a
  faithful tracial state `vecSum Ξ` on `M`; the trace norm of `a ∈ M` is `‖ampApply Ξ a‖`.
* `VonNeumannAlgebra.IsMatrixUnitsOf e p`: `e` is a system of matrix units with sum `p`.
* `VonNeumannAlgebra.unitsSpan e`: the linear span of a family of operators indexed by pairs.
* `VonNeumannAlgebra.IsDyadicTower M E`: for every `n`, `E n` is a system of `2 ^ n × 2 ^ n`
  matrix units of `M` with sum `1`, indexed by words of length `n` in two letters, and each unit
  is the sum of the two units of the next level that extend it.

## Main statements

* `VonNeumannAlgebra.IsTrace.exists_isTraceVector`: every trace comes from a trace sequence.
* `VonNeumannAlgebra.IsTraceSeq.isTrace`: the functional of a trace sequence is a trace.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `Ξ` is a *trace sequence* of `M`: a sequence of vectors of square-summable norms, of total
square norm `1`, whose vector-sum functional `vecSum Ξ` is tracial and faithful on `M`. -/
structure IsTraceSeq (M : VonNeumannAlgebra H) (Ξ : lp (fun _ : ℕ => H) 2) : Prop where
  /-- The functional is normalised. -/
  norm_eq : ‖Ξ‖ = 1
  /-- The functional is tracial on `M`. -/
  mul_comm : ∀ a ∈ M, ∀ b ∈ M, vecSum Ξ (a * b) = vecSum Ξ (b * a)
  /-- The functional is faithful on `M`. -/
  faithful : ∀ a ∈ M, ampApply Ξ a = 0 → a = 0

/-- A system of matrix units with sum `p`: `e i j * e k l` is `e i l` if `j = k` and `0`
otherwise, `(e i j)⋆ = e j i`, and the diagonal units add up to `p`. -/
structure IsMatrixUnitsOf {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ι → H →L[ℂ] H)
    (p : H →L[ℂ] H) : Prop where
  /-- The multiplication table. -/
  mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  /-- The adjoints. -/
  star_eq : ∀ i j, star (e i j) = e j i
  /-- The sum of the diagonal units. -/
  sum_eq : ∑ i, e i i = p

/-- The linear span of a family of operators indexed by pairs. -/
def unitsSpan {ι : Type*} (e : ι → ι → H →L[ℂ] H) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ (Set.range fun ij : ι × ι => e ij.1 ij.2)

/-- A *dyadic tower* in `M`: for every `n` a system `E n` of matrix units of `M` with sum `1`,
indexed by the words of length `n` in two letters, such that every unit is the sum of the two
units of the next level that extend it by one letter. -/
structure IsDyadicTower (M : VonNeumannAlgebra H)
    (E : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → H →L[ℂ] H) : Prop where
  /-- The units lie in `M`. -/
  mem : ∀ n a b, E n a b ∈ M
  /-- Each level is a system of matrix units with sum `1`. -/
  units : ∀ n, IsMatrixUnitsOf (E n) 1
  /-- Each unit is the sum of its two extensions. -/
  refine : ∀ n a b, E n a b =
    ∑ c : Bool, E (n + 1) (Fin.snoc (α := fun _ => Bool) a c) (Fin.snoc (α := fun _ => Bool) b c)

variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2} {τ : (H →L[ℂ] H) → ℂ}

/-- The functional of a trace sequence takes the value `1` at the identity. -/
theorem IsTraceSeq.vecSum_one (hΞ : M.IsTraceSeq Ξ) : vecSum Ξ 1 = 1 := by
  rw [VonNeumannAlgebra.vecSum_one, hΞ.norm_eq]
  norm_num

/-- Every trace of `M` is the functional of a trace sequence. -/
theorem IsTrace.exists_isTraceVector (hτ : M.IsTrace τ) :
    ∃ Ξ : lp (fun _ : ℕ => H) 2, M.IsTraceSeq Ξ ∧ ∀ x ∈ M, τ x = vecSum Ξ x := by
  obtain ⟨Ξ, hval, hf⟩ := hτ.exists_vecSum
  refine ⟨Ξ, ⟨?_, fun a ha b hb => ?_, hf⟩, hval⟩
  · have h1 : ((‖Ξ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← VonNeumannAlgebra.vecSum_one, ← hval 1 (one_mem _), hτ.map_one]
    have h2 : ‖Ξ‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg Ξ, sq_nonneg (‖Ξ‖ - 1)]
  · rw [← hval _ (mul_mem ha hb), ← hval _ (mul_mem hb ha), hτ.mul_comm ha hb]

/-- The functional of a trace sequence of `M` is a trace of `M`. -/
theorem IsTraceSeq.isTrace (hΞ : M.IsTraceSeq Ξ) : M.IsTrace (vecSum Ξ) := by
  refine ⟨⟨fun n => Ξ n, ?_, fun x _ => vecSum_eq_tsum Ξ x⟩, hΞ.vecSum_one, hΞ.mul_comm,
    fun x hx h => hΞ.faithful x hx ?_⟩
  · have h := (lp.memℓp Ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    simpa using h
  · rw [vecSum_star_mul_self] at h
    have h2 : ‖ampApply Ξ x‖ ^ 2 = 0 := by exact_mod_cast h
    exact norm_eq_zero.mp (by simpa using h2)

end VonNeumannAlgebra

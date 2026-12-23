/-
Classes of a trace whose shift is bounded below lie in a bounded stretch of their orbit.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.ChernPairing

/-!
# The shifts along the orbit of a knot trace

For a negative definite triple of one component with self-intersection `m` the shift of a class
whose Chern pairing is `l` is `(l² / m + 1) / 4`, which tends to minus infinity with `l`.  So when
the shift is at least `C` the pairing is at most `-m (1 - 4 C)` in absolute value, and when two
pairings differ by `2 i u` with `u ≠ 0`, as along the orbit of one structure of the incoming end,
so is `i`.  The bound depends only on `m` and `C`, not on the diagram or the basepoint.

## Main results

* `FloerAnalysis.NegDefTriple.abs_pairing_le`: the pairing of a class of shift at least `C`.
* `FloerAnalysis.NegDefTriple.abs_step_le`: the distance of two such classes in the orbit.
-/

open scoped Manifold Matrix
open Set Matrix HeegaardFloer

noncomputable section

namespace FloerAnalysis.NegDefTriple

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}
  {P : Fin 1 → S → ℤ} {M : Matrix (Fin 1) (Fin 1) ℤ}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}

/-- **The pairing of a class of shift at least `C`** is bounded by the form and `C` alone. -/
theorem abs_pairing_le (H : NegDefTriple a b c z P M) (hQ : HasQuadraticIndex a b c z x y v)
    {l : ℤ} (hl : HasTriangleChernPairing z ψ (P 0) l) {r C : ℚ}
    (hr : HasTriangleShift z 1 ψ r) (hC : C ≤ r) :
    |(l : ℚ)| ≤ -(M 0 0 : ℚ) * (1 - 4 * C) := by
  set m : ℚ := (M 0 0 : ℚ) with hm_def
  have hm : m < 0 := by
    have := H.negDef.diag_pos (i := 0)
    simpa [hm_def] using this
  obtain ⟨q, hq, -, rfl⟩ := H.shift_eq hr
  obtain ⟨l', hl', rfl⟩ := H.square_eq hq
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  have e : l' 0 = l :=
    ((hL _ (H.periodic 0) _).1 (hl' 0)).trans ((hL _ (H.periodic 0) _).1 hl).symm
  set A : Matrix (Fin 1) (Fin 1) ℚ := M.map (Int.cast : ℤ → ℚ) with hA
  set c₀ : Fin 1 → ℚ := fun i => (l' i : ℚ) with hc
  set w := A⁻¹ *ᵥ c₀ with hw
  have hAw : m * w 0 = (l : ℚ) := by
    have h := congrFun (show A *ᵥ w = c₀ by
      rw [hw, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_negDef H.negDef), one_mulVec]) 0
    simpa [hA, hc, hm_def, mulVec, dotProduct, e] using h
  have hq' : c₀ ⬝ᵥ w = (l : ℚ) * w 0 := by simp [hc, dotProduct, e]
  rw [hq'] at hC
  norm_num at hC
  have hsq : (l : ℚ) ^ 2 ≤ -m * (1 - 4 * C) := by
    have hmul : m * ((l : ℚ) * w 0) ≤ m * (4 * C - 1) :=
      mul_le_mul_of_nonpos_left (by linarith) hm.le
    have : (l : ℚ) ^ 2 = m * ((l : ℚ) * w 0) := by rw [← hAw]; ring
    linarith
  refine le_trans ?_ hsq
  have hint : |l| ≤ l ^ 2 := by
    rcases eq_or_ne l 0 with rfl | h
    · simp
    · nlinarith [Int.one_le_abs h, sq_abs l, abs_nonneg l]
  exact_mod_cast hint

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d' : ℕ} {a' b' c' : Fin d' → Circle → S'} {z' : S'} {x' y' v' : SymmetricProductSpace S' d'}
  {P' : Fin 1 → S' → ℤ}
  {ψ' : TriangleClass (torus (range ∘ a')) (torus (range ∘ b')) (torus (range ∘ c')) x' y' v'}

/-- **Two classes of shift at least `C` are close in the orbit**: when their pairings differ by
`2 i u` with `u ≠ 0`, the number of steps is bounded by the form and `C` alone, in whatever
triples with this form the classes are read. -/
theorem abs_step_le (H : NegDefTriple a b c z P M) (H' : NegDefTriple a' b' c' z' P' M)
    (hQ : HasQuadraticIndex a b c z x y v) (hQ' : HasQuadraticIndex a' b' c' z' x' y' v')
    {l l' i u : ℤ} (hl : HasTriangleChernPairing z ψ (P 0) l)
    (hl' : HasTriangleChernPairing z' ψ' (P' 0) l') (hu : u ≠ 0) (hstep : l' = l - 2 * i * u)
    {r r' C : ℚ} (hr : HasTriangleShift z 1 ψ r) (hr' : HasTriangleShift z' 1 ψ' r')
    (hC : C ≤ r) (hC' : C ≤ r') : |(i : ℚ)| ≤ -(M 0 0 : ℚ) * (1 - 4 * C) := by
  have e₁ := H.abs_pairing_le hQ hl hr hC
  have e₂ := H'.abs_pairing_le hQ' hl' hr' hC'
  have h : 2 * |i| ≤ |l| + |l'| := by
    have h1 : |i| * 1 ≤ |i| * |u| :=
      mul_le_mul_of_nonneg_left (Int.one_le_abs hu) (abs_nonneg i)
    have h2 := abs_sub l l'
    rw [show l - l' = 2 * (i * u) by rw [hstep]; ring, abs_mul, abs_mul,
      abs_of_nonneg (zero_le_two : (0 : ℤ) ≤ 2)] at h2
    omega
  have h' : 2 * |(i : ℚ)| ≤ |(l : ℚ)| + |(l' : ℚ)| := by exact_mod_cast h
  linarith

end FloerAnalysis.NegDefTriple

end

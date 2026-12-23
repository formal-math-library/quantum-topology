/-
A cyclic product of affine braid generators telescopes to the braids of Aiston's closed curves.
-/
import Canon.Lemmas.Garside.ArtinDelta
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Group

/-!
# The telescope of an affine Coxeter element

In a group let `s 0, …, s (m - 1)` satisfy the braid relations, and let `X` satisfy
`X (s 0) X (s 0) = (s 0) X (s 0) X` and commute with the other `s i`, as the braids in the
cylinder do.  With `τ = X (s 0 ⋯ s (m-1))` conjugation by `τ` permutes cyclically the `m + 1`
elements `s 0, …, s (m-1)`, `T₀ = τ (s (m-1)) τ⁻¹`.  For a function with `f (g h) = f (h g)` and
the skein relation at every `s i`, the switch of one letter at a time of the product
`s (m-1) ⋯ s 0 T₀` gives `z` times the sum of the values of the braids `s 0 ⋯ s (m-1)`, the first
`i` letters positive and the others negative, `0 ≤ i ≤ m`.

## Main results

* `SkeinStructure.SlopeRelations.telescope_cyclic`: the telescope of a cyclic family.
* `SkeinStructure.SlopeRelations.sub_eq_smul_sum_signedRun`: the telescope in the braids of the
  cylinder, written for the curves of classes `(1, 1)` and `(-1, m)`.
-/

namespace SkeinStructure.SlopeRelations

open Garside Finset

variable {G : Type*} [Group G]

section Products

/-- Conjugation distributes over a descending product. -/
theorem conj_descProd (g : G) (c : ℕ → G) (n : ℕ) :
    g * descProd c n * g⁻¹ = descProd (fun l => g * c l * g⁻¹) n := by
  induction n with
  | zero => simp [descProd_zero]
  | succ n ih => rw [descProd_succ, descProd_succ, ← ih]; group

/-- Descending products of two families which agree below `n` are equal. -/
theorem descProd_congr {c d : ℕ → G} {n : ℕ} (h : ∀ l < n, c l = d l) :
    descProd c n = descProd d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [descProd_succ, descProd_succ, h n (by omega), ih fun l hl => h l (by omega)]

/-- Ascending products of two families which agree below `n` are equal. -/
theorem ascProd_congr {c d : ℕ → G} {n : ℕ} (h : ∀ l < n, c l = d l) :
    ascProd c n = ascProd d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ascProd_succ, ascProd_succ, h n (by omega), ih fun l hl => h l (by omega)]

/-- A descending product splits into its top and bottom parts. -/
theorem descProd_add (c : ℕ → G) (a b : ℕ) :
    descProd c (a + b) = descProd (fun l => c (l + a)) b * descProd c a := by
  induction b with
  | zero => simp [descProd_zero]
  | succ b ih => rw [← add_assoc, descProd_succ, ih, descProd_succ, mul_assoc, add_comm a b]

/-- The first factor of an ascending product. -/
theorem ascProd_succ' (c : ℕ → G) (n : ℕ) :
    ascProd c (n + 1) = c 0 * ascProd (fun l => c (l + 1)) n := by
  induction n with
  | zero => simp [ascProd_succ, ascProd_zero]
  | succ n ih => rw [ascProd_succ, ih, ascProd_succ, mul_assoc]

/-- An ascending product with the order reversed. -/
theorem ascProd_rev (c : ℕ → G) (n : ℕ) :
    ascProd (fun l => c (n - 1 - l)) n = descProd c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ascProd_succ', descProd_succ, ← ih]
    congr 1
    refine ascProd_congr fun l hl => ?_
    congr 1
    omega

/-- The inverse of an ascending product. -/
theorem inv_ascProd (c : ℕ → G) (n : ℕ) :
    (ascProd c n)⁻¹ = descProd (fun l => (c l)⁻¹) n := by
  induction n with
  | zero => simp [ascProd_zero, descProd_zero]
  | succ n ih => rw [ascProd_succ, descProd_succ, mul_inv_rev, ih]

/-- Conjugation by a power shifts a descending product of a family which it shifts. -/
theorem conj_pow_descProd {c : ℕ → G} {τ : G} (hτ : ∀ l, τ * c l * τ⁻¹ = c (l + 1)) (p n : ℕ) :
    τ ^ p * descProd c n * (τ ^ p)⁻¹ = descProd (fun l => c (l + p)) n := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', mul_inv_rev,
      show τ * τ ^ p * descProd c n * ((τ ^ p)⁻¹ * τ⁻¹) =
        τ * (τ ^ p * descProd c n * (τ ^ p)⁻¹) * τ⁻¹ by group, ih, conj_descProd]
    refine descProd_congr fun l _ => ?_
    rw [hτ, add_assoc]

end Products

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] (z : R) (f : G → V)

/-- **The telescope of a cyclic family.**  Switching from the top, one at a time, the letters of
`c (N-1) ⋯ c 0` gives `z` times the sum over `p < N` of the values of the same product with the
bottom letter removed, the lowest `p` remaining letters inverted. -/
theorem telescope_cyclic (hf : ∀ g h, f (g * h) = f (h * g)) {N : ℕ} {c : ℕ → G} {τ : G}
    (hτ : ∀ l, τ * c l * τ⁻¹ = c (l + 1)) (hper : ∀ l, c (l + N) = c l)
    (hskein : ∀ l g h, f (g * c l * h) - f (g * (c l)⁻¹ * h) = z • f (g * h)) :
    f (descProd c N) - f (descProd (fun l => (c l)⁻¹) N) =
      z • ∑ p ∈ range N,
        f (descProd (fun l => if l < p then (c (l + 1))⁻¹ else c (l + 1)) (N - 1)) := by
  set S : ℕ → V := fun p =>
    f (descProd (fun l => (c (l + (N - p)))⁻¹) p * descProd c (N - p)) with hS
  have hconj : ∀ g a, f (g * a * g⁻¹) = f a := fun g a => by
    rw [mul_assoc, hf, mul_assoc, inv_mul_cancel, mul_one]
  have hτ' : ∀ l, τ * (c l)⁻¹ * τ⁻¹ = (c (l + 1))⁻¹ := fun l => by
    rw [← hτ]; group
  have step : ∀ p ∈ range N, S p - S (p + 1) =
      z • f (descProd (fun l => if l < p then (c (l + 1))⁻¹ else c (l + 1)) (N - 1)) := by
    intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, N = q + p + 1 := ⟨N - (p + 1), by rw [mem_range] at hp; omega⟩
    have h1 : q + p + 1 - p = q + 1 := by omega
    have h2 : q + p + 1 - (p + 1) = q := by omega
    simp only [hS, h1, h2]
    rw [show p + 1 = 1 + p by omega, descProd_add (fun l => (c (l + q))⁻¹) 1 p, descProd_succ c q,
      descProd_succ, descProd_zero, mul_one, zero_add, ← mul_assoc]
    have h3 : (fun l => (fun l => (c (l + q))⁻¹) (l + 1)) = fun l => (c (l + (q + 1)))⁻¹ := by
      funext l
      show (c (l + 1 + q))⁻¹ = _
      congr 2
      omega
    rw [h3, hskein, hf, ← hconj (τ ^ (p + 1))]
    congr 2
    rw [show ∀ a b : G, τ ^ (p + 1) * (a * b) * (τ ^ (p + 1))⁻¹ =
        τ ^ (p + 1) * a * (τ ^ (p + 1))⁻¹ * (τ ^ (p + 1) * b * (τ ^ (p + 1))⁻¹) from
        fun a b => by group,
      conj_pow_descProd hτ, conj_pow_descProd (c := fun l => (c (l + (q + 1)))⁻¹)
        (fun l => (hτ' _).trans (by congr 2; omega)),
      show q + p + 1 - 1 = p + q by omega, descProd_add _ p q]
    congr 1
    · refine descProd_congr fun l _ => ?_
      rw [if_neg (by omega), add_assoc]
    · refine descProd_congr fun l hl => ?_
      rw [if_pos hl]
      show (c (l + (p + 1) + (q + 1)))⁻¹ = _
      rw [show l + (p + 1) + (q + 1) = l + 1 + (q + p + 1) by omega, hper]
  rw [smul_sum, ← sum_congr rfl step, sum_range_sub']
  simp [hS, descProd_zero]

/-- **The commutator of a curve meeting `m + 1` parallel strands once each.**  In the braids of
the cylinder let `u = (s 0 ⋯ s (m-2))⁻¹ X⁻¹` turn `m` inner strands backwards and
`s (m-1) ⋯ s 0 X s 0 ⋯ s (m-1)` take one outer strand forwards round the axis.  Their product less
the product with that strand taken innermost is `z` times the sum over `i ≤ m` of the braids
`s 0 ⋯ s (m-1)` with the first `i` letters positive and the others negative. -/
theorem sub_eq_smul_sum_signedRun (hf : ∀ g h, f (g * h) = f (h * g)) {s : ℕ → G} {n : ℕ}
    (hs : ArtinFamily s (n + 1)) {X : G} (hX : X * s 0 * X * s 0 = s 0 * X * s 0 * X)
    (hXs : ∀ i, 0 < i → i < n + 1 → X * s i = s i * X)
    (hskein : ∀ i < n + 1, ∀ g h, f (g * s i * h) - f (g * (s i)⁻¹ * h) = z • f (g * h)) :
    f (descProd s (n + 1) * X * ascProd s (n + 1) * ((ascProd s n)⁻¹ * X⁻¹)) -
        f (X * ((ascProd (fun l => s (l + 1)) n)⁻¹ * (s 0 * X * s 0)⁻¹)) =
      z • ∑ i ∈ range (n + 2),
        f (ascProd (fun l => if l < i then s l else (s l)⁻¹) (n + 1)) := by
  set δ := ascProd s (n + 1) with hδ
  set δ' := ascProd s n with hδ'
  set δ'' := ascProd (fun l => s (l + 1)) n with hδ''
  have e1 : δ = δ' * s n := ascProd_succ s n
  have e2 : δ = s 0 * δ'' := ascProd_succ' s n
  have hshift : ∀ i < n, δ * s i * δ⁻¹ = s (i + 1) := fun i hi => by
    rw [← hs.mul_ascProd (show i + 1 < n + 1 by omega) le_rfl, mul_inv_cancel_right]
  have e3 : δ * δ' = δ'' * δ := by
    have : ∀ j ≤ n, δ * ascProd s j = ascProd (fun l => s (l + 1)) j * δ := by
      intro j hj
      induction j with
      | zero => simp [ascProd_zero]
      | succ j ih =>
        rw [ascProd_succ, ascProd_succ, ← mul_assoc, ih (by omega), mul_assoc, mul_assoc,
          ← hshift j (by omega)]
        group
    exact this n le_rfl
  have hlast : δ * δ * s n = s 0 * (δ * δ) := by
    have h1 : s n = δ'⁻¹ * δ := by rw [e1]; group
    have h2 : δ' = δ⁻¹ * δ'' * δ := by rw [mul_assoc, ← e3]; group
    have h3 : δ'' = (s 0)⁻¹ * δ := by rw [e2]; group
    rw [h1, h2, h3]
    group
  set τ := X * δ with hτdef
  set T := τ * s n * τ⁻¹ with hT
  have hXδ'' : X * δ'' = δ'' * X := by
    have : ∀ j ≤ n, X * ascProd (fun l => s (l + 1)) j = ascProd (fun l => s (l + 1)) j * X := by
      intro j hj
      induction j with
      | zero => simp [ascProd_zero]
      | succ j ih =>
        rw [ascProd_succ, ← mul_assoc, ih (by omega), mul_assoc, hXs _ (by omega) (by omega),
          mul_assoc]
    exact this n le_rfl
  have hτs : ∀ i < n, τ * s i * τ⁻¹ = s (i + 1) := fun i hi => by
    rw [show τ * s i * τ⁻¹ = X * (δ * s i * δ⁻¹) * X⁻¹ by rw [hτdef]; group, hshift i hi,
      hXs _ (by omega) (by omega), mul_inv_cancel_right]
  have hτT : τ * T * τ⁻¹ = s 0 := by
    have h1 : τ * τ = X * s 0 * X * (s 0)⁻¹ * (δ * δ) :=
      calc τ * τ = X * δ * X * δ := by rw [hτdef]; group
        _ = X * s 0 * (δ'' * X) * δ := by rw [e2]; group
        _ = X * s 0 * (X * δ'') * δ := by rw [hXδ'']
        _ = _ := by rw [e2]; group
    calc τ * T * τ⁻¹ = τ * τ * s n * (τ * τ)⁻¹ := by rw [hT]; group
      _ = X * s 0 * X * (s 0)⁻¹ * (δ * δ * s n) * (X * s 0 * X * (s 0)⁻¹ * (δ * δ))⁻¹ := by
          rw [h1]; group
      _ = X * s 0 * X * s 0 * X⁻¹ * (s 0)⁻¹ * X⁻¹ := by rw [hlast]; group
      _ = s 0 * X * s 0 * X * X⁻¹ * (s 0)⁻¹ * X⁻¹ := by rw [hX]
      _ = s 0 := by group
  set c : ℕ → G := fun l => τ ^ l * T * (τ ^ l)⁻¹ with hc
  have hcτ : ∀ l, τ * c l * τ⁻¹ = c (l + 1) := fun l => by
    simp only [hc, pow_succ' τ l, mul_inv_rev]; group
  have hc0 : c 0 = T := by simp [hc]
  have hcs : ∀ i < n + 1, c (i + 1) = s i := by
    intro i hi
    induction i with
    | zero => rw [← hcτ, hc0, hτT]
    | succ i ih => rw [← hcτ, ih (by omega), hτs i (by omega)]
  have hper : ∀ l, c (l + (n + 2)) = c l := by
    intro l
    induction l with
    | zero => rw [zero_add, ← hcτ, hcs n (by omega), ← hT, hc0]
    | succ l ih => rw [show l + 1 + (n + 2) = l + (n + 2) + 1 by omega, ← hcτ, ih, hcτ]
  have hconj : ∀ g a, f (g * a * g⁻¹) = f a := fun g a => by
    rw [mul_assoc, hf, mul_assoc, inv_mul_cancel, mul_one]
  have hskc : ∀ l g h, f (g * c l * h) - f (g * (c l)⁻¹ * h) = z • f (g * h) := by
    intro l g h
    set ζ := τ ^ (l + 1) with hζ
    have h1 : c l = ζ * s n * ζ⁻¹ := by
      simp only [hc, hT, hζ, pow_succ τ l, mul_inv_rev]; group
    rw [h1, show g * (ζ * s n * ζ⁻¹) * h = (g * ζ) * s n * (ζ⁻¹ * h) by group,
      show g * (ζ * s n * ζ⁻¹)⁻¹ * h = (g * ζ) * (s n)⁻¹ * (ζ⁻¹ * h) by group,
      hskein n (by omega)]
    group
  have hmain := telescope_cyclic z f hf hcτ hper hskc
  have hA : descProd c (n + 2) =
      descProd s (n + 1) * X * δ * (δ'⁻¹ * X⁻¹) := by
    rw [show n + 2 = 1 + (n + 1) by omega, descProd_add, descProd_succ _ 0, descProd_zero,
      mul_one, hc0,
      descProd_congr (d := s) fun l hl => hcs l hl]
    rw [hT, hτdef, e1]
    group
  have hB : f (descProd (fun l => (c l)⁻¹) (n + 2)) =
      f (X * (δ''⁻¹ * (s 0 * X * s 0)⁻¹)) := by
    rw [show n + 2 = 1 + (n + 1) by omega, descProd_add, descProd_succ _ 0, descProd_zero,
      mul_one, hc0,
      descProd_congr (d := fun l => (s l)⁻¹) fun l hl => congrArg (·⁻¹) (hcs l hl),
      ← inv_ascProd, ← hδ, ← hconj δ (δ⁻¹ * T⁻¹)]
    congr 1
    have h2 : δ' = δ⁻¹ * δ'' * δ := by rw [mul_assoc, ← e3]; group
    have h4 : T⁻¹ = X * δ' * δ⁻¹ * X⁻¹ := by
      rw [hT, hτdef, e1]; group
    rw [h4, h2]
    have h5 : δ'' * X⁻¹ = X⁻¹ * δ'' := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hXδ'', mul_inv_cancel_right]
    calc δ * (δ⁻¹ * (X * (δ⁻¹ * δ'' * δ) * δ⁻¹ * X⁻¹)) * δ⁻¹
        = X * δ⁻¹ * (δ'' * X⁻¹) * δ⁻¹ := by group
      _ = X * δ⁻¹ * (X⁻¹ * δ'') * δ⁻¹ := by rw [h5]
      _ = _ := by rw [e2]; group
  rw [← hA, ← hB, hmain]
  congr 1
  conv_rhs => rw [← sum_range_reflect _ (n + 2)]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  set D := halfTwist s (n + 1) with hD
  rw [show n + 2 - 1 = n + 1 by omega, ← hconj D]
  congr 1
  rw [conj_descProd, ← ascProd_rev]
  refine ascProd_congr fun l hl => ?_
  have hflip : D * s (n + 1 - 1 - l) * D⁻¹ = s l := by
    rw [hs.halfTwist_mul (by omega) le_rfl, mul_inv_cancel_right]
    congr 1
    omega
  rcases lt_or_ge (n + 1 - 1 - l) p with h | h
  · rw [if_pos h, if_neg (by omega), hcs _ (by omega), ← hflip]
    group
  · rw [if_neg (by omega), if_pos (by omega), hcs _ (by omega), hflip]

end SkeinStructure.SlopeRelations

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.LocusPresentations
import Canon.Lemmas.OblomkovRozansky.Parabolic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Regular sequences in a window of strands

Where a matrix of variables is block triangular, its determinant lies in the radical of every
ideal containing the determinant of the block of a window, or that of the same block of the
adjugate.  A minor of two by two is linear in each of its four variables, so it cuts out its ideal
regularly with further variables if some point where it vanishes has the four different from zero.

## Main results

* `OblomkovRozansky.det_mem_radical_of_block`: the radical.
* `OblomkovRozansky.cutsOutRegularly_append_minor`: variables and a minor.
* `OblomkovRozansky.CutsOutRegularly.pow`, `OblomkovRozansky.CutsOutRegularly.of_pow`: powers of
  the element outside whose zeros a list cuts out its ideal.
-/

noncomputable section

open Matrix MvPolynomial

namespace OblomkovRozansky

section Radical

variable {R : Type*} [CommRing R]

/-- A determinant lies in every ideal containing a column. -/
theorem det_mem_of_column_mem {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m R}
    {I : Ideal R} (j : m) (h : ∀ k, W k j ∈ I) : W.det ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
  exact Matrix.det_eq_zero_of_column_eq_zero j fun k => Ideal.Quotient.eq_zero_iff_mem.2 (h k)

/-- A determinant lies in every ideal containing a row. -/
theorem det_mem_of_row_mem {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m R}
    {I : Ideal R} (i : m) (h : ∀ k, W i k ∈ I) : W.det ∈ I := by
  rw [← Matrix.det_transpose]
  exact det_mem_of_column_mem i h

/-- Modulo an ideal where a matrix is block triangular, the determinant is nilpotent if that of
the block of a window is zero, or that of the block of the adjugate. -/
theorem det_mem_radical_of_block {n m i : ℕ} (h : i + m ≤ n) {α : Type*} [LinearOrder α]
    {b : Fin n → α} (hb : ∀ (k : Fin n) a, ((k : ℕ) < i → b k < b (windowIdx h a)) ∧
      (i + m ≤ k → b (windowIdx h a) < b k))
    {M : Matrix (Fin n) (Fin n) R} {I : Ideal R} (hlow : ∀ k l, b l < b k → M k l ∈ I)
    (hblock : (block h M).det ∈ I ∨ (block h M.adjugate).det ∈ I) : M.det ∈ I.radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hIP, hP⟩
  by_contra hdet
  let φ : R →+* FractionRing (R ⧸ P) := (algebraMap _ _).comp (Ideal.Quotient.mk P)
  have hφ : ∀ r, φ r = 0 ↔ r ∈ P := fun r =>
    (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) _)).trans Ideal.Quotient.eq_zero_iff_mem
  set N := M.map φ with hN
  have hdetN : N.det ≠ 0 := by
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Ne, hφ]
    exact hdet
  have hbt : N.BlockTriangular b := fun k l hkl => (hφ _).2 (hIP (hlow k l hkl))
  have hinv := Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.2 hdetN)
  have hbt' := blockTriangular_of_mul_eq_one hbt hinv
  have hW : block h N⁻¹ * block h N = 1 := by
    rw [← block_mul_of_blockTriangular h hb hbt' hbt, hinv, block_one]
  have hadj : N.adjugate = N.det • N⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.2 hdetN),
      one_smul]
  rcases hblock with hblock | hblock
  · have h0 : (block h N).det = 0 := by
      rw [show block h N = (block h M).map φ from rfl, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, hφ]
      exact hIP hblock
    have := congrArg Matrix.det hW
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · have h0 : (block h N.adjugate).det = 0 := by
      rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate,
        show block h (φ.mapMatrix M.adjugate) = φ.mapMatrix (block h M.adjugate) from rfl,
        ← RingHom.map_det, hφ]
      exact hIP hblock
    rw [hadj, show block h (N.det • N⁻¹) = N.det • block h N⁻¹ from rfl, Matrix.det_smul,
      mul_eq_zero] at h0
    have := congrArg Matrix.det hW
    rw [Matrix.det_mul, h0.resolve_left (pow_ne_zero _ hdetN), zero_mul, Matrix.det_one] at this
    exact zero_ne_one this

/-- On block triangular inverse matrices, the entry below the two others of the inverse of the
block of three strands is the minor divided by the determinant of the block. -/
theorem det_block_mul_inv_apply {n i : ℕ} (h : i + 3 ≤ n) {M N : Matrix (Fin n) (Fin n) R}
    (hM : IsParabolic i 3 M) (hN : IsParabolic i 3 N) (hNM : N * M = 1) :
    (block h M).det * N (windowIdx h 2) (windowIdx h 0) =
      M (windowIdx h 1) (windowIdx h 0) * M (windowIdx h 2) (windowIdx h 1) -
        M (windowIdx h 1) (windowIdx h 1) * M (windowIdx h 2) (windowIdx h 0) := by
  have hb : block h N * block h M = 1 := by rw [← block_mul h hN hM, hNM, block_one]
  have key : block h N * (block h M * (block h M).adjugate) = (block h M).adjugate := by
    rw [← Matrix.mul_assoc, hb, Matrix.one_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at key
  have := congrFun (congrFun key 2) 0
  simp [Matrix.adjugate_fin_three, block_apply] at this
  exact this

end Radical

section Polynomials

variable {σ : Type*} {B : Type*} [Field B] {D : MvPolynomial σ B}

/-- A list that cuts out its ideal regularly off `D = 0` does so off the zeros of a power. -/
theorem CutsOutRegularly.pow {L : List (MvPolynomial σ B)} (hL : CutsOutRegularly D L) {k : ℕ}
    (hk : k ≠ 0) : CutsOutRegularly (D ^ k) L := by
  have up : ∀ {I : Ideal (MvPolynomial σ B)} {h : MvPolynomial σ B} {m : ℕ}, D ^ m * h ∈ I →
      (D ^ k) ^ m * h ∈ I := fun {I h m} hm => by
    rw [← pow_mul, ← Nat.sub_add_cancel (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hk)),
      pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ hm
  refine ⟨fun p hp => ?_, fun i hi h hmem => (hL.regular i hi h hmem).imp fun _ => up⟩
  exact (hL.cutsOut p fun x hx hD => hp x hx (by rw [map_pow]; exact pow_ne_zero k hD)).imp
    fun _ => up

/-- A list that cuts out its ideal regularly off the zeros of a power of `D` does so off
`D = 0`. -/
theorem CutsOutRegularly.of_pow {L : List (MvPolynomial σ B)} {k : ℕ} (hk : k ≠ 0)
    (hL : CutsOutRegularly (D ^ k) L) : CutsOutRegularly D L := by
  refine ⟨fun p hp => ?_, fun i hi h hmem => ?_⟩
  · obtain ⟨m, hm⟩ := hL.cutsOut p fun x hx hD => hp x hx fun h0 => hD (by
      rw [map_pow, h0, zero_pow hk])
    exact ⟨k * m, by rwa [pow_mul]⟩
  · obtain ⟨m, hm⟩ := hL.regular i hi h hmem
    exact ⟨k * m, by rwa [pow_mul]⟩

variable [Infinite B]

/-- A polynomial vanishing where the variables in `K` and `g` do and `D` does not is brought into
their ideal by a power of the coefficient of a variable in which `g` is linear, if this
coefficient and `D` are not zero at some of these points. -/
theorem exists_pow_mul_mem_of_vanishing_witness {K : Set σ} {p : MvPolynomial σ B} {j : σ}
    {c r g : MvPolynomial σ B} (hc : c ∈ freeOf B j) (hr : r ∈ freeOf B j) (hg : g = c * X j + r)
    (hj : j ∉ K) {x₀ : σ → B} (hx₀ : ∀ v ∈ K, x₀ v = 0) (hgx : eval x₀ g = 0)
    (hcx : eval x₀ c ≠ 0) (hDx : eval x₀ D ≠ 0)
    (hp : ∀ x : σ → B, (∀ v ∈ K, x v = 0) → eval x D ≠ 0 → eval x g = 0 → eval x p = 0) :
    ∃ m, c ^ m * p ∈ Ideal.span (X '' K ∪ {g}) := by
  classical
  obtain ⟨m, p₁, hp₁, hmem⟩ := exists_pow_mul_sub_mem_freeOf hc hr hg p
  obtain ⟨m', D₁, hD₁, hDmem⟩ := exists_pow_mul_sub_mem_freeOf hc hr hg D
  have hev : ∀ {q q₁ : MvPolynomial σ B} {k : ℕ}, c ^ k * q - q₁ ∈ Ideal.span {g} → ∀ y : σ → B,
      eval y g = 0 → eval y q₁ = eval y c ^ k * eval y q := fun {q q₁ k} h y hy => by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
    have := congrArg (eval y) ha
    rw [map_mul, hy, mul_zero, map_sub, map_mul, map_pow] at this
    exact (sub_eq_zero.1 this.symm).symm
  have hne : killVars K (D₁ * c) ≠ 0 := fun h0 => by
    have := congrArg (eval x₀) h0
    rw [eval_killVars_of_eq_zero hx₀, map_mul, hev hDmem x₀ hgx, map_zero, mul_eq_zero,
      mul_eq_zero] at this
    exact this.elim (fun h => h.elim (fun h => pow_ne_zero _ hcx h) hDx) hcx
  have h0 : killVars K p₁ = 0 := by
    refine (mul_eq_zero.1 (MvPolynomial.funext fun x => ?_ :
      killVars K p₁ * killVars K (D₁ * c) = 0)).resolve_right hne
    rw [map_mul, eval_killVars, eval_killVars, map_zero, map_mul]
    set y := Kᶜ.indicator x with hy
    by_cases hcy : eval y c = 0
    · rw [hcy, mul_zero, mul_zero]
    let y' := Function.update y j (-(eval y r) / eval y c)
    have hy' : ∀ v ∈ K, y' v = 0 := fun v hv => by
      simp [y', Function.update_of_ne (fun e : v = j => hj (e ▸ hv)), hy, hv]
    have hgy : eval y' g = 0 := by
      rw [hg, map_add, map_mul, eval_X, eval_update_of_mem_freeOf hc,
        eval_update_of_mem_freeOf hr, show y' j = -(eval y r) / eval y c from
          Function.update_self .., mul_div_cancel₀ _ hcy, neg_add_cancel]
    rw [← eval_update_of_mem_freeOf hp₁ y (-(eval y r) / eval y c),
      ← eval_update_of_mem_freeOf hD₁ y (-(eval y r) / eval y c), hev hmem y' hgy,
      hev hDmem y' hgy]
    by_cases hDy : eval y' D = 0
    · rw [hDy, mul_zero, zero_mul, mul_zero]
    · rw [hp y' hy' hDy hgy, mul_zero, zero_mul]
  refine ⟨m, ?_⟩
  rw [show c ^ m * p = (c ^ m * p - p₁) + (p₁ - killVars K p₁) by rw [h0]; ring]
  exact add_mem (Ideal.span_mono Set.subset_union_right hmem)
    (Ideal.span_mono Set.subset_union_left (sub_killVars_mem K p₁))

/-- **Variables and a minor of four others.** -/
theorem cutsOutRegularly_append_minor {L : List σ} (hL : L.Nodup) {a : Fin 4 → σ}
    (ha : Function.Injective a) (haL : ∀ k, a k ∉ L) {x₀ : σ → B} (hx₀ : ∀ v ∈ L, x₀ v = 0)
    (hgx : x₀ (a 0) * x₀ (a 1) = x₀ (a 2) * x₀ (a 3)) (hax : ∀ k, x₀ (a k) ≠ 0)
    (hDx : eval x₀ D ≠ 0)
    (hrad : D ∈ (Ideal.ofList (L.map X) ⊔ Ideal.span (Set.range fun k => X (a k))).radical) :
    CutsOutRegularly D (L.map X ++ [X (a 0) * X (a 1) - X (a 2) * X (a 3)]) := by
  let g : MvPolynomial σ B := X (a 0) * X (a 1) - X (a 2) * X (a 3)
  let c : Fin 4 → MvPolynomial σ B := ![X (a 1), X (a 0), -X (a 3), -X (a 2)]
  have hX : ∀ {k l : Fin 4}, k ≠ l → (X (a k) : MvPolynomial σ B) ∈ freeOf B (a l) :=
    fun h => X_mem_freeOf fun e => h (ha e)
  have hc : ∀ k, c k ∈ freeOf B (a k) := fun k => match k with
    | 0 => hX (k := 1) (l := 0) (by decide)
    | 1 => hX (k := 0) (l := 1) (by decide)
    | 2 => neg_mem (hX (k := 3) (l := 2) (by decide))
    | 3 => neg_mem (hX (k := 2) (l := 3) (by decide))
  have hr : ∀ k, g - c k * X (a k) ∈ freeOf B (a k) := fun k => match k with
    | 0 => by
      show g - X (a 1) * X (a 0) ∈ _
      rw [show g - X (a 1) * X (a 0) = -(X (a 2) * X (a 3)) by simp only [g]; ring]
      exact neg_mem (mul_mem (hX (by decide)) (hX (by decide)))
    | 1 => by
      show g - X (a 0) * X (a 1) ∈ _
      rw [show g - X (a 0) * X (a 1) = -(X (a 2) * X (a 3)) by simp only [g]; ring]
      exact neg_mem (mul_mem (hX (by decide)) (hX (by decide)))
    | 2 => by
      show g - -X (a 3) * X (a 2) ∈ _
      rw [show g - -X (a 3) * X (a 2) = X (a 0) * X (a 1) by simp only [g]; ring]
      exact mul_mem (hX (by decide)) (hX (by decide))
    | 3 => by
      show g - -X (a 2) * X (a 3) ∈ _
      rw [show g - -X (a 2) * X (a 3) = X (a 0) * X (a 1) by simp only [g]; ring]
      exact mul_mem (hX (by decide)) (hX (by decide))
  have hLfree : ∀ k, ∀ q ∈ L.map (X (R := B)), q ∈ freeOf B (a k) := fun k _ hq =>
    mem_freeOf_of_mem_map_X (haL k) hq
  have hrad' : D ∈ (Ideal.ofList (L.map X) ⊔ Ideal.span (Set.range c)).radical := by
    refine Ideal.radical_mono (sup_le le_sup_left (Ideal.span_le.2 ?_)) hrad
    rintro _ ⟨k, rfl⟩
    exact Ideal.mem_sup_right <| match k with
      | 0 => Ideal.subset_span ⟨1, rfl⟩
      | 1 => Ideal.subset_span ⟨0, rfl⟩
      | 2 => neg_mem_iff.1 (Ideal.subset_span ⟨3, rfl⟩)
      | 3 => neg_mem_iff.1 (Ideal.subset_span ⟨2, rfl⟩)
  have hgx' : eval x₀ g = 0 := by simp [g, hgx]
  have hset : {q | q ∈ L.map (X (R := B))} = X '' {v | v ∈ L} := by ext; simp
  constructor
  · intro p hp
    rw [setOf_mem_append_singleton, hset, Set.insert_eq, Set.union_comm] at hp ⊢
    let J : Ideal (MvPolynomial σ B) :=
      Submodule.comap (LinearMap.mulRight (MvPolynomial σ B) p)
        (Ideal.span (X '' {v | v ∈ L} ∪ {g}))
    suffices hle : Ideal.ofList (L.map X) ⊔ Ideal.span (Set.range c) ≤ J.radical by
      have h' := Ideal.radical_mono hle hrad'
      rwa [Ideal.radical_idem] at h'
    refine sup_le (le_trans (fun q hq => ?_) Ideal.le_radical) (Ideal.span_le.2 ?_)
    · exact Ideal.mul_mem_right p _ (Ideal.span_mono Set.subset_union_left
        (show q ∈ Ideal.span (X '' {v | v ∈ L}) from hset ▸ hq))
    rintro _ ⟨k, rfl⟩
    refine exists_pow_mul_mem_of_vanishing_witness (hc k) (hr k) (add_sub_cancel _ _).symm
      (haL k) hx₀ hgx' ?_ hDx fun x hx hD hg => hp x ?_ hD
    · exact match k with
        | 0 => by simpa [c] using hax 1
        | 1 => by simpa [c] using hax 0
        | 2 => by simpa [c] using hax 3
        | 3 => by simpa [c] using hax 2
    · rintro q (⟨v, hv, rfl⟩ | rfl)
      · rw [eval_X]
        exact hx v hv
      · exact hg
  · refine regular_append_singleton (fun i hi h hmem => ?_) fun _ hmem =>
      exists_pow_mul_mem_of_linear_family a c hLfree hc hr hrad' hmem
    have key := exists_pow_mul_mem_of_variables (D := D) hL (tail := []) (by simp)
    simp only [List.append_nil] at key
    exact key i hi h hmem

end Polynomials

end OblomkovRozansky

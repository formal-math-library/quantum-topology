import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Tactic.LinearCombination

/-!
# Weighted representations of a based root datum

A representation of a based root datum `(P, b)` over a field `k` is a vector space graded by the
weight lattice with raising and lowering operators `e i`, `f i` for the simple roots that satisfy
`[e i, f j] = δ i j ⟨μ, αᵢ^∨⟩` on weight `μ`. This is what a representation of a split reductive
group with that based root datum differentiates to; no Serre relation is imposed.

## Main definitions and results

* `RootPairing.Base.WeightRep`: these representations.
* `RootPairing.Base.WeightRep.opposite`: exchanging `e` with `f` and `μ` with `-μ`.
* `RootPairing.Base.WeightRep.eq_zero_of_f_pow_apply`: the `m`th power of `f i` is injective on a
  weight with value `m ≥ 0` at `αᵢ^∨` when `e i` is locally nilpotent there.
* `RootPairing.Base.WeightRep.exists_nat_of_singular`: singular weights are dominant.
* `RootPairing.Base.WeightRep.wt_reflection_ne_bot`: the weights are stable under the Weyl group.
-/

noncomputable section

open Function

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

open Classical in
/-- A representation of the based root datum `(P, b)` on `V`: weight spaces indexed by the weight
lattice, and operators for the simple roots that move the weights by `± αᵢ` and have the
commutators of `sl₂`. -/
structure WeightRep (k : Type*) [Field k] (b : P.Base) (V : Type*) [AddCommGroup V]
    [Module k V] where
  /-- The weight spaces. -/
  wt : X → Submodule k V
  /-- The raising operators. -/
  e : b.support → Module.End k V
  /-- The lowering operators. -/
  f : b.support → Module.End k V
  iSupIndep_wt : iSupIndep wt
  iSup_wt : ⨆ μ, wt μ = ⊤
  e_mem : ∀ (i : b.support) μ, ∀ x ∈ wt μ, e i x ∈ wt (μ + P.root i)
  f_mem : ∀ (i : b.support) μ, ∀ x ∈ wt μ, f i x ∈ wt (μ - P.root i)
  comm : ∀ i j μ, ∀ x ∈ wt μ,
    e i (f j x) - f j (e i x) = if i = j then ((P.coroot' i μ : ℤ) : k) • x else 0

namespace WeightRep

variable {k : Type*} [Field k] {b : P.Base} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : WeightRep k b V)

/-- Linear maps that agree on every weight space are equal. -/
theorem hom_ext {g g' : V →ₗ[k] W} (h : ∀ μ, ∀ x ∈ ρ.wt μ, g x = g' x) : g = g' := by
  refine LinearMap.ext fun x => ?_
  have hle : ⨆ μ, ρ.wt μ ≤ LinearMap.eqLocus g g' := iSup_le fun μ y hy => h μ y hy
  exact hle (ρ.iSup_wt ▸ Submodule.mem_top)

/-- The commutator of `e i` with `f i`. -/
theorem e_f_apply (i : b.support) {μ : X} {x : V} (hx : x ∈ ρ.wt μ) :
    ρ.e i (ρ.f i x) = ρ.f i (ρ.e i x) + ((P.coroot' i μ : ℤ) : k) • x := by
  have h := ρ.comm i i μ x hx
  rw [if_pos rfl] at h
  rw [← h]; abel

/-- The operators of different simple roots commute. -/
theorem e_f_apply_of_ne {i j : b.support} (hij : i ≠ j) (x : V) :
    ρ.e i (ρ.f j x) = ρ.f j (ρ.e i x) := by
  suffices ρ.e i ∘ₗ ρ.f j = ρ.f j ∘ₗ ρ.e i from LinearMap.congr_fun this x
  refine ρ.hom_ext fun μ y hy => sub_eq_zero.1 ?_
  simpa [hij] using ρ.comm i j μ y hy

/-- Exchanging `e` with `f` and `μ` with `-μ` gives another representation. -/
def opposite : WeightRep k b V where
  wt μ := ρ.wt (-μ)
  e := ρ.f
  f := ρ.e
  iSupIndep_wt := ρ.iSupIndep_wt.comp neg_injective
  iSup_wt := by
    rw [← ρ.iSup_wt]; exact neg_surjective.iSup_comp ρ.wt
  e_mem i μ x hx := by
    rw [neg_add, ← sub_eq_add_neg]; exact ρ.f_mem i _ x hx
  f_mem i μ x hx := by
    rw [neg_sub, sub_eq_neg_add]; exact ρ.e_mem i _ x hx
  comm i j μ x hx := by
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, ρ.e_f_apply i hx]
      simp
    · rw [if_neg h, ρ.e_f_apply_of_ne (Ne.symm h) x, sub_self]

/-- The powers of `f i` lower the weight. -/
theorem f_pow_mem (i : b.support) {μ : X} {x : V} (hx : x ∈ ρ.wt μ) :
    ∀ n : ℕ, (ρ.f i ^ n) x ∈ ρ.wt (μ - n • P.root i)
  | 0 => by simpa using hx
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
    exact ρ.f_mem i _ _ (f_pow_mem i hx n)

/-- The powers of `e i` raise the weight. -/
theorem e_pow_mem (i : b.support) {μ : X} {x : V} (hx : x ∈ ρ.wt μ) :
    ∀ n : ℕ, (ρ.e i ^ n) x ∈ ρ.wt (μ + n • P.root i)
  | 0 => by simpa using hx
  | n + 1 => by
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact ρ.e_mem i _ _ (e_pow_mem i hx n)

/-- The value at `αᵢ^∨` of a weight moved by multiples of `αᵢ`. -/
theorem coroot'_sub_nsmul (i : ι) (μ : X) (n : ℕ) :
    P.coroot' i (μ - n • P.root i) = P.coroot' i μ - 2 * n := by
  simp [mul_comm]

/-- The commutator of `e i` with a power of `f i`. -/
theorem e_f_pow_succ (i : b.support) {μ : X} {x : V} (hx : x ∈ ρ.wt μ) :
    ∀ n : ℕ, ρ.e i ((ρ.f i ^ (n + 1)) x) = (ρ.f i ^ (n + 1)) (ρ.e i x) +
      (((n + 1 : ℕ) * (P.coroot' i μ - n) : ℤ) : k) • (ρ.f i ^ n) x
  | 0 => by simpa using ρ.e_f_apply i hx
  | n + 1 => by
    rw [pow_succ' (ρ.f i) (n + 1), Module.End.mul_apply,
      ρ.e_f_apply i (ρ.f_pow_mem i hx (n + 1)), e_f_pow_succ i hx n, map_add, map_smul,
      coroot'_sub_nsmul, Module.End.mul_apply, pow_succ' (ρ.f i) n, Module.End.mul_apply,
      add_assoc, Module.End.mul_apply, ← add_smul]
    congr 2
    push_cast
    ring

variable [CharZero k]

/-- On a weight with value `m ≥ 0` at `αᵢ^∨` where `e i` is locally nilpotent, `f i ^ m` is
injective. -/
theorem eq_zero_of_f_pow_apply (i : b.support) {μ : X} {x : V} (hx : x ∈ ρ.wt μ) {p : ℕ}
    (hp : (ρ.e i ^ p) x = 0) {m : ℕ} (hm : P.coroot' i μ = m)
    (hf : (ρ.f i ^ m) x = 0) : x = 0 := by
  induction p generalizing μ x m with
  | zero => simpa using hp
  | succ p ih =>
    have hex : ρ.e i x = 0 := by
      refine ih (ρ.e_mem i μ x hx) (by rwa [pow_succ, Module.End.mul_apply] at hp) (m := m + 2)
        (by rw [map_add, hm, P.root_coroot'_eq_pairing, P.pairing_same, Nat.cast_add]; rfl) ?_
      have h := ρ.e_f_pow_succ i hx (m + 1)
      have h1 : (ρ.f i ^ (m + 1)) x = 0 := by
        rw [pow_succ', Module.End.mul_apply, hf, map_zero]
      have h2 : (ρ.f i ^ (m + 1 + 1)) x = 0 := by
        rw [pow_succ', Module.End.mul_apply, h1, map_zero]
      simpa [h1, h2] using h.symm
    have hzero : ∀ n ≤ m, (ρ.f i ^ n) x = 0 → x = 0 := by
      intro n
      induction n with
      | zero => intro _ h; simpa using h
      | succ n ihn =>
        intro hn h
        refine ihn (by omega) ?_
        have h3 := ρ.e_f_pow_succ i hx n
        rw [h, map_zero, hex, map_zero, zero_add, eq_comm, smul_eq_zero] at h3
        refine h3.resolve_left ?_
        rw [hm, Int.cast_eq_zero, mul_eq_zero]
        omega
    exact hzero m le_rfl hf

/-- A nonzero vector killed by `e i` on which `f i` is nilpotent has a natural value `m` at
`αᵢ^∨`, and `f i ^ (m + 1)` kills it. -/
theorem exists_nat_of_singular (i : b.support) {μ : X} {x : V} (hx : x ∈ ρ.wt μ) (h0 : x ≠ 0)
    (he : ρ.e i x = 0) {p : ℕ} (hp : (ρ.f i ^ p) x = 0) :
    ∃ m : ℕ, P.coroot' i μ = m ∧ (ρ.f i ^ (m + 1)) x = 0 := by
  induction p with
  | zero => exact absurd (by simpa using hp) h0
  | succ p ih =>
    by_cases hp' : (ρ.f i ^ p) x = 0
    · exact ih hp'
    · have h := ρ.e_f_pow_succ i hx p
      rw [hp, map_zero, he, map_zero, zero_add, eq_comm, smul_eq_zero, Int.cast_eq_zero,
        mul_eq_zero] at h
      refine ⟨p, ?_, hp⟩
      rcases h.resolve_right hp' with h | h <;> omega

/-- The weights of a representation in which `e i` and `f i` are locally nilpotent are stable
under the simple reflection. -/
theorem wt_reflection_ne_bot (i : b.support) (he : ∀ x, ∃ p : ℕ, (ρ.e i ^ p) x = 0)
    (hf : ∀ x, ∃ p : ℕ, (ρ.f i ^ p) x = 0) {μ : X} (h : ρ.wt μ ≠ ⊥) :
    ρ.wt (P.reflection i μ) ≠ ⊥ := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [reflection_apply]
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (P.coroot' i μ)
  · obtain ⟨p, hp⟩ := he x
    refine (Submodule.ne_bot_iff _).2 ⟨(ρ.f i ^ m) x, ?_,
      fun h1 => h0 (ρ.eq_zero_of_f_pow_apply i hx hp hm h1)⟩
    rw [hm, natCast_zsmul]
    exact ρ.f_pow_mem i hx m
  · obtain ⟨p, hp⟩ := hf x
    refine (Submodule.ne_bot_iff _).2 ⟨(ρ.e i ^ m) x, ?_, fun h1 => h0 <|
      ρ.opposite.eq_zero_of_f_pow_apply i (μ := -μ) (by show x ∈ ρ.wt (- -μ); rwa [neg_neg]) hp
        (by rw [map_neg, hm, neg_neg]) h1⟩
    rw [hm, neg_smul, sub_neg_eq_add, natCast_zsmul]
    exact ρ.e_pow_mem i hx m

end WeightRep

end RootPairing.Base

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Step
import Canon.Lemmas.Subfactor.StringAlgebra.StabilityUnit

/-!
# Matrices over the string algebra and matrices on pairs of an index and a path

A rectangular matrix over the string algebra of a graph `L` whose entries lie in the `n`-th
level is the same thing as a complex matrix on the pairs of an index and a path of length `n`
that vanishes between paths with different end points. This file is the dictionary between the
two descriptions: it is compatible with differences and with the inclusion of a level into the
next one, and it computes the two-norm.

## Main definitions

* `Subfactor.StringGraph.normSq`: the squared two-norm of a rectangular matrix over the string
  algebra.
* `Subfactor.StringGraph.IsLevelMat`: a matrix on the pairs of an index and a path that vanishes
  between paths with different end points.
* `Subfactor.StringGraph.ofLevelMat`: the matrix over the string algebra of a matrix on the
  pairs of an index and a path.

## Main results

* `Subfactor.StringGraph.exists_ofLevelMat_eq`, `Subfactor.StringGraph.ofLevelMat_injective`:
  the matrices over the string algebra with entries in the `n`-th level are exactly the matrices
  of the level matrices, in one way.
* `Subfactor.StringGraph.ofLevelMat_inclMat`: the inclusion into the next level.
* `Subfactor.StringGraph.normSq_ofLevelMat`: the two-norm through the dictionary.
-/

open Matrix

namespace Subfactor

namespace StringGraph

variable (L : StringGraph) {J J' : Type*} [Fintype J] [Fintype J'] (n : ℕ)

/-- The squared two-norm of a rectangular matrix over the string algebra. -/
noncomputable def normSq (ξ : Matrix J' J L.Alg) : ℝ :=
  ∑ j, ∑ k, (L.tr (star (ξ j k) * ξ j k)).re

/-- A matrix on the pairs of an index and a path is a level matrix when it vanishes between paths
with different end points. -/
def IsLevelMat (Ξ : Matrix (J' × L.Path n) (J × L.Path n) ℂ) : Prop :=
  ∀ q q', q.2.last ≠ q'.2.last → Ξ q q' = 0

/-- The matrix over the string algebra of a matrix on the pairs of an index and a path (its blocks
are cut down to the level). -/
noncomputable def ofLevelMat (Ξ : Matrix (J' × L.Path n) (J × L.Path n) ℂ) : Matrix J' J L.Alg :=
  Matrix.of fun f e => L.ofLevel n
    ⟨Matrix.of fun η η' => if η.last = η'.last then Ξ (f, η) (e, η') else 0,
      fun _ _ h => if_neg h⟩

variable {n}

omit [Fintype J] [Fintype J'] in
/-- The entries of the matrix over the string algebra of a matrix on the pairs of an index and a
path. -/
theorem ofLevelMat_apply (Ξ : Matrix (J' × L.Path n) (J × L.Path n) ℂ) (f : J') (e : J) :
    L.ofLevelMat n Ξ f e = L.ofLevel n
      ⟨Matrix.of fun η η' => if η.last = η'.last then Ξ (f, η) (e, η') else 0,
        fun _ _ h => if_neg h⟩ :=
  rfl

omit [Fintype J] [Fintype J'] in
/-- A matrix over the string algebra with entries in the `n`-th level is the matrix of a level
matrix. -/
theorem exists_ofLevelMat_eq {ξ : Matrix J' J L.Alg} (hξ : ∀ f e, ξ f e ∈ L.level n) :
    ∃ Ξ : Matrix (J' × L.Path n) (J × L.Path n) ℂ, L.IsLevelMat n Ξ ∧ L.ofLevelMat n Ξ = ξ := by
  choose y hy using fun f e => mem_level_iff.1 (hξ f e)
  refine ⟨Matrix.of fun q q' => (y q.1 q'.1).1 q.2 q'.2,
    fun q q' h => mem_Level.1 (y q.1 q'.1).2 q.2 q'.2 h, ?_⟩
  ext f e
  rw [ofLevelMat_apply, ← hy f e]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  change (if η.last = η'.last then (y f e).1 η η' else 0) = (y f e).1 η η'
  by_cases hl : η.last = η'.last
  · rw [if_pos hl]
  · rw [if_neg hl, mem_Level.1 (y f e).2 η η' hl]

omit [Fintype J] [Fintype J'] in
/-- A level matrix is determined by its matrix over the string algebra. -/
theorem ofLevelMat_injective {Ξ Ξ' : Matrix (J' × L.Path n) (J × L.Path n) ℂ}
    (h : L.IsLevelMat n Ξ) (h' : L.IsLevelMat n Ξ') (heq : L.ofLevelMat n Ξ = L.ofLevelMat n Ξ') :
    Ξ = Ξ' := by
  ext ⟨f, η⟩ ⟨e, η'⟩
  by_cases hl : η.last = η'.last
  · have h1 := L.ofLevel_injective n (congrFun (congrFun heq f) e)
    have h2 := congrFun (congrFun (congrArg Subtype.val h1) η) η'
    change (if η.last = η'.last then Ξ (f, η) (e, η') else 0) =
      if η.last = η'.last then Ξ' (f, η) (e, η') else 0 at h2
    rwa [if_pos hl, if_pos hl] at h2
  · rw [h (f, η) (e, η') hl, h' (f, η) (e, η') hl]

omit [Fintype J] [Fintype J'] in
/-- The matrix over the string algebra of a difference. -/
theorem ofLevelMat_sub (Ξ Ξ' : Matrix (J' × L.Path n) (J × L.Path n) ℂ) :
    L.ofLevelMat n (Ξ - Ξ') = L.ofLevelMat n Ξ - L.ofLevelMat n Ξ' := by
  ext f e
  rw [Matrix.sub_apply, ofLevelMat_apply, ofLevelMat_apply, ofLevelMat_apply, ← map_sub]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  change (if η.last = η'.last then Ξ (f, η) (e, η') - Ξ' (f, η) (e, η') else 0) =
    (if η.last = η'.last then Ξ (f, η) (e, η') else 0) -
      if η.last = η'.last then Ξ' (f, η) (e, η') else 0
  by_cases hl : η.last = η'.last
  · rw [if_pos hl, if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl, if_neg hl, sub_zero]

omit [Fintype J] [Fintype J'] in
/-- The inclusion into the next level of any matrix is a level matrix. -/
theorem isLevelMat_inclMat (Ξ : Matrix (J' × L.Path n) (J × L.Path n) ℂ) :
    L.IsLevelMat (n + 1) (L.inclMat Ξ) :=
  fun q q' h => (L.inclMat_apply Ξ q q').trans (if_neg h)

omit [Fintype J] [Fintype J'] in
/-- The matrix over the string algebra of a level matrix is that of its inclusion into the next
level. -/
theorem ofLevelMat_inclMat {Ξ : Matrix (J' × L.Path n) (J × L.Path n) ℂ}
    (h : L.IsLevelMat n Ξ) : L.ofLevelMat (n + 1) (L.inclMat Ξ) = L.ofLevelMat n Ξ := by
  ext f e
  rw [ofLevelMat_apply, ofLevelMat_apply, ← L.ofLevel_inclSucc n]
  congr 1
  refine Subtype.ext (Matrix.ext fun η η' => ?_)
  rw [inclSucc_apply]
  change (if η.last = η'.last then L.inclMat Ξ (f, η) (e, η') else 0) =
    if η.last = η'.last then
      (if η.init.last = η'.init.last then Ξ (f, η.init) (e, η'.init) else 0) else 0
  by_cases hl : η.last = η'.last
  · rw [if_pos hl, if_pos hl, inclMat_apply, if_pos hl]
    by_cases hi : η.init.last = η'.init.last
    · rw [if_pos hi]
    · rw [if_neg hi, h (f, η.init) (e, η'.init) hi]
  · rw [if_neg hl, if_neg hl]

/-- The two-norm through the dictionary. -/
theorem normSq_ofLevelMat {Ξ : Matrix (J' × L.Path n) (J × L.Path n) ℂ}
    (h : L.IsLevelMat n Ξ) :
    L.normSq (L.ofLevelMat n Ξ) =
      (L.β ^ n * L.mass)⁻¹ * ∑ q, ∑ q', L.μ q'.2.last * Complex.normSq (Ξ q q') := by
  have key : ∀ (f : J') (e : J),
      (L.tr (star (L.ofLevelMat n Ξ f e) * L.ofLevelMat n Ξ f e)).re =
        (L.β ^ n * L.mass)⁻¹ *
          ∑ η' : L.Path n, ∑ η : L.Path n, L.μ η'.last * Complex.normSq (Ξ (f, η) (e, η')) := by
    intro f e
    rw [ofLevelMat_apply, tr_star_mul_self_ofLevel]
    congr 1
    refine Finset.sum_congr rfl fun η' _ => Finset.sum_congr rfl fun η _ => ?_
    change L.μ η'.last * Complex.normSq (if η.last = η'.last then Ξ (f, η) (e, η') else 0) = _
    by_cases hl : η.last = η'.last
    · rw [if_pos hl]
    · rw [if_neg hl, h (f, η) (e, η') hl]
  have hmul : ∀ S : J' → J → ℝ, ∑ f, ∑ e, (L.β ^ n * L.mass)⁻¹ * S f e =
      (L.β ^ n * L.mass)⁻¹ * ∑ f, ∑ e, S f e := by
    intro S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
  rw [normSq, Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => key f e, hmul]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fintype.sum_prod_type]
  calc ∑ e, ∑ η' : L.Path n, ∑ η : L.Path n, L.μ η'.last * Complex.normSq (Ξ (f, η) (e, η'))
      = ∑ e, ∑ η : L.Path n, ∑ η' : L.Path n, L.μ η'.last * Complex.normSq (Ξ (f, η) (e, η')) :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ η : L.Path n, ∑ e, ∑ η' : L.Path n, L.μ η'.last * Complex.normSq (Ξ (f, η) (e, η')) :=
        Finset.sum_comm

end StringGraph

end Subfactor

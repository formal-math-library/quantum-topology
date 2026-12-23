import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ColourPlaces
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.TopVectors

/-!
# Colours with highest vectors and the outer blocks of a sector

A colouring of a module splits it by equivariant projections, each with a Casimir value and a
highest vector. A sector has the colour `none` at a first place, then tokens along a list read
from its end, and the same tokens at the last places; the tensors of their highest vectors are
highest for every block, of the sums of the weights.

## Main definitions

* `Canon.FiniteType.KZ.IsColouring`, `Canon.FiniteType.KZ.IsColouredSummand`
* `Canon.FiniteType.KZ.tokenColour`, `Canon.FiniteType.KZ.strandColour`
* `Canon.FiniteType.KZ.topTensor`, `Canon.FiniteType.KZ.sectorWeight`

## Main results

* `Canon.FiniteType.KZ.sum_tokenColour`, `Canon.FiniteType.KZ.sum_strandColour`
* `Canon.FiniteType.KZ.blockLie_topTensor`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra

/-- The entries of a list counted from its end sum up to the sums of its last parts. -/
theorem sum_get_rev {α A : Type*} [AddCommMonoid A] (f : α → A) (η : List α) :
    ∀ {k : ℕ} (hk : k ≤ η.length), ∑ j : Fin k, f (η.get (Fin.castLE hk j).rev) =
      ((η.drop (η.length - k)).map f).sum
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Fin.sum_univ_castSucc, List.drop_eq_getElem_cons (show η.length - (k + 1) < η.length by
      omega), List.map_cons, List.sum_cons, add_comm,
      show η.length - (k + 1) + 1 = η.length - k by omega, ← sum_get_rev f η (by omega : k ≤ _)]
    refine congrArg₂ (· + ·) ?_ rfl
    simp [Fin.rev, List.get_eq_getElem]

/-- An element of a mapped list, by the part after it. -/
theorem exists_of_cons_suffix_map {α β : Type*} {η : List α} {g : α → β} {x : β} {τ : List β}
    (h : x :: τ <:+ η.map g) : ∃ hk : τ.length < η.length,
      x = g (η.get (Fin.rev ⟨τ.length, hk⟩)) ∧ τ = (η.drop (η.length - τ.length)).map g := by
  have h₁ := List.suffix_iff_eq_drop.1 h
  have h₂ := List.suffix_iff_eq_drop.1 ((List.suffix_cons x τ).trans h)
  have hl := h.length_le
  simp only [List.length_cons, List.length_map] at h₁ h₂ hl
  refine ⟨hl, ?_, h₂.trans (List.map_drop ..).symm⟩
  rw [List.drop_eq_getElem_cons (by simp; omega), List.cons.injEq] at h₁
  rw [h₁.1, List.getElem_map]
  simp [Fin.rev, List.get_eq_getElem]

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {Y V : Type} [AddCommGroup Y] [Module ℂ Y]
  [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y] [AddCommGroup V] [Module ℂ V]
  {R : Type} [Fintype R]

variable (D) in
/-- Orthogonal equivariant projections summing to one, each with a Casimir value and a highest
vector of its weight. -/
structure IsColouring [Fintype I] (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ)
    (π : Option R → Module.End ℂ Y) (w : Option R → I → ℤ) (top : Option R → Y) : Prop where
  equivariant : ∀ c (x : D.lieAlgebra ℂ) y, π c ⁅x, y⁆ = ⁅x, π c y⁆
  sum_eq_one : ∑ c, π c = 1
  orth : ∀ c c', c ≠ c' → π c * π c' = 0
  casimir : ∀ c, actProduct (LieModule.toEnd ℂ (D.lieAlgebra ℂ) Y) t * π c =
    (D.casimirValue (w c) : ℂ) • π c
  genH_top : ∀ c i, ⁅genH ℂ (Matrix.of D.a) i, top c⁆ = (w c i : ℂ) • top c
  genE_top : ∀ c i, ⁅genE ℂ (Matrix.of D.a) i, top c⁆ = 0
  proj_top : ∀ c, π c (top c) = top c

variable (D) in
open Classical in
/-- An equivariant embedding on whose source the colours in `S` restrict to a splitting. -/
structure IsColouredSummand [LieRingModule (D.lieAlgebra ℂ) V] (π : Option R → Module.End ℂ Y)
    (ι : V →ₗ[ℂ] Y) (piV : R → Module.End ℂ V) (S : Set R) : Prop where
  equivariant : ∀ (x : D.lieAlgebra ℂ) v, ι ⁅x, v⁆ = ⁅x, ι v⁆
  injective : Injective ι
  comp : ∀ r ∈ S, ∀ v, π (some r) (ι v) = ι (piV r v)
  sum_eq : ∀ v, ∑ r with r ∈ S, piV r v = v

/-- The colour of the token at the place `j` of a row along `η`, read from its end. -/
def tokenColour (tok : I → R) (η : List I) (j : Fin η.length) : Option R :=
  some (tok (η.get j.rev))

/-- The colours of the first block: the fixed strand and the tokens along `η`. -/
def strandColour (tok : I → R) (η : List I) : Fin (η.length + 1) → Option R :=
  Fin.cons none (tokenColour tok η)

/-- The tensor of the highest vectors of given colours. -/
def topTensor (top : Option R → Y) {m : ℕ} (cs : Fin m → Option R) : ⨂[ℂ] _ : Fin m, Y :=
  PiTensorProduct.tprod ℂ fun a => top (cs a)

/-- The weight of the first `k` tokens of a row along `η`. -/
def tokenWeight (w : Option R → I → ℤ) (tok : I → R) (η : List I) (k : ℕ) : I → ℤ :=
  ((η.drop (η.length - k)).map fun i => w (some (tok i))).sum

/-- The weight of the places up to `k` tokens of the second row of a sector of weight `μ`. -/
def sectorWeight (w : Option R → I → ℤ) (tok : I → R) (η : List I) (μ : I → ℤ) (k : ℕ) : I → ℤ :=
  w none + tokenWeight w tok η η.length + μ + tokenWeight w tok η k

variable {w : Option R → I → ℤ} {tok : I → R} {η : List I}

omit [DecidableEq I] [Fintype R] in
/-- The weight of all tokens. -/
theorem tokenWeight_length :
    tokenWeight w tok η η.length = (η.map fun i => w (some (tok i))).sum := by
  simp [tokenWeight]

omit [DecidableEq I] [Fintype R] in
/-- The weight of no tokens. -/
theorem tokenWeight_zero : tokenWeight w tok η 0 = 0 := by
  simp [tokenWeight]

omit [DecidableEq I] [Fintype R] in
/-- The weights of the first tokens of a row. -/
theorem sum_tokenColour {k : ℕ} (hk : k ≤ η.length) :
    ∑ a ∈ ({a | (a : ℕ) < k} : Finset (Fin η.length)), w (tokenColour tok η a) =
      tokenWeight w tok η k := by
  rw [sum_filter_lt hk]
  exact sum_get_rev (fun i => w (some (tok i))) η hk

omit [DecidableEq I] [Fintype R] in
/-- The weights of the first places of the first block. -/
theorem sum_strandColour {k : ℕ} (hk : k ≤ η.length) :
    ∑ a ∈ ({a | (a : ℕ) < k + 1} : Finset (Fin (η.length + 1))), w (strandColour tok η a) =
      w none + tokenWeight w tok η k := by
  rw [sum_filter_lt (show k + 1 ≤ η.length + 1 by omega), Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) (by simp [strandColour]) ((Finset.sum_congr rfl fun j _ => ?_).trans
    (sum_get_rev (fun i => w (some (tok i))) η hk))
  rw [show Fin.castLE (show k + 1 ≤ η.length + 1 by omega) j.succ = (Fin.castLE hk j).succ from
    Fin.ext rfl, strandColour, Fin.cons_succ]
  rfl

variable [Fintype I] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {π : Option R → Module.End ℂ Y}
  {top : Option R → Y}

namespace IsColouring

variable (h : IsColouring D t π w top)
include h

/-- The projections are idempotent. -/
theorem mul_self (c : Option R) : π c * π c = π c := by
  conv_rhs => rw [← mul_one (π c), ← h.sum_eq_one, Finset.mul_sum,
    Finset.sum_eq_single c (fun c' _ hc => h.orth c c' hc.symm) (by simp)]

/-- The sum of the colours other than `none` fixes each of them. -/
theorem sum_some_mul (r : R) : (∑ r, π (some r)) * π (some r) = π (some r) := by
  rw [Finset.sum_mul, Finset.sum_eq_single r
    (fun r' _ hr => h.orth _ _ (by simpa using hr)) (by simp), h.mul_self]

/-- The sum of the colours other than `none` is idempotent. -/
theorem sum_some_mul_self : (∑ r, π (some r)) * ∑ r, π (some r) = ∑ r, π (some r) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => h.sum_some_mul r

/-- The sum of the colours other than `none` is equivariant. -/
theorem sum_some_equivariant (x : D.lieAlgebra ℂ) (y : Y) :
    (∑ r, π (some r)) ⁅x, y⁆ = ⁅x, (∑ r, π (some r)) y⁆ := by
  simp only [LinearMap.sum_apply, h.equivariant, lie_sum]

/-- The sum of the colours other than `none` fixes their highest vectors. -/
theorem sum_some_top (r : R) : (∑ r, π (some r)) (top (some r)) = top (some r) := by
  rw [← h.proj_top (some r), ← Module.End.mul_apply, h.sum_some_mul]

variable [LieRingModule (D.lieAlgebra ℂ) V] {ι : V →ₗ[ℂ] Y} {piV : R → Module.End ℂ V} {S : Set R}
  (hV : IsColouredSummand D π ι piV S)
include hV

/-- The sum of the colours other than `none` fixes the summand. -/
theorem sum_some_summand (v : V) : (∑ r, π (some r)) (ι v) = ι v := by
  classical
  conv_lhs => rw [← hV.sum_eq v]
  conv_rhs => rw [← hV.sum_eq v]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← hV.comp r (Finset.mem_filter.1 hr).2, ← Module.End.mul_apply, h.sum_some_mul]

/-- The restricted projections are idempotent. -/
theorem mul_self_summand : ∀ r ∈ S, piV r * piV r = piV r := fun r hr =>
  LinearMap.ext fun v => hV.injective (by
    rw [Module.End.mul_apply, ← hV.comp r hr, ← hV.comp r hr, ← Module.End.mul_apply, h.mul_self])

/-- The restricted projections are orthogonal. -/
theorem orth_summand : ∀ r ∈ S, ∀ r' ∈ S, r ≠ r' → piV r * piV r' = 0 := fun r hr r' hr' hne =>
  LinearMap.ext fun v => hV.injective (by
    rw [Module.End.mul_apply, ← hV.comp r hr, ← hV.comp r' hr', ← Module.End.mul_apply,
      h.orth _ _ (by simpa using hne), LinearMap.zero_apply, LinearMap.zero_apply, map_zero])

/-- The restricted projections are equivariant. -/
theorem equivariant_summand :
    ∀ r ∈ S, ∀ (x : D.lieAlgebra ℂ) v, piV r ⁅x, v⁆ = ⁅x, piV r v⁆ := fun r hr x v =>
  hV.injective (by
    rw [← hV.comp r hr, hV.equivariant, hV.equivariant, h.equivariant, hV.comp r hr])

end IsColouring

/-- A block acts on a tensor of highest vectors by the sum of their weights. -/
theorem blockLie_topTensor (h : IsColouring D t π w top) {m : ℕ} (cs : Fin m → Option R)
    (T : Finset (Fin m)) (i : I) :
    blockLie D Y T (genH ℂ (Matrix.of D.a) i) (topTensor top cs) =
        ((∑ a ∈ T, w (cs a)) i : ℂ) • topTensor top cs ∧
      blockLie D Y T (genE ℂ (Matrix.of D.a) i) (topTensor top cs) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_apply, Int.cast_sum]
    exact blockLie_tprod_of_eigen T _ fun a _ => h.genH_top (cs a) i
  · rw [topTensor, blockLie_tprod_of_eigen T _ (c := fun _ => 0) fun a _ => by
      rw [zero_smul]; exact h.genE_top (cs a) i]
    simp

end Canon.FiniteType.KZ

end

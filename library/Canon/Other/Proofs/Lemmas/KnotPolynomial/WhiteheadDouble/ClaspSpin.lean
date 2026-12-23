import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspDual
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.GridMatrix

/-!
# The cabled clasp in the two-letter model

In the two-letter model of the bracket the nested cups and caps of the cabled clasp are turns of
the tensor power of the fundamental module and its grids are crossings of that module, so its
multiplicity traces are differences of clasp traces.

## Main results

* `Canon.WhiteheadDouble.weightMap_claspTangle`
* `Canon.WhiteheadDouble.multiplicityTrace_claspTangle_false`
* `Canon.WhiteheadDouble.multiplicityTrace_claspTangle_true`
-/

noncomputable section

open Matrix Finset Function CategoryTheory

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule PlanarMatching CableFormula

section Pieces

variable {R : Type*} [CommRing R] {L : Type*} [Fintype L] [DecidableEq L] (c d : L → L → R)

omit [Fintype L] in
/-- Nested cups have the product of the forms of their arcs. -/
theorem weightMatrix_nestedCup {j : ℕ} (s : Fin 0 → L) (u v : Fin j → L) :
    weightMatrix c d (nestedCup j) s (Fin.append u v) = ∏ k, c (u k) (v k.rev) := by
  rw [weightMatrix_apply, Fintype.prod_sum_type, Fin.prod_univ_zero, one_mul, Fin.prod_univ_add,
    prod_eq_one fun k _ => ?_, one_mul]
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun k => ?_
    rw [nestedCup_partner, rev_natAdd_self, pointFactor, if_pos (by simp; omega)]
    simp only [arcWeight, Sum.elim_inr, Fin.append_left, Fin.append_right, Fin.revPerm_apply,
      Fin.rev_rev]
  · rw [nestedCup_partner, rev_castAdd_self, pointFactor, if_neg (by simp; omega)]

/-- A sum weighted by the cups in the middle runs over the labels of the cups. -/
theorem sum_middleCup {j : ℕ} (a b : Fin j → L) (e : Fin 0 → L)
    (F : (Fin (j + (j + j) + j) → L) → R) :
    ∑ t, weightMatrix c d (middleCup j) (Fin.append (Fin.append a e) b) t * F t =
      ∑ u, ∑ v, (∏ k, c (u k) (v k.rev)) * F (Fin.append (Fin.append a (Fin.append u v)) b) := by
  simp only [← (Fin.appendEquiv (α := L) (j + (j + j)) j).sum_comp,
    ← (Fin.appendEquiv (α := L) j (j + j)).sum_comp, ← (Fin.appendEquiv (α := L) j j).sum_comp,
    Fintype.sum_prod_type, Fin.appendEquiv, Equiv.coe_fn_mk, middleCup, weightMatrix_tensor,
    weightMatrix_nestedCup, weightMatrix_id, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ, if_true]

end Pieces

variable {K : Type*} [Field K] (A : Kˣ)

/-- Two windows side by side. -/
theorem windowMatrix_mul_windowMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {n r r' : ℕ}
    (h : r + r' = n) (B : Matrix (Fin r → ι) (Fin r → ι) K)
    (C : Matrix (Fin r' → ι) (Fin r' → ι) K) (x y : Fin n → ι) :
    (windowMatrix n 0 r (by omega) B * windowMatrix n r r' h.le C) x y =
      B (windowPart 0 r (by omega) x) (windowPart 0 r (by omega) y) *
        C (windowPart r r' h.le x) (windowPart r r' h.le y) := by
  rw [Matrix.mul_apply, sum_windowMatrix,
    Finset.sum_eq_single (windowPart 0 r (by omega) y) (fun z _ hz => ?_) (by simp)]
  · rw [windowMatrix, Matrix.of_apply, if_pos fun q hq => ?_]
    · congr 2
      funext i
      exact windowUpdate_of_outside _ _ (by simp only; omega)
    · rw [windowUpdate, dif_pos (by omega), windowPart]
      exact congrArg y (Fin.ext (by simp))
  · rw [windowMatrix, Matrix.of_apply, if_neg fun hq => hz (funext fun i => ?_), mul_zero]
    have := hq ⟨0 + (i : ℕ), by omega⟩ (by simp only; omega)
    rw [windowUpdate, dif_pos (by simp)] at this
    exact (congrArg z (Fin.ext (by simp))).trans this

/-- The grids of a clasp are two crossings of tensor powers. -/
theorem weightMap_crossingWord_grids (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (σ : Bool) (j : ℕ)
    (a u v b a' u' v' b' : Fin j → Bool) :
    TL.weightMap (aboveForm A) (belowForm A)
        (crossingWord (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) σ (j + (j + j) + j)
          (gridLines j ++ (gridLines j).map (j + j + ·)))
        (Fin.append (Fin.append a (Fin.append u v)) b)
        (Fin.append (Fin.append a' (Fin.append u' v')) b') =
      crossingMatrix A (!σ) (tensorPower A j) (b', v') (b, v) *
        crossingMatrix A (!σ) (tensorPower A j) (u', a') (u, a) := by
  have hg : ∀ i ∈ gridLetters j j, i + 2 ≤ j + j := fun i hi => add_two_le_of_mem_gridLetters hi
  have hl : ∀ i ∈ gridLines j ++ (gridLines j).map (j + j + ·), i + 2 ≤ j + (j + j) + j := by
    intro i hi
    simp only [gridLines, List.mem_append, List.mem_map, List.map_map, Function.comp_apply] at hi
    rcases hi with ⟨g, hg', rfl⟩ | ⟨g, hg', rfl⟩ <;> have := hg g hg' <;> omega
  have hletters : (gridLines j ++ (gridLines j).map (j + j + ·)).map
      (fun i => (j + (j + j) + j - 2 - i, !σ)) =
        ((gridLetters j j).map (·, !σ)).map (Prod.map (j + j + ·) id) ++
          ((gridLetters j j).map (·, !σ)).map (Prod.map (0 + ·) id) := by
    simp only [gridLines, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_ <;> refine List.map_congr_left fun g hg' => ?_ <;>
      have := hg g hg' <;> simp only [Function.comp_apply, Prod.map_apply, id, Prod.mk.injEq,
        and_true] <;> omega
  have hv : ∀ x ∈ (gridLetters j j).map (·, !σ), x.1 + 2 ≤ j + j := by
    intro x hx
    obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hx
    exact hg g hg'
  rw [weightMap_crossingWord A hA σ _ hl, hletters, windowAction_append,
    windowAction_shift _ (by omega) _ hv, windowAction_shift _ (by omega) _ hv,
    windowMatrix_mul_windowMatrix (by omega), windowAction_grid_fundamental A hA,
    windowAction_grid_fundamental A hA]
  refine congrArg₂ (· * ·) ?_ ?_ <;>
    refine congrArg₂ _ (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> funext i <;>
    simp only [revWords_apply, windowPart] <;>
    first
    | (rw [show ∀ h, (⟨0 + (0 + (i.rev : ℕ)), h⟩ : Fin (j + (j + j) + j)).rev =
          Fin.natAdd (j + (j + j)) i from fun h => Fin.ext (by simp; omega)]
       simp)
    | (rw [show ∀ h, (⟨0 + (j + (i.rev : ℕ)), h⟩ : Fin (j + (j + j) + j)).rev =
          Fin.castAdd j (Fin.natAdd j (Fin.natAdd j i)) from fun h => Fin.ext (by simp; omega)]
       simp only [Fin.append_left, Fin.append_right])
    | (rw [show ∀ h, (⟨j + j + (0 + (i.rev : ℕ)), h⟩ : Fin (j + (j + j) + j)).rev =
          Fin.castAdd j (Fin.natAdd j (Fin.castAdd j i)) from fun h => Fin.ext (by simp; omega)]
       simp)
    | (rw [show ∀ h, (⟨j + j + (j + (i.rev : ℕ)), h⟩ : Fin (j + (j + j) + j)).rev =
          Fin.castAdd j (Fin.castAdd (j + j) i) from fun h => Fin.ext (by simp; omega)]
       simp)

/-- The cabled clasp has the diagonal entries of the clasp of the tensor power. -/
theorem weightMap_claspTangle (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (σ : Bool) (j : ℕ)
    (a b : Fin j → Bool) (e : Fin 0 → Bool) :
    TL.weightMap (aboveForm A) (belowForm A)
        (claspTangle (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) σ j)
        (Fin.append (Fin.append a e) b) (Fin.append (Fin.append a e) b) =
      claspMatrix A (!σ) (tensorPower A j) (aboveTurns A j) (belowTurns A j) (a, b) (a, b) := by
  rw [claspTangle, TL.weightMap_comp (isSnakePair_forms A),
    TL.weightMap_comp (isSnakePair_forms A), Matrix.mul_apply, TL.weightMap_diagram,
    TL.weightMap_diagram, sum_middleCup]
  simp only [claspMatrix, of_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [← aboveTurns_apply, Matrix.mul_apply]
  simp only [weightMatrix_reflect, transpose_apply, mul_comm (TL.weightMap _ _ _ _ _)]
  rw [sum_middleCup, mul_sum]
  refine sum_congr rfl fun u' _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v' _ => ?_
  rw [weightMap_crossingWord_grids A hA, ← belowTurns_apply]
  ring

/-- The multiplicity traces of the cabled clasp are differences of weight traces. -/
theorem multiplicityTrace_claspTangle (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (σ : Bool) (j : ℕ)
    (k : ℤ) :
    multiplicityTrace A (j + 0 + j) k (claspTangle (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) σ j) =
      weightTrace ((tensorPower A j).tensor A (tensorPower A j))
          (claspMatrix A (!σ) (tensorPower A j) (aboveTurns A j) (belowTurns A j)) k -
        weightTrace ((tensorPower A j).tensor A (tensorPower A j))
          (claspMatrix A (!σ) (tensorPower A j) (aboveTurns A j) (belowTurns A j)) (k + 2) := by
  have key : ∀ μ : ℤ,
      (∑ s with wordWeight s = μ, TL.weightMap (aboveForm A) (belowForm A)
        (claspTangle (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) σ j) s s) =
      weightTrace ((tensorPower A j).tensor A (tensorPower A j))
        (claspMatrix A (!σ) (tensorPower A j) (aboveTurns A j) (belowTurns A j)) μ := by
    intro μ
    rw [weightTrace, sum_filter, sum_filter, ← (Fin.appendEquiv (α := Bool) (j + 0) j).sum_comp]
    refine sum_congr rfl fun ab _ => ?_
    have hab : Fin.appendEquiv (j + 0) j ab = Fin.append (Fin.append ab.1 Fin.elim0) ab.2 := by
      simp [Fin.appendEquiv, Fin.append_elim0]
    have hw : ∀ {p q : ℕ} (x : Fin p → Bool) (y : Fin q → Bool),
        wordWeight (Fin.append x y) = wordWeight x + wordWeight y := fun x y => by
      simp [wordWeight, Fin.sum_univ_add]
    rw [hab, weightMap_claspTangle A hA, hw, hw]
    simp only [WeightModule.tensor, wt_tensorPower, wordWeight, Fin.sum_univ_zero, add_zero]
    rfl
  rw [multiplicityTrace_apply, key, key]

theorem multiplicityTrace_claspTangle_false (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {j L : ℕ}
    (hL : (tensorPower A j).raise ^ L = 0) (k : ℤ) :
    multiplicityTrace A (j + 0 + j) k
        (claspTangle (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) false j) =
      claspTrace A L (tensorPower A j) k - claspTrace A L (tensorPower A j) (k + 2) := by
  rw [multiplicityTrace_claspTangle A hA, Bool.not_false,
    weightTrace_claspMatrix (isTurnPair_tensorPower A j) hL,
    weightTrace_claspMatrix (isTurnPair_tensorPower A j) hL]

theorem multiplicityTrace_claspTangle_true (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {j L : ℕ}
    (hL : (tensorPower A j).raise ^ L = 0) (k : ℤ) :
    multiplicityTrace A (j + 0 + j) k
        (claspTangle (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) true j) =
      claspTrace A⁻¹ L (tensorPower A j).dual (-k) -
        claspTrace A⁻¹ L (tensorPower A j).dual (-(k + 2)) := by
  have h := (isTurnPair_tensorPower A j).dual
  have hd : (tensorPower A j).dual.raise ^ L = 0 := by
    simp [WeightModule.dual, ← transpose_pow, hL]
  rw [multiplicityTrace_claspTangle A hA, Bool.not_true, claspMatrix_false,
    ← weightTrace_claspMatrix h hd, ← weightTrace_claspMatrix h hd]
  simp only [weightTrace, transpose_apply, WeightModule.tensor, WeightModule.dual, ← neg_add,
    neg_inj]
  rfl

end Canon.WhiteheadDouble

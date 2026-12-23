import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.WeightMap
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TensorPower
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspTangle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.SlideInvariant

/-!
# The matrices of crossings and grids in the two-letter model

A crossing of two neighbouring lines, written as the combination of its smoothings, has in the
two-letter model the matrix of the braiding of two fundamental modules, and a grid that of the
braiding of two tensor powers. Lines are counted from the left, positions of letters from the right.

## Main results

* `Canon.WhiteheadDouble.weightMap_crossingWord`
* `Canon.WhiteheadDouble.windowAction_grid_fundamental`
-/

noncomputable section

open Matrix Finset Function CategoryTheory
open scoped Kronecker

namespace Canon.WhiteheadDouble

open QHolonomicity QHolonomicity.WeightModule PlanarMatching CableFormula

variable {K : Type*} [Field K] (A : Kˣ)

/-- The raising operator of a power of the fundamental module, entry by entry. -/
theorem power_raise_apply : ∀ (m : ℕ) (w' w : Fin m → Bool),
    ((fundamental : WeightModule K Bool).power A m).raise w' w =
      ∑ i, if w i = false ∧ w' = update w i true then
        ((A ^ (-2 * ∑ i' ∈ Ioi i, letterSign (w i')) : Kˣ) : K) else 0
  | 0, w', w => by simp [power, WeightModule.unit]
  | m + 1, w', w => by
    rw [Fin.sum_univ_succ]
    have hmul : ∀ (f : Fin m → K) (c : K), c * ∑ i, f i = ∑ i, c * f i := fun f c => mul_sum _ _ _
    have hs : ∀ i : Fin m, ∑ i' ∈ Ioi i.succ, letterSign (w i') =
        ∑ i' ∈ Ioi i, letterSign (Fin.tail w i') := fun i => by
      rw [← Fin.map_succEmb_Ioi, sum_map]; rfl
    have h0 : ∑ i' ∈ Ioi (0 : Fin (m + 1)), letterSign (w i') =
        wordWeight (Fin.tail w) := by
      rw [Fin.Ioi_zero_eq_map, sum_map]; rfl
    obtain ⟨a', x', rfl⟩ : ∃ a x, w' = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w').symm⟩
    obtain ⟨a, x, rfl⟩ : ∃ a x, w = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w).symm⟩
    have e : ∀ (a : Bool) (x : Fin m → Bool), (Fin.consEquiv fun _ => Bool).symm (Fin.cons a x) =
        (a, x) := fun a x => (Fin.consEquiv fun _ => Bool).symm_apply_apply (a, x)
    have hwt : ∀ z, ((fundamental : WeightModule K Bool).power A m).wt z = wordWeight z :=
      fun z => by rw [wt_power]; rfl
    simp only [raise_power_succ, Matrix.submatrix_apply, e, Matrix.add_apply, kroneckerMap_apply,
      power_raise_apply m, weightPow, hs, h0, diagonal_apply, Matrix.one_apply, hmul]
    rw [add_comm]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, Fin.update_cons_zero,
      ← Fin.cons_update, Fin.cons_inj, hwt]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · cases a <;> cases a' <;> by_cases hx : x' = x <;> simp [fundamental, hx]
    · by_cases ha : a' = a
      · subst ha
        simp only [true_and, if_true, one_mul]
      · simp [ha]

/-- The lowering operator of a power of the fundamental module, entry by entry. -/
theorem power_lower_apply : ∀ (m : ℕ) (w' w : Fin m → Bool),
    ((fundamental : WeightModule K Bool).power A m).lower w' w =
      ∑ i, if w i = true ∧ w' = update w i false then
        ((A ^ (2 * ∑ i' ∈ Iio i, letterSign (w i')) : Kˣ) : K) else 0
  | 0, w', w => by simp [power, WeightModule.unit]
  | m + 1, w', w => by
    rw [Fin.sum_univ_succ]
    have hmul : ∀ (f : Fin m → K) (c : K), c * ∑ i, f i = ∑ i, c * f i := fun f c => mul_sum _ _ _
    have hs : ∀ i : Fin m, ∑ i' ∈ Iio i.succ, letterSign (w i') =
        letterSign (w 0) + ∑ i' ∈ Iio i, letterSign (Fin.tail w i') := fun i => by
      rw [show Iio i.succ = insert 0 ((Iio i).map (Fin.succEmb m)) by
        ext z; cases z using Fin.cases <;> simp]
      rw [sum_insert (by simp), sum_map]
      rfl
    obtain ⟨a', x', rfl⟩ : ∃ a x, w' = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w').symm⟩
    obtain ⟨a, x, rfl⟩ : ∃ a x, w = Fin.cons a x := ⟨_, _, (Fin.cons_self_tail w).symm⟩
    have e : ∀ (a : Bool) (x : Fin m → Bool), (Fin.consEquiv fun _ => Bool).symm (Fin.cons a x) =
        (a, x) := fun a x => (Fin.consEquiv fun _ => Bool).symm_apply_apply (a, x)
    simp only [lower_power_succ, Matrix.submatrix_apply, e, Matrix.add_apply, kroneckerMap_apply,
      power_lower_apply m, weightPow, hs, diagonal_apply, Matrix.one_apply, hmul]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, Fin.update_cons_zero,
      ← Fin.cons_update, Fin.cons_inj]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => ?_)
    · cases a <;> cases a' <;> by_cases hx : x' = x <;>
        simp [fundamental, hx, show Iio (0 : Fin (m + 1)) = ∅ by ext; simp]
    · by_cases ha : a' = a
      · subst ha
        simp only [true_and, if_true, mul_ite, mul_zero]
        refine if_congr Iff.rfl ?_ rfl
        rw [← Units.val_mul, ← zpow_add, mul_add]
        rfl
      · simp [ha]

/-- Reading the positions from the other side. -/
def revWords (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)

theorem revWords_apply {m : ℕ} (x : Fin m → Bool) (i : Fin m) : revWords m x i = x i.rev := rfl

theorem revWords_symm {m : ℕ} : (revWords m).symm = revWords m := rfl

/-- The power of the fundamental module is the tensor power read from the other side. -/
theorem power_fundamental (m : ℕ) :
    (fundamental : WeightModule K Bool).power A m = (tensorPower A m).reindex (revWords m) := by
  have hupd : ∀ (w' w : Fin m → Bool) (i : Fin m) (b : Bool),
      revWords m w' = update (revWords m w) i.rev b ↔ w' = update w i b := by
    intro w' w i b
    have h : update (revWords m w) i.rev b = revWords m (update w i b) := funext fun q => by
      simp only [revWords_apply, update_apply]
      by_cases hq : q = i.rev
      · simp [hq]
      · rw [if_neg hq, if_neg fun h => hq (by rw [← h, Fin.rev_rev])]
    rw [h, (revWords m).injective.eq_iff]
  refine WeightModule.ext ?_ ?_ ?_
  · funext x
    simp only [WeightModule.reindex, Function.comp_apply, revWords_symm, wt_power, wt_tensorPower,
      wordWeight, fundamental]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [revWords_apply]
  · ext w' w
    simp only [WeightModule.reindex, Matrix.submatrix_apply, revWords_symm, power_raise_apply,
      tensorPower_raise_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, hupd, revWords_apply, Fin.rev_rev]
    refine if_congr Iff.rfl ?_ rfl
    refine congrArg (fun z : ℤ => ((A ^ z : Kˣ) : K)) (congrArg _ ?_)
    exact sum_equiv Fin.revPerm (fun q => by simp) fun q _ => by simp
  · ext w' w
    simp only [WeightModule.reindex, Matrix.submatrix_apply, revWords_symm, power_lower_apply,
      tensorPower_lower_apply]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    simp only [Fin.revPerm_apply, hupd, revWords_apply, Fin.rev_rev]
    refine if_congr Iff.rfl ?_ rfl
    refine congrArg (fun z : ℤ => ((A ^ z : Kˣ) : K)) (congrArg _ ?_)
    exact sum_equiv Fin.revPerm (fun q => by simp) fun q _ => by simp

/-- A grid of crossings of the fundamental module acts as the crossing of two tensor powers. -/
theorem windowAction_grid_fundamental (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool)
    (j : ℕ) (x y : Fin (j + j) → Bool) :
    windowAction A (fundamental : WeightModule K Bool) (j + j)
        ((gridLetters j j).map (·, pos)) x y =
      crossingMatrix A pos (tensorPower A j)
        (revWords j (windowPart 0 j (by omega) x), revWords j (windowPart j j le_rfl x))
        (revWords j (windowPart 0 j (by omega) y), revWords j (windowPart j j le_rfl y)) := by
  rw [windowAction_gridLetters hA, power_fundamental]
  cases pos <;>
    simp [crossingMatrix, braiding_reindex_left, braiding_reindex_right, revWords_symm]

/-- A cap and a cup at the lines `i` and `i + 1`. -/
theorem weightMatrix_capCup {m : ℕ} (i : Fin (m - 1)) (s t : Fin m → Bool) :
    weightMatrix (aboveForm A) (belowForm A) (capCup i) s t =
      if ∀ q : Fin m, (q : ℕ) ≠ i → (q : ℕ) ≠ i + 1 → s q = t q then
        belowForm A (s ⟨i, by omega⟩) (s ⟨i + 1, by omega⟩) *
          aboveForm A (t ⟨i, by omega⟩) (t ⟨i + 1, by omega⟩)
      else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by have := i.isLt; omega⟩
  obtain ⟨hc, hl⟩ := capAt_comp_cupAt (n := n) i
  have h := weightMatrix_comp (isSnakePair_forms A) (capAt i) (cupAt i)
  rw [hl, pow_zero, one_smul, hc] at h
  rw [← h, Matrix.mul_apply]
  simp only [cupAt, weightMatrix_reflect, Matrix.transpose_apply, capAt, weightMatrix_insertCap,
    weightMatrix_id, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (mem_univ _)]
  refine if_congr ⟨fun h q hq hq' => ?_, fun h => funext fun a => ?_⟩ ?_ rfl
  · obtain ⟨z, rfl⟩ := (skipEquiv i).surjective q
    rcases z with z | z
    · fin_cases z <;> simp at hq hq'
    · exact congrFun h z
  · have := skipEquiv_inr i a
    exact h _ (by split_ifs at this <;> omega) (by split_ifs at this <;> omega)
  · congr 2

/-- A crossing has the matrix of a letter, counted from the other side. -/
theorem weightMap_crossingAt (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (σ : Bool) {m i : ℕ}
    (hi : i + 2 ≤ m) (s t : Fin m → Bool) :
    TL.weightMap (aboveForm A) (belowForm A)
        (crossingAt (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) σ m i) s t =
      letterAction A (fundamental : WeightModule K Bool) m (m - 2 - i, !σ)
        (fun q => t q.rev) (fun q => s q.rev) := by
  have hi' : i < m - 1 := by omega
  rw [crossingAt, dif_pos hi', map_add, map_smul, map_smul, TL.weightMap_diagram,
    ← TL.diagram_id, TL.weightMap_diagram, weightMatrix_id, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, weightMatrix_capCup, letterAction, dif_pos (by simp; omega)]
  simp only [windowMatrix, twoSite, Matrix.of_apply, windowPart, smul_eq_mul]
  set u : Fin m := ⟨i, by omega⟩
  set v : Fin m := ⟨i + 1, by omega⟩
  have e0 : ∀ h, (⟨m - 2 - i + ((0 : Fin 2) : ℕ), h⟩ : Fin m).rev = v := fun h =>
    Fin.ext (by simp [v]; omega)
  have e1 : ∀ h, (⟨m - 2 - i + ((1 : Fin 2) : ℕ), h⟩ : Fin m).rev = u := fun h =>
    Fin.ext (by simp [u]; omega)
  simp only [e0, e1]
  have hP' : (∀ q : Fin m, (q : ℕ) < m - 2 - i ∨ m - 2 - i + 2 ≤ q → t q.rev = s q.rev) ↔
      ∀ q : Fin m, (q : ℕ) ≠ i → (q : ℕ) ≠ i + 1 → s q = t q := by
    refine ⟨fun h q h1 h2 => ?_, fun h q hq => (h q.rev (by simp; omega) (by simp; omega)).symm⟩
    have := h q.rev (by simp; omega)
    rw [Fin.rev_rev] at this
    exact this.symm
  simp only [hP']
  by_cases hP : ∀ q : Fin m, (q : ℕ) ≠ i → (q : ℕ) ≠ i + 1 → s q = t q
  · rw [if_pos hP, if_pos hP, Matrix.one_apply]
    have hst : s = t ↔ s u = t u ∧ s v = t v := by
      refine ⟨fun h => by simp [h], fun ⟨hu, hv⟩ => funext fun q => ?_⟩
      by_cases h1 : (q : ℕ) = i
      · rw [show q = u from Fin.ext h1, hu]
      by_cases h2 : (q : ℕ) = i + 1
      · rw [show q = v from Fin.ext h2, hv]
      exact hP q h1 h2
    simp only [hst]
    have hA' := A.ne_zero
    generalize s u = a
    generalize s v = b
    generalize t u = a'
    generalize t v = b'
    simp only [crossingMatrix, Matrix.of_apply, braiding_fundamental hA]
    cases σ <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [crossingWeight, aboveForm, belowForm] <;> field_simp <;> ring
  · rw [if_neg hP, if_neg hP, Matrix.one_apply, if_neg fun h => hP fun q _ _ => congrFun h q]
    simp

/-- A word of crossings has the matrix of the letters, counted from the other side. -/
theorem weightMap_crossingWord (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (σ : Bool) {m : ℕ} :
    ∀ (l : List ℕ), (∀ i ∈ l, i + 2 ≤ m) →
    ∀ s t : Fin m → Bool,
      TL.weightMap (aboveForm A) (belowForm A)
          (crossingWord (A : K) ((A⁻¹ : Kˣ) : K) (modelLoop A) σ m l) s t =
        windowAction A (fundamental : WeightModule K Bool) m (l.map fun i => (m - 2 - i, !σ))
          (fun q => t q.rev) (fun q => s q.rev)
  | [], _, s, t => by
    simp only [crossingWord, List.foldr_nil, List.map_nil, windowAction, List.reverse_nil,
      List.prod_nil]
    rw [← TL.diagram_id, TL.weightMap_diagram, weightMatrix_id, Matrix.one_apply, Matrix.one_apply]
    exact if_congr ⟨fun h => h ▸ rfl, fun h => funext fun q => by
      simpa using (congrFun h q.rev).symm⟩ rfl rfl
  | i :: l, hl, s, t => by
    rw [List.map_cons, ← List.singleton_append (l := List.map _ l), windowAction_append,
      Matrix.mul_apply, crossingWord, List.foldr_cons, TL.weightMap_comp (isSnakePair_forms A),
          Matrix.mul_apply]
    refine Fintype.sum_equiv (revWords m) _ _ fun r => ?_
    rw [weightMap_crossingAt A hA σ (hl i (by simp)), mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (weightMap_crossingWord hA σ l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) r t)
    · simp [windowAction]
      rfl

end Canon.WhiteheadDouble

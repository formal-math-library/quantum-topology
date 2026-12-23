import Canon.Other.Proofs.Lemmas.Braid.Word.NatLetters
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Decomposition
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Words
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable

/-!
# The coloured bracket of a satellite braid

The coloured bracket of the closure of a satellite word is the weighted trace of the companion on
the power `q` of the irreducible module, decorated with the pattern. On a sum of irreducible
modules it is therefore the sum over the dimensions of the multiplicity trace of the pattern times
the coloured bracket of the companion in that dimension.

## Main results

* `Canon.CableFormula.coloredBracket_satellite`
-/

noncomputable section

open Matrix Finset

namespace Canon.CableFormula

open QHolonomicity QHolonomicity.WeightModule BraidWord MelvinMorton

variable {K : Type*} [Field K] (A : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A crossing at two neighbouring positions is a map of a window. -/
theorem windowMatrix_twoSite (M : WeightModule K ι) (pos : Bool) {m : ℕ} (i : Fin m) :
    windowMatrix (m + 1) i 2 (by omega) (twoSite A M pos) =
      localMatrix (WeightModule.crossingMatrix A pos M) i := by
  ext x y
  simp only [windowMatrix, localMatrix, twoSite, Matrix.of_apply, windowPart]
  refine if_congr ⟨fun h j h1 h2 => h j ?_, fun h q hq => h q ?_ ?_⟩ rfl rfl
  · have h1' := Fin.val_ne_iff.2 h1
    have h2' := Fin.val_ne_iff.2 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega
  · exact Fin.ne_of_val_ne (by simp only [Fin.val_castSucc]; omega)
  · exact Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega)

/-- The matrix of a word, transposed, is the action of its letters. -/
theorem transpose_wordMatrix_braiding {n : ℕ} (M : WeightModule K ι) (w : BraidWord n) :
    (wordMatrix w fun pos => braiding A pos M M).transpose =
      windowAction A M n (natLetters w) := by
  rw [transpose_wordMatrix, windowAction, natLetters, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨i, pos⟩ := a
  simp only [Function.comp_apply, letterAction, Prod.map_fst, Prod.map_snd, id]
  rw [dif_pos (by have := i.isLt; omega)]
  ext x y
  simp only [Matrix.transpose_apply, letterMatrix, windowMatrix, twoSite,
      WeightModule.crossingMatrix,
    Matrix.of_apply, windowPart]
  refine if_congr ⟨fun h q hq => h q ?_ ?_, fun h p h1 h2 => h p ?_⟩ ?_ rfl
  · exact Fin.ne_of_val_ne (by simp only [BraidGroup.left]; omega)
  · exact Fin.ne_of_val_ne (by simp only [BraidGroup.right]; omega)
  · have h1' := Fin.val_ne_iff.2 h1
    have h2' := Fin.val_ne_iff.2 h2
    simp only [BraidGroup.left, BraidGroup.right] at h1' h2'
    omega
  · rfl

/-- The letters act on neighbouring positions as on windows. -/
theorem windowAction_natLetters {m : ℕ} (M : WeightModule K ι) (w : BraidWord (m + 1)) :
    windowAction A M (m + 1) (natLetters w) = braidAction A M (w.reverse : List (Fin m × Bool)) :=
        by
  rw [windowAction, natLetters, braidAction, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨i, pos⟩ := a
  simp only [Function.comp_apply, letterAction, Prod.map_fst, Prod.map_snd, id]
  rw [dif_pos (by have := i.isLt; omega)]
  exact windowMatrix_twoSite A M pos (m := m) i

section Blocks

variable (m q : ℕ)

/-- A labelling by blocks as a labelling of all parallels. -/
def blockEquiv (ι : Type*) : (Fin (m + 1) → Fin q → ι) ≃ (Fin ((m + 1) * q) → ι) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl ι))

variable {m q}

omit [Fintype ι] [DecidableEq ι] in
theorem blockEquiv_apply (X : Fin (m + 1) → Fin q → ι) (p : Fin ((m + 1) * q)) (j : Fin (m + 1))
    (i : Fin q) (h : (p : ℕ) = q * j + i) : blockEquiv m q ι X p = X j i := by
  obtain rfl : p = finProdFinEquiv (j, i) := Fin.ext (by simp [finProdFinEquiv]; omega)
  simp [blockEquiv, Function.uncurry]

omit [Fintype ι] [DecidableEq ι] in
theorem forall_blockEquiv_eq_iff (X Y : Fin (m + 1) → Fin q → ι) (P : Fin (m + 1) → Prop)
    (Q : ℕ → Prop) (hPQ : ∀ j (i : Fin q), P j ↔ Q (q * (j : ℕ) + i)) :
    (∀ p : Fin ((m + 1) * q), Q p → blockEquiv m q ι X p = blockEquiv m q ι Y p) ↔
      ∀ j, P j → X j = Y j := by
  refine ⟨fun h j hj => funext fun i => ?_, fun h p hp => ?_⟩
  · have := h (finProdFinEquiv (j, i)) (by
      have e : ((finProdFinEquiv (j, i) : Fin ((m + 1) * q)) : ℕ) = q * (j : ℕ) + i := by
        simp [finProdFinEquiv]; omega
      rw [e]; exact (hPQ j i).1 hj)
    rwa [blockEquiv_apply X _ j i (by simp [finProdFinEquiv]; omega),
      blockEquiv_apply Y _ j i (by simp [finProdFinEquiv]; omega)] at this
  · obtain ⟨⟨j, i⟩, rfl⟩ := (finProdFinEquiv : Fin (m + 1) × Fin q ≃ _).surjective p
    have e : ((finProdFinEquiv (j, i) : Fin ((m + 1) * q)) : ℕ) = q * (j : ℕ) + i := by
      simp [finProdFinEquiv]; omega
    rw [blockEquiv_apply X _ j i e, blockEquiv_apply Y _ j i e,
      h j ((hPQ j i).2 (e ▸ hp))]

variable {A} (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι)

include hA in
/-- The grid of one letter acts on the blocks as its crossing. -/
theorem submatrix_windowAction_grid (hq : 0 < q) (i : Fin m) (pos : Bool) :
    (windowAction A M ((m + 1) * q)
        (((gridLetters q q).map (·, pos)).map (Prod.map (q * (i : ℕ) + ·) id))).submatrix
          (blockEquiv m q ι) (blockEquiv m q ι) =
      localMatrix (WeightModule.crossingMatrix A pos (M.power A q)) i := by
  have hb : q * (i : ℕ) + (q + q) ≤ (m + 1) * q := by
    have := Nat.mul_le_mul_left q (show (i : ℕ) + 1 ≤ m from i.isLt)
    rw [Nat.mul_add, Nat.mul_one] at this
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m q]
    omega
  rw [windowAction_shift M hb _ (by
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ x hx rfl
    exact add_two_le_of_mem_gridLetters hx)]
  ext X Y
  simp only [Matrix.submatrix_apply, windowMatrix, Matrix.of_apply, localMatrix]
  refine if_congr ?_ ?_ rfl
  · refine (forall_blockEquiv_eq_iff X Y (fun j => j ≠ i.castSucc ∧ j ≠ i.succ)
      (fun z => z < q * (i : ℕ) ∨ q * (i : ℕ) + (q + q) ≤ z) fun j r => ?_).trans ?_
    · simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      have hr := r.isLt
      rcases lt_trichotomy (j : ℕ) i with h | h | h
      · have := Nat.mul_le_mul_left q (show (j : ℕ) + 1 ≤ i from h)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · rw [h]; omega
      · rcases eq_or_ne (j : ℕ) ((i : ℕ) + 1) with h' | h'
        · rw [h', Nat.mul_add, Nat.mul_one]; omega
        · have := Nat.mul_le_mul_left q (show (i : ℕ) + 2 ≤ j by omega)
          rw [Nat.mul_add] at this
          omega
    · exact forall_congr' fun j => and_imp
  · rw [windowAction_gridLetters hA]
    have e1 : ∀ Z : Fin (m + 1) → Fin q → ι, windowPart 0 q (by omega)
        (windowPart (q * (i : ℕ)) (q + q) hb (blockEquiv m q ι Z)) = Z i.castSucc := fun Z =>
      funext fun r => blockEquiv_apply Z _ i.castSucc r (by simp)
    have e2 : ∀ Z : Fin (m + 1) → Fin q → ι, windowPart q q le_rfl
        (windowPart (q * (i : ℕ)) (q + q) hb (blockEquiv m q ι Z)) = Z i.succ := fun Z =>
      funext fun r => blockEquiv_apply Z _ i.succ r (by simp [Nat.mul_add]; omega)
    simp only [e1, e2, WeightModule.crossingMatrix, Matrix.of_apply]

include hA in
/-- The cable of a word acts on the blocks as the word does on the power of the module. -/
theorem submatrix_windowAction_cable (hq : 0 < q) : ∀ w : BraidWord (m + 1),
    (windowAction A M ((m + 1) * q) (cableLetters q (natLetters w))).submatrix (blockEquiv m q ι)
      (blockEquiv m q ι) = braidAction A (M.power A q) (w.reverse : List (Fin m × Bool))
  | [] => by
    simp only [natLetters, List.map_nil, cableLetters, List.flatMap_nil, windowAction,
      List.reverse_nil, List.prod_nil, braidAction]
    exact Matrix.submatrix_one_equiv _
  | a :: w => by
    have h : cableLetters q (natLetters (a :: w : BraidWord (m + 1))) =
        ((gridLetters q q).map (·, a.2)).map (Prod.map (q * (a.1 : ℕ) + ·) id) ++
          cableLetters q (natLetters w) := by
      simp [cableLetters, natLetters]
    rw [h, windowAction_append, ← submatrix_mul_equiv _ _ _ (blockEquiv m q ι) _,
      submatrix_windowAction_cable hq w]
    erw [submatrix_windowAction_grid hA M hq a.1 a.2]
    simp [braidAction]

/-- A pattern on the first block acts at the first position. -/
theorem submatrix_windowAction_pattern (u : List (ℕ × Bool)) (hu : ∀ a ∈ u, a.1 + 2 ≤ q) :
    (windowAction A M ((m + 1) * q) u).submatrix (blockEquiv m q ι) (blockEquiv m q ι) =
      headMap m (windowAction A M q u) := by
  have hb : 0 + q ≤ (m + 1) * q := by
    rw [Nat.zero_add]; exact Nat.le_mul_of_pos_left q (Nat.succ_pos m)
  have hu' : u = u.map (Prod.map (0 + ·) id) :=
    (List.map_id u).symm.trans (List.map_congr_left fun a _ => by simp [Prod.map])
  conv_lhs => rw [hu', windowAction_shift M hb u hu]
  ext X Y
  simp only [Matrix.submatrix_apply, windowMatrix, Matrix.of_apply, headMap, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine if_congr ?_ ?_ rfl
  · refine (forall_blockEquiv_eq_iff X Y (fun j => j ≠ 0)
      (fun z => z < 0 ∨ 0 + q ≤ z) fun j r => ?_).trans ?_
    · simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
      have hr := r.isLt
      rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
      · rw [h]; omega
      · have := Nat.mul_le_mul_left q (show 1 ≤ (j : ℕ) from h)
        omega
    · simp [funext_iff, Fin.forall_fin_succ, Fin.succ_ne_zero, Fin.tail]
  · congr 1 <;>
      exact funext fun r => blockEquiv_apply _ _ 0 r (by simp)

omit [Fintype ι] in
theorem submatrix_closingMatrix :
    (diagonal fun s : Fin ((m + 1) * q) → ι =>
        (((-A ^ 2) ^ (-∑ p, M.wt (s p)) : Kˣ) : K)).submatrix (blockEquiv m q ι)
          (blockEquiv m q ι) = closingMatrix A (M.power A q) m := by
  rw [submatrix_diagonal_equiv, closingMatrix]
  congr 1
  funext X
  simp only [Function.comp_apply, wt_power]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [blockEquiv, Function.uncurry]

end Blocks

theorem toPerm_ofWord_pow_eq {n : ℕ} (w : BraidWord n) (k : ℕ) (p : Fin n) :
    (((BraidGroup.toPerm (BraidGroup.ofWord w) ^ k) p : Fin n) : ℕ) =
      (natPerm ((natLetters w).map Prod.fst) ^ k) p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, toPerm_ofWord_eq, ih]

theorem exists_natPerm_pow_of_isKnotDiagram {n : ℕ} {w : BraidWord n}
    (hK : w.closureDiagram.IsKnotDiagram) {j : ℕ} (hj : j < n) :
    ∃ k, (natPerm ((natLetters w).map Prod.fst) ^ k) 0 = j := by
  set π := BraidGroup.toPerm (BraidGroup.ofWord w)
  have h : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) = 1 := by
    rw [← numComponents_closureDiagram]; exact hK
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (π ^ k) ⟨0, by omega⟩ = ⟨j, hj⟩ :=
    (Quotient.exact (((Nat.card_eq_one_iff_unique.1 h).1).elim (Quotient.mk _ _)
      (Quotient.mk _ _)) : π.SameCycle ⟨0, by omega⟩ ⟨j, hj⟩).exists_pow_eq''.imp fun i hi => hi.2.2
  refine ⟨k, ?_⟩
  rw [← toPerm_ofWord_pow_eq w k ⟨0, by omega⟩, hk]

theorem isKnotDiagram_of_natPerm {n : ℕ} {w : BraidWord n} (hn : 0 < n)
    (h : ∀ j < n, ∃ k, (natPerm ((natLetters w).map Prod.fst) ^ k) 0 = j) :
    w.closureDiagram.IsKnotDiagram := by
  set π := BraidGroup.toPerm (BraidGroup.ofWord w)
  have h1 : ∀ p : Fin n, π.SameCycle ⟨0, hn⟩ p := fun p => by
    obtain ⟨k, hk⟩ := h p p.isLt
    exact ⟨k, by rw [zpow_natCast]; exact Fin.ext ((toPerm_ofWord_pow_eq w k ⟨0, hn⟩).trans hk)⟩
  unfold UnorientedDiagram.IsKnotDiagram
  rw [numComponents_closureDiagram,
    Nat.card_eq_one_iff_unique]
  exact ⟨⟨Quotient.ind₂ fun a b => Quotient.sound ((h1 a).symm.trans (h1 b))⟩,
    ⟨Quotient.mk _ ⟨0, hn⟩⟩⟩

/-- The cycle condition on the letters from that on numbers. -/
theorem exists_letterPerm_pow {m : ℕ} {w : BraidWord (m + 1)}
    (hK : w.closureDiagram.IsKnotDiagram) (p : Fin (m + 1)) :
    ∃ k : ℕ, ((letterPerm (w.reverse : List (Fin m × Bool))) ^ k) 0 = p := by
  have happ : ∀ (l : List (Fin m × Bool)) (a : Fin m × Bool),
      letterPerm (l ++ [a]) = Equiv.swap a.1.castSucc a.1.succ * letterPerm l := by
    intro l a
    induction l with
    | nil => simp [letterPerm]
    | cons b l ih => simp [letterPerm, ih, mul_assoc]
  have hperm : ∀ v : BraidWord (m + 1), letterPerm (v.reverse : List (Fin m × Bool)) =
      BraidGroup.toPerm (BraidGroup.ofWord v) := by
    intro v
    induction v with
    | nil => simp [letterPerm]; rfl
    | cons a v ih =>
      rw [BraidGroup.toPerm_ofWord_cons, List.reverse_cons, happ, ih]
      rfl
  obtain ⟨k, hk⟩ := exists_natPerm_pow_of_isKnotDiagram hK p.isLt
  refine ⟨k, Fin.ext ?_⟩
  rw [hperm]
  exact (toPerm_ofWord_pow_eq w k 0).trans hk

theorem isAscending_of_natLetters {n : ℕ} {w : BraidWord n}
    (h : IsAscendingNat ((natLetters w).map Prod.fst)) : w.IsAscending := by
  intro a x b hw
  rcases h ((natLetters a).map Prod.fst) (x.1 : ℕ) ((natLetters b).map Prod.fst)
    (by simp [natLetters, hw]) with h0 | ⟨y, hy, hxy⟩
  · exact Or.inl h0
  · obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h1
    exact Or.inr ⟨z, hz, hxy⟩

theorem isAscendingNat_natLetters {n : ℕ} {w : BraidWord n} (h : w.IsAscending) :
    IsAscendingNat ((natLetters w).map Prod.fst) := by
  intro a x b hw
  simp only [natLetters, List.map_map] at hw
  obtain ⟨a', r, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 hw
  obtain ⟨x', b', rfl, rfl, -⟩ := List.map_eq_cons_iff.1 hr
  rcases h a' x' b' rfl with h0 | ⟨y, hy, hxy⟩
  · exact Or.inl h0
  · exact Or.inr ⟨y.1, List.mem_map.2 ⟨y, hy, rfl⟩, hxy⟩

/-- The coloured bracket of a diagram without free circles whose cables are state sums over
letters is the state sum on an irreducible module. -/
theorem coloredBracket_eq_stateWeightSum {D : LinkDiagram} {σ : Fin D.numCrossings × Bool → ℤ}
    (hcable : ∀ j : D.Component → ℕ, (D.cable j).kauffmanBracket =
      circleValue ^ (∑ k, j (Sum.inr k)) * cableStateSum laurentVariable D σ j)
    (hfree : D.numFreeCircles = 0) (N : ℕ) :
    intLaurentToRatFunc (D.coloredBracket fun _ => (N : ℤ) - 1) =
      D.stateWeightSum
        (fun pos => braiding QHolonomicity.bracketUnit pos
          (irreducible QHolonomicity.bracketUnit N) (irreducible QHolonomicity.bracketUnit N))
        (fun v a => (((-QHolonomicity.bracketUnit ^ 2) ^
          (σ v * (irreducible QHolonomicity.bracketUnit N).wt a) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
  have hnet : intLaurentToRatFunc (D.coloredBracket fun _ => (N : ℤ) - 1) = _ :=
    intLaurentToRatFunc_coloredBracket D σ hcable fun _ => N
  rw [network_const, hfree, pow_zero, mul_one] at hnet
  exact hnet

/-- The coloured bracket of an ascending closed braid that is a knot is the weighted trace of its
letters on an irreducible module. -/
theorem coloredBracket_closureDiagram {n : ℕ} {w : BraidWord n} (hn : 2 ≤ n)
    (hK : w.closureDiagram.IsKnotDiagram) (hasc : w.IsAscending) (N : ℕ) :
    intLaurentToRatFunc (w.closureDiagram.coloredBracket fun _ => (N : ℤ) - 1) =
      ∑ s : Fin n → Fin N,
        (((-QHolonomicity.bracketUnit ^ 2) ^
          (-∑ p, (irreducible QHolonomicity.bracketUnit N).wt (s p)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        windowAction QHolonomicity.bracketUnit (irreducible QHolonomicity.bracketUnit N) n
          (natLetters w) s s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hw := isTouched_of_isKnotDiagram hn hK
  have hcable : ∀ j : w.closureDiagram.Component → ℕ,
      (w.closureDiagram.cable j).kauffmanBracket = circleValue ^ (∑ k, j (Sum.inr k)) *
        cableStateSum laurentVariable w.closureDiagram (axisTurning w) j :=
    fun j => kauffmanBracket_cable_closureDiagram hw (by omega) hasc j
  have hnet := @coloredBracket_eq_stateWeightSum w.closureDiagram (axisTurning w) hcable
    (numFreeCircles_eq_zero hn hK) N
  have hs := stateWeightSum_closureDiagram w hw
    (fun pos => braiding QHolonomicity.bracketUnit pos
      (irreducible QHolonomicity.bracketUnit N) (irreducible QHolonomicity.bracketUnit N))
    (closingWeight QHolonomicity.bracketUnit N)
  rw [axisWeight_closingWeight] at hs
  refine (hnet.trans hs).trans ?_
  refine sum_congr rfl fun s _ => ?_
  rw [← transpose_wordMatrix_braiding]
  simp only [closingWeight, Matrix.transpose_apply, prod_val_zpow, sum_neg_distrib]

open QHolonomicity (bracketUnit) in
/-- The coloured bracket of the closure of a satellite word, over a splitting of the power of the
irreducible module into irreducible ones: the multiplicity trace of the pattern at each dimension
times the coloured bracket of the companion. -/
theorem coloredBracket_satellite {m q : ℕ} (hm : 1 ≤ m) {w : BraidWord (m + 1)}
    (hK : w.closureDiagram.IsKnotDiagram) (hasc : w.IsAscending) (hq : 2 ≤ q)
    {u : List (ℕ × Bool)} (hu : ∀ a ∈ u, a.1 + 2 ≤ q)
    (huasc : IsAscendingNat (u.map Prod.fst)) (htop : q - 2 ∈ u.map Prod.fst)
    (hcu : ∀ i < q, ∃ k, (natPerm (u.map Prod.fst) ^ k) 0 = i)
    (N : ℕ) {S : Type*} [Fintype S] [DecidableEq S] {d : S → ℕ}
    (hM : Isomorphic (WeightModule.sum fun s => irreducible bracketUnit (d s))
      ((irreducible bracketUnit N).power bracketUnit q)) {D : ℕ} (hd : ∀ s, d s ≤ D)
    (hXw : PreservesWeight ((irreducible bracketUnit N).power bracketUnit q).wt
      (windowAction bracketUnit (irreducible bracketUnit N) q u))
    (hX : Commute (windowAction bracketUnit (irreducible bracketUnit N) q u)
      ((irreducible bracketUnit N).power bracketUnit q).lower) :
    intLaurentToRatFunc ((toWord ((m + 1) * q)
        (satelliteLetters q u (natLetters w))).closureDiagram.coloredBracket
          fun _ => (N : ℤ) - 1) =
      ∑ k ∈ range D,
        (weightTrace ((irreducible bracketUnit N).power bracketUnit q)
            (windowAction bracketUnit (irreducible bracketUnit N) q u) k -
          weightTrace ((irreducible bracketUnit N).power bracketUnit q)
            (windowAction bracketUnit (irreducible bracketUnit N) q u) (k + 2)) *
        intLaurentToRatFunc (w.closureDiagram.coloredBracket fun _ => (k : ℤ)) := by
  have hA := forall_pow_ne_one bracketUnit_zpow_inj
  set V := irreducible bracketUnit N
  set n := (m + 1) * q with hn_def
  have hbound : ∀ a ∈ satelliteLetters q u (natLetters w), a.1 + 2 ≤ n := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact (hu a h).trans (Nat.le_mul_of_pos_left q (Nat.succ_pos m))
    · exact add_two_le_of_mem_cableLetters (fun b hb => add_two_le_of_mem_natLetters hb) h
  have hW := natLetters_toWord hbound
  have hn2 : 2 ≤ n := hq.trans (Nat.le_mul_of_pos_left q (Nat.succ_pos m))
  have hKW : (toWord n (satelliteLetters q u (natLetters w))).closureDiagram.IsKnotDiagram :=
    isKnotDiagram_of_natPerm (by omega) fun j hj => by
      rw [hW]
      exact exists_natPerm_pow_satelliteLetters hu hcu
        (fun i hi => exists_natPerm_pow_of_isKnotDiagram hK hi) hj
  have hascW : (toWord n (satelliteLetters q u (natLetters w))).IsAscending :=
    isAscending_of_natLetters (by
      rw [hW]
      exact isAscendingNat_satelliteLetters hq huasc htop (isAscendingNat_natLetters hasc))
  rw [coloredBracket_closureDiagram hn2 hKW hascW, hW]
  have hdec := decoratedTrace_eq_sum_weightTrace bracketUnit hM hd
    (exists_letterPerm_pow hK) (windowAction bracketUnit V q u) hXw hX
  refine Eq.trans ?_ (hdec.trans (sum_congr rfl fun k _ => congrArg _ ?_))
  · rw [decoratedTrace, ← submatrix_closingMatrix (q := q) V,
      ← submatrix_windowAction_cable hA V (by omega) w,
      ← submatrix_windowAction_pattern (m := m) V u hu, submatrix_mul_equiv, submatrix_mul_equiv,
      Matrix.trace, ← (blockEquiv m q (Fin N)).sum_comp]
    refine sum_congr rfl fun X _ => ?_
    rw [Matrix.diag_apply, Matrix.submatrix_apply, Matrix.mul_assoc,
      ← windowAction_append, Matrix.diagonal_mul]
    rfl
  · have h := coloredBracket_closureDiagram (n := m + 1) (by omega) hK hasc (k + 1)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    rw [h, decoratedTrace, windowAction_natLetters, Matrix.trace,
      show headMap m (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) (RatFunc ℚ)) = 1 by
        rw [headMap, one_kronecker_one, submatrix_one_equiv], Matrix.mul_one]
    refine sum_congr rfl fun s _ => ?_
    rw [Matrix.diag_apply, closingMatrix, Matrix.diagonal_mul]

end Canon.CableFormula

end

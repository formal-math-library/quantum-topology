import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Hexagon
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.LeftCrossing

/-!
# The braid relations of exchanged half-turns

Exchanged half-turns of disjoint pairs commute, since one solution collapses both pairs. For
overlapping pairs the two solutions collapsing either pair of the triple first differ by the
associator, and the braid relation follows from the hexagon relation.

## Main results

* `Canon.NilpotentODE.transport_comm`: far apart exchanged half-turns commute.
* `Canon.NilpotentODE.transport_braid`: the braid relation.
-/

noncomputable section

open Set Filter Topology NormedSpace
open Complex (I)

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_mem merge_merge merge_isInfinitesimalBraidFamily)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

omit [NormedAlgebra ℂ 𝔸] in
/-- A conjugate fixed by an involution is a commutation. -/
theorem commute_of_conj_eq {e x : 𝔸} (he : e * e = 1) (h : e * x * e = x) : Commute e x := by
  have := congrArg (e * ·) h
  simp only [← mul_assoc, he, one_mul] at this
  exact this.symm

/-- An involution carries exponentials to exponentials. -/
theorem conj_exp [CompleteSpace 𝔸] {e x y : 𝔸} (he : e * e = 1) (h : e * x * e = y) (c : ℂ) :
    e * exp (c • x) * e = exp (c • y) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hs : SemiconjBy e (c • x) (c • y) := by
    rw [SemiconjBy, mul_smul_comm, smul_mul_assoc, ← h, mul_assoc, he, mul_one]
  rw [hs.exp_right.eq, mul_assoc, he, mul_one]

/-- An involution carries associators to associators. -/
theorem conj_phi [CompleteSpace 𝔸] {J : Submodule ℂ 𝔸} {N : ℕ} (hN : IsNilpotentSpace J N)
    {e A B A' B' : 𝔸} (he : e * e = 1) (hA : A ∈ J) (hB : B ∈ J) (hA' : A' ∈ J) (hB' : B' ∈ J)
    (h₁ : e * A * e = A') (h₂ : e * B * e = B') : e * phi A B * e = phi A' B' := by
  refine map_phi (e := ((ContinuousLinearMap.mul ℂ 𝔸).flip e).comp (ContinuousLinearMap.mul ℂ 𝔸 e))
    hN hA hB hN hA' hB' (by simp [he]) (fun y => ?_) fun y => ?_
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', ← h₁, mul_assoc]
    simp only [← mul_assoc e e, he, one_mul]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', ← h₂, mul_assoc]
    simp only [← mul_assoc e e, he, one_mul]

variable [CompleteSpace 𝔸] {J : Submodule ℂ 𝔸} {N : ℕ}

/-- Three chords and two involutions with the hexagon satisfy the braid relation of regrouped
crossings. -/
theorem crossing_braid_eq (hN : IsNilpotentSpace J N) {s r A B C : 𝔸} (hA : A ∈ J) (hB : B ∈ J)
    (hC : C ∈ J) (hs : s * s = 1) (hr : r * r = 1) (hsr : s * r * s = r * s * r)
    (sA : s * A * s = A) (sB : s * B * s = C) (rB : r * B * r = B) (rA : r * A * r = C)
    (hTA : Commute (A + B + C) A) (hTB : Commute (A + B + C) B) :
    s * exp ((Real.pi * I : ℂ) • A) * (phi B A * (r * exp ((Real.pi * I : ℂ) • B)) * phi A B) *
        (s * exp ((Real.pi * I : ℂ) • A)) =
      phi B A * (r * exp ((Real.pi * I : ℂ) • B)) * phi A B * (s * exp ((Real.pi * I : ℂ) • A)) *
        (phi B A * (r * exp ((Real.pi * I : ℂ) • B)) * phi A B) := by
  set c : ℂ := Real.pi * I
  have conj' : ∀ {e x y : 𝔸}, e * e = 1 → e * x * e = y → x * e = e * y := fun he h => by
    rw [← h, ← mul_assoc, ← mul_assoc, he, one_mul]
  have sC : s * C * s = B := by
    rw [← sB]
    simp only [← mul_assoc, hs, one_mul]
    rw [mul_assoc, hs, mul_one]
  have rC : r * C * r = A := by
    rw [← rA]
    simp only [← mul_assoc, hr, one_mul]
    rw [mul_assoc, hr, mul_one]
  have hBAC : Commute B (A + C) := by
    have : Commute (A + B + C - B) B := hTB.sub_left (Commute.refl B)
    rw [show A + B + C - B = A + C by abel] at this
    exact this.symm
  -- exchanges move to the left, renaming the chords
  have p₁ : phi B A * r = r * phi B C := conj' hr (conj_phi hN hr hB hA hB hC rB rA)
  have p₂ : phi A B * s = s * phi A C := conj' hs (conj_phi hN hs hA hB hA hC sA sB)
  have p₃ : exp (c • B) * s = s * exp (c • C) := conj' hs (conj_exp hs sB c)
  have p₄ : phi B C * s = s * phi C B := conj' hs (conj_phi hN hs hB hC hC hB sB sC)
  have p₅ : exp (c • A) * r = r * exp (c • C) := conj' hr (conj_exp hr rA c)
  have p₆ : exp (c • C) * s = s * exp (c • B) := conj' hs (conj_exp hs sC c)
  have p₇ : exp (c • (A + C)) * r = r * exp (c • (A + C)) :=
    conj' hr (conj_exp hr (by rw [mul_add, add_mul, rA, rC, add_comm]) c)
  have p₈ : exp (c • B) * exp (c • (A + C)) = exp (c • (A + C)) * exp (c • B) :=
    ((hBAC.smul_left c).smul_right c).exp
  have hex : exp (c • C) * phi A C * exp (c • A) = phi B C * exp (c • (A + C)) * phi A B :=
    (phi_hexagon_of_commute hN hA hB hC hTA hTB).symm
  have hba : phi B A * (r * exp (c • B)) * phi A B * (s * exp (c • A)) =
      r * s * exp (c • (A + C)) * phi A B := by
    calc _ = (phi B A * r) * exp (c • B) * (phi A B * s) * exp (c • A) := by simp only [mul_assoc]
      _ = r * phi B C * (exp (c • B) * s) * phi A C * exp (c • A) := by
          rw [p₁, p₂]; simp only [mul_assoc]
      _ = r * (phi B C * s) * (exp (c • C) * phi A C * exp (c • A)) := by
          rw [p₃]; simp only [mul_assoc]
      _ = r * s * (phi C B * phi B C) * exp (c • (A + C)) * phi A B := by
          rw [p₄, hex]; simp only [mul_assoc]
      _ = _ := by rw [phi_swap_mul_phi hN hB hC, mul_one]
  calc s * exp (c • A) * (phi B A * (r * exp (c • B)) * phi A B) * (s * exp (c • A))
      = s * exp (c • A) * (phi B A * (r * exp (c • B)) * phi A B * (s * exp (c • A))) := by
        simp only [mul_assoc]
    _ = s * (exp (c • A) * r) * s * exp (c • (A + C)) * phi A B := by
        rw [hba]; simp only [mul_assoc]
    _ = s * r * (exp (c • C) * s) * exp (c • (A + C)) * phi A B := by
        rw [p₅]; simp only [mul_assoc]
    _ = s * r * s * (exp (c • B) * exp (c • (A + C))) * phi A B := by
        rw [p₆]; simp only [mul_assoc]
    _ = r * s * (r * exp (c • (A + C))) * exp (c • B) * phi A B := by
        rw [p₈, hsr]; simp only [mul_assoc]
    _ = r * s * exp (c • (A + C)) * (phi A B * phi B A) * (r * exp (c • B)) * phi A B := by
        rw [← p₇, phi_swap_mul_phi hN hB hA, mul_one]; simp only [mul_assoc]
    _ = _ := by rw [hba]; simp only [mul_assoc]

/-- Exchanged half-turns of disjoint pairs commute. -/
theorem transport_comm {T : Fin (n + 2) → Fin (n + 2) → 𝔸} (hN : IsNilpotentSpace J N)
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J) {i j : Fin (n + 1)}
    (hij : (i : ℕ) + 2 ≤ j) {e f : 𝔸} (he1 : e * e = 1) (hf1 : f * f = 1) (hef : e * f = f * e)
    (he : ∀ a b, e * T a b * e = T (pairSwap i a) (pairSwap i b))
    (hf : ∀ a b, f * T a b * f = T (pairSwap j a) (pairSwap j b))
    {P Q : ℝ → 𝔸} (hP0 : P 0 = 1)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt P (halfTurnRate T i s * P s) (Icc 0 1) s)
    (hQ0 : Q 0 = 1)
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q (halfTurnRate T j s * Q s) (Icc 0 1) s) :
    e * P 1 * (f * Q 1) = f * Q 1 * (e * P 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.isLt; omega⟩
  set i' : Fin (m + 1) := ⟨i, by have := j.isLt; omega⟩
  set j' : Fin (m + 1) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
  have hj : (j' : ℕ) + 1 = j := by simp [j']; omega
  have hi : (i' : ℕ) = i := rfl
  have hcomm := predAbove_comm_of_separated hij hj hi
  set T'' := merge j'.predAbove (merge i.predAbove T)
  have hff : merge i'.predAbove (merge j.predAbove T) = T'' := by
    simp only [T'', merge_merge, hcomm]
  have hTi := merge_isInfinitesimalBraidFamily hT i.predAbove
  have hJi : ∀ a b, merge i.predAbove T a b ∈ J := merge_mem hJ _
  have hTj := merge_isInfinitesimalBraidFamily hT j.predAbove
  have hJj : ∀ a b, merge j.predAbove T a b ∈ J := merge_mem hJ _
  have hT'' : IsInfinitesimalBraidFamily T'' := merge_isInfinitesimalBraidFamily hTi _
  have hJ'' : ∀ a b, T'' a b ∈ J := merge_mem hJi _
  have hL := isJointSolutionOn_leftConjugator hN hT'' hJ''
  obtain ⟨X₁, hX₁, cX₁⟩ := exists_isCollapse j' hN hTi hJi hL (natVal_mem_orderedConfigs (m + 1))
  obtain ⟨Z₁, hZ₁, cZ₁⟩ := exists_isCollapse i hN hT hJ hX₁ (natVal_mem_orderedConfigs (m + 2))
  obtain ⟨X₂, hX₂, cX₂⟩ := exists_isCollapse i' hN hTj hJj (G' := leftConjugator m T'')
    (by rw [hff]; exact hL) (natVal_mem_orderedConfigs (m + 1))
  obtain ⟨Z₂, hZ₂, cZ₂⟩ := exists_isCollapse j hN hT hJ hX₂ (natVal_mem_orderedConfigs (m + 2))
  have hZ : EqOn Z₁ Z₂ (orderedConfigs (m + 3)) :=
    eqOn_collapse_collapse hN hT hJ (splitDir_eq_of_separated hij hj)
      (splitDir_eq_of_separated' hij hi) hcomm (doubleDir_comm_of_separated hij hj hi)
      hZ₁ hZ₂ cZ₁ cX₁ cZ₂ cX₂ (natVal_mem_orderedConfigs (m + 1))
  have h₁ : ∀ x, (∀ a b, Commute x (merge i.predAbove T a b)) →
      ∀ p ∈ orderedConfigs (m + 2), Commute x (X₁ p) := fun x hx p hp =>
    cX₁.commute hN hTi hJi hX₁ hx
      (fun q hq => commute_leftConjugator hN hT'' hJ'' (commute_merge _ hx) hq) hp
  have h₂ : ∀ x, (∀ a b, Commute x (merge j.predAbove T a b)) →
      ∀ p ∈ orderedConfigs (m + 2), Commute x (X₂ p) := fun x hx p hp =>
    cX₂.commute hN hTj hJj hX₂ hx (fun q hq => commute_leftConjugator hN hT'' hJ''
      (fun a b => hff ▸ commute_merge _ hx a b) hq) hp
  set x₀ : Fin (m + 3) → ℝ := fun k => ((k : ℕ) : ℝ)
  have hx₀ : x₀ ∈ orderedConfigs (m + 3) := natVal_mem_orderedConfigs _
  have e₁ : e * P 1 * Z₁ x₀ = Z₁ x₀ * (e * exp ((Real.pi * I : ℂ) • pairChord i T)) :=
    crossing hN hT hJ he1 he hZ₁ cZ₁
    (h₁ e (commute_exchange_merge i he1 he) _ (halfTurnCentre_mem i))
    (h₁ _ (commute_pairChord_merge i hT) _ (halfTurnCentre_mem i)) hP0 hP
  have e₂ := crossing hN hT hJ hf1 hf hZ₂ cZ₂
    (h₂ f (commute_exchange_merge j hf1 hf) _ (halfTurnCentre_mem j))
    (h₂ _ (commute_pairChord_merge j hT) _ (halfTurnCentre_mem j)) hQ0 hQ
  rw [← hZ hx₀] at e₂
  have hu : IsUnit (Z₁ x₀) := cZ₁.isUnit hN hT hJ hZ₁
    (cX₁.isUnit hN hTi hJi hX₁ (isUnit_leftConjugator hN hJ'' (halfTurnCentre_mem j'))
      (halfTurnCentre_mem i)) hx₀
  -- the two crossings commute
  have hne : i.castSucc ≠ i.succ ∧ j.castSucc ≠ j.succ :=
    ⟨(Fin.castSucc_lt_succ (i := i)).ne, (Fin.castSucc_lt_succ (i := j)).ne⟩
  have d : i.castSucc ≠ j.castSucc ∧ i.castSucc ≠ j.succ ∧ i.succ ≠ j.castSucc ∧
      i.succ ≠ j.succ := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hCC : Commute (pairChord i T) (pairChord j T) :=
    hT.disjoint hne.1 hne.2 d.1 d.2.1 d.2.2.1 d.2.2.2
  have heC : Commute e (pairChord j T) := commute_of_conj_eq he1 (by
    rw [he, Equiv.swap_apply_of_ne_of_ne d.1.symm d.2.2.1.symm,
      Equiv.swap_apply_of_ne_of_ne d.2.1.symm d.2.2.2.symm])
  have hfC : Commute f (pairChord i T) := commute_of_conj_eq hf1 (by
    rw [hf, Equiv.swap_apply_of_ne_of_ne d.1 d.2.1, Equiv.swap_apply_of_ne_of_ne d.2.2.1 d.2.2.2])
  have hab : Commute (e * exp ((Real.pi * I : ℂ) • pairChord i T))
      (f * exp ((Real.pi * I : ℂ) • pairChord j T)) :=
    ((show Commute e f from hef).mul_right ((heC.smul_right _).exp_right)).mul_left
      (((hfC.smul_right _).exp_right.symm).mul_right (((hCC.smul_left _).smul_right _).exp))
  refine hu.mul_right_cancel ?_
  calc e * P 1 * (f * Q 1) * Z₁ x₀ = e * P 1 * (f * Q 1 * Z₁ x₀) := by simp only [mul_assoc]
    _ = Z₁ x₀ * (e * exp ((Real.pi * I : ℂ) • pairChord i T) *
          (f * exp ((Real.pi * I : ℂ) • pairChord j T))) := by
        rw [e₂, ← mul_assoc, e₁, mul_assoc]
    _ = f * Q 1 * (e * P 1 * Z₁ x₀) := by
        rw [hab.eq, e₁, ← mul_assoc (f * Q 1), e₂]
        simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- Exchanged half-turns of overlapping pairs satisfy the braid relation. -/
theorem transport_braid {T : Fin (n + 2) → Fin (n + 2) → 𝔸} (hN : IsNilpotentSpace J N)
    (hT : IsInfinitesimalBraidFamily T) (hJ : ∀ a b, T a b ∈ J) (i : Fin n) {e f : 𝔸}
    (he1 : e * e = 1) (hf1 : f * f = 1) (hef : e * f * e = f * e * f)
    (he : ∀ a b, e * T a b * e = T (pairSwap i.castSucc a) (pairSwap i.castSucc b))
    (hf : ∀ a b, f * T a b * f = T (pairSwap i.succ a) (pairSwap i.succ b))
    {P Q : ℝ → 𝔸} (hP0 : P 0 = 1)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt P (halfTurnRate T i.castSucc s * P s) (Icc 0 1) s)
    (hQ0 : Q 0 = 1)
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Q (halfTurnRate T i.succ s * Q s) (Icc 0 1) s) :
    e * P 1 * (f * Q 1) * (e * P 1) = f * Q 1 * (e * P 1) * (f * Q 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  set T' := merge i.castSucc.predAbove T
  set R' := merge i.succ.predAbove T
  set T'' := merge i.predAbove T'
  have hT' := merge_isInfinitesimalBraidFamily hT i.castSucc.predAbove
  have hJ' : ∀ a b, T' a b ∈ J := merge_mem hJ _
  have hR' := merge_isInfinitesimalBraidFamily hT i.succ.predAbove
  have hJR : ∀ a b, R' a b ∈ J := merge_mem hJ _
  have hff : merge i.predAbove R' = T'' := by
    simp only [T'', T', R', merge_merge, predAbove_triple]
  have hT'' : IsInfinitesimalBraidFamily T'' := merge_isInfinitesimalBraidFamily hT' _
  have hJ'' : ∀ a b, T'' a b ∈ J := merge_mem hJ' _
  have hL := isJointSolutionOn_leftConjugator hN hT'' hJ''
  have hL' : IsJointSolutionOn (configForm (merge i.predAbove R')) (leftConjugator m T'')
      (orderedConfigs (m + 1)) := by rw [hff]; exact hL
  obtain ⟨G', hG', cG'⟩ := exists_isCollapse i hN hT' hJ' hL (natVal_mem_orderedConfigs (m + 1))
  obtain ⟨G, hG, cG⟩ :=
    exists_isCollapse i.castSucc hN hT hJ hG' (natVal_mem_orderedConfigs (m + 2))
  obtain ⟨Y', hY', cY'⟩ := exists_isCollapse i hN hR' hJR hL' (natVal_mem_orderedConfigs (m + 1))
  obtain ⟨Y, hY, cY⟩ := exists_isCollapse i.succ hN hT hJ hY' (natVal_mem_orderedConfigs (m + 2))
  set A := pairChord i.castSucc T
  set B := pairChord i.succ T
  set C := T i.castSucc.castSucc i.succ.succ
  have hΦ : ∀ a b, Commute (phi A B) (T'' a b) := fun a b => by
    refine (commute_phi hN (hJ _ _) (hJ _ _) ?_ ?_).symm
    · exact (commute_merge _ (commute_pairChord_merge _ hT) a b).symm
    · rw [← hff]
      exact (commute_merge _ (commute_pairChord_merge i.succ hT) a b).symm
  have hGY : EqOn G (fun x => Y x * phi A B) (orderedConfigs (m + 3)) :=
    eqOn_triple_collapse (p := fun k => ((k : ℕ) : ℝ)) (Y' := fun x => Y' x * phi A B)
      (Y'' := fun x => leftConjugator m T'' x * phi A B) i hN hT hJ hG
      (isJointSolutionOn_mul_const hY _) hG' (isJointSolutionOn_mul_const hY' _) hL
      (isJointSolutionOn_mul_const hL' _) cG cG' (cY.mul_const _ _) (cY'.mul_const _ _)
      (natVal_mem_orderedConfigs _)
      (commute_leftConjugator hN hT'' hJ'' hΦ (natVal_mem_orderedConfigs (m + 1))).eq.symm
  have h₁ : ∀ x, (∀ a b, Commute x (T' a b)) → ∀ p ∈ orderedConfigs (m + 2), Commute x (G' p) :=
    fun x hx p hp => cG'.commute hN hT' hJ' hG' hx
      (fun q hq => commute_leftConjugator hN hT'' hJ'' (commute_merge _ hx) hq) hp
  have h₂ : ∀ x, (∀ a b, Commute x (R' a b)) → ∀ p ∈ orderedConfigs (m + 2), Commute x (Y' p) :=
    fun x hx p hp => cY'.commute hN hR' hJR hY' hx (fun q hq => commute_leftConjugator hN hT''
      hJ'' (fun a b => hff ▸ commute_merge _ hx a b) hq) hp
  set x₀ : Fin (m + 3) → ℝ := fun k => ((k : ℕ) : ℝ)
  have hx₀ : x₀ ∈ orderedConfigs (m + 3) := natVal_mem_orderedConfigs _
  have e₁ : e * P 1 * G x₀ = G x₀ * (e * exp ((Real.pi * I : ℂ) • A)) :=
    crossing hN hT hJ he1 he hG cG
    (h₁ e (commute_exchange_merge _ he1 he) _ (halfTurnCentre_mem _))
    (h₁ _ (commute_pairChord_merge _ hT) _ (halfTurnCentre_mem _)) hP0 hP
  have e₂ : f * Q 1 * Y x₀ = Y x₀ * (f * exp ((Real.pi * I : ℂ) • B)) :=
    crossing hN hT hJ hf1 hf hY cY
    (h₂ f (commute_exchange_merge _ hf1 hf) _ (halfTurnCentre_mem _))
    (h₂ _ (commute_pairChord_merge _ hT) _ (halfTurnCentre_mem _)) hQ0 hQ
  have e₂' : f * Q 1 * G x₀ =
      G x₀ * (phi B A * (f * exp ((Real.pi * I : ℂ) • B)) * phi A B) := by
    simp only [show G x₀ = Y x₀ * phi A B from hGY hx₀]
    rw [← mul_assoc, e₂]
    simp only [← mul_assoc]
    rw [mul_assoc (Y x₀) (phi A B) (phi B A), phi_swap_mul_phi hN (hJ _ _) (hJ _ _), mul_one]
  have hu : IsUnit (G x₀) := cG.isUnit hN hT hJ hG
    (cG'.isUnit hN hT' hJ' hG' (isUnit_leftConjugator hN hJ'' (halfTurnCentre_mem i))
      (halfTurnCentre_mem _)) hx₀
  -- the three chords
  have n₁ : i.castSucc.castSucc ≠ i.castSucc.succ := (Fin.castSucc_lt_succ (i := i.castSucc)).ne
  have n₂ : i.succ.castSucc ≠ i.succ.succ := (Fin.castSucc_lt_succ (i := i.succ)).ne
  have n₃ : i.castSucc.castSucc ≠ i.succ.succ := by simp [Fin.ext_iff]; omega
  have hm : i.castSucc.succ = i.succ.castSucc := Fin.succ_castSucc i
  have sA : e * A * e = A := by
    rw [he, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hT.symm _ _
  have sB : e * B * e = C := by
    show e * T i.succ.castSucc i.succ.succ * e = C
    rw [← hm, he, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne n₃.symm (hm ▸ n₂.symm)]
  have rB : f * B * f = B := by
    rw [hf, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hT.symm _ _
  have rA : f * A * f = C := by
    show f * T i.castSucc.castSucc i.castSucc.succ * f = C
    rw [hm, hf, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hm ▸ n₁) n₃]
  have hTA : Commute (A + B + C) A := by
    have h := hT.fourTerm n₁ n₃ (hm.symm ▸ n₂ : i.castSucc.succ ≠ i.succ.succ)
    have e : A + B + C =
        A + (T i.castSucc.castSucc i.succ.succ + T i.castSucc.succ i.succ.succ) := by
      simp only [A, B, C, pairChord, hm]; abel
    rw [e]
    exact (Commute.refl A).add_left h.symm
  have hTB : Commute (A + B + C) B := by
    have h := hT.fourTerm n₂ (hm ▸ n₁.symm : i.succ.castSucc ≠ i.castSucc.castSucc) n₃.symm
    have e : A + B + C = B + (T i.succ.castSucc i.castSucc.castSucc +
        T i.succ.succ i.castSucc.castSucc) := by
      simp only [A, B, C, pairChord, hm, hT.symm i.succ.succ,
        hT.symm i.succ.castSucc i.castSucc.castSucc]
      abel
    rw [e]
    exact (Commute.refl B).add_left h.symm
  have hbraid := crossing_braid_eq hN (hJ _ _) (hJ _ _) (hJ _ _ : C ∈ J) he1 hf1 hef sA sB rB rA
    hTA hTB
  refine hu.mul_right_cancel ?_
  calc e * P 1 * (f * Q 1) * (e * P 1) * G x₀
      = e * P 1 * (f * Q 1 * (e * P 1 * G x₀)) := by simp only [mul_assoc]
    _ = G x₀ * (e * exp ((Real.pi * I : ℂ) • A) *
          (phi B A * (f * exp ((Real.pi * I : ℂ) • B)) * phi A B) *
            (e * exp ((Real.pi * I : ℂ) • A))) := by
        rw [e₁, ← mul_assoc (f * Q 1), e₂', ← mul_assoc (e * P 1), ← mul_assoc (e * P 1), e₁]
        simp only [mul_assoc]
    _ = f * Q 1 * (e * P 1 * (f * Q 1 * G x₀)) := by
        rw [hbraid, e₂', ← mul_assoc (e * P 1), e₁, ← mul_assoc (f * Q 1), ← mul_assoc (f * Q 1),
          e₂']
        simp only [mul_assoc, A, B]
    _ = _ := by simp only [mul_assoc]

end Canon.NilpotentODE

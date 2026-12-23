/-
The discs of a torus-knot brane as insertions.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Descendants
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.FixedIntegral
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.RationalInsertion

/-!
# The discs of a torus-knot brane as insertions

A disc of winding `m` has the same effect on an integral over fixed maps as the insertion
`D(m) [p₀] / (1/m - ψ)` at a marked point, whatever other discs there are.

## Main results

* `RefinedNotions.TorusKnotBrane.exists_fixedIntegral_cons`: the localisation formula, disc by disc.
-/

noncomputable section

open Finset Polynomial GromovWitten GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

namespace RefinedNotions.TorusKnotBrane

variable {P Q g d n a b e : ℕ}

/-- The flag of a new disc with the parameter `y` cancels no other flag of its vertex, and no two
flags of a vertex cancel, if no edge has a degree that is a multiple of `P + Q`. -/
theorem sum_flags_cons_ne_zero (hP : 0 < P) (hQ : 0 < Q) {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j)
    (Γ : FixedGraph g d (n + 1) a b e) (hΓ : ∀ i m, 0 < m → (Γ.degree i : ℕ) ≠ (P + Q) * m)
    (u : Fin a) {y : ℚ} (hy : (∃ m : ℕ, 0 < m ∧ y = 1 / m) ∨ (P : ℚ) + Q < |y|)
    (hu : Fintype.card ({j // Γ.leg j = u} ⊕ {i // (Γ.ends i).1 = u}) = 2) :
    ∑ f, Sum.elim (fun j : {j // Γ.leg j = u} =>
        (Fin.cons y fun j => 1 / (μ j : ℚ) : Fin (n + 1) → ℚ) j)
      (fun i : {i // (Γ.ends i).1 = u} => tangentWeights P Q 0 0 / (Γ.degree i : ℕ)) f ≠ 0 := by
  have hS : (2 : ℚ) ≤ (P : ℚ) + Q := by exact_mod_cast (by omega : 2 ≤ P + Q)
  have hS0 : (0 : ℚ) < (P : ℚ) + Q := by linarith
  have hk : ∀ i, (1 : ℚ) ≤ (Γ.degree i : ℕ) := fun i => by exact_mod_cast Γ.degree_pos i
  have h1 : ∀ m : ℕ, 0 < m → (0 : ℚ) < 1 / m ∧ (1 : ℚ) / m ≤ 1 := fun m hm => by
    have : (1 : ℚ) ≤ m := by exact_mod_cast hm
    exact ⟨by positivity, (div_le_one (by positivity)).2 this⟩
  set z : Fin (n + 1) → ℚ := Fin.cons y fun j => 1 / (μ j : ℚ) with hz
  have hz1 : ∀ j, (∃ m : ℕ, 0 < m ∧ z j = 1 / m) ∨ j = 0 ∧ (P : ℚ) + Q < |z j| := fun j => by
    refine Fin.cases ?_ (fun j => Or.inl ⟨μ j, hμ j, rfl⟩) j
    exact hy.imp_right fun h => ⟨rfl, h⟩
  have hedge : ∀ i j, z j + tangentWeights P Q 0 0 / (Γ.degree i : ℕ) ≠ 0 := fun i j h0 => by
    have hi := hk i
    simp only [tangentWeights, if_true, Matrix.cons_val_zero] at h0
    obtain ⟨m, hm, hj⟩ | ⟨-, hj⟩ := hz1 j
    · refine hΓ i m hm ?_
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have hi' : ((Γ.degree i : ℕ) : ℚ) ≠ 0 := by linarith
      rw [hj] at h0
      field_simp at h0
      exact_mod_cast (by linear_combination h0 : ((Γ.degree i : ℕ) : ℚ) = ((P : ℚ) + Q) * m)
    · rw [show z j = ((P : ℚ) + Q) / (Γ.degree i : ℕ) by linear_combination h0,
        abs_of_nonneg (by positivity)] at hj
      exact hj.not_ge (div_le_self hS0.le hi)
  have hleg : ∀ i j, i ≠ j → z i + z j ≠ 0 := by
    have key : ∀ i j, (∃ m : ℕ, 0 < m ∧ z i = 1 / m) → i ≠ j → z i + z j ≠ 0 := by
      rintro i j ⟨m, hm, hi⟩ hij h0
      obtain ⟨m', hm', hj⟩ | ⟨-, hj⟩ := hz1 j
      · have := (h1 m hm).1
        have := (h1 m' hm').1
        linarith
      · rw [show z j = -(1 / m) by linear_combination h0 - hi, abs_neg,
          abs_of_pos (h1 m hm).1] at hj
        linarith [(h1 m hm).2]
    intro i j hij
    obtain hi | ⟨hi, -⟩ := hz1 i
    · exact key i j hi hij
    · obtain hj | ⟨hj, -⟩ := hz1 j
      · rw [add_comm]
        exact key j i hj hij.symm
      · exact absurd (hi.trans hj.symm) hij
  obtain ⟨x, x', hx, hu⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hu)
  rw [hu, sum_pair hx]
  rcases x with j | i <;> rcases x' with j' | i'
  · exact hleg _ _ fun h => hx (congrArg _ (Subtype.ext h))
  · exact hedge _ _
  · rw [add_comm]
    exact hedge _ _
  · have hneg : ∀ i, tangentWeights P Q 0 0 / (Γ.degree i : ℕ) < 0 := fun i =>
      div_neg_of_neg_of_pos (neg_neg_of_pos hS0) (by linarith [hk i])
    exact (add_neg (hneg _) (hneg _)).ne

/-- **An insertion is a rational function of its parameter**, whatever discs there are, with no pole
at the inverse of a winding `m` and beyond `P + Q`. -/
theorem exists_rational_insertion_cons (hP : 0 < P) (hQ : 0 < Q) {m : ℕ} (hm : 0 < m)
    {μ : Fin n → ℕ} (hμ : ∀ j, 0 < μ j) (g d : ℕ) (γ : List (ℕ × (Fin 2 → ℚ))) :
    ∃ f h : ℚ[X], ∀ y : ℚ, y = 1 / m ∨ (P : ℚ) + Q < |y| → h.eval y ≠ 0 ∧
      closedGraphSum P Q g d 1 γ (n + 1) (Fin.cons y fun j => 1 / (μ j : ℚ)) =
        f.eval y / h.eval y := by
  have hS : (0 : ℚ) < (P : ℚ) + Q := by exact_mod_cast (by omega : 0 < P + Q)
  have hμ' : ∀ m : ℕ, 0 < m → (0 : ℚ) < 1 / m := fun m hm => by
    have : (0 : ℚ) < m := by exact_mod_cast hm
    positivity
  suffices h : (fun y => closedGraphSum P Q g d 1 γ (n + 1) (Fin.cons y fun j => 1 / (μ j : ℚ))) ∈
      rationalFunctions {y : ℚ | y = 1 / m ∨ (P : ℚ) + Q < |y|} by
    exact h
  set ν : Fin n → ℚ := fun j => 1 / (μ j : ℚ) with hν
  set Y := {y : ℚ | y = 1 / m ∨ (P : ℚ) + Q < |y|} with hY
  simp only [closedGraphSum_one, div_eq_mul_inv]
  refine rationalFunctions.sum_apply_mem fun e _ => rationalFunctions.sum_apply_mem fun a _ =>
    rationalFunctions.sum_apply_mem fun b _ => mul_mem (rationalFunctions.sum_apply_mem fun Γ _ =>
      rationalFunctions.sum_apply_mem fun mark _ => mul_mem ?_ (rationalFunctions.const_mem _))
      (rationalFunctions.const_mem _)
  simp only [FixedGraph.weight]
  by_cases hΓ : ∃ i m, 0 < m ∧ (Γ.degree i : ℕ) = (P + Q) * m
  · obtain ⟨i, m, hm, hi⟩ := hΓ
    rw [prod_eq_zero (mem_univ i) ((congrArg _ hi).trans
      (FurtherTheory.TorusKnotBrane.edgeContribution_eq_zero hP hQ hm))]
    simpa using rationalFunctions.const_mem 0
  push Not at hΓ
  refine mul_mem (mul_mem (rationalFunctions.const_mem _) (rationalFunctions.prod_apply_mem
    fun u _ => ?_)) (rationalFunctions.const_mem _)
  have hk : ∀ i, (1 : ℚ) ≤ (Γ.degree i : ℕ) := fun i => by exact_mod_cast Γ.degree_pos i
  refine rationalFunctions.markedVertexContribution_mem _ _ (fun j => ?_) (fun j y hy => ?_)
    (fun h2 y hy => ?_) _
  · rcases (Fintype.equivFin _).symm j with j | i
    · change (fun y => (Fin.cons y ν : Fin (n + 1) → ℚ) j) ∈ _
      obtain h | ⟨i, h⟩ := Fin.eq_zero_or_eq_succ (j : Fin (n + 1))
      · rw [h]
        exact rationalFunctions.id_mem
      · rw [h]
        exact rationalFunctions.const_mem (ν i)
    · exact rationalFunctions.const_mem _
  · rcases (Fintype.equivFin _).symm j with j | i
    · change (Fin.cons y ν : Fin (n + 1) → ℚ) j ≠ 0
      obtain h | ⟨i, h⟩ := Fin.eq_zero_or_eq_succ (j : Fin (n + 1))
      · rw [h, Fin.cons_zero]
        rcases hy with rfl | hy
        · exact (hμ' m hm).ne'
        · rintro rfl
          rw [abs_zero] at hy
          exact hy.not_gt hS
      · rw [h, Fin.cons_succ]
        exact (hμ' _ (hμ i)).ne'
    · exact div_ne_zero (neg_ne_zero.2 hS.ne') (zero_lt_one.trans_le (hk i)).ne'
  · rw [Equiv.sum_comp (Fintype.equivFin _).symm fun f => Sum.elim
      (fun j : {j // Γ.leg j = u} => (Fin.cons y ν : Fin (n + 1) → ℚ) j)
      (fun i : {i // (Γ.ends i).1 = u} => tangentWeights P Q 0 0 / (Γ.degree i : ℕ)) f]
    exact sum_flags_cons_ne_zero hP hQ hμ Γ (fun i m hm => hΓ i m hm) u
      (hy.imp_left fun h => ⟨m, hm, h⟩) h2

/-- **The localisation formula**, disc by disc: a disc of winding `m` is the insertion
`D(m) [p₀] / (1/m - ψ)` at a marked point of the fixed maps with the discs `μ`.  For large `z` the
insertion `[p₀] / (z - ψ)` is the generating series of the descendants of the class of `p₀`.  It is
a rational function `f / h` of `z`, and its value at `z = 1/m`, times `D(m)`, is the integral over
the fixed maps with one disc more. -/
theorem exists_fixedIntegral_cons (hP : 0 < P) (hQ : 0 < Q) {m : ℕ} (hm : 0 < m) {μ : Fin n → ℕ}
    (hμ : ∀ j, 0 < μ j) (γ : List (ℕ × (Fin 2 → ℚ))) (hs : 2 ≤ 2 * (g + d) + n + γ.length) :
    ∃ f h : ℚ[X], h.eval (1 / (m : ℚ)) ≠ 0 ∧
      fixedIntegral P Q g d 1 (Fin.cons m μ : Fin (n + 1) → ℕ)
          (γ.map fun c => (c.1, fun α => (c.2 α : ℂ))) =
        ((diskFactor P Q m * (f.eval (1 / (m : ℚ)) / h.eval (1 / (m : ℚ))) : ℚ) : ℂ) ∧
      ∀ z : ℚ, (P : ℚ) + Q < |z| → HasSum (fun k => (z : ℂ)⁻¹ ^ (k + 1) *
          fixedIntegral P Q g d 1 μ ((k, ![∏ i, (tangentWeights P Q 0 i : ℂ), 0]) ::
            γ.map fun c => (c.1, fun α => (c.2 α : ℂ)))) ((f.eval z / h.eval z : ℚ) : ℂ) := by
  obtain ⟨f, h, hf⟩ := exists_rational_insertion_cons hP hQ hm hμ g d γ
  have hfix : ∀ {n : ℕ} {μ : Fin n → ℕ}, (∀ j, 0 < μ j) → ∀ γ : List (ℕ × (Fin 2 → ℚ)),
      fixedIntegral P Q g d 1 μ (γ.map fun c => (c.1, fun α => (c.2 α : ℂ))) =
        (((∏ j, diskFactor P Q (μ j)) * closedGraphSum P Q g d 1 γ n fun j => 1 / (μ j : ℚ) : ℚ) :
          ℂ) := fun {n μ} hμ γ => by
    have h := map_closedGraphSum (P := P) (Q := Q) (g := g) (d := d) (Rat.castHom ℂ) 1 γ
      fun j => 1 / (μ j : ℚ)
    rw [fixedIntegral_eq (Nat.add_pos_left hP Q) one_ne_zero hμ,
      prod_congr rfl fun j _ => discClass_one_div hP hQ (hμ j), Rat.cast_mul, Rat.cast_prod]
    refine congrArg (_ * ·) (Eq.trans ?_ h.symm)
    simp
  set D := ∏ j, diskFactor P Q (μ j) with hD
  refine ⟨C D * f, h, (hf _ (.inl rfl)).1, ?_, fun z hz => ?_⟩
  · rw [hfix (Fin.cases hm hμ) γ, Fin.prod_univ_succ, eval_mul, eval_C, mul_div_assoc,
      ← (hf _ (.inl rfl)).2]
    congr 1
    simp only [Fin.cons_zero, Fin.cons_succ, ← hD, mul_assoc]
    congr 3
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  · have hz0 : z ≠ 0 := fun h => by
      rw [h, abs_zero] at hz
      exact hz.not_ge (by positivity)
    have hc : Continuous (Rat.castHom ℂ) :=
      Complex.continuous_ofReal.comp Rat.continuous_coe_real
    have h3 := ((FurtherTheory.TorusKnotBrane.hasSum_closedGraphSum (g := g) (d := d) hP hQ
      one_ne_zero (fun j => 1 / (μ j : ℚ)) γ hs hz0 fun _ => by
        simpa using hz).mul_left D).map (Rat.castHom ℂ) hc
    rw [(hf z (.inr hz)).2, ← mul_div_assoc, ← eval_C (a := D) (x := z), ← eval_mul] at h3
    refine h3.congr_fun fun k => ?_
    have h4 := hfix hμ ((k, ![∏ i, tangentWeights P Q 0 i, 0]) :: γ)
    have h5 : (fun α => ((![∏ i, tangentWeights P Q 0 i, 0] : Fin 2 → ℚ) α : ℂ)) =
        ![∏ i, (tangentWeights P Q 0 i : ℂ), 0] := by
      ext α; fin_cases α <;> simp
    rw [List.map_cons, h5, ← hD] at h4
    rw [h4]
    simp
    ring

end RefinedNotions.TorusKnotBrane

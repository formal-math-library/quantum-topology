import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.WordFamily

/-!
# Forty-five elements of the fourth relative commutant

In a Jones tower with the projections of an intermediate algebra the products `x e₃ y*` of the
words of the third level with one right atom, and the product of the three complements `1 - fⱼ`,
are forty-four orthogonal elements of the fourth relative commutant. An element of it whose product
with some `q` killed on the right by all `fⱼ` is no multiple of `q` lies outside their span.

## Main results

* `FarTopology.Subfactor.exists_linearIndependent_of_not_word`
-/

open Subfactor Subfactor.Tower Subfactor.Intermediate SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B} {ρ : ℕ → ℂ}

/-- The index set of the orthogonal elements: pairs of words with one right atom, and one more. -/
abbrev FourthIndex : Type :=
  {p : ((Fin 3 × Fin 3) ⊕ Fin 2) × ((Fin 3 × Fin 3) ⊕ Fin 2) // rightAtom p.1 = rightAtom p.2} ⊕
    Unit

/-- The orthogonal elements of the fourth level. -/
noncomputable def fourthWord (τ : ℂ) (ρ : ℕ → ℂ) (e f : ℕ → B) : FourthIndex → B :=
  Sum.elim (fun p => thirdWord τ ρ e f p.1.1 * e 3 * star (thirdWord τ ρ e f p.1.2))
    fun _ => secondAtom e f 2 * (1 - f 2) * (1 - f 3)

variable (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f ρ)
include h hs

/-- The elements lie in the fourth relative commutant. -/
theorem fourthWord_mem (i : FourthIndex) :
    fourthWord (tr (e 1)) ρ e f i ∈ relativeCommutant (T 0) (T 4) := by
  obtain ⟨he, hf⟩ := e_f_mem_relativeCommutant h hs (j := 3) (by norm_num)
  have hX : ∀ k, thirdWord (tr (e 1)) ρ e f k ∈ relativeCommutant (T 0) (T 4) := fun k =>
    relativeCommutant_le_of_le h (by norm_num) (thirdWord_mem h hs k)
  rcases i with p | -
  · exact mul_mem (mul_mem (hX _) he) (star_mem (hX _))
  · exact mul_mem (hX (.inr 0)) (sub_mem (one_mem _) hf)

/-- The last element is a projection that `e₃` annihilates behind each word of the third level. -/
theorem fourthWord_inr_relations (hw : secondWeight (tr (e 1)) ρ 2 ≠ 0)
    (k : (Fin 3 × Fin 3) ⊕ Fin 2) :
    let p := fourthWord (tr (e 1)) ρ e f (.inr ())
    star p = p ∧ p * p = p ∧ e 3 * star (thirdWord (tr (e 1)) ρ e f k) * p = 0 := by
  have hF := hs.isFamily h 3
  have h13 : Commute (f 1) (f 3) := (hF.far 0 2 le_rfl (by norm_num) _ (.inr rfl)).2
  have h23 : Commute (f 2) (f 3) := hF.f_comm 1 (by norm_num)
  obtain ⟨hPs, hPP, -⟩ := exceptionalWord_relations h hs hw 0 0
  have hP : thirdWord (tr (e 1)) ρ e f (.inr 0) = secondAtom e f 2 * (1 - f 2) := rfl
  have hPc : Commute (thirdWord (tr (e 1)) ρ e f (.inr 0)) (1 - f 3) := by
    rw [hP]
    exact (Commute.one_right _).sub_right
      (((Commute.one_left _).sub_left h13).mul_left ((Commute.one_left _).sub_left h23))
  have h3 := hs.isStarProjection h 2
  have he3 : e 3 * (1 - f 3) = 0 := by
    have h1 : e 3 * f 3 = e 3 := hF.e_mul_f 2 (by norm_num)
    rw [mul_sub, mul_one, h1, sub_self]
  show star (thirdWord (tr (e 1)) ρ e f (.inr 0) * (1 - f 3)) =
      thirdWord (tr (e 1)) ρ e f (.inr 0) * (1 - f 3) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rw [star_mul, hPs, star_sub, star_one, h3.isSelfAdjoint.star_eq, hPc.eq]
  · show thirdWord (tr (e 1)) ρ e f (.inr 0) * (1 - f 3) *
      (thirdWord (tr (e 1)) ρ e f (.inr 0) * (1 - f 3)) = _
    rw [hPc.symm.mul_mul_mul_comm, hPP, (IsIdempotentElem.one_sub h3.isIdempotentElem).eq]
    rfl
  · show e 3 * star (thirdWord (tr (e 1)) ρ e f k) *
      (thirdWord (tr (e 1)) ρ e f (.inr 0) * (1 - f 3)) = 0
    have hXP : star (thirdWord (tr (e 1)) ρ e f k) * thirdWord (tr (e 1)) ρ e f (.inr 0) = 0 ∨
        star (thirdWord (tr (e 1)) ρ e f k) * thirdWord (tr (e 1)) ρ e f (.inr 0) =
          thirdWord (tr (e 1)) ρ e f (.inr 0) := by
      rcases k with ⟨i, j⟩ | k
      · refine .inl ?_
        rw [star_thirdWord_inl h hs, mul_assoc (secondAtom e f j), mul_assoc (secondAtom e f j),
          (exceptionalWord_relations h hs hw 0 i).2.2, mul_zero]
      · obtain ⟨hks, hkk, -⟩ := exceptionalWord_relations h hs hw k 0
        rw [hks]
        fin_cases k
        · exact .inr hkk
        · refine .inl ?_
          have h01 := congrArg star (exceptionalWord_mul_eq_zero h hs)
          obtain ⟨h1s, -, -⟩ := exceptionalWord_relations h hs hw 1 0
          rwa [star_mul, hPs, h1s, star_zero] at h01
    rw [mul_assoc, ← mul_assoc (star (thirdWord (tr (e 1)) ρ e f k))]
    rcases hXP with hX | hX <;> rw [hX]
    · simp
    · rw [hPc.eq, ← mul_assoc, he3, zero_mul]

/-- The elements are orthogonal for the trace, with nonzero norms. -/
theorem tr_star_fourthWord_mul (hw : secondWeight (tr (e 1)) ρ 2 ≠ 0) (i j : FourthIndex) :
    tr (star (fourthWord (tr (e 1)) ρ e f i) * fourthWord (tr (e 1)) ρ e f j) =
      if i = j then Sum.elim (fun p => thirdWeight (tr (e 1)) ρ p.1.1 * (tr (e 1) *
        (thirdWeight (tr (e 1)) ρ p.1.2 * secondWeight (tr (e 1)) ρ (rightAtom p.1.2))))
          (fun _ => (1 - ρ 2) * ((1 - ρ 1) * secondWeight (tr (e 1)) ρ 2)) i else 0 := by
  set X := thirdWord (tr (e 1)) ρ e f with hX
  have hmem : ∀ k, X k ∈ T 3 := fun k =>
    (mem_relativeCommutant_iff.1 (thirdWord_mem h hs k)).1
  have ha := secondAtom_mem_level h hs
  have hE := cexp_star_thirdWord_mul h hs hw
  have htra : ∀ r, tr (secondAtom e f r) = secondWeight (tr (e 1)) ρ r := fun r => by
    have hf1 : tr (f 1) = ρ 0 := by simpa [h.tr_one] using hs.tr_mul h 0 (one_mem (T 1))
    fin_cases r <;> simp [secondAtom, secondWeight, h.tr_one, hf1]
  rcases i with ⟨⟨x, y⟩, hxy⟩ | ⟨⟩ <;> rcases j with ⟨⟨x', y'⟩, hxy'⟩ | ⟨⟩
  · simp only at hxy hxy'
    have hprod : star (X x * e 3 * star (X y)) * (X x' * e 3 * star (X y')) =
        X y * (e 3 * (star (X x) * X x') * e 3) * star (X y') := by
      simp only [star_mul, star_star, h.star_e 2, mul_assoc]
    show tr (star (X x * e 3 * star (X y)) * (X x' * e 3 * star (X y'))) = _
    rw [hprod, e_mul_mul_e_eq_cexp h (mul_mem (star_mem (hmem x)) (hmem x')), hX, hE, ← hX]
    by_cases hxx : x = x'
    · subst hxx
      rw [if_pos rfl, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
        ← mul_assoc (X y), hxy, hX, thirdWord_mul_secondAtom h hs, ← hX]
      have hm : tr (X y * e 3 * star (X y')) =
          tr (e 1) * tr (cexp T tr 2 (star (X y') * X y)) := by
        rw [h.tr_mul_comm 4 (X y * e 3) (mul_mem (h.mono 3 (hmem y)) (h.e_mem 2)) _
          (star_mem (h.mono 3 (hmem y'))), ← mul_assoc,
          h.markov 2 _ (mul_mem (star_mem (hmem y')) (hmem y)),
          tr_cexp h (mul_mem (star_mem (hmem y')) (hmem y))]
      rw [hm, hX, hE]
      by_cases hyy : y' = y
      · subst hyy
        simp [htra]
      · simp [hyy, Ne.symm hyy]
    · simp [hxx]
  · obtain ⟨-, -, h0⟩ := fourthWord_inr_relations h hs hw x
    rw [show star (fourthWord (tr (e 1)) ρ e f (.inl ⟨(x, y), hxy⟩)) *
        fourthWord (tr (e 1)) ρ e f (.inr ()) = X y * (e 3 * star (X x) *
          fourthWord (tr (e 1)) ρ e f (.inr ())) by
        simp only [fourthWord, Sum.elim_inl, star_mul, star_star, h.star_e 2, mul_assoc, hX],
      h0, mul_zero, map_zero, if_neg (by simp)]
  · obtain ⟨hps, -, h0⟩ := fourthWord_inr_relations h hs hw x'
    have h0' := congrArg star h0
    simp only [star_mul, star_star, star_zero, hps, h.star_e 2] at h0'
    rw [show star (fourthWord (tr (e 1)) ρ e f (.inr ())) *
        fourthWord (tr (e 1)) ρ e f (.inl ⟨(x', y'), hxy'⟩) =
          fourthWord (tr (e 1)) ρ e f (.inr ()) * (X x' * e 3) * star (X y') by
        rw [hps]; simp only [fourthWord, Sum.elim_inl, mul_assoc, hX],
      h0', zero_mul, map_zero, if_neg (by simp)]
  · obtain ⟨hps, hpp, -⟩ := fourthWord_inr_relations h hs hw (.inr 0)
    rw [hps, hpp, if_pos rfl]
    show tr (X (.inr 0) * (1 - f 3)) = _
    rw [mul_sub, mul_one, map_sub, hs.tr_mul h 2 (hmem _)]
    have hP : X (.inr 0) = secondAtom e f 2 * (1 - f 2) := rfl
    rw [hP, mul_sub, mul_one, map_sub, hs.tr_mul h 1 (ha 2), htra]
    simp only [Sum.elim_inr]
    ring

/-- An element killed on the right by the three projections sends each of the forty-four elements
to a multiple of itself. -/
theorem mul_fourthWord_mem_span {q : B} (hq : ∀ k, 1 ≤ k → k < 4 → q * f k = 0)
    (i : FourthIndex) : q * fourthWord (tr (e 1)) ρ e f i ∈ Submodule.span ℂ {q} := by
  have hF := hs.isFamily h 3
  have hf1 : q * f 1 = 0 := hq 1 le_rfl (by norm_num)
  have hf2 : q * f 2 = 0 := hq 2 one_le_two (by norm_num)
  have hf3 : q * f 3 = 0 := hq 3 (by norm_num) (by norm_num)
  have he : ∀ j < 3, q * e (j + 1) = 0 := fun j hj => by
    rw [← hF.f_mul_e j hj, ← mul_assoc, hq (j + 1) (by omega) (by omega), zero_mul]
  have he1 : q * e 1 = 0 := he 0 (by norm_num)
  have he2 : q * e 2 = 0 := he 1 (by norm_num)
  have he3 : q * e 3 = 0 := he 2 (by norm_num)
  have ha : ∀ r, q * secondAtom e f r = if r = 2 then q else 0 := fun r => by
    fin_cases r <;> simp [secondAtom, mul_sub, hf1, he1]
  have hX : ∀ k, ∃ c : ℂ, q * thirdWord (tr (e 1)) ρ e f k = c • q := fun k => by
    rcases k with ⟨i, j⟩ | k
    · refine ⟨0, ?_⟩
      show q * (secondAtom e f i * e 2 * secondAtom e f j) = _
      rw [← mul_assoc, ← mul_assoc, ha]
      split_ifs <;> simp [he2]
    · fin_cases k
      · exact ⟨1, by simp [thirdWord, ← mul_assoc, ha, mul_sub, hf2]⟩
      · exact ⟨0, by simp [thirdWord, ← mul_assoc, ha, mul_sub, hf2, he2]⟩
  rcases i with ⟨⟨x, y⟩, hxy⟩ | -
  · obtain ⟨c, hc⟩ := hX x
    show q * (thirdWord (tr (e 1)) ρ e f x * e 3 * star (thirdWord (tr (e 1)) ρ e f y)) ∈ _
    rw [← mul_assoc, ← mul_assoc, hc, smul_mul_assoc, he3, smul_zero, zero_mul]
    exact zero_mem _
  · refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
    simp [fourthWord, ← mul_assoc, ha, mul_sub, hf2, hf3]

/-- **Forty-five independent elements.** If some element of the fourth relative commutant sends
some `q` killed on the right by the three projections to no multiple of it, the fourth relative
commutant has at least forty-five independent elements. -/
theorem exists_linearIndependent_of_not_word (h0 : ρ 0 ≠ tr (e 1)) (h0' : ρ 0 ≠ 1)
    (h1 : ρ 1 ≠ 1) (h1' : ρ 1 * (1 - ρ 0) ≠ tr (e 1)) (h2 : ρ 2 ≠ 1) {q z : B}
    (hq : ∀ k, 1 ≤ k → k < 4 → q * f k = 0) (hz : z ∈ relativeCommutant (T 0) (T 4))
    (hne : ∀ c : ℂ, q * z ≠ c • q) :
    ∃ v : Fin 45 → B, (∀ i, v i ∈ relativeCommutant (T 0) (T 4)) ∧ LinearIndependent ℂ v := by
  have hw : ∀ r, secondWeight (tr (e 1)) ρ r ≠ 0 := fun r => by
    fin_cases r <;> simp [secondWeight, h.tau_ne_zero, sub_ne_zero, h0, Ne.symm h0']
  have hw3 : ∀ k, thirdWeight (tr (e 1)) ρ k ≠ 0 := fun k => by
    rcases k with ⟨i, j⟩ | k
    · exact mul_ne_zero (hw i) h.tau_ne_zero
    · fin_cases k
      · simp [thirdWeight, sub_ne_zero, Ne.symm h1]
      · simp only [thirdWeight, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        intro h'
        refine h1' ?_
        have hw2 := hw 2
        have hv : secondWeight (tr (e 1)) ρ 2 = 1 - ρ 0 := rfl
        rw [hv] at h' hw2
        field_simp at h'
        linear_combination h'
  have hF : LinearIndependent ℂ (fourthWord (tr (e 1)) ρ e f) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have := congrArg (fun w => tr (star (fourthWord (tr (e 1)) ρ e f i) * w)) hg
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      tr_star_fourthWord_mul h hs (hw 2), mul_zero, map_zero, mul_ite, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at this
    refine (mul_eq_zero.1 this).resolve_right ?_
    rcases i with p | -
    · exact mul_ne_zero (hw3 _) (mul_ne_zero h.tau_ne_zero (mul_ne_zero (hw3 _) (hw _)))
    · exact mul_ne_zero (sub_ne_zero.2 (Ne.symm h2)) (mul_ne_zero (sub_ne_zero.2 (Ne.symm h1))
        (hw 2))
  have hzspan : z ∉ Submodule.span ℂ (Set.range (fourthWord (tr (e 1)) ρ e f)) := fun hmem => by
    have : q * z ∈ Submodule.span ℂ {q} := by
      refine Submodule.span_induction (p := fun w _ => q * w ∈ Submodule.span ℂ {q}) ?_
        (by simp) (fun a b _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
        (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hmem
      rintro _ ⟨i, rfl⟩
      exact mul_fourthWord_mem_span h hs hq i
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact hne c hc.symm
  have hv : LinearIndependent ℂ
      (fun o : Option FourthIndex => o.casesOn' z (fourthWord (tr (e 1)) ρ e f)) :=
    linearIndependent_option'.2 ⟨hF, hzspan⟩
  let E := (Fintype.equivFinOfCardEq (α := Option FourthIndex)
    (by decide +kernel : Fintype.card (Option FourthIndex) = 45)).symm
  refine ⟨_, fun i => ?_, hv.comp E E.injective⟩
  simp only [Function.comp_apply]
  cases E i with
  | none => exact hz
  | some j => exact fourthWord_mem h hs j

end FarTopology.Subfactor

/-
Refinements of a small surface pulled back from a larger one reach both Arf invariants.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.RefinementTransitivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# Changing the Arf invariant of a pulled back refinement

A quadratic refinement `q` in genus `n` and an additive map `P` from genus `g < n` along which it
pulls back to a refinement give refinements in genus `g` of both Arf invariants, after composing
with automorphisms fixing the word of genus `n`.  The invariant is changed by a class orthogonal
to the image.

## Main results

* `StableMappingClass.TorelliAbelianisation.IsRefinement.eq_sum`: a refinement in coordinates.
* `StableMappingClass.TorelliAbelianisation.arfSum_add_form`: the invariant of `q + form · c`.
* `StableMappingClass.TorelliAbelianisation.exists_arfSum_pullback_eq`: both invariants occur.
-/

open Surface.Johnson (Homology wordStabilizer form form_single J_entries)

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {g n : ℕ}

/-- The form modulo two in coordinates. -/
theorem form_cast_eq_sum (u v : Homology g) :
    (form u v : ZMod 2) =
      ∑ i, ((u (.inl i) : ZMod 2) * v (.inr i) + (u (.inr i) : ZMod 2) * v (.inl i)) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, LinearMap.add_apply, Int.cast_add, hu, hu', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.add_apply, Int.cast_add]
    ring
  | single x a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' =>
      rw [map_add, Int.cast_add, hv, hv', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.add_apply, Int.cast_add]
      ring
    | single y b =>
      rw [← Finsupp.smul_single_one x a, ← Finsupp.smul_single_one y b]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, form_single, Finsupp.smul_apply,
        Int.cast_mul]
      rcases x with i | i <;> rcases y with j | j <;> by_cases h : i = j <;>
        simp [J_entries, Finsupp.single_apply, h, CharTwo.neg_eq, mul_comm]

/-- A refinement in coordinates. -/
theorem IsRefinement.eq_sum {q : Homology g → ZMod 2} (hq : IsRefinement q) (c : Homology g) :
    q c = ∑ i, ((c (.inl i) : ZMod 2) * q (Finsupp.single (.inl i) 1) +
      (c (.inr i) : ZMod 2) * q (Finsupp.single (.inr i) 1) +
      (c (.inl i) : ZMod 2) * c (.inr i)) := by
  let q' : Homology g → ZMod 2 := fun c => ∑ i, ((c (.inl i) : ZMod 2) *
    q (Finsupp.single (.inl i) 1) + (c (.inr i) : ZMod 2) * q (Finsupp.single (.inr i) 1) +
      (c (.inl i) : ZMod 2) * c (.inr i))
  have hq' : IsRefinement q' := by
    intro x y
    simp only [q', form_cast_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finsupp.add_apply, Int.cast_add]
    ring
  refine (congrFun (refinement_eq_of_basis hq hq' fun i => ?_) c).symm
  simp [q', handleValues, Finsupp.single_apply]

/-- Adding the pairing with `c` is again a refinement. -/
theorem isRefinement_add_form {q : Homology g → ZMod 2} (hq : IsRefinement q) (c : Homology g) :
    IsRefinement fun x => q x + (form x c : ZMod 2) := by
  intro x y
  simp only [map_add, LinearMap.add_apply, Int.cast_add, hq x y]
  ring

/-- Adding the pairing with `c` adds `q c` to the Arf invariant. -/
theorem arfSum_add_form {q : Homology g → ZMod 2} (hq : IsRefinement q) (c : Homology g) :
    arfSum (fun x => q x + (form x c : ZMod 2)) = arfSum q + q c := by
  rw [hq.eq_sum c]
  simp only [arfSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [form_cast_eq_sum, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    if_false, apply_ite (Int.cast : ℤ → ZMod 2), Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

variable {q : Homology n → ZMod 2} {P : Homology g →+ Homology n}

/-- A pulled back refinement forces the map to keep the form modulo two. -/
theorem form_cast_comp (hq : IsRefinement q) (hqP : IsRefinement fun v => q (P v))
    (u v : Homology g) : (form (P u) (P v) : ZMod 2) = (form u v : ZMod 2) := by
  have h := hqP u v
  simp only [map_add, hq] at h
  exact add_left_cancel h

/-- Outside the image there is a class of value one orthogonal to it. -/
theorem exists_orthogonal_value_one (hgn : g < n) (hq : IsRefinement q)
    (hqP : IsRefinement fun v => q (P v)) :
    ∃ x, q x = 1 ∧ ∀ u, (form (P u) x : ZMod 2) = 0 := by
  have hbin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let pa := fun i => P (Finsupp.single (.inl i) (1 : ℤ))
  let pb := fun i => P (Finsupp.single (.inr i) (1 : ℤ))
  let proj : Homology n → Homology n := fun v =>
    v + ∑ i, (form v (pb i) • pa i + form v (pa i) • pb i)
  have hcoord : ∀ (v : Homology g) (x : Homology n),
      (form (P v) x : ZMod 2) = ∑ i, ((v (.inl i) : ZMod 2) * form (pa i) x +
        (v (.inr i) : ZMod 2) * form (pb i) x) := by
    intro v x
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' =>
      rw [map_add, map_add, LinearMap.add_apply, Int.cast_add, hv, hv', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.add_apply, Int.cast_add]
      ring
    | single z a =>
      rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul]
      rcases z with i | i <;>
        simp [pa, pb, Finsupp.single_apply, apply_ite (Int.cast : ℤ → ZMod 2)]
  have horth : ∀ v u, (form (P u) (proj v) : ZMod 2) = 0 := by
    intro v u
    have hsymm : ∀ a b : Homology n, (form a b : ZMod 2) = (form b a : ZMod 2) := fun a b => by
      rw [form_cast_eq_sum, form_cast_eq_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hbase : ∀ z, (form (P (Finsupp.single z 1)) (proj v) : ZMod 2) = 0 := by
      intro z
      simp only [proj, map_add, map_sum, map_smul, smul_eq_mul, Int.cast_add, Int.cast_sum,
        Int.cast_mul, pa, pb, form_cast_comp hq hqP, form_single]
      rcases z with i | i <;>
        simp [J_entries, apply_ite (Int.cast : ℤ → ZMod 2), CharTwo.neg_eq, hsymm v,
          CharTwo.add_self_eq_zero]
    rw [hcoord]
    exact Finset.sum_eq_zero fun i _ => by simp [pa, pb, hbase]
  by_contra hno
  push Not at hno
  have hzero : ∀ v, q (proj v) = 0 := fun v => by
    rcases hbin (q (proj v)) with h | h
    · exact h
    · exact absurd (horth v) (fun h' => (hno _ h).elim fun u hu => hu (h' u))
  have hpair : ∀ v v', (form v (proj v') : ZMod 2) = 0 := by
    intro v v'
    have hlin : proj (v + v') = proj v + proj v' := by
      simp only [proj, map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    have h := hq (proj v) (proj v')
    rw [← hlin, hzero, hzero, hzero, zero_add, zero_add] at h
    have hexp : ∀ x, (∀ u, (form (P u) x : ZMod 2) = 0) →
        (form (proj v) x : ZMod 2) = (form v x : ZMod 2) := fun x hx => by
      simp [proj, pa, pb, hx]
    rw [← hexp _ (horth v')]
    exact h.symm
  have hmod : ∀ (v' : Homology n) r, (proj v' r : ZMod 2) = 0 := by
    intro v' r
    rcases r with i | i
    · simpa [form_cast_eq_sum, Finsupp.single_apply, apply_ite (Int.cast : ℤ → ZMod 2)]
        using hpair (Finsupp.single (.inr i) 1) v'
    · simpa [form_cast_eq_sum, Finsupp.single_apply, apply_ite (Int.cast : ℤ → ZMod 2)]
        using hpair (Finsupp.single (.inl i) 1) v'
  let φ : (Fin g ⊕ Fin g → ZMod 2) → (Fin n ⊕ Fin n → ZMod 2) := fun s r =>
    ∑ i, (s (.inl i) * (pa i r : ZMod 2) + s (.inr i) * (pb i r : ZMod 2))
  have hφ : Function.Surjective φ := by
    intro t
    let v : Homology n := Finsupp.equivFunOnFinite.symm fun r => ((t r).val : ℤ)
    refine ⟨Sum.elim (fun i => (form v (pb i) : ZMod 2)) fun i => (form v (pa i) : ZMod 2),
      funext fun r => ?_⟩
    have h := hmod v r
    simp only [proj, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_sum, Int.cast_mul, CharTwo.add_eq_zero] at h
    simp only [φ, Sum.elim_inl, Sum.elim_inr]
    rw [← h]
    simp [v]
  have hcard := Fintype.card_le_of_surjective φ hφ
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)] at hcard
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- A refinement whose pull back has the other Arf invariant after an automorphism fixing the
word. -/
theorem exists_flip_arfSum (hgn : g < n) (hg : 2 ≤ g) (hq : IsRefinement q)
    (hqP : IsRefinement fun v => q (P v)) :
    ∃ σ ∈ wordStabilizer n, IsRefinement (fun v => q (Johnson.homAction n σ (P v))) ∧
      arfSum (fun v => q (Johnson.homAction n σ (P v))) = arfSum (fun v => q (P v)) + 1 := by
  obtain ⟨x, hx, hxo⟩ := exists_orthogonal_value_one hgn hq hqP
  obtain ⟨w, hw⟩ : ∃ w, q (P w) = 1 := by
    have h := hqP (Finsupp.single (.inl ⟨0, by omega⟩) 1) (Finsupp.single (.inr ⟨0, by omega⟩) 1)
    simp only [form_single, J_entries, if_true, Int.cast_neg, Int.cast_one, CharTwo.neg_eq] at h
    have hbin : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hbin (q (P (Finsupp.single (.inl ⟨0, by omega⟩) 1))) with ha | ha
    · rcases hbin (q (P (Finsupp.single (.inr ⟨0, by omega⟩) 1))) with hb | hb
      · exact ⟨_, by rw [h, ha, hb]; rfl⟩
      · exact ⟨_, hb⟩
    · exact ⟨_, ha⟩
  have hc : q (P w + x) = 0 := by
    rw [hq, hw, hx, hxo]
    decide
  obtain ⟨σ, hσ, h⟩ := exists_homAction_refinement_eq (by omega : 2 ≤ n) hq
    (isRefinement_add_form hq (P w + x)) (by rw [arfSum_add_form hq, hc, add_zero])
  have e : (fun v => q (Johnson.homAction n σ (P v))) =
      fun v => q (P v) + (form v w : ZMod 2) := by
    funext v
    rw [← h, map_add, Int.cast_add, hxo, add_zero, form_cast_comp hq hqP]
  refine ⟨σ, hσ, ?_, ?_⟩ <;> rw [e]
  · exact isRefinement_add_form hqP w
  · exact (arfSum_add_form hqP w).trans (by rw [hw])

/-- Both values of the Arf invariant occur among the pull backs. -/
theorem exists_arfSum_pullback_eq (hgn : g < n) (hg : 2 ≤ g) (hq : IsRefinement q)
    (hqP : IsRefinement fun v => q (P v)) (A : ZMod 2) :
    ∃ σ ∈ wordStabilizer n, IsRefinement (fun v => q (Johnson.homAction n σ (P v))) ∧
      arfSum (fun v => q (Johnson.homAction n σ (P v))) = A := by
  by_cases hA : arfSum (fun v => q (P v)) = A
  · refine ⟨1, one_mem _, ?_, ?_⟩ <;> rw [map_one]
    · exact hqP
    · exact hA
  · obtain ⟨σ, hσ, href, harf⟩ := exists_flip_arfSum hgn hg hq hqP
    have hneq : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
    exact ⟨σ, hσ, href, harf.trans (hneq _ _ hA)⟩

end StableMappingClass.TorelliAbelianisation

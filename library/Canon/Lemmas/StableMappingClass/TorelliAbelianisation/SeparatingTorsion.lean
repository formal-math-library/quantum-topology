/-
Separating twists have order at most two in the abelianised word Torelli group.
-/
import Canon.Lemmas.StableMappingClass.Johnson.TauValues
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.Involution
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.TwoTorsion

/-!
# Separating twists are 2-torsion in the abelianised word Torelli group

For `g ≥ 2` let `G` be the stabiliser of the surface word and `I` the word Torelli group in it.
The automorphism `negation` inverts the bounding pair map `bpMap 0 1` and commutes with the
twists `sepTwist 0 h`.  So once `bpMap 0 1` normally generates `I`, the conjugates of these
twists generate a subgroup with image of exponent two in the abelianisation of `I`.

## Main results

* `StableMappingClass.TorelliAbelianisation.commute_negation_sepTwist`
* `StableMappingClass.TorelliAbelianisation.conj_negation_mul_mem_commutator`
* `StableMappingClass.TorelliAbelianisation.sq_mem_commutator_of_mem_closure_sepTwist`
-/

open scoped commutatorElement
open Surface.Johnson (genA genB wordStabilizer)
open StableMappingClass.Torelli (HandleFree seg handleA handleB sepTwist bpMap)

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {n : ℕ}

/-- The first letter of the handle with number `j`. -/
theorem handleA_val (j : Fin (n + 2)) : handleA (n + 2) (j : ℕ) = genA j := by
  simp [Torelli.handleA]

/-- The second letter of the handle with number `j`. -/
theorem handleB_val (j : Fin (n + 2)) : handleB (n + 2) (j : ℕ) = genB j := by
  simp [Torelli.handleB]

/-- The letters of the handle with number one. -/
theorem handle_one :
    handleA (n + 2) 1 = genA (1 : Fin (n + 2)) ∧ handleB (n + 2) 1 = genB (1 : Fin (n + 2)) :=
  ⟨handleA_val 1, handleB_val 1⟩

/-- The letters of the handle with number zero. -/
theorem handle_zero :
    handleA (n + 2) 0 = genA (0 : Fin (n + 2)) ∧ handleB (n + 2) 0 = genB (0 : Fin (n + 2)) :=
  ⟨handleA_val 0, handleB_val 0⟩

/-- The word of the first handle. -/
theorem seg_zero_one :
    seg (n + 2) 0 1 = ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ := by
  rw [Torelli.seg_single 0, handle_zero.1, handle_zero.2]

/-- `negation` fixes the word of a block of handles after the first two. -/
theorem negation_seg {p q : ℕ} (hp : 2 ≤ p) (hq : q ≤ n + 2) :
    negation n (seg (n + 2) p q) = seg (n + 2) p q := by
  rcases le_total q p with hqp | hqp
  · simp [Torelli.seg_of_le hqp]
  · induction q, hqp using Nat.le_induction with
    | base => simp [Torelli.seg_of_le le_rfl]
    | succ q hpq ih =>
      have e : ((⟨q, by omega⟩ : Fin (n + 2)) : ℕ) = q := rfl
      rw [Torelli.seg_succ hpq, map_mul, ih (by omega), ← e, handleA_val, handleB_val,
        negation_comm_of_ne n (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]

/-- `negation` fixes the word of the first `h ≥ 2` handles. -/
theorem negation_seg_zero {h : ℕ} (h₂ : 2 ≤ h) (hh : h ≤ n + 2) :
    negation n (seg (n + 2) 0 h) = seg (n + 2) 0 h := by
  rw [← Torelli.seg_trans (Nat.zero_le 2) h₂, map_mul, negation_seg le_rfl hh,
    Torelli.seg_succ (by omega : 0 ≤ 1), seg_zero_one, handle_one.1, handle_one.2,
    negation_comm_zero_mul_comm_one]

/-- The twist about the boundary of the first `h` handles on the letters of the handle `j`. -/
theorem sepTwist_gen {h : ℕ} (hh : h ≤ n + 2) (j : Fin (n + 2)) :
    ((sepTwist 0 h hh : MulAut (HandleFree (n + 2))) (genA j) =
        if (j : ℕ) < h then seg (n + 2) 0 h * genA j * (seg (n + 2) 0 h)⁻¹ else genA j) ∧
      (sepTwist 0 h hh : MulAut (HandleFree (n + 2))) (genB j) =
        if (j : ℕ) < h then seg (n + 2) 0 h * genB j * (seg (n + 2) 0 h)⁻¹ else genB j := by
  rw [← handleA_val, ← handleB_val]
  split_ifs with hj
  · exact (Torelli.sepTwist_mem (Nat.zero_le _) hj).1
  · exact (Torelli.sepTwist_out j.isLt (Or.inr (not_lt.1 hj))).1

/-- `negation` commutes with the twist about the boundary of the first `h` handles. -/
theorem commute_negation_sepTwist {h : ℕ} (hh : h ≤ n + 2) :
    Commute (negation n) (sepTwist 0 h hh : MulAut (HandleFree (n + 2))) := by
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.mul_apply, negation_of]
  have eA := fun j => (sepTwist_gen hh j).1
  have eB := fun j => (sepTwist_gen hh j).2
  have hseg : (sepTwist 0 h hh : MulAut (HandleFree (n + 2))) (seg (n + 2) 0 h) =
      seg (n + 2) 0 h := Torelli.sepTwist_fix_seg.1
  rcases (by omega : h = 0 ∨ h = 1 ∨ 2 ≤ h) with h0 | h1 | h2
  · subst h0
    have e : (sepTwist 0 0 hh : MulAut (HandleFree (n + 2))).toMonoidHom = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ fun y => by rcases y with j | j <;> simp [eA, eB]
    have e' := fun y => DFunLike.congr_fun e y
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MonoidHom.id_apply] at e'
    simp [e']
  · subst h1
    rw [seg_zero_one] at eA eB hseg
    rcases x with j | j
    all_goals
      rcases (by tauto : j = 0 ∨ j = 1 ∨ (j ≠ 0 ∧ j ≠ 1)) with rfl | rfl | ⟨h0, h1⟩
    all_goals simp only [Fin.val_eq_zero_iff, Nat.lt_one_iff, one_ne_zero_fin, if_pos,
      if_false, map_mul, map_inv, negation_comm_zero, negation_of, negationGen, Sum.elim_inl,
      Sum.elim_inr, negationConj, pairLoop, *]
    all_goals generalize ⁅genA (0 : Fin (n + 2)), genB (0 : Fin (n + 2))⁆ = u
    all_goals simp [commutatorElement_def, mul_assoc, *]
  · have hP := negation_seg_zero h2 hh
    have h0 : ((0 : Fin (n + 2)) : ℕ) < h := by simp only [Fin.val_zero]; omega
    have h1 : ((1 : Fin (n + 2)) : ℕ) < h := by simp only [Fin.val_one]; omega
    rcases x with j | j
    all_goals
      by_cases hj : (j : ℕ) < h
      · simp only [eA, eB, if_pos hj, map_mul, map_inv, hP, negation_of, negationGen,
          Sum.elim_inl, Sum.elim_inr]
        split_ifs <;>
          simp only [negationConj, pairLoop, map_mul, map_inv, map_commutatorElement, eA, eB,
            if_pos h0, if_pos h1, if_pos hj, ← conjugate_commutatorElement] <;> group
      · have hj0 : j ≠ 0 := fun e => hj (e ▸ h0)
        have hj1 : j ≠ 1 := fun e => hj (e ▸ h1)
        simp [eA, eB, hj, hj0, hj1, negationGen, map_commutatorElement]

/-- The word Torelli group inside the stabiliser of the word is normal. -/
instance : ((Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2))).Normal :=
  ⟨fun _ ha b => Johnson.conj_mem_wordTorelli b.2 ha⟩

/-- `negation` as an element of the stabiliser of the word. -/
def negationElt (n : ℕ) : wordStabilizer (n + 2) :=
  ⟨negation n, negation_mem_wordStabilizer n⟩

/-- Commutators with `negation` lie in the word Torelli group. -/
theorem commutator_negationElt_mem (x : wordStabilizer (n + 2)) :
    ⁅x, negationElt n⁆ ∈ (Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2)) := by
  rw [Subgroup.mem_subgroupOf]
  refine ⟨(⁅x, negationElt n⁆).2, MonoidHom.mem_ker.2 ?_⟩
  rw [← Subgroup.coe_subtype, map_commutatorElement, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  refine LinearEquiv.ext fun v => ?_
  simp [negationElt, homAction_negation]

/-- If the bounding pair map `bpMap 0 1` normally generates the word Torelli group, conjugation by
`negation` inverts that group modulo its commutator subgroup. -/
theorem conj_negation_mul_mem_commutator
    (hgen : (Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2)) ≤
      Subgroup.normalClosure {bpMap 0 1 (by omega : 1 < n + 2)})
    {x : wordStabilizer (n + 2)}
    (hx : x ∈ (Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2))) :
    negationElt n * x * (negationElt n)⁻¹ * x ∈
      ⁅(Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2)),
        (Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2))⁆ := by
  refine conj_mul_mem_commutator_of_normalClosure commutator_negationElt_mem
    (Set.singleton_subset_iff.2 (Johnson.bpMap_mem_wordTorelli (g := n + 2) 0 1 (by omega)))
      hgen (fun s hs => ?_) hx
  rw [Set.mem_singleton_iff.1 hs]
  suffices h : negationElt n * bpMap 0 1 (by omega : 1 < n + 2) * (negationElt n)⁻¹ =
      (bpMap 0 1 (by omega : 1 < n + 2))⁻¹ by
    rw [h, inv_mul_cancel]
    exact Subgroup.one_mem _
  have hA0 := (Torelli.bpMap_mem (g := n + 2) (hh := (by omega : 1 < n + 2)) (Nat.zero_le 0)
    Nat.zero_lt_one).1
  have hA1 := (Torelli.bpMap_pivot (g := n + 2) (hh := (by omega : 1 < n + 2))
    (Nat.zero_le 1)).1
  have ew : Torelli.pivotWord (n + 2) 0 1 = pairLoop n := by
    rw [Torelli.pivotWord, seg_zero_one, handle_one.1, handle_one.2, pairLoop]
    group
  rw [ew, handle_zero.1, handle_zero.2] at hA0
  rw [seg_zero_one, handle_one.1, handle_one.2] at hA1
  refine Subtype.ext (negation_conj_eq_inv n hA0.1 hA0.2 hA1.1 hA1.2 fun j h0 h1 => ?_)
  rw [← handleA_val, ← handleB_val]
  refine (Torelli.bpMap_out j.isLt (Or.inr ?_)).1
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0 h1
  omega

/-- If `bpMap 0 1` normally generates the word Torelli group, every product of conjugates of
separating twists has its square in the commutator subgroup of that group. -/
theorem sq_mem_commutator_of_mem_closure_sepTwist
    (hgen : (Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2)) ≤
      Subgroup.normalClosure {bpMap 0 1 (by omega : 1 < n + 2)})
    {z : wordStabilizer (n + 2)}
    (hz : z ∈ Subgroup.closure {y | ∃ (f : wordStabilizer (n + 2)) (h : ℕ) (hh : h ≤ n + 2),
      y = f * sepTwist 0 h hh * f⁻¹}) :
    z ^ 2 ∈ ⁅(Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2)),
      (Johnson.wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2))⁆ := by
  refine (sq_mem_commutator_of_closure (fun x hx => conj_negation_mul_mem_commutator hgen hx)
    (fun y hy => ?_) hz).2
  obtain ⟨f, h, hh, rfl⟩ := hy
  exact ⟨f, sepTwist 0 h hh, Johnson.sepTwist_mem_wordTorelli 0 h hh,
    Subtype.ext (commute_negation_sepTwist hh).eq, rfl⟩

end StableMappingClass.TorelliAbelianisation

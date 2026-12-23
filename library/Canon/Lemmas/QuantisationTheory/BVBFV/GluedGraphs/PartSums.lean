/-
Sums over the ways to give vertices and variables to two parts.
-/
import Canon.FieldTheory.BVBFV.FormalFunctional
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CollapseField
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingBlocks
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Cast

/-!
# Sums over divisions between two parts

The divisions of a list of variables into two sublists are the functions of the positions with two
values, the Koszul sign being that of the exchanged pairs.  A sum over monomials at numbered
vertices and their parts, over the number of orders, is a sum over monomials at the vertices of
both parts, over theirs.

## Main definitions

* `QuantisationTheory.BVBFV.partList`, `QuantisationTheory.BVBFV.partItems`: a part of a list.
* `QuantisationTheory.BVBFV.partBulk`: numbered vertices of two parts among all.

## Main results

* `QuantisationTheory.BVBFV.sum_splits_eq_sum_parts`
* `QuantisationTheory.BVBFV.inv_factorial_smul_sum_parts`

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV
open Function

noncomputable section

namespace QuantisationTheory.BVBFV

variable {W : GradedSpace} {R : Type*} [CommRing R]

/-- The positions of a part, in order. -/
def partPositions {L : ℕ} (f : Fin L → Bool) (b : Bool) : List (Fin L) :=
  (List.finRange L).filter fun i => f i == b

/-- The variables of a part, in order. -/
def partList (l : List W.Point) (f : Fin l.length → Bool) (b : Bool) : List W.Point :=
  (partPositions f b).map l.get

/-- The degrees and positions of a part. -/
def partItems (l : List W.Point) (f : Fin l.length → Bool) (b : Bool) : List (ℤ × ℕ) :=
  (partPositions f b).map fun i => (W.degree (l.get i).1, i.1)

/-- The parts of positions with a first one given to a part. -/
theorem partPositions_cons {L : ℕ} (c : Bool) (g : Fin L → Bool) (b : Bool) :
    partPositions (Fin.cons c g : Fin (L + 1) → Bool) b =
      (if c = b then [0] else []) ++ (partPositions g b).map Fin.succ := by
  simp only [partPositions, List.finRange_succ, List.filter_cons, List.filter_map,
    Fin.cons_zero]
  cases c <;> cases b <;> simp [comp_def]

/-- A part of a list with a first entry. -/
theorem partList_cons (x : W.Point) (l : List W.Point) (c : Bool) (g : Fin l.length → Bool)
    (b : Bool) :
    partList (x :: l) (Fin.cons c g : Fin (l.length + 1) → Bool) b =
      (if c = b then [x] else []) ++ partList l g b := by
  rw [partList, partPositions_cons, List.map_append, List.map_map]
  split <;> rfl

/-- The degrees and positions of a part of a list with a first entry. -/
theorem partItems_cons (x : W.Point) (l : List W.Point) (c : Bool) (g : Fin l.length → Bool)
    (b : Bool) :
    partItems (x :: l) (Fin.cons c g : Fin (l.length + 1) → Bool) b =
      (if c = b then [(W.degree x.1, 0)] else []) ++
        (partItems l g b).map fun z => (z.1, z.2 + 1) := by
  rw [partItems, partPositions_cons, List.map_append, List.map_map, partItems, List.map_map]
  split <;> rfl

/-- Moving all keys up by one keeps the exchanges. -/
theorem crossParity_map_succ (A B : List (ℤ × ℕ)) :
    crossParity (A.map fun z => (z.1, z.2 + 1)) (B.map fun z => (z.1, z.2 + 1)) =
      crossParity A B := by
  simp [crossParity, List.filter_map, comp_def]

/-- The degree of a part. -/
theorem degreeTotal_partItems (l : List W.Point) (f : Fin l.length → Bool) (b : Bool) :
    degreeTotal (partItems l f b) = W.listDegree (partList l f b) := by
  simp [degreeTotal, GradedSpace.listDegree, partItems, partList, comp_def]

/-- **Divisions of a list are functions of the positions.** -/
theorem sum_splits_eq_sum_parts (l : List W.Point) (w : List W.Point → List W.Point → R) :
    ((splits R l).map fun s => s.2.2 * w s.1 s.2.1).sum =
      ∑ f : Fin l.length → Bool,
        ((((crossParity (partItems l f false) (partItems l f true)).negOnePow : ℤˣ) : ℤ) : R) *
          w (partList l f false) (partList l f true) := by
  show splitSum w l = _
  induction l generalizing w with
  | nil => simp [partList, partItems, partPositions, crossParity]
  | cons x l ih =>
    rw [splitSum_cons, ih, ih]
    refine Eq.trans ?_ ((Fin.consEquiv fun _ : Fin (l.length + 1) => Bool).sum_comp _)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    have e0 : ∀ A : List (ℤ × ℕ), crossParity [(W.degree x.1, 0)]
        (A.map fun z => (z.1, z.2 + 1)) = 0 := fun A => crossParity_eq_zero (by simp)
    have e1 : ∀ A : List (ℤ × ℕ), crossParity (A.map fun z => (z.1, z.2 + 1))
        [(W.degree x.1, 0)] = degreeTotal A * W.degree x.1 := fun A => by
      rw [crossParity_eq_mul (by
        intro u hu v hv
        simp at hu hv
        obtain ⟨_, _, _, rfl⟩ := hu
        simp [hv])]
      simp [degreeTotal, comp_def]
    congr 1 <;> refine Finset.sum_congr rfl fun g _ => ?_
    all_goals
      simp only [show ∀ c, (Fin.consEquiv fun _ : Fin (l.length + 1) => Bool) (c, g) =
        Fin.cons c g from fun _ => rfl]
      simp only [partList_cons, partItems_cons, if_true, reduceCtorEq, if_false,
        List.nil_append]
    · rw [crossParity_append_right, List.singleton_append, crossParity_map_succ, e1,
        degreeTotal_partItems, koszulSign, Int.negOnePow_add, Units.val_mul, Int.cast_mul,
        mul_comm (W.listDegree _) (W.degree x.1)]
      ring
    · rw [crossParity_append_left, List.singleton_append, e0, zero_add, crossParity_map_succ]

/-- The size of a part. -/
theorem length_partPositions {K : ℕ} (f : Fin K → Bool) (b : Bool) :
    (partPositions f b).length = (Finset.univ.filter fun i => f i = b).card := by
  rw [partPositions, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i
  simp

/-- The vertices of both parts among all, each in order. -/
def partBulk {K : ℕ} (f : Fin K → Bool) :
    Fin (partPositions f false).length ⊕ Fin (partPositions f true).length ≃ Fin K :=
  Equiv.ofBijective (Sum.elim (partPositions f false).get (partPositions f true).get) <| by
    have hn : ∀ b, (partPositions f b).Nodup := fun b => (List.nodup_finRange _).filter _
    refine ⟨Injective.sumElim (hn false).injective_get (hn true).injective_get fun a b h => ?_,
      fun i => ?_⟩
    · have ha := List.of_mem_filter (List.get_mem (partPositions f false) a)
      have hb := List.of_mem_filter (List.get_mem (partPositions f true) b)
      rw [h] at ha
      simp_all
    · have hm : i ∈ partPositions f (f i) := by simp [partPositions]
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 hm
      generalize f i = b at j
      cases b
      exacts [⟨Sum.inl j, hj⟩, ⟨Sum.inr j, hj⟩]

/-- **Monomials and parts of numbered vertices.** -/
theorem inv_factorial_smul_sum_parts {T A : Type*} [Fintype T] [AddCommGroup A] [Module ℂ A]
    (K : ℕ) (F : ∀ K₁ K₂ : ℕ, (Fin K₁ → T) → (Fin K₂ → T) → A) :
    (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → T, ∑ f : Fin K → Bool,
        F (partPositions f false).length (partPositions f true).length
          (τ ∘ (partPositions f false).get) (τ ∘ (partPositions f true).get) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
        ((p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹) •
          ∑ τ₁ : Fin p.1 → T, ∑ τ₂ : Fin p.2 → T, F p.1 p.2 τ₁ τ₂ := by
  classical
  let G := fun K₁ K₂ : ℕ => ∑ τ₁ : Fin K₁ → T, ∑ τ₂ : Fin K₂ → T, F K₁ K₂ τ₁ τ₂
  have hf : ∀ f : Fin K → Bool, ∑ τ : Fin K → T, F (partPositions f false).length
      (partPositions f true).length (τ ∘ (partPositions f false).get)
        (τ ∘ (partPositions f true).get) =
      G (K - (Finset.univ.filter fun i => f i = true).card)
        (Finset.univ.filter fun i => f i = true).card := fun f => by
    have e := Fintype.card_congr (partBulk f)
    simp only [Fintype.card_sum, Fintype.card_fin] at e
    rw [← length_partPositions f true,
      show K - (partPositions f true).length = (partPositions f false).length by omega,
      ← ((Equiv.sumArrowEquivProdArrow _ _ T).symm.trans
        (Equiv.arrowCongr (partBulk f) (Equiv.refl T))).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ₁ _ => Finset.sum_congr rfl fun τ₂ _ => ?_
    congr 1 <;> funext j
    · exact congrArg (Sum.elim τ₁ τ₂) ((partBulk f).symm_apply_apply (Sum.inl j))
    · exact congrArg (Sum.elim τ₁ τ₂) ((partBulk f).symm_apply_apply (Sum.inr j))
  let E : Finset (Fin K) ≃ (Fin K → Bool) :=
    { toFun := fun s i => decide (i ∈ s)
      invFun := fun f => Finset.univ.filter fun i => f i = true
      left_inv := fun s => by simp
      right_inv := fun f => by funext i; simp }
  rw [Finset.sum_comm, Finset.sum_congr rfl fun f _ => hf f, ← E.sum_comp]
  simp only [E, Equiv.coe_fn_mk, decide_eq_true_eq, Finset.filter_univ_mem]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun a => G (K - a) a),
    Finset.card_univ, Fintype.card_fin, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [show K + 1 - 1 - a = K - a by omega, show K - (K - a) = a by omega,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  rw [Nat.choose_symm ha', Nat.cast_choose ℂ ha']
  field_simp [Nat.factorial_ne_zero]

end QuantisationTheory.BVBFV

/-
The exchange of the transports across two corners that share a side.
-/
import Canon.Lemmas.SLnSkein.CornerTransport

/-!
# The exchange of two corners

The transports `T` and `T'` across two corners that share a side are exchanged by the crossing
weights of the strands on that side.  If this holds for one pair of directions and both transports
satisfy the relations of a corner, it holds for all pairs of directions and for all words, with
the braiding of the words in place of the crossing.

## Main definitions

* `SLnSkein.IsExchange v T T' u w`: the transports of the words `u`, `w` are exchanged by their
  braiding.

## Main results

* `SLnSkein.isExchange_gen`: all directions from one.
* `SLnSkein.isExchange_word`: all words.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u w

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {B : Type w} [Ring B] [Algebra R B] {v : Rˣ}
  {T T' : Bool → Fin n → Fin n → B}

/-- The transports of the words `u` and `w` across two corners that share a side are exchanged by
the braiding of the ends on that side. -/
def IsExchange (v : Rˣ) (T T' : Bool → Fin n → Fin n → B) (u w : Word Bool) : Prop :=
  ∀ j a c, wordTransport v T u j.2 a * wordTransport v T' w j.1 c =
    ∑ i, ((vectorBraiding (R := R) n v).braid u w).hom i j •
      (wordTransport v T' w i.2 c * wordTransport v T u i.1 a)

/-- The exchange of two strands in entries. -/
theorem isExchange_gen_iff {x z : Bool} :
    IsExchange v T T' (.gen x) (.gen z) ↔ ∀ r p a c, T x p a * T' z r c =
      ∑ p', ∑ r', crossWeight v x z p' r' r p • (T' z r' c * T x p' a) := by
  refine ⟨fun h r p a c => ?_, fun h j a c => ?_⟩
  · exact (h (r, p) a c).trans (RMat.sum_tensorObj _)
  · obtain ⟨r, p⟩ := j
    refine (h r p a c).trans (Eq.trans ?_ (RMat.sum_tensorObj _).symm)
    rfl

/-- Inverting a relation by the weights of a crossing. -/
theorem sum_smul_of_inverse {W W' : Fin n → Fin n → Fin n → Fin n → R}
    (hW : ∀ a b e f, ∑ c, ∑ d, W a b c d * W' c d e f = if e = a ∧ f = b then 1 else 0)
    {F G : Fin n → Fin n → B} (h : ∀ c d, F c d = ∑ a, ∑ b, W a b c d • G a b) (e f : Fin n) :
    G e f = ∑ c, ∑ d, W' c d e f • F c d := by
  have h' : ∑ c, ∑ d, W' c d e f • F c d =
      ∑ a, ∑ b, (∑ c, ∑ d, W a b c d * W' c d e f) • G a b := by
    simp only [h, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm (W' _ _ e f)]
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  rw [h']
  simp [hW, ite_and]

/-- The two forms of the inverse of a crossing. -/
theorem sum_crossWeight_mul_crossInvWeight (v : Rˣ) (x z : Bool) (a b e f : Fin n) :
    ∑ c, ∑ d, crossWeight v x z a b c d * (crossInvWeight v x z c d e f : R) =
      if e = a ∧ f = b then 1 else 0 := by
  unfold crossWeight crossInvWeight
  by_cases h : x = z
  · simp only [h, if_true]; exact rPos_mul_rNeg v a b e f
  · simp only [h, if_false]; exact mixNeg_mul_mixPos v a b e f

/-- The inverse of a crossing, in the other order. -/
theorem sum_crossInvWeight_mul_crossWeight (v : Rˣ) (x z : Bool) (a b e f : Fin n) :
    ∑ c, ∑ d, (crossInvWeight v x z a b c d : R) * crossWeight v x z c d e f =
      if e = a ∧ f = b then 1 else 0 := by
  unfold crossWeight crossInvWeight
  by_cases h : x = z
  · simp only [h, if_true]; exact rNeg_mul_rPos v a b e f
  · simp only [h, if_false]; exact mixPos_mul_mixNeg v a b e f

/-- The exchange of two strands, solved for the other product. -/
theorem isExchange_gen_iff_inv {x z : Bool} :
    IsExchange v T T' (.gen x) (.gen z) ↔ ∀ r p a c, T' z r c * T x p a =
      ∑ r', ∑ p', crossInvWeight v x z r' p' p r • (T x p' a * T' z r' c) := by
  rw [isExchange_gen_iff]
  constructor
  · intro h r p a c
    exact sum_smul_of_inverse (sum_crossWeight_mul_crossInvWeight v x z)
      (F := fun r p => T x p a * T' z r c) (G := fun p r => T' z r c * T x p a)
      (fun r p => h r p a c) p r
  · intro h r p a c
    exact sum_smul_of_inverse (sum_crossInvWeight_mul_crossWeight v x z)
      (F := fun p r => T' z r c * T x p a) (G := fun r p => T x p a * T' z r c)
      (fun p r => h r p a c) r p

/-- The inverse of a crossing is the crossing with a reversed strand, bent. -/
theorem crossInvWeight_eq_bend (v : Rˣ) (x z : Bool) :
    (crossInvWeight v x z : Fin n → _) = bend (R := R) v (crossWeight v (!x) z) := by
  cases x <;> cases z <;>
    simp [crossWeight, crossInvWeight, bend_rPos, bend_mixNeg]

/-- **Reversing the strand at the first corner.** -/
theorem IsCorner.isExchange_left (hT : IsCorner v T) {z : Bool}
    (h : IsExchange v T T' (.gen false) (.gen z)) : IsExchange v T T' (.gen true) (.gen z) := by
  rw [isExchange_gen_iff_inv] at h
  rw [isExchange_gen_iff]
  intro rc b a c
  have hL : T true b a * T' z rc c = ∑ r : Fin n, ∑ s : Fin n,
      ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R)) •
        (T true b r * (T' z rc c * (T false s.rev r.rev * T true s a))) := by
    have hr : ∀ r, ∑ s : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R)) •
        (T true b r * (T' z rc c * (T false s.rev r.rev * T true s a))) =
        if r = a then T true b a * T' z rc c else 0 := by
      intro r
      rw [show ∑ s : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R)) •
          (T true b r * (T' z rc c * (T false s.rev r.rev * T true s a))) =
          (↑(wallConst v r)⁻¹ : R) • (T true b r * (T' z rc c * ∑ s : Fin n,
            (wallConst v s : R) • (T false s.rev r.rev * T true s a))) by
        simp [Finset.mul_sum, Finset.smul_sum, smul_smul], hT.cup a r.rev]
      simp only [Fin.rev_inj]
      split_ifs with hra
      · subst hra
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm, smul_smul, Units.inv_mul,
          one_smul, mul_one]
      · simp
    simp only [hr, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hR : ∀ s r : Fin n, T true b r * (T' z rc c * (T false s.rev r.rev * T true s a)) =
      ∑ r', ∑ p', crossInvWeight v false z r' p' s.rev rc •
        ((T true b r * T false p' r.rev) * (T' z r' c * T true s a)) := by
    intro s r
    rw [← mul_assoc (T' z rc c), h rc s.rev r.rev c]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [hR, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_comm]
  have hp : ∀ p', ∑ r : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R) *
      crossInvWeight v false z r' p' s.rev rc) •
        ((T true b r * T false p' r.rev) * (T' z r' c * T true s a)) =
      if p' = b.rev then crossWeight v true z s r' rc b • (T' z r' c * T true s a) else 0 := by
    intro p'
    rw [show ∑ r : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R) *
        crossInvWeight v false z r' p' s.rev rc) •
          ((T true b r * T false p' r.rev) * (T' z r' c * T true s a)) =
        ((wallConst v s : R) * crossInvWeight v false z r' p' s.rev rc) •
          ((∑ r : Fin n, (↑(wallConst v r)⁻¹ : R) • (T true b r * T false p' r.rev)) *
            (T' z r' c * T true s a)) by
      simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
      exact Finset.sum_congr rfl fun r _ => by congr 1; ring, hT.cap p' b]
    split_ifs with hb
    · subst hb
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
      congr 1
      rw [crossInvWeight_eq_bend, bend, Fin.rev_rev, Fin.rev_rev, Bool.not_false,
        crossWeight_comm v true z rc b s r', Units.val_mul]
      have e1 : (wallConst v s : R) * ↑(wallConst v s.rev) =
          (wallConst v b : R) * ↑(wallConst v b.rev) := by
        rw [← Units.val_mul, ← Units.val_mul, wallConst_mul_rev v s b]
      linear_combination ((↑(wallConst v b)⁻¹ : R) * (↑(wallConst v b.rev)⁻¹ : R) *
          crossWeight v true z s r' rc b) * e1 +
        (crossWeight v true z s r' rc b * (↑(wallConst v b.rev)⁻¹ : R) * (wallConst v b.rev : R)) *
          Units.mul_inv (wallConst v b) +
        crossWeight v true z s r' rc b * Units.mul_inv (wallConst v b.rev)
    · simp
  simp only [hp, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Reversing the strand at the second corner.** -/
theorem IsCorner.isExchange_right (hT : IsCorner v T') {x : Bool}
    (h : IsExchange v T T' (.gen x) (.gen false)) : IsExchange v T T' (.gen x) (.gen true) := by
  rw [isExchange_gen_iff] at h
  rw [isExchange_gen_iff_inv]
  intro b p' a' a
  have hL : T' true b a * T x p' a' = ∑ r : Fin n, ∑ s : Fin n,
      ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R)) •
        (T' true b r * ((T x p' a' * T' false s.rev r.rev) * T' true s a)) := by
    have hr : ∀ r, ∑ s : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R)) •
        (T' true b r * ((T x p' a' * T' false s.rev r.rev) * T' true s a)) =
        if r = a then T' true b a * T x p' a' else 0 := by
      intro r
      rw [show ∑ s : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R)) •
          (T' true b r * ((T x p' a' * T' false s.rev r.rev) * T' true s a)) =
          (↑(wallConst v r)⁻¹ : R) • (T' true b r * (T x p' a' * ∑ s : Fin n,
            (wallConst v s : R) • (T' false s.rev r.rev * T' true s a))) by
        simp [Finset.mul_sum, Finset.smul_sum, smul_smul, mul_assoc], hT.cup a r.rev]
      simp only [Fin.rev_inj]
      split_ifs with hra
      · subst hra
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm, smul_smul, Units.inv_mul,
          one_smul, mul_one]
      · simp
    simp only [hr, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hR : ∀ s r : Fin n, T' true b r * ((T x p' a' * T' false s.rev r.rev) * T' true s a) =
      ∑ p, ∑ rf, crossWeight v x false p rf s.rev p' •
        ((T' true b r * T' false rf r.rev) * (T x p a' * T' true s a)) := by
    intro s r
    rw [h s.rev p' a' r.rev]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [hR, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  have hp : ∀ rf, ∑ r : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R) *
      crossWeight v x false p rf s.rev p') •
        ((T' true b r * T' false rf r.rev) * (T x p a' * T' true s a)) =
      if rf = b.rev then crossInvWeight v x true s p p' b • (T x p a' * T' true s a) else 0 := by
    intro rf
    rw [show ∑ r : Fin n, ((↑(wallConst v r)⁻¹ : R) * (wallConst v s : R) *
        crossWeight v x false p rf s.rev p') •
          ((T' true b r * T' false rf r.rev) * (T x p a' * T' true s a)) =
        ((wallConst v s : R) * crossWeight v x false p rf s.rev p') •
          ((∑ r : Fin n, (↑(wallConst v r)⁻¹ : R) • (T' true b r * T' false rf r.rev)) *
            (T x p a' * T' true s a)) by
      simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
      exact Finset.sum_congr rfl fun r _ => by congr 1; ring, hT.cap rf b]
    split_ifs with hb
    · subst hb
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
      congr 1
      have hsymm : crossWeight v (!x) true = (crossWeight v x false : Fin n → _ → _ → _ → R) := by
        cases x <;> rfl
      have hc : bend v (crossWeight v x false) s p p' b =
          (bend v (crossWeight v x false) p' b s p : R) := by
        cases x
        · simp only [crossWeight, if_true, bend_rPos]
          exact mixPos_comm v s p p' b
        · simp only [crossWeight, Bool.true_eq_false, if_false, bend_mixNeg]
          exact rNeg_comm v s p p' b
      rw [crossInvWeight_eq_bend, hsymm, hc, bend, Units.val_mul]
      ring
    · simp
  simp only [hp, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The exchange of all directions from one.** -/
theorem isExchange_gen (hT : IsCorner v T) (hT' : IsCorner v T')
    (h : IsExchange v T T' (.gen false) (.gen false)) :
    ∀ x z, IsExchange v T T' (.gen x) (.gen z)
  | false, false => h
  | true, false => hT.isExchange_left h
  | false, true => hT'.isExchange_right h
  | true, true => hT'.isExchange_right (hT.isExchange_left h)

/-- The entries of the braiding of a word past a juxtaposition. -/
theorem braid_tensor_right_apply (u l r : Word Bool)
    (i : ((vectorBraiding (R := R) n v).val (.tensor u (.tensor l r))).ι)
    (j : ((vectorBraiding (R := R) n v).val (.tensor (.tensor l r) u)).ι) :
    ((vectorBraiding (R := R) n v).braid u (.tensor l r)).hom i j =
      ∑ a, ((vectorBraiding (R := R) n v).braid u l).hom (i.1, i.2.1) (j.1.1, a) *
        ((vectorBraiding (R := R) n v).braid u r).hom (a, i.2.2) (j.1.2, j.2) := by
  simp only [GenBraiding.braid, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  rw [RMat.associator_inv_comp_apply, RMat.whiskerRight_comp_apply]
  refine (RMat.sum_tensorObj _).trans ?_
  simp only [RMat.associator_comp_apply, RMat.comp_associator_inv_apply, RMat.whiskerLeft_apply]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The entries of the braiding of a juxtaposition past a word. -/
theorem braid_tensor_left_apply (l r w : Word Bool)
    (i : ((vectorBraiding (R := R) n v).val (.tensor (.tensor l r) w)).ι)
    (j : ((vectorBraiding (R := R) n v).val (.tensor w (.tensor l r))).ι) :
    ((vectorBraiding (R := R) n v).braid (.tensor l r) w).hom i j =
      ∑ c, ((vectorBraiding (R := R) n v).braid r w).hom (i.1.2, i.2) (c, j.2.2) *
        ((vectorBraiding (R := R) n v).braid l w).hom (i.1.1, c) (j.1, j.2.1) := by
  rw [GenBraiding.braid_tensor_left, RMat.associator_comp_apply, RMat.whiskerLeft_comp_apply]
  refine (RMat.sum_tensorObj _).trans ?_
  simp only [RMat.associator_inv_comp_apply, RMat.comp_associator_apply, RMat.whiskerRight_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A word is exchanged with the empty word. -/
theorem isExchange_unit_right (u : Word Bool) : IsExchange v T T' u .unit := fun j a c => by
  obtain ⟨⟨⟩, p⟩ := j
  refine Eq.trans ?_ (RMat.sum_tensorObj _).symm
  simp only [GenBraiding.braid, Iso.trans_hom, Iso.symm_hom, RMat.rightUnitor_comp_apply,
    RMat.leftUnitor_inv_apply, RMat.sum_unitObj]
  simp [wordTransport]

/-- The empty word is exchanged with a word. -/
theorem isExchange_unit_left (w : Word Bool) : IsExchange v T T' .unit w := fun j a c => by
  obtain ⟨q, ⟨⟩⟩ := j
  refine Eq.trans ?_ (RMat.sum_tensorObj _).symm
  simp only [GenBraiding.braid_unit_left, RMat.sum_unitObj, RMat.leftUnitor_comp_apply,
    RMat.rightUnitor_inv_apply]
  simp [wordTransport]

/-- A word exchanged with two words is exchanged with their juxtaposition. -/
theorem IsExchange.tensor_right {u l r : Word Bool} (hl : IsExchange v T T' u l)
    (hr : IsExchange v T T' u r) : IsExchange v T T' u (.tensor l r) := by
  intro j a c
  obtain ⟨⟨b', c'⟩, p⟩ := j
  simp only [wordTransport_tensor]
  rw [← mul_assoc, hr (c', p) a c.2, Finset.sum_mul]
  refine ((RMat.sum_tensorObj _).trans ?_).trans (RMat.sum_tensorObj _).symm
  simp only [smul_mul_assoc, mul_assoc, hl (b', _) a c.1, RMat.sum_tensorObj, Finset.mul_sum,
    mul_smul_comm, smul_smul, Finset.smul_sum, braid_tensor_right_apply, Finset.sum_smul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- Two words exchanged with a word are exchanged with it juxtaposed. -/
theorem IsExchange.tensor_left {l r w : Word Bool} (hl : IsExchange v T T' l w)
    (hr : IsExchange v T T' r w) : IsExchange v T T' (.tensor l r) w := by
  intro j a c
  obtain ⟨c', a', b'⟩ := j
  simp only [wordTransport_tensor]
  rw [mul_assoc, hl (c', a') a.1 c, Finset.mul_sum]
  refine ((RMat.sum_tensorObj _).trans ?_).trans (RMat.sum_tensorObj _).symm
  simp only [mul_smul_comm, ← mul_assoc, hr (_, b') a.2 c, RMat.sum_tensorObj, Finset.sum_mul,
    smul_mul_assoc, smul_smul, Finset.smul_sum, braid_tensor_left_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => Eq.trans ?_ Finset.sum_comm_cycle.symm
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- **The exchange of all words from that of the strands.** -/
theorem isExchange_word (h : ∀ x z, IsExchange v T T' (.gen x) (.gen z)) :
    ∀ u w : Word Bool, IsExchange v T T' u w
  | u, .unit => isExchange_unit_right u
  | .unit, .gen z => isExchange_unit_left (.gen z)
  | .gen x, .gen z => h x z
  | .tensor l r, .gen z => (isExchange_word h l (.gen z)).tensor_left (isExchange_word h r (.gen z))
  | u, .tensor l r => (isExchange_word h u l).tensor_right (isExchange_word h u r)

end SLnSkein

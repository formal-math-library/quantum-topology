import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Pairing
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The sign of rearranging paired homogeneous factors

An element of parity `a + c` is split into two factors of parities `a` and `c`, as the matrix unit
`e_ac` of a super vector space is. When the factors are paired in two ways, each pair having one
parity, the sign between the two orders in which partners are neighbours is one sign for each odd
cycle of the union of the pairings: this is the reason why a closed loop in the graph of a
supertrace gives the superdimension.
-/

namespace Canon.FiniteType

open Equiv (Perm)

variable {R : Type*} [CommRing R] {α : Type*} [Fintype α]

/-- A ring map carries Koszul signs to Koszul signs. -/
theorem map_koszulSign {S : Type*} [CommRing S] (f : R →+* S) (i j : ZMod 2) :
    f (koszulSign R i j) = koszulSign S i j := by
  simp [koszulSign]

/-- The sign of rearranging is a whole number. -/
theorem intCast_orderSign {β γ : Type*} [LinearOrder β] [LinearOrder γ] (π : α → β) (π' : α → γ)
    (s : α → ZMod 2) : ((orderSign ℤ π π' s : ℤ) : R) = orderSign R π π' s := by
  rw [orderSign, Int.cast_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  split_ifs
  · exact map_koszulSign (Int.castRingHom R) _ _
  · exact Int.cast_one

/-- Only the odd elements contribute to the sign of rearranging. -/
theorem orderSign_subtype_odd {β γ : Type*} [LinearOrder β] [LinearOrder γ] (π : α → β)
    (π' : α → γ) (s : α → ZMod 2) :
    orderSign R π π' s =
      orderSign R (fun x : {x // s x = 1} => π x) (fun x : {x // s x = 1} => π' x) fun _ => 1 := by
  classical
  have hz : ∀ x, s x ≠ 1 → s x = 0 := fun x h => (zmod_two_eq (s x)).resolve_right h
  rw [orderSign, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => s x = 1),
    Finset.prod_eq_one (s := Finset.univ.filter fun x => ¬s x = 1), mul_one,
    Finset.prod_subtype (p := fun x => s x = 1) (Finset.univ.filter fun x => s x = 1) (by simp)]
  · refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun y => s y = 1),
      Finset.prod_eq_one (s := Finset.univ.filter fun y => ¬s y = 1), mul_one,
      Finset.prod_subtype (p := fun y => s y = 1) (Finset.univ.filter fun y => s y = 1) (by simp)]
    · exact Finset.prod_congr rfl fun y _ => by rw [x.2, y.2]
    · intro y hy
      simp [hz y (Finset.mem_filter.1 hy).2]
  · intro x hx
    exact Finset.prod_eq_one fun y _ => by simp [hz x (Finset.mem_filter.1 hx).2]

/-- For odd elements the sign of a rearrangement is the sign of the permutation. -/
theorem orderSign_comp_perm [DecidableEq α] {β : Type*} [LinearOrder β] {π : α → β}
    (hπ : Function.Injective π) (g : Perm α) :
    orderSign ℤ π (π ∘ g) (fun _ => 1) = (Perm.sign g : ℤ) := by
  set one : α → ZMod 2 := fun _ => 1 with hone
  have hcomp : ∀ g h : Perm α,
      orderSign ℤ π (π ∘ (g * h : Perm α)) one =
        orderSign ℤ π (π ∘ g) one * orderSign ℤ π (π ∘ h) one := fun g h => by
    rw [mul_comm (orderSign ℤ π (π ∘ g) one), ← orderSign_comp h π (π ∘ g),
      show one ∘ h = one from rfl,
      orderSign_mul hπ (hπ.comp h.injective) ((hπ.comp g.injective).comp h.injective)]
    rfl
  let F : Perm α →* ℤˣ :=
    { toFun := fun g => ⟨orderSign ℤ π (π ∘ g) one, orderSign ℤ π (π ∘ g) one,
        orderSign_mul_self _ _ _, orderSign_mul_self _ _ _⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun g h => Units.ext (hcomp g h) }
  by_cases hα : Subsingleton α
  · rw [Subsingleton.elim g 1]
    simp
  · obtain ⟨u, v, huv⟩ := not_subsingleton_iff_nontrivial.1 hα |>.exists_pair_ne
    obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ π ⟨u, Finset.mem_univ _⟩
    obtain ⟨c, hc, hc'⟩ := Finset.exists_min_image (Finset.univ.erase a) π (by
      rcases eq_or_ne u a with rfl | h
      · exact ⟨v, by simp [huv.symm]⟩
      · exact ⟨u, by simp [h]⟩)
    have hca : c ≠ a := Finset.ne_of_mem_erase hc
    have hlt : π a < π c := lt_of_le_of_ne (ha c (Finset.mem_univ _)) fun h => hca (hπ h).symm
    have hswap : F (Equiv.swap a c) = -1 := Units.ext <| by
      show orderSign ℤ π (π ∘ Equiv.swap a c) one = -1
      rw [orderSign_swap hlt fun z h => not_le.2 h.2 (hc' z (Finset.mem_erase.2
        ⟨fun e => by simp [e] at h, Finset.mem_univ _⟩))]
      rfl
    have hsurj : Function.Surjective F := fun x => by
      rcases Int.units_eq_one_or x with rfl | rfl
      exacts [⟨1, map_one F⟩, ⟨_, hswap⟩]
    exact congrArg Units.val (DFunLike.congr_fun (Perm.eq_sign_of_surjective_hom hsurj) g)

/-- A permutation which preserves parities rearranges with the sign of its action on the odd
elements. -/
theorem orderSign_comp_of_invariant [DecidableEq α] {β : Type*} [LinearOrder β] {π : α → β}
    (hπ : Function.Injective π) (g : Perm α) {t : α → ZMod 2} (hg : ∀ x, t (g x) = t x) :
    orderSign R π (π ∘ g) t =
      ((Perm.sign (g.subtypePerm (p := fun x => t x = 1) fun x => by rw [hg]) : ℤ) : R) := by
  rw [← intCast_orderSign, orderSign_subtype_odd]
  congr 1
  exact orderSign_comp_perm (hπ.comp Subtype.val_injective)
    (g.subtypePerm (p := fun x => t x = 1) fun x => by rw [hg])

/-- The sign of a permutation is the parity of its number of elements and its number of orbits. -/
theorem neg_one_pow_card_mul_sign [DecidableEq α] (g : Perm α)
    [Fintype (Quotient (Perm.SameCycle.setoid g))] :
    (-1 : ℤˣ) ^ Fintype.card α * Perm.sign g =
      (-1) ^ Fintype.card (Quotient (Perm.SameCycle.setoid g)) := by
  classical
  let E : Quotient (Perm.SameCycle.setoid g) →
      {c // c ∈ g.cycleFactorsFinset} ⊕ Function.fixedPoints g :=
    Quotient.lift (fun x => if h : g x = x then .inr ⟨x, h⟩ else
      .inl ⟨g.cycleOf x,
        Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 h)⟩) fun x y h => by
      have h : g.SameCycle x y := h
      by_cases hx : g x = x
      · obtain rfl : x = y := h.eq_of_left hx
        rfl
      · have hy : g y ≠ y := fun hy => hx (by rwa [(h.symm.eq_of_left hy : y = x)] at hy)
        simp only [dif_neg hx, dif_neg hy, h.cycleOf_eq]
  have hE : Function.Bijective E := by
    refine ⟨?_, ?_⟩
    · intro p q
      induction p, q using Quotient.inductionOn₂ with
      | h x y =>
      intro h
      refine Quotient.sound ?_
      show g.SameCycle x y
      by_cases hx : g x = x <;> by_cases hy : g y = y <;>
        simp only [E, Quotient.lift_mk, dif_pos, dif_neg, hx, hy, not_false_eq_true] at h
      · rw [Subtype.mk.injEq _ _ _ _ |>.mp (Sum.inr.inj h)]
      · exact (Sum.inr_ne_inl h).elim
      · exact (Sum.inl_ne_inr h).elim
      · have hmem : y ∈ (g.cycleOf x).support := by
          rw [Subtype.mk.injEq _ _ _ _ |>.mp (Sum.inl.inj h)]
          exact Perm.mem_support_cycleOf_iff.2 ⟨.refl g y, Perm.mem_support.2 hy⟩
        exact (Perm.mem_support_cycleOf_iff.1 hmem).1
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
        refine ⟨⟦x⟧, ?_⟩
        have hgx : g x ≠ x := Perm.mem_support.1 (Perm.mem_cycleFactorsFinset_support_le hc hx)
        simp only [E, Quotient.lift_mk, dif_neg hgx]
        exact congrArg Sum.inl (Subtype.ext (Perm.cycle_is_cycleOf hx hc).symm)
      · refine ⟨⟦x⟧, ?_⟩
        have hgx : g x = x := hx
        simp only [E, Quotient.lift_mk, dif_pos hgx]
  rw [Fintype.card_congr (Equiv.ofBijective E hE), Fintype.card_sum, Fintype.card_coe,
    Perm.card_fixedPoints, Perm.sign_of_cycleType,
    show g.cycleFactorsFinset.card = Multiset.card g.cycleType by
      simp [Perm.cycleType_def]]
  have hle : g.cycleType.sum ≤ Fintype.card α := by
    rw [Perm.sum_cycleType]
    exact Finset.card_le_univ _
  rw [← pow_add, show Fintype.card α + (g.cycleType.sum + Multiset.card g.cycleType) =
      2 * g.cycleType.sum + (Multiset.card g.cycleType + (Fintype.card α - g.cycleType.sum)) by
    omega, pow_add, pow_mul, Int.units_sq, one_pow, one_mul]

/-- A parity constant on the orbits of a permutation: one sign for each odd element, times the sign
of the permutation on them, is one sign for each odd orbit. -/
theorem prod_koszulSign_mul_sign [DecidableEq α] (g : Perm α) {t : α → ZMod 2}
    (hg : ∀ x, t (g x) = t x) [Fintype (Quotient (Perm.SameCycle.setoid g))]
    (t' : Quotient (Perm.SameCycle.setoid g) → ZMod 2) (ht' : ∀ x, t' ⟦x⟧ = t x) :
    (∏ x, koszulSign R (t x) (t x)) *
        ((Perm.sign (g.subtypePerm (p := fun x => t x = 1) fun x => by rw [hg]) : ℤ) : R) =
      ∏ o, koszulSign R (t' o) (t' o) := by
  classical
  set h := g.subtypePerm (p := fun x => t x = 1) fun x => by rw [hg] with hh
  have hκ : ∀ {ι : Type _} [Fintype ι] (s : ι → ZMod 2),
      ∏ x, koszulSign R (s x) (s x) = (-1 : R) ^ Fintype.card {x // s x = 1} := fun {ι} _ s => by
    rw [Fintype.card_subtype, ← Finset.prod_const (-1 : R), Finset.prod_filter]
    refine Finset.prod_congr rfl fun x _ => ?_
    rcases zmod_two_eq (s x) with e | e <;> simp [e, koszulSign, ZMod.val_one]
  let Φ : Quotient (Perm.SameCycle.setoid h) → {o // t' o = 1} :=
    Quotient.lift (fun x => ⟨⟦x.1⟧, by rw [ht', x.2]⟩) fun x y e =>
      Subtype.ext (Quotient.sound (Perm.sameCycle_subtypePerm.1 e))
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun p q => Quotient.inductionOn₂ p q fun x y e =>
      Quotient.sound (Perm.sameCycle_subtypePerm.2 (Quotient.exact (congrArg Subtype.val e))), ?_⟩
    rintro ⟨o, ho⟩
    induction o using Quotient.inductionOn with
    | h x => exact ⟨⟦⟨x, by rw [← ht', ho]⟩⟧, rfl⟩
  rw [hκ, hκ, ← Fintype.card_congr (Equiv.ofBijective Φ hΦ)]
  have e : (((-1 : ℤˣ) ^ Fintype.card {x // t x = 1} * Perm.sign h : ℤˣ) : ℤ) =
      (((-1 : ℤˣ) ^ Fintype.card (Quotient (Perm.SameCycle.setoid h)) : ℤˣ) : ℤ) := by
    rw [neg_one_pow_card_mul_sign h]
  simpa using congrArg (Int.cast (R := R)) e

section Atoms

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- The ranking of the factors of elements ranked by `r`, the first factor (`false`) of each
element directly before its second. -/
def atomRank (r : H → ℕ) (x : H × Bool) : ℕ :=
  2 * r x.1 + if x.2 then 1 else 0

/-- The ranking in which the second factor of each element stands directly before the first
factor of its image under `M`, these pairs ordered by `r`. -/
def pairRank (r : H → ℕ) (M : Perm H) (x : H × Bool) : ℕ :=
  if x.2 then 2 * r x.1 else 2 * r (M.symm x.1) + 1

omit [Fintype H] [DecidableEq H] in
theorem atomRank_injective {r : H → ℕ} (hr : Function.Injective r) :
    Function.Injective (atomRank r) := by
  rintro ⟨x, a⟩ ⟨y, c⟩ h
  cases a <;> cases c <;> simp [atomRank] at h <;>
    first
    | omega
    | exact Prod.ext (hr h) rfl

omit [Fintype H] [DecidableEq H] in
theorem pairRank_injective {r : H → ℕ} (hr : Function.Injective r) (M : Perm H) :
    Function.Injective (pairRank r M) := by
  rintro ⟨x, a⟩ ⟨y, c⟩ h
  cases a <;> cases c <;> simp [pairRank] at h <;>
    first
    | omega
    | exact Prod.ext (hr h) rfl
    | exact Prod.ext (M.symm.injective (hr h)) rfl

/-- The parities of the factors: `a` for the first, `a ∘ M` for the second. -/
def atomParity (a : H → ZMod 2) (M : H → H) (x : H × Bool) : ZMod 2 :=
  if x.2 then a (M x.1) else a x.1

/-- An element may be rearranged factor by factor. -/
theorem orderSign_atomRank {r r' : H → ℕ} (hr : Function.Injective r) (hr' : Function.Injective r')
    (a : H → ZMod 2) (M : H → H) :
    orderSign R (atomRank r) (atomRank r') (atomParity a M) =
      orderSign R r r' fun h => a h + a (M h) := by
  rw [orderSign_blocks_of_agree Prod.fst r r' (fun x y h => ?_) (fun x y h => ?_)
    (fun x y h h' => ?_)]
  · congr 1
    funext h
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single h]
    · simp [atomParity, add_comm]
    · intro y _ hy
      simp [hy]
    · simp
  all_goals obtain ⟨x, c⟩ := x; obtain ⟨y, d⟩ := y
  · have := hr.ne h
    cases c <;> cases d <;> simp [atomRank] at this ⊢ <;> omega
  · have := hr'.ne h
    cases c <;> cases d <;> simp [atomRank] at this ⊢ <;> omega
  · cases h
    cases c <;> cases d <;> simp [atomRank] at h' ⊢

/-- The order of the pairs of one parity does not matter. -/
theorem orderSign_pairRank_congr {r r' : H → ℕ} (hr : Function.Injective r)
    (hr' : Function.Injective r') (M : Perm H) (a : H → ZMod 2) :
    orderSign R (pairRank r M) (pairRank r' M) (atomParity a M) = 1 := by
  set bl : H × Bool → H := fun x => if x.2 then x.1 else M.symm x.1 with hbl
  rw [orderSign_blocks_of_agree bl r r' (fun x y h => ?_) (fun x y h => ?_) (fun x y h h' => ?_)]
  · refine Finset.prod_eq_one fun h _ => Finset.prod_eq_one fun k _ => ?_
    have : ∀ z : H, ∑ x with bl x = z, atomParity a M x = 0 := fun z => by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, hbl, atomParity, if_true, Bool.false_eq_true, if_false,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, Equiv.symm_apply_eq]
      exact CharTwo.add_self_eq_zero _
    simp [this]
  all_goals obtain ⟨x, c⟩ := x; obtain ⟨y, d⟩ := y
  · have := hr.ne h
    cases c <;> cases d <;> simp [hbl, pairRank] at this h ⊢ <;> omega
  · have := hr'.ne h
    cases c <;> cases d <;> simp [hbl, pairRank] at this h ⊢ <;> omega
  · cases c <;> cases d <;> simp [hbl] at h <;> subst h <;> simp [pairRank] at h' ⊢

/-- Passing from one pairing to another costs the sign of the permutation made of both on the odd
first factors. -/
theorem orderSign_pairRank_trans {r : H → ℕ} (hr : Function.Injective r) (θ M : Perm H)
    {a : H → ZMod 2} (ha : ∀ h, a (θ (M.symm h)) = a h) :
    orderSign R (pairRank r θ) (pairRank r M) (atomParity a M) =
      ((Perm.sign ((θ * M.symm).subtypePerm (p := fun x => a x = 1) fun x => by
        rw [Perm.mul_apply, ha]) : ℤ) : R) := by
  let g : Perm (H × Bool) := Equiv.prodCongrLeft fun c => if c then 1 else θ * M.symm
  have hg : pairRank r M = pairRank r θ ∘ g := funext fun x => by
    obtain ⟨x, c⟩ := x
    cases c <;> simp [g, pairRank, Equiv.prodCongrLeft]
  have ht : ∀ x, atomParity a M (g x) = atomParity a M x := fun x => by
    obtain ⟨x, c⟩ := x
    cases c <;> simp [g, atomParity, Equiv.prodCongrLeft, ha]
  rw [hg, orderSign_comp_of_invariant (pairRank_injective hr θ) g ht]
  have hmoved : ∀ x : H × Bool, g x ≠ x → x.2 = false := fun x hx => by
    obtain ⟨x, c⟩ := x
    cases c with
    | false => rfl
    | true => exact absurd (by simp [g, Equiv.prodCongrLeft]) hx
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : R)) ?_
  refine Perm.sign_bij (fun x hx => ⟨x.1.1, ?_⟩) (fun x hx hx' => ?_) (fun x₁ x₂ h₁ h₂ e => ?_)
    fun y hy => ?_
  · have h2 := hmoved x.1 fun e => hx (Subtype.ext e)
    simpa [atomParity, h2] using x.2
  · obtain ⟨⟨x, c⟩, hxc⟩ := x
    obtain rfl : c = false := hmoved _ fun e => hx (Subtype.ext e)
    apply Subtype.ext
    simp [g, Equiv.prodCongrLeft]
  · have e₁ := hmoved x₁.1 fun e => h₁ (Subtype.ext e)
    have e₂ := hmoved x₂.1 fun e => h₂ (Subtype.ext e)
    exact Subtype.ext (Prod.ext (congrArg Subtype.val e) (e₁.trans e₂.symm))
  · exact ⟨⟨(y.1, false), by simpa [atomParity] using y.2⟩, fun e => hy (Subtype.ext (by
      simpa [g, Equiv.prodCongrLeft] using congrArg (Prod.fst ∘ Subtype.val) e)), rfl⟩

/-- At an edge, standing as two factors and two factors, one factor passes the other three. -/
theorem orderSign_edge (a c : ZMod 2) :
    orderSign R
      (fun x : Bool × Bool => if x.1 then (if x.2 then 3 else 2) else if x.2 then 1 else 0)
      (fun x : Bool × Bool => if x.1 then (if x.2 then 2 else 1) else if x.2 then 0 else 3)
      (fun x => if x.1 then (if x.2 then a else c) else if x.2 then c else a) =
      koszulSign R a a := by
  rw [← intCast_orderSign, ← map_koszulSign (Int.castRingHom R)]
  congr 1
  revert a c
  decide

/-- Between the order by the elements and the order by the pairs along the edges there is one sign
for the first factor of the earlier end of each edge. -/
theorem orderSign_pairRank_atomRank {μ : Perm H} (hμ : Function.Involutive μ)
    (hne : ∀ h, μ h ≠ h) {Q : H → ℕ} (hQ : IsAdjacentRanking μ Q) (a : H → ZMod 2) :
    orderSign R (atomRank Q) (pairRank Q μ) (atomParity a μ) =
      ∏ h with Q h < Q (μ h), koszulSign R (a h) (a h) := by
  have hμs : μ.symm = μ := Equiv.ext fun h => (Equiv.symm_apply_eq μ).2 (hμ h).symm
  set rep : H → H := fun h => if Q h < Q (μ h) then h else μ h with hrep
  set bl : H × Bool → H := fun x => rep x.1 with hbl
  have hrepμ : ∀ h, rep (μ h) = rep h := fun h => by
    rcases lt_or_gt_of_ne (hQ.1.ne (hne h)) with e | e <;> simp [hrep, hμ h, e, e.not_gt]
  have hord : ∀ h k, rep h ≠ rep k → (Q h < Q k ↔ Q (rep h) < Q (rep k)) ∧ h ≠ k ∧ h ≠ μ k := by
    intro h k hk
    have h₁ : h ≠ k := fun e => hk (e ▸ rfl)
    have h₂ : h ≠ μ k := fun e => hk (by rw [e, hrepμ])
    refine ⟨?_, h₁, h₂⟩
    have h₃ : k ≠ μ h := fun e => h₂ (by rw [e, hμ])
    simp only [hrep]
    have a₁ := hQ.2 h k h₁.symm h₃
    have a₂ := hQ.2 k h h₁ h₂
    have a₃ := hQ.2 h (μ k) h₂.symm fun e => h₁ (μ.injective e).symm
    have n₁ := hQ.1.ne h₁
    have n₂ := hQ.1.ne h₂
    have n₃ := hQ.1.ne (show μ h ≠ μ k from μ.injective.ne h₁)
    have n₄ := hQ.1.ne (show μ h ≠ k from fun e => h₂ (by rw [← e, hμ]))
    split_ifs <;> omega
  rw [orderSign_blocks bl Q Q (fun x y h => ?_) (fun x y h => ?_), orderSign_self, one_mul,
    Finset.prod_filter]
  · refine Finset.prod_congr rfl fun h₀ _ => ?_
    split_ifs with hh
    · have hr₀ : rep h₀ = h₀ := by simp [hrep, hh]
      refine (prod_fiber_eq_orderSign bl h₀
        (fun z : Bool × Bool => (if z.1 then μ h₀ else h₀, z.2)) ?_ ?_ _ _ _).trans ?_
      · rintro ⟨u, v⟩ ⟨u', v'⟩ e
        cases u <;> cases u' <;> simp [(hne h₀), (hne h₀).symm] at e ⊢ <;> exact e
      · rintro ⟨z, c⟩
        constructor
        · intro e
          by_cases e' : Q z < Q (μ z)
          · exact ⟨(false, c), by simp [← e, hbl, hrep, e']⟩
          · exact ⟨(true, c), by simp [← e, hbl, hrep, e', hμ z]⟩
        · rintro ⟨⟨u, v⟩, e⟩
          cases u <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at e <;>
            simp [hbl, ← e.1, hrepμ, hr₀]
      · refine Eq.trans ?_ (orderSign_edge (R := R) (a h₀) (a (μ h₀)))
        refine (orderSign_congr ?_ ?_ _).trans (congrArg _ (funext fun z => ?_))
        · rintro ⟨u, v⟩ ⟨u', v'⟩
          cases u <;> cases v <;> cases u' <;> cases v' <;> simp [atomRank] <;> omega
        · rintro ⟨u, v⟩ ⟨u', v'⟩
          cases u <;> cases v <;> cases u' <;> cases v' <;>
            simp [pairRank, hμs, hμ h₀] <;> omega
        · obtain ⟨u, v⟩ := z
          cases u <;> cases v <;> simp [atomParity, hμ h₀]
    · refine Finset.prod_eq_one fun x hx => absurd (Finset.mem_filter.1 hx).2 fun e => hh ?_
      rw [← e]
      simp only [hbl, hrep]
      split_ifs with e'
      · exact e'
      · rw [hμ]
        exact lt_of_le_of_ne (not_lt.1 e') (hQ.1.ne (hne _))
  all_goals obtain ⟨x, c⟩ := x; obtain ⟨y, d⟩ := y
  · obtain ⟨h₁, h₂, h₃⟩ := hord x y h
    have := hQ.1.ne h₂
    cases c <;> cases d <;> simp [hbl, atomRank] <;> omega
  · obtain ⟨h₁, h₂, h₃⟩ := hord x y h
    obtain ⟨g₁, g₂, g₃⟩ := hord (μ x) y (by rwa [hrepμ])
    obtain ⟨f₁, f₂, f₃⟩ := hord x (μ y) (by rwa [hrepμ])
    obtain ⟨e₁, e₂, e₃⟩ := hord (μ x) (μ y) (by rwa [hrepμ, hrepμ])
    simp only [hrepμ] at g₁ f₁ e₁
    have := hQ.1.ne h₂
    have := hQ.1.ne g₂
    have := hQ.1.ne f₂
    have := hQ.1.ne e₂
    cases c <;> cases d <;> simp [hbl, pairRank, hμs] <;> omega

/-- **The loop sign.** Elements `h` split into factors of parities `a h` and `a (μ h)`, whose
orders by `θ` and by `μ` are compared: with the signs of the edges, what remains besides the
passage from the order `r` to the pairs of `θ` is one sign for each odd orbit of `θ ∘ μ`. -/
theorem orderSign_mul_edgeSign_mul {μ : Perm H} (hμ : Function.Involutive μ)
    (hne : ∀ h, μ h ≠ h) (θ : Perm H) {r Q : H → ℕ} (hr : Function.Injective r)
    (hQ : IsAdjacentRanking μ Q) {a : H → ZMod 2} (ha : ∀ h, a (θ (μ h)) = a h)
    [Fintype (Quotient (Perm.SameCycle.setoid (θ * μ)))]
    (a' : Quotient (Perm.SameCycle.setoid (θ * μ)) → ZMod 2) (ha' : ∀ h, a' ⟦h⟧ = a h) :
    orderSign R r Q (fun h => a h + a (μ h)) *
        (∏ h with Q h < Q (μ h), koszulSign R (a (μ h)) (a (μ h))) *
        orderSign R (atomRank r) (pairRank r θ) (atomParity a μ) =
      ∏ o, koszulSign R (a' o) (a' o) := by
  have hμs : μ.symm = μ := Equiv.ext fun h => (Equiv.symm_apply_eq μ).2 (hμ h).symm
  set t := atomParity a μ
  have i₁ := atomRank_injective hr
  have i₂ := pairRank_injective hr θ
  have i₃ := pairRank_injective hQ.1 μ
  have i₄ := atomRank_injective hQ.1
  rw [← orderSign_atomRank hr hQ.1 a μ, ← orderSign_mul i₁ i₂ i₄, ← orderSign_mul i₂ i₃ i₄,
    orderSign_comm (pairRank Q μ), orderSign_pairRank_atomRank hμ hne hQ a,
    ← orderSign_mul i₂ (pairRank_injective hr μ) i₃, orderSign_pairRank_congr hr hQ.1,
    orderSign_pairRank_trans hr θ μ (a := a) (by rwa [hμs]), mul_one]
  have hpairs : (∏ h with Q h < Q (μ h), koszulSign R (a h) (a h)) *
      ∏ h with Q h < Q (μ h), koszulSign R (a (μ h)) (a (μ h)) =
        ∏ h, koszulSign R (a h) (a h) := by
    rw [← Finset.prod_mul_distrib]
    exact (prod_pairs hμ hne hQ.1 fun h => koszulSign R (a h) (a h)).symm
  rw [← prod_koszulSign_mul_sign (θ * μ) (t := a) (fun h => ha h) a' ha', ← hpairs]
  have hsq := orderSign_mul_self (R := R) (atomRank r) (pairRank r θ) t
  simp only [hμs]
  linear_combination (((Perm.sign ((θ * μ).subtypePerm (p := fun x => a x = 1) fun x => by
      rw [Perm.mul_apply, ha]) : ℤ) : R) * (∏ h with Q h < Q (μ h), koszulSign R (a h) (a h)) *
      ∏ h with Q h < Q (μ h), koszulSign R (a (μ h)) (a (μ h))) * hsq

end Atoms

section Triples

variable {H ι : Type*} [Fintype H] [Fintype ι] [DecidableEq ι]

/-- The sign of passing from the order of the factors of three elements to that of the pairs of a
permutation of the three. -/
def tripleSign (R : Type*) [CommRing R] (τ : Perm (Fin 3)) (a : Fin 3 → ZMod 2) : R :=
  orderSign R (atomRank Fin.val) (pairRank Fin.val τ) (atomParity a τ)

/-- In blocks of three, each permuted by itself, the passage to the pairs is made block by
block. -/
theorem orderSign_atomRank_pairRank_eq_prod (e : ι × Fin 3 ≃ H) {ρ : ι → ℕ}
    (hρ : Function.Injective ρ) {r : H → ℕ} (hr : ∀ x, r (e x) = 3 * ρ x.1 + x.2)
    {θ : Perm H} {τ : ι → Perm (Fin 3)} (hθ : ∀ x, θ (e x) = e (x.1, τ x.1 x.2))
    {a : H → ZMod 2} {μ : H → H} (ha : ∀ h, a (μ h) = a (θ h)) :
    orderSign R (atomRank r) (pairRank r θ) (atomParity a μ) =
      ∏ b, tripleSign R (τ b) fun j => a (e (b, j)) := by
  classical
  have hs : ∀ x, θ.symm (e x) = e (x.1, (τ x.1).symm x.2) := fun x => by
    rw [Equiv.symm_apply_eq, hθ]
    simp
  rw [orderSign_blocks (fun x => (e.symm x.1).1) ρ ρ, orderSign_self, one_mul]
  · refine Finset.prod_congr rfl fun b _ => ?_
    refine (prod_fiber_eq_orderSign (fun x => (e.symm x.1).1) b
      (fun z : Fin 3 × Bool => (e (b, z.1), z.2)) ?_ ?_ _ _ _).trans ?_
    · rintro ⟨i, c⟩ ⟨j, d⟩ h
      simpa using h
    · rintro ⟨x, c⟩
      constructor
      · intro h
        exact ⟨((e.symm x).2, c), by simp [← h]⟩
      · rintro ⟨⟨i, d⟩, h⟩
        obtain ⟨h₁, -⟩ := Prod.ext_iff.1 h
        simp only at h₁
        simp [← h₁]
    · refine (orderSign_congr ?_ ?_ _).trans (congrArg _ (funext fun z => ?_))
      · rintro ⟨i, c⟩ ⟨j, d⟩
        cases c <;> cases d <;>
          simp only [Function.comp_apply, atomRank, hr, Bool.false_eq_true, if_true, if_false] <;>
          omega
      · rintro ⟨i, c⟩ ⟨j, d⟩
        cases c <;> cases d <;>
          simp only [Function.comp_apply, pairRank, hr, hs, Bool.false_eq_true, if_true,
            if_false] <;>
          omega
      · obtain ⟨i, c⟩ := z
        cases c <;> simp [atomParity, ha, hθ]
  all_goals
    rintro ⟨x, c⟩ ⟨y, d⟩ h
    obtain ⟨⟨u, i⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨v, j⟩, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply] at h ⊢
    have := hρ.ne h
    have := i.isLt
    have := j.isLt
    have := ((τ u).symm i).isLt
    have := ((τ v).symm j).isLt
  · cases c <;> cases d <;> simp [atomRank, hr] <;> omega
  · cases c <;> cases d <;> simp [pairRank, hr, hs] <;> omega

/-- Three elements in their cyclic order: the first factor passes all others. -/
theorem tripleSign_finRotate (a : Fin 3 → ZMod 2) :
    tripleSign R (finRotate 3) a = koszulSign R (a 0) (a 0) := by
  rw [tripleSign, ← intCast_orderSign, ← map_koszulSign (Int.castRingHom R)]
  congr 1
  revert a
  decide

/-- Three elements in the opposite cyclic order: the first two are exchanged first. -/
theorem tripleSign_finRotate_symm (a : Fin 3 → ZMod 2) :
    tripleSign R (finRotate 3).symm a =
      koszulSign R (a 0 + a 2) (a 1 + a 0) * koszulSign R (a 1) (a 1) := by
  rw [tripleSign, ← intCast_orderSign, ← map_koszulSign (Int.castRingHom R),
    ← map_koszulSign (Int.castRingHom R), ← map_mul]
  congr 1
  revert a
  decide

end Triples

end Canon.FiniteType

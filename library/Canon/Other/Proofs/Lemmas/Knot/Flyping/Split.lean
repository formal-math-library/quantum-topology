import Canon.Other.Proofs.Lemmas.Knot.Flyping.Ribbon
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Int.Notation

/-!
# An arc of a system against an arc beside it

Let turning over some polygons untwist an arc `a` of a system and twist an arc `a'` outside it,
changing nothing else. The two systems have with both arcs a common order of sides, which keeps
the two sides of the polygons apart. In a reduced system the order round the polygons crosses
from one side to the other exactly twice, at the sides of `a'`.
-/

open Function

namespace Canon.Flyping

/-- Along orbits a function takes no total change. -/
theorem sum_changes {X : Type} (π : Equiv.Perm X) (v : X → ℤ) (S : Finset X)
    (hS : ∀ x, π x ∈ S ↔ x ∈ S) : ∑ x ∈ S, (v (π x) - v x) = 0 := by
  rw [Finset.sum_sub_distrib,
    Finset.sum_equiv π (t := S) (fun x => (hS x).symm) (g := v) fun _ _ => rfl, sub_self]

namespace Ribbon

variable {A : Type} (R : Ribbon A)

/-- The sides of an arc changed over, those of the others left. -/
noncomputable def flipAt {B : Type} (p : B → Prop) : Equiv.Perm (B × Bool) :=
  open Classical in glue fun b => decide (¬ p b)

theorem flipAt_pos {B : Type} {p : B → Prop} {x : B × Bool} (h : p x.1) :
    flipAt p x = (x.1, !x.2) := by simp [flipAt, glue_apply, h]

theorem flipAt_neg {B : Type} {p : B → Prop} {x : B × Bool} (h : ¬ p x.1) : flipAt p x = x := by
  simp [flipAt, glue_apply, h]

theorem order_eq [Finite A] {t : A → Bool} {τ : Equiv.Perm (Mem t × Bool)}
    (h : IsFirstReturn (R.walk t) (incl t) τ) : R.order t = τ :=
  (R.isFirstReturn_order t).unique h

section Side

variable [Finite A] {t : A → Bool} {g : A × Bool → Bool} (hg : IsSide R.next g)
  (hgl : ∀ p, g (glue t p) = g p)

include hg hgl

/-- A function that is constant round the polygons and across the glued arcs is constant along the
order. -/
theorem apply_order (x : Mem t × Bool) : g (incl t (R.order t x)) = g (incl t x) :=
  apply_isFirstReturn (R.isFirstReturn_order t) (fun p => (hg _).trans (hgl p)) x

/-- When polygons are turned over and glued arcs join only polygons turned over alike, the order
runs backwards on the side turned over. -/
theorem order_switch : (R.switch g hg).order t =
    switchPerm (R.order t) (g ∘ incl t) (R.apply_order hg hgl) := by
  refine order_eq _ (isFirstReturn_congr (R.isFirstReturn_order t)
    (isFirstReturn_conj (isFirstReturn_symm (R.isFirstReturn_order t))
      (glue_glue t) (glue_incl t)) (g := g) (fun p => ?_) (fun p => ?_) fun x => ?_)
  · show g (switchPerm R.next g hg (glue t p)) = g p
    rw [apply_switchPerm g hg, hgl]
  · show switchPerm R.next g hg (glue t p) = _
    rw [switchPerm_apply, hgl]
    cases g p
    · rfl
    · simp only [if_true, Equiv.trans_apply]
      exact (glue_glue t _).symm
  · exact switchPerm_apply _ _ x

end Side

section AddArc

variable {t u : A → Bool} {e : A} (ht : t e = false) (hu : ∀ b, u b = true ↔ t b = true ∨ b = e)

include hu in
/-- The sides of a system among those of a larger one. -/
def toLarger (x : Mem t × Bool) : Mem u × Bool := (⟨x.1.1, (hu _).2 (.inl x.1.2)⟩, x.2)

theorem toLarger_injective : Injective (toLarger (u := u) (e := e) hu) := fun x y h => by
  simp only [toLarger, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

theorem mem_range_toLarger {x : Mem u × Bool} (ht : t e = false) :
    x ∈ Set.range (toLarger (t := t) hu) ↔ x.1.1 ≠ e := by
  refine ⟨fun ⟨y, hy⟩ h => ?_, fun h => ?_⟩
  · rw [← hy] at h
    exact absurd y.1.2 (by rw [show y.1.1 = e from h, ht]; simp)
  · exact ⟨(⟨x.1.1, ((hu _).1 x.1.2).resolve_right h⟩, x.2), rfl⟩

include ht in
/-- Without an arc, the order is the first return of the larger order with the sides of that arc
changed over. -/
theorem isFirstReturn_order_addArc [Finite A] : IsFirstReturn
    ((flipAt fun b : Mem u => b.1 = e).trans (R.order u)) (toLarger hu) (R.order t) := by
  have hw : R.walk t = (flipAt fun b => b = e).trans (R.walk u) := Equiv.ext fun p => by
    refine congrArg R.next ?_
    by_cases h : p.1 = e
    · simp [flipAt_pos (p := fun b => b = e) h, glue_apply, h, ht, (hu e).2 (.inr rfl)]
    · rw [flipAt_neg (p := fun b => b = e) h]
      have : u p.1 = t p.1 := Bool.eq_iff_iff.2 (by simp [hu p.1, h])
      simp [glue_apply, this]
  have h₁ := isFirstReturn_trans (R.isFirstReturn_order u)
    (β := flipAt fun b : Mem u => b.1 = e) (β' := flipAt fun b => b = e)
    (fun x => by
      by_cases h : x.1.1 = e
      · exact (flipAt_pos (p := fun b => b = e) (x := incl u x) h).trans
          (congrArg (incl u) (flipAt_pos (p := fun b : Mem u => b.1 = e) h)).symm
      · exact (flipAt_neg (p := fun b => b = e) (x := incl u x) h).trans
          (congrArg (incl u) (flipAt_neg (p := fun b : Mem u => b.1 = e) h)).symm)
    fun p hp => flipAt_neg fun h => hp (mem_range_incl.2 ((hu _).2 (.inr h)))
  rw [← hw] at h₁
  exact h₁.of_comp (Y := Mem t × Bool) (e := toLarger hu) (R.isFirstReturn_order t)

/-- A side of the added arc. -/
def addedSide (i : Bool) : Mem u × Bool := (⟨e, (hu e).2 (.inr rfl)⟩, i)

include ht in
/-- Where the larger order reaches a side of the system, so does the order. -/
theorem order_addArc_of_eq [Finite A] {x y : Mem t × Bool}
    (h : R.order u (toLarger hu x) = toLarger hu y) : R.order t x = y := by
  refine (R.isFirstReturn_order_addArc ht hu).apply_eq_of_next ?_
  rw [Equiv.trans_apply, flipAt_neg]
  · exact h
  · exact (mem_range_toLarger hu ht).1 ⟨x, rfl⟩

include ht in
/-- Where the larger order reaches the added arc, the order goes on from its other side. -/
theorem order_addArc_of_added [Finite A] {x y : Mem t × Bool} {i : Bool}
    (h : R.order u (toLarger hu x) = addedSide hu i)
    (h' : R.order u (addedSide hu (!i)) = toLarger hu y) : R.order t x = y := by
  have h₁ : ((flipAt fun b : Mem u => b.1 = e).trans (R.order u)) (toLarger hu x) =
      addedSide hu i := by
    rw [Equiv.trans_apply, flipAt_neg]
    · exact h
    · exact (mem_range_toLarger hu ht).1 ⟨x, rfl⟩
  refine (R.isFirstReturn_order_addArc ht hu).eq_of_iterate (k := 2) two_pos ?_
    fun j hj hj' => ?_
  · show ((flipAt fun b : Mem u => b.1 = e).trans (R.order u)) _ = _
    rw [h₁, Equiv.trans_apply, flipAt_pos (by rfl)]
    exact h'
  · obtain rfl : j = 1 := by omega
    rw [iterate_one, h₁]
    exact fun hm => (mem_range_toLarger hu ht).1 hm rfl

theorem toLarger_or_addedSide (z : Mem u × Bool) :
    (∃ x : Mem t × Bool, z = toLarger hu x) ∨ ∃ i, z = addedSide hu i := by
  obtain ⟨⟨b, hb⟩, i⟩ := z
  rcases (hu b).1 hb with hb' | rfl
  exacts [.inl ⟨(⟨b, hb'⟩, i), rfl⟩, .inr ⟨i, rfl⟩]

include ht in
theorem toLarger_ne_addedSide (x : Mem t × Bool) (i : Bool) :
    toLarger hu x ≠ addedSide hu i := fun h =>
  (mem_range_toLarger hu ht).1 ⟨x, rfl⟩ (congrArg (fun z : Mem u × Bool => z.1.1) h)

end AddArc

theorem not_sameCycle_flip [Finite A] (hred : R.frame.IsReduced) (k : Mem R.twist × Bool) :
    ¬ R.frame.under.SameCycle k (Frame.flip k) := fun hk => (hred k).1 <| by
  obtain ⟨n, hn⟩ := hk.exists_nat_pow_eq
  rw [← hn, Equiv.Perm.coe_pow]
  clear hn
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ih.trans _ _ _ (.rel _ _ (iterate_succ_apply' _ _ _).symm)

theorem order_under [Finite A] (k : Mem R.twist × Bool) :
    R.order R.twist (R.frame.under k) = Frame.flip k := by
  have h := congrArg Frame.flip (R.frame_under_symm (R.frame.under k))
  rw [Equiv.symm_apply_apply, Frame.flip_flip] at h
  exact h.symm

/-- The system of twisted arcs with one more arc. -/
noncomputable def withArc (e : A) : A → Bool :=
  open Classical in fun b => R.twist b || decide (b = e)

theorem withArc_iff (e b : A) : R.withArc e b = true ↔ R.twist b = true ∨ b = e := by
  simp [withArc]

/-- Turning over the polygons on which `g` is true twists just `a'` anew, and untwists `a`. -/
structure IsExchange (g : A × Bool → Bool) (a a' : A) : Prop where
  isSide : IsSide R.next g
  twist_out : R.twist a = true
  twist_in : R.twist a' = false
  ne_iff : ∀ b, g (b, false) ≠ g (b, true) ↔ b = a ∨ b = a'

namespace IsExchange

variable {R} {g : A × Bool → Bool} {a a' : A} (h : R.IsExchange g a a')

include h

theorem ne : a ≠ a' := fun e => by
  have := h.twist_in
  rw [← e, h.twist_out] at this
  exact Bool.false_ne_true this.symm

theorem apply_flip {b : A} (hb : b ≠ a) (hb' : b ≠ a') (i j : Bool) : g (b, i) = g (b, j) := by
  have := mt (h.ne_iff b).1 (by simp [hb, hb'])
  simp only [ne_eq, not_not] at this
  cases i <;> cases j <;> simp [this]

theorem apply_not {b : A} (hb : b = a ∨ b = a') (i : Bool) : g (b, !i) = !g (b, i) := by
  have := (h.ne_iff b).2 hb
  cases i <;> simpa [Bool.eq_not_iff, eq_comm] using this

theorem withArc_iff' (b : A) :
    R.withArc a' b = true ↔ (R.switch g h.isSide).twist b = true ∨ b = a := by
  have hne := h.ne_iff b
  rw [R.withArc_iff]
  by_cases hb : b = a
  · simp [hb, h.twist_out]
  by_cases hb' : b = a'
  · subst hb'
    have := hne.2 (.inr rfl)
    revert this
    simp only [switch, hb, h.twist_in]
    cases g (b, false) <;> cases g (b, true) <;> simp
  · have := h.apply_flip hb hb' false true
    simp [switch, hb, hb', this]

theorem switch_twist_out : (R.switch g h.isSide).twist a = false := by
  have := (h.ne_iff a).2 (.inl rfl)
  revert this
  simp only [switch, h.twist_out]
  cases g (a, false) <;> cases g (a, true) <;> simp

theorem apply_glue_both (p : A × Bool) : g (glue (R.withArc a') p) = g p := by
  by_cases hp : (R.withArc a') p.1 = true
  · simp [glue_apply, hp]
  · have hp' := mt (R.withArc_iff a' p.1).2 hp
    rw [not_or] at hp'
    simp only [Bool.not_eq_true] at hp
    simp only [glue_apply, hp, Bool.false_eq_true, if_false]
    exact h.apply_flip (fun e => hp'.1 (by rw [e]; exact h.twist_out)) hp'.2 _ _

section Finite

variable [Finite A]

theorem side_order (x : Mem (R.withArc a') × Bool) :
    g (incl (R.withArc a') (R.order (R.withArc a') x)) = g (incl (R.withArc a') x) :=
  R.apply_order h.isSide h.apply_glue_both x

omit [Finite A] in
theorem side_addedSide (i : Bool) :
    g (incl _ (addedSide (R.withArc_iff a') (!i))) =
      !g (incl _ (addedSide (R.withArc_iff a') i)) := h.apply_not (.inr rfl) i

section Reduced

variable (hred : R.frame.IsReduced)

include hred

/-- Round the face of one corner at `a` the changes of side elsewhere balance the one at `a`. -/
theorem orbit_balance [Fintype (Mem R.twist)] (i : Bool)
    [DecidablePred (R.frame.under.SameCycle (⟨a, h.twist_out⟩, i))] :
    (((g (a, !i)).toNat : ℤ) - (g (a, i)).toNat) +
      ∑ k ∈ Finset.univ.filter (R.frame.under.SameCycle (⟨a, h.twist_out⟩, i)),
        (((g (incl _ (R.frame.under k))).toNat : ℤ) - (g (incl _ (Frame.flip k))).toNat) = 0 := by
  classical
  set S := Finset.univ.filter (R.frame.under.SameCycle (⟨a, h.twist_out⟩, i))
  let ζ : Mem R.twist × Bool → ℤ := fun k => (g (incl _ k)).toNat
  have h₀ := sum_changes R.frame.under ζ S fun k => by
    simp [S, Equiv.Perm.sameCycle_apply_right]
  have h₁ : ∑ k ∈ S, (ζ (Frame.flip k) - ζ k) =
      ζ (⟨a, h.twist_out⟩, !i) - ζ (⟨a, h.twist_out⟩, i) := by
    rw [Finset.sum_eq_single (⟨a, h.twist_out⟩, i)]
    · rfl
    · rintro ⟨⟨b, hb⟩, j⟩ hk hne
      refine sub_eq_zero.2 (congrArg (fun v : Bool => (v.toNat : ℤ)) ?_)
      by_cases hba : b = a
      · subst hba
        refine absurd (Finset.mem_filter.1 hk).2 ?_
        rw [Bool.eq_not_iff.2 fun e : j = i => hne (by rw [e])]
        exact R.not_sameCycle_flip hred (⟨b, hb⟩, i)
      · refine h.apply_flip hba (fun e => ?_) _ _
        rw [e, h.twist_in] at hb
        exact Bool.false_ne_true hb
    · exact fun hn => absurd (by simp [S, Equiv.Perm.SameCycle.refl]) hn
  refine Eq.trans ?_ h₀
  rw [← Finset.sum_congr rfl fun k _ => sub_add_sub_cancel (ζ (R.frame.under k))
    (ζ (Frame.flip k)) (ζ k), Finset.sum_add_distrib, h₁, add_comm]
  rfl

/-- The order round the polygons somewhere passes from one side to the other. -/
theorem exists_change : ∃ x, g (incl _ (R.order R.twist x)) ≠ g (incl _ x) := by
  classical
  by_contra hx
  simp only [not_exists, ne_eq, not_not] at hx
  have := Fintype.ofFinite (Mem R.twist)
  have h₀ := h.orbit_balance hred false
  rw [Finset.sum_eq_zero fun k _ => by rw [← R.order_under k, hx, sub_self]] at h₀
  have h₁ := (h.ne_iff a).2 (.inl rfl)
  simp only [Bool.not_false] at h₀
  revert h₀ h₁
  cases g (a, false) <;> cases g (a, true) <;> simp

/-- No side of the added arc is alone in the common order. -/
theorem bothOrder_addedSide_ne (i : Bool) :
    R.order (R.withArc a') (addedSide (R.withArc_iff a') i) ≠
      addedSide (R.withArc_iff a') i := by
  intro hi
  obtain ⟨x, hx⟩ := h.exists_change hred
  refine hx ?_
  rcases toLarger_or_addedSide (R.withArc_iff a')
    (R.order (R.withArc a') (toLarger (R.withArc_iff a') x)) with ⟨y, hy⟩ | ⟨j, hj⟩
  · rw [R.order_addArc_of_eq h.twist_in _ hy]
    exact (congrArg (fun z => g (incl _ z)) hy).symm.trans (h.side_order _)
  obtain rfl : j = !i := by
    refine Bool.eq_not_iff.2 fun e => toLarger_ne_addedSide h.twist_in (R.withArc_iff a') x i ?_
    exact (R.order _).injective ((hj.trans (congrArg _ e)).trans hi.symm)
  have h₁ := R.isFirstReturn_order_addArc h.twist_in (R.withArc_iff a')
  rcases toLarger_or_addedSide (R.withArc_iff a')
    (R.order (R.withArc a') (addedSide (R.withArc_iff a') (!i))) with ⟨y, hy⟩ | ⟨l, hl⟩
  · have h₂ : R.order R.twist x = y := by
      refine h₁.eq_of_iterate (k := 3) three_pos ?_ fun l hl hl' => ?_
      all_goals
        set ρ := (flipAt fun b : Mem (R.withArc a') => b.1 = a').trans
          (R.order (R.withArc a')) with hρ
        have e₁ : ρ (toLarger (R.withArc_iff a') x) = addedSide (R.withArc_iff a') (!i) := by
          rw [hρ, Equiv.trans_apply, flipAt_neg]
          · exact hj
          · exact (mem_range_toLarger _ h.twist_in).1 ⟨x, rfl⟩
        have e₂ : ρ (addedSide (R.withArc_iff a') (!i)) = addedSide (R.withArc_iff a') i := by
          rw [hρ, Equiv.trans_apply, flipAt_pos (by rfl)]
          simpa [addedSide] using hi
      · show ρ^[3] _ = _
        simp only [Function.iterate_succ, Function.iterate_zero, comp_apply, id, e₁, e₂]
        rw [hρ, Equiv.trans_apply, flipAt_pos (by rfl)]
        exact hy
      · obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
        · simp only [iterate_one, e₁]
          exact fun hm => (mem_range_toLarger _ h.twist_in).1 hm rfl
        · simp only [Function.iterate_succ, Function.iterate_zero, comp_apply, id, e₁, e₂]
          exact fun hm => (mem_range_toLarger _ h.twist_in).1 hm rfl
    rw [h₂]
    exact (congrArg (fun z => g (incl _ z)) hy).symm.trans
      ((h.side_order _).trans ((congrArg (fun z => g (incl _ z)) hj).symm.trans (h.side_order _)))
  · exfalso
    have h₃ := congrArg (fun z => g (incl _ z)) hl
    rw [h.side_order, h.side_addedSide] at h₃
    obtain rfl : l = !i := Bool.eq_not_iff.2 fun e => by subst e; simp at h₃
    have h₄ := (R.order _).injective (hj.trans hl.symm)
    exact toLarger_ne_addedSide h.twist_in _ _ _ h₄

/-- The polygons on either side meet the added arc once, between two sides of the system, and the
order differs from the common order only there. -/
theorem exists_ends : ∃ P Q : Bool → Mem R.twist × Bool,
    (∀ i, R.order (R.withArc a') (toLarger (R.withArc_iff a') (P i)) =
        addedSide (R.withArc_iff a') i ∧
      R.order (R.withArc a') (addedSide (R.withArc_iff a') i) =
        toLarger (R.withArc_iff a') (Q i) ∧
      R.order R.twist (P i) = Q (!i) ∧
      g (incl _ (P i)) = g (a', i) ∧ g (incl _ (Q i)) = g (a', i)) ∧
    ∀ x, (∀ i, x ≠ P i) → R.order (R.withArc a') (toLarger (R.withArc_iff a') x) =
      toLarger (R.withArc_iff a') (R.order R.twist x) := by
  have hQ : ∀ i, ∃ y, R.order (R.withArc a') (addedSide (R.withArc_iff a') i) =
      toLarger (R.withArc_iff a') y := fun i => by
    refine (toLarger_or_addedSide _ _).resolve_right fun ⟨l, hl⟩ => ?_
    have hg := congrArg (fun z => g (incl _ z)) hl
    rw [h.side_order] at hg
    obtain rfl : l = i := not_not.1 fun e => by
      rw [Bool.eq_not_iff.2 e, h.side_addedSide] at hg
      simp at hg
    exact h.bothOrder_addedSide_ne hred l hl
  have hP : ∀ i, ∃ x, R.order (R.withArc a') (toLarger (R.withArc_iff a') x) =
      addedSide (R.withArc_iff a') i := fun i => by
    rcases toLarger_or_addedSide (R.withArc_iff a')
      ((R.order (R.withArc a')).symm (addedSide (R.withArc_iff a') i)) with ⟨x, hx⟩ | ⟨l, hl⟩
    · exact ⟨x, by rw [← hx, Equiv.apply_symm_apply]⟩
    · obtain ⟨y, hy⟩ := hQ l
      rw [← hl, Equiv.apply_symm_apply] at hy
      exact absurd hy.symm (toLarger_ne_addedSide h.twist_in _ _ _)
  choose P hP using hP
  choose Q hQ using hQ
  have hPQ : ∀ i, R.order R.twist (P i) = Q (!i) := fun i =>
    R.order_addArc_of_added h.twist_in _ (hP i) (hQ (!i))
  have hgP : ∀ i, g (incl _ (P i)) = g (a', i) := fun i =>
    ((h.side_order _).symm.trans (congrArg (fun z => g (incl _ z)) (hP i)) :)
  have hgQ : ∀ i, g (incl _ (Q i)) = g (a', i) := fun i =>
    ((congrArg (fun z => g (incl _ z)) (hQ i)).symm.trans (h.side_order _) :)
  refine ⟨P, Q, fun i => ⟨hP i, hQ i, hPQ i, hgP i, hgQ i⟩, fun x hx => ?_⟩
  rcases toLarger_or_addedSide (R.withArc_iff a')
    (R.order (R.withArc a') (toLarger (R.withArc_iff a') x)) with ⟨y, hy⟩ | ⟨l, hl⟩
  · rw [hy, R.order_addArc_of_eq h.twist_in _ hy]
  · exact absurd (toLarger_injective _ ((R.order _).injective (hl.trans (hP l).symm))) (hx l)

/-- No side of the untwisted arc is alone in the common order. -/
theorem bothOrder_out_ne (i : Bool) :
    R.order (R.withArc a') (toLarger (R.withArc_iff a') (⟨a, h.twist_out⟩, i)) ≠
      toLarger (R.withArc_iff a') (⟨a, h.twist_out⟩, i) := fun hi => by
  have e := R.order_addArc_of_eq h.twist_in _ hi
  have h' : R.frame.under.symm (⟨a, h.twist_out⟩, i) = Frame.flip (⟨a, h.twist_out⟩, i) :=
    (R.frame_under_symm _).trans (congrArg Frame.flip e)
  refine (hred (⟨a, h.twist_out⟩, i)).1 (.symm _ _ (.rel _ _ ?_))
  rw [← h', Equiv.apply_symm_apply]

/-- The cut edge into the side that follows the added arc lies on the face of the corner at `a`
whose edge leaves for that side. -/
theorem sameCycle_face {P Q : Bool → Mem R.twist × Bool}
    (hPQ : ∀ i, R.order R.twist (P i) = Q (!i) ∧ g (incl _ (P i)) = g (a', i) ∧
      g (incl _ (Q i)) = g (a', i))
    (hother : ∀ x, (∀ i, x ≠ P i) → g (incl _ (R.order R.twist x)) = g (incl _ x))
    {i j : Bool} (hij : g (a, !i) = g (a', j)) :
    R.frame.under.SameCycle (⟨a, h.twist_out⟩, i) (Frame.flip (Q j)) := by
  classical
  have := Fintype.ofFinite (Mem R.twist)
  set S := Finset.univ.filter (R.frame.under.SameCycle (⟨a, h.twist_out⟩, i)) with hS
  have hne : g (a', false) ≠ g (a', true) := (h.ne_iff a').2 (.inr rfl)
  let d : Mem R.twist × Bool → ℤ := fun k =>
    ((g (incl _ (R.frame.under k))).toNat : ℤ) - (g (incl _ (Frame.flip k))).toNat
  have hE : ∀ l, d (Frame.flip (Q l)) = ((g (a', !l)).toNat : ℤ) - (g (a', l)).toNat := fun l => by
    have e : R.frame.under (Frame.flip (Q l)) = P (!l) := (R.order R.twist).injective <| by
      rw [R.order_under, Frame.flip_flip, (hPQ (!l)).1, Bool.not_not]
    simp only [d, e, Frame.flip_flip, (hPQ (!l)).2.1, (hPQ l).2.2]
  have hQ : Frame.flip (Q false) ≠ Frame.flip (Q true) := fun e => hne <| by
    rw [← (hPQ false).2.2, ← (hPQ true).2.2, Frame.flip.injective e]
  have hsum : ∑ k ∈ S, d k =
      ∑ l : Bool, if Frame.flip (Q l) ∈ S then d (Frame.flip (Q l)) else 0 := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij_ne_zero (fun l _ _ => Frame.flip (Q l))
      (fun l hl _ => (Finset.mem_filter.1 hl).2)
      (fun l _ _ l' _ _ e => ?_) (fun k hk hk0 => ?_) fun l _ _ => rfl).symm
    · cases l <;> cases l' <;> simp_all
    · by_contra hn
      refine hk0 (sub_eq_zero.2 (congrArg (fun v : Bool => (v.toNat : ℤ)) ?_))
      rw [← R.order_under k]
      refine (hother _ fun l hl => hn ⟨!l, ?_⟩).symm
      have e : Frame.flip (Q (!l)) = k := by
        rw [← (hPQ l).1, ← hl, R.order_under, Frame.flip_flip]
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm ▸ hk⟩, e ▸ hk0, e⟩
  have h₀ : (((g (a, !i)).toNat : ℤ) - (g (a, i)).toNat) + ∑ k ∈ S, d k = 0 :=
    h.orbit_balance hred i
  have hi : g (a, i) = !g (a', j) := by
    have := h.apply_not (.inl rfl) i
    rw [← hij, this, Bool.not_not]
  have hj : g (a', !j) = !g (a', j) := h.apply_not (.inr rfl) j
  rw [hsum, Fintype.sum_bool] at h₀
  by_contra hn
  have hn' : Frame.flip (Q j) ∉ S := fun e => hn (Finset.mem_filter.1 e).2
  rw [hij, hi] at h₀
  cases j <;> simp only [hE, hn', if_false, Bool.not_false, Bool.not_true] at h₀ hj <;>
    revert h₀ <;> split_ifs <;> simp [hj] <;> cases g (a', _) <;> simp

end Reduced

end Finite

end IsExchange

end Ribbon

end Canon.Flyping

import Canon.Other.Proofs.Lemmas.Knot.Flyping.Ribbon

/-!
# Chains of arcs on a link

A system of arcs on a surface spanning a link is given by the halves at the ends of its arcs, two
at each end, and three involutions: to the other half at the same end, along the link to the next
half, and along the arc on the same side to its other end. A part of the system has the halves
that are marked, and the link joins each to the next one marked.

A ribbon complex is that of a chain when its sides name the halves by which the link leaves them.
An arc is twisted when both its sides are left at one end. When these are the marked arcs, the
frame of the complex is the frame of the marked part.

## Main definitions

* `Canon.Flyping.ArcChain`, `Canon.Flyping.ArcChain.restrict`
* `Canon.Flyping.ArcChain.IsRibbon`, `Canon.Flyping.ArcChain.IsFrame`

## Main results

* `Canon.Flyping.ArcChain.exists_isRibbon`, `Canon.Flyping.ArcChain.IsRibbon.exists_isFrame`
* `Canon.Flyping.ArcChain.IsRibbon.switch`
-/

open Function

namespace Canon.Flyping

/-- The halves of the ends of some arcs on a link: `turn` goes to the other half at the same end,
`link` along the link to the next end, `across` along the arc on the same side to the other end. -/
structure ArcChain (H : Type) where
  /-- The other half at the same end. -/
  turn : Equiv.Perm H
  /-- The next half along the link. -/
  link : Equiv.Perm H
  /-- The half on the same side at the other end of the arc. -/
  across : Equiv.Perm H
  turn_turn : ∀ h, turn (turn h) = h
  link_link : ∀ h, link (link h) = h
  across_across : ∀ h, across (across h) = h
  turn_ne : ∀ h, turn h ≠ h
  across_ne : ∀ h, across h ≠ h
  across_ne_turn : ∀ h, across h ≠ turn h
  across_turn : ∀ h, across (turn h) = turn (across h)

namespace ArcChain

variable {H : Type} (c : ArcChain H)

/-- A marking of the halves that is one on each arc. -/
def IsLabel {α : Type*} (t : H → α) : Prop :=
  ∀ h, t (c.turn h) = t h ∧ t (c.across h) = t h

/-- The halves by which the link leaves the arcs, when it leaves the two sides of the marked arcs
at one end and of the others at different ends. -/
def IsOrientation (t η : H → Bool) : Prop :=
  ∀ h, η (c.link h) = !η h ∧ η (c.across h) = !η h ∧ η (c.turn h) = xor (!η h) (t h)

/-- A function of the sides of the pieces that jumps at the arcs where `δ` holds. -/
def IsJump (δ g : H → Bool) : Prop :=
  ∀ h, g (c.link h) = g h ∧ g (c.across h) = g h ∧ g (c.turn h) = xor (g h) (δ h)

theorem IsOrientation.isJump {t t' η η' : H → Bool} (hη : c.IsOrientation t η)
    (hη' : c.IsOrientation t' η') :
    c.IsJump (fun h => xor (t h) (t' h)) fun h => xor (η h) (η' h) := fun h => by
  obtain ⟨h₁, h₂, h₃⟩ := hη h
  obtain ⟨k₁, k₂, k₃⟩ := hη' h
  simp only [h₁, h₂, h₃, k₁, k₂, k₃]
  cases η h <;> cases η' h <;> cases t h <;> cases t' h <;> decide

/-- Two halves lie on one arc. -/
def SameArc (h h' : H) : Prop :=
  h' = h ∨ h' = c.turn h ∨ h' = c.across h ∨ h' = c.turn (c.across h)

theorem SameArc.apply_eq {h h' : H} (hh : c.SameArc h h') {α : Type*} {t : H → α}
    (ht : c.IsLabel t) : t h' = t h := by
  rcases hh with rfl | rfl | rfl | rfl
  exacts [rfl, (ht h).1, (ht h).2, ((ht _).1).trans (ht h).2]

theorem sameArc_equivalence : Equivalence c.SameArc where
  refl _ := .inl rfl
  symm := by
    rintro h _ (rfl | rfl | rfl | rfl) <;>
      simp [SameArc, c.turn_turn, c.across_across, c.across_turn]
  trans := by
    rintro h _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp [SameArc, c.turn_turn, c.across_across, c.across_turn]

end ArcChain

section Pass

variable {H : Type} [Finite H] (link turn : Equiv.Perm H) (t : H → Bool)

/-- The marked halves in the order in which the link passes their ends. -/
noncomputable def returnPerm : Equiv.Perm {h // t h = true} :=
  (exists_isFirstReturn (link.trans turn) Subtype.val_injective).choose

theorem isFirstReturn_returnPerm :
    IsFirstReturn (link.trans turn) Subtype.val (returnPerm link turn t) :=
  (exists_isFirstReturn (link.trans turn) Subtype.val_injective).choose_spec

variable (hl : ∀ h, link (link h) = h) (ht : ∀ h, turn (turn h) = h) (hm : ∀ h, t (turn h) = t h)

/-- Going along the link from a marked half to the next marked one. -/
noncomputable def passFun (x : {h // t h = true}) : {h // t h = true} :=
  ⟨turn (returnPerm link turn t x), by rw [hm]; exact (returnPerm link turn t x).2⟩

include hl ht in
theorem passFun_passFun (x : {h // t h = true}) :
    passFun link turn t hm (passFun link turn t hm x) = x := by
  let τ : Equiv.Perm {h // t h = true} := turn.subtypePerm fun h => by rw [hm]
  have hτ : ∀ y, τ (τ y) = y := fun y => Subtype.ext (ht y.1)
  have hlink : ∀ h, link.symm h = link h := fun h => by rw [Equiv.symm_apply_eq, hl]
  have hturn : ∀ h, turn.symm h = turn h := fun h => by rw [Equiv.symm_apply_eq, ht]
  have h₁ := isFirstReturn_symm (isFirstReturn_returnPerm link turn t)
  have h₂ : IsFirstReturn (link.trans turn) Subtype.val
      ((τ.trans (returnPerm link turn t).symm).trans τ) := by
    refine ⟨Subtype.val_injective, fun y => ?_⟩
    obtain ⟨k, hk, hk', hj⟩ := h₁.exists_iterate (τ y)
    have key : ∀ j, (link.trans turn)^[j] y.1 =
        turn ((link.trans turn).symm^[j] (τ y).1) := fun j => by
      induction j with
      | zero => exact (ht y.1).symm
      | succ j ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih]
        simp only [Equiv.trans_apply, Equiv.symm_trans_apply, hlink, hturn]
    refine ⟨k, hk, by rw [key, hk']; rfl, fun j hj0 hjk ⟨z, hz⟩ => hj j hj0 hjk ⟨τ z, ?_⟩⟩
    show turn z.1 = _
    rw [hz, key]
    exact ht _
  have hu := (isFirstReturn_returnPerm link turn t).unique h₂
  have := Equiv.ext_iff.1 hu (τ (returnPerm link turn t x))
  simp only [Equiv.trans_apply, hτ, Equiv.symm_apply_apply] at this
  exact Subtype.ext ((congrArg (fun y : {h // t h = true} => turn y.1) this).trans (ht _))

/-- The link between the marked halves. -/
noncomputable def passLink : Equiv.Perm {h // t h = true} :=
  Involutive.toPerm (passFun link turn t hm) (passFun_passFun link turn t hl ht hm)

theorem passLink_val (x : {h // t h = true}) :
    (passLink link turn t hl ht hm x : H) = turn (returnPerm link turn t x) :=
  rfl

/-- The marked half that the link reaches next is found by iteration. -/
theorem passLink_eq_of_iterate {x y : {h // t h = true}} {n : ℕ}
    (hn : (link.trans turn)^[n] x.1 = turn y.1) (hn' : 0 < n)
    (hj : ∀ j, 0 < j → j < n → t ((link.trans turn)^[j] x.1) = false) :
    passLink link turn t hl ht hm x = y := by
  have hy : t (turn y.1) = true := by rw [hm]; exact y.2
  have hP : returnPerm link turn t x = ⟨_, hy⟩ :=
    (isFirstReturn_returnPerm link turn t).eq_of_iterate hn' hn fun j hj0 hjn ⟨z, hz⟩ => by
      have := hj j hj0 hjn
      rw [← hz] at this
      exact Bool.false_ne_true (this.symm.trans z.2)
  refine Subtype.ext ?_
  rw [passLink_val, hP]
  exact ht _

/-- Between two marked halves the link passes unmarked ones. -/
theorem exists_iterate_passLink (x : {h // t h = true}) :
    ∃ n, 0 < n ∧ (link.trans turn)^[n] x.1 = turn (passLink link turn t hl ht hm x).1 ∧
      ∀ j, 0 < j → j < n → t ((link.trans turn)^[j] x.1) = false := by
  obtain ⟨n, hn, hn', hj⟩ := (isFirstReturn_returnPerm link turn t).exists_iterate x
  exact ⟨n, hn, by rw [passLink_val, ht]; exact hn', fun j hj0 hjn =>
    Bool.eq_false_of_not_eq_true fun h => hj j hj0 hjn ⟨⟨_, h⟩, rfl⟩⟩

end Pass

namespace ArcChain

variable {H : Type} (c : ArcChain H)

section Restrict

variable [Finite H] (t : H → Bool) (ht : c.IsLabel t)

/-- The part of a chain on the marked arcs. -/
noncomputable def restrict : ArcChain {h // t h = true} where
  turn := c.turn.subtypePerm fun h => by rw [(ht h).1]
  across := c.across.subtypePerm fun h => by rw [(ht h).2]
  link := passLink c.link c.turn t c.link_link c.turn_turn fun h => (ht h).1
  turn_turn x := Subtype.ext (c.turn_turn x.1)
  link_link x := passFun_passFun _ _ _ c.link_link c.turn_turn (fun h => (ht h).1) x
  across_across x := Subtype.ext (c.across_across x.1)
  turn_ne x h := c.turn_ne x.1 (congrArg Subtype.val h)
  across_ne x h := c.across_ne x.1 (congrArg Subtype.val h)
  across_ne_turn x h := c.across_ne_turn x.1 (congrArg Subtype.val h)
  across_turn x := Subtype.ext (c.across_turn x.1)

theorem restrict_turn_val (x : {h // t h = true}) :
    ((c.restrict t ht).turn x : H) = c.turn x :=
  rfl

theorem restrict_across_val (x : {h // t h = true}) :
    ((c.restrict t ht).across x : H) = c.across x :=
  rfl

theorem restrict_link :
    (c.restrict t ht).link = passLink c.link c.turn t c.link_link c.turn_turn fun h => (ht h).1 :=
  rfl

end Restrict

/-- A ribbon complex of a chain: the sides name the halves by which the link leaves the arcs, the
next side is the one that the link enters next, and the twisted arcs are the marked ones. -/
structure IsRibbon {A : Type} (t : H → Bool) (R : Ribbon A) (e : (A × Bool) × Bool ≃ H) :
    Prop where
  across_eq : ∀ k b, c.across (e (k, b)) = e (k, !b)
  turn_eq : ∀ k b, c.turn (e (k, b)) = e (Frame.flip k, xor b (!R.twist k.1))
  link_eq : ∀ k, c.link (e (k, false)) = e (R.next k, true)
  label_eq : ∀ k b, t (e (k, b)) = R.twist k.1

/-- The frame of a chain: its white corners name the halves at the under ends. -/
structure IsFrame {A : Type} (G : Frame A) (e : (A × Bool) × Bool ≃ H) : Prop where
  across_eq : ∀ k b, c.across (e (k, b)) = e (k, !b)
  turn_eq : ∀ k b, c.turn (e (k, b)) = e (Frame.flip k, b)
  link_eq : ∀ k, c.link (e (k, false)) = e (G.whiteNext k, true)

variable {c}

/-- With an orientation a chain has a ribbon complex. -/
theorem exists_isRibbon [Finite H] {t η : H → Bool} (ht : c.IsLabel t)
    (hη : c.IsOrientation t η) :
    ∃ (A : Type) (_ : Fintype A) (R : Ribbon A) (e : (A × Bool) × Bool ≃ H),
      c.IsRibbon t R e := by
  classical
  let s : Setoid H := ⟨c.SameArc, c.sameArc_equivalence⟩
  let A := Quotient s
  let := Fintype.ofFinite H
  let base : A → H := fun a => if η a.out then c.across a.out else a.out
  have hbase : ∀ a, η (base a) = false := fun a => by
    simp only [base]
    split
    · rename_i hh; rw [(hη _).2.1, hh]; rfl
    · simpa using ‹¬ η a.out = true›
  have hclass : ∀ a, Quotient.mk s (base a) = a := fun a => by
    conv_rhs => rw [← Quotient.out_eq a]
    refine Quotient.sound ?_
    simp only [base]
    split
    · exact c.sameArc_equivalence.symm (.inr (.inr (.inl rfl)))
    · exact .inl rfl
  let mate : H → H := fun h => if t h then c.turn h else c.turn (c.across h)
  let pick : A × Bool → H := fun k => if k.2 then mate (base k.1) else base k.1
  have hpick : ∀ k, η (pick k) = false := by
    rintro ⟨a, _ | _⟩
    · exact hbase a
    · simp only [pick, mate, if_true]
      cases hta : t (base a)
      · simp [(hη _).2.2, (hη _).2.1, (ht _).2, hta, hbase]
      · simp [(hη _).2.2, hta, hbase]
  have hmk : ∀ k, Quotient.mk s (pick k) = k.1 := by
    rintro ⟨a, _ | _⟩
    · exact hclass a
    · refine Eq.trans (Quotient.sound (s := s) (c.sameArc_equivalence.symm ?_)) (hclass a)
      simp only [pick, mate, if_true]
      split
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr rfl))
  let f : (A × Bool) × Bool → H := fun z => if z.2 then c.across (pick z.1) else pick z.1
  have hηf : ∀ z, η (f z) = z.2 := by
    rintro ⟨k, _ | _⟩
    · exact hpick k
    · simp [f, (hη _).2.1, hpick]
  have hmkf : ∀ z, Quotient.mk s (f z) = z.1.1 := by
    rintro ⟨k, _ | _⟩
    · exact hmk k
    · exact (Quotient.sound (s := s) (c.sameArc_equivalence.symm (.inr (.inr (.inl rfl))))).trans
        (hmk k)
  have hflip : ∀ a, pick (a, false) ≠ pick (a, true) := fun a => by
    simp only [pick, mate, if_true, Bool.false_eq_true, if_false]
    split
    · exact (c.turn_ne _).symm
    · intro he
      apply c.across_ne_turn (base a)
      have := congrArg c.turn he
      rw [c.turn_turn] at this
      exact this.symm
  have hinj : Injective f := by
    rintro ⟨⟨a, i⟩, b⟩ ⟨⟨a', i'⟩, b'⟩ he
    obtain rfl : a = a' := by simpa [hmkf] using congrArg (Quotient.mk s) he
    obtain rfl : b = b' := by simpa [hηf] using congrArg η he
    have he' : pick (a, i) = pick (a, i') := by
      cases b
      · exact he
      · exact c.across.injective he
    cases i <;> cases i' <;> first | rfl | exact absurd he' (hflip a) |
      exact absurd he'.symm (hflip a)
  have hsurj : Surjective f := fun h => by
    suffices hlow : ∀ h, η h = false → ∃ k, pick k = h by
      cases hh : η h
      · obtain ⟨k, rfl⟩ := hlow h hh
        exact ⟨(k, false), rfl⟩
      · obtain ⟨k, hk⟩ := hlow (c.across h) (by simp [(hη _).2.1, hh])
        exact ⟨(k, true), by simp [f, hk, c.across_across]⟩
    intro h hh
    generalize hq : Quotient.mk s h = q
    have hqh : c.SameArc (base q) h := Quotient.exact ((hclass q).trans hq.symm)
    rcases hqh with rfl | rfl | rfl | rfl
    · exact ⟨(q, false), rfl⟩
    · refine ⟨(q, true), ?_⟩
      cases hta : t (base q)
      · simp [(hη _).2.2, hta, hbase] at hh
      · simp [pick, mate, hta]
    · simp [(hη _).2.1, hbase] at hh
    · refine ⟨(q, true), ?_⟩
      cases hta : t (base q)
      · simp [pick, mate, hta]
      · simp [(hη _).2.2, (hη _).2.1, (ht _).2, hta, hbase] at hh
  let e : (A × Bool) × Bool ≃ H := Equiv.ofBijective f ⟨hinj, hsurj⟩
  let next : A × Bool → A × Bool := fun k => (e.symm (c.link (f (k, false)))).1
  have hnext : ∀ k, f (next k, true) = c.link (f (k, false)) := fun k => by
    have hz : f (e.symm (c.link (f (k, false)))) = c.link (f (k, false)) :=
      e.apply_symm_apply _
    have hb := hηf (e.symm (c.link (f (k, false))))
    rw [hz, (hη _).1, hηf] at hb
    exact (congrArg (fun b => f (next k, b)) hb).trans hz
  have hbij : Bijective next := Finite.injective_iff_bijective.1 fun k l hkl => by
    have := congrArg (fun x => f (x, true)) hkl
    simp only [hnext] at this
    exact congrArg Prod.fst (hinj (c.link.injective this))
  refine ⟨A, Fintype.ofFinite A, ⟨Equiv.ofBijective next hbij, fun a => t (base a)⟩, e,
    fun k b => ?_, fun k b => ?_, fun k => (hnext k).symm, fun k b => ?_⟩
  · cases b
    · rfl
    · exact c.across_across _
  · obtain ⟨a, i⟩ := k
    show c.turn (f ((a, i), b)) = f (_, _)
    cases hta : t (base a) <;> cases i <;> cases b <;>
      simp [f, pick, mate, hta, c.turn_turn, c.across_across, c.across_turn]
  · show t (f (k, b)) = t (base k.1)
    have hp : t (pick k) = t (base k.1) := by
      obtain ⟨a, _ | _⟩ := k
      · rfl
      · simp only [pick, mate, if_true]
        split <;> simp [(ht _).1, (ht _).2]
    cases b
    · exact hp
    · exact (ht _).2.trans hp

namespace IsRibbon

variable {A : Type} {t : H → Bool} {R : Ribbon A} {e : (A × Bool) × Bool ≃ H}
  (h : c.IsRibbon t R e)
include h

theorem isSide_jump {δ g : H → Bool} (hg : c.IsJump δ g) :
    IsSide R.next fun k => g (e (k, false)) := fun k => by
  have h₁ := (hg (e (k, false))).1
  rw [h.link_eq] at h₁
  have h₂ := (hg (e (R.next k, true))).2.1
  rw [h.across_eq] at h₂
  exact h₂.trans h₁

theorem jump_eq {δ g : H → Bool} (hg : c.IsJump δ g) (k : A × Bool) :
    g (e (Frame.flip k, false)) = xor (g (e (k, false))) (δ (e (k, false))) := by
  have h₁ := (hg (e (k, false))).2.2
  rw [h.turn_eq, Bool.false_xor] at h₁
  rw [← h₁]
  cases R.twist k.1
  · have h₂ := (hg (e (Frame.flip k, true))).2.1
    rw [h.across_eq] at h₂
    exact h₂
  · rfl

/-- Turning over the polygons where a side function is true gives the complex of the arcs with
changed marks. -/
theorem switch {t' g : H → Bool} (ht' : c.IsLabel t')
    (hg : c.IsJump (fun x => xor (t x) (t' x)) g) :
    c.IsRibbon t' (R.switch _ (h.isSide_jump hg))
      ((Involutive.toPerm (fun z : (A × Bool) × Bool => (z.1, xor z.2 (g (e (z.1, false)))))
        fun z => by simp).trans e) := by
  have hx : ∀ a i, g (e ((a, !i), false)) =
      xor (g (e ((a, i), false))) (xor (R.twist a) (t' (e ((a, i), false)))) := fun a i => by
    rw [← h.label_eq (a, i) false]
    exact h.jump_eq hg (a, i)
  have hlab : ∀ a i b, t' (e ((a, i), b)) = t' (e ((a, false), false)) := fun a i b => by
    have hb : ∀ i, t' (e ((a, i), b)) = t' (e ((a, i), false)) := fun i => by
      cases b
      · rfl
      · rw [← (ht' (e ((a, i), false))).2, h.across_eq]; rfl
    rw [hb]
    cases i
    · rfl
    · have := (ht' (e ((a, false), false))).1
      rw [h.turn_eq] at this
      rw [← this]
      cases R.twist a
      · exact ((ht' (e ((a, true), false))).2.symm.trans (congrArg t' (h.across_eq _ _))).trans rfl
      · rfl
  have htw : ∀ a, (R.switch _ (h.isSide_jump hg)).twist a = t' (e ((a, false), false)) :=
      fun a => by
    show xor (R.twist a) (xor (g (e ((a, false), false))) (g (e ((a, !false), false)))) = _
    rw [hx]
    cases R.twist a <;> cases g (e ((a, false), false)) <;> simp
  refine ⟨fun k b => ?_, fun k b => ?_, fun k => ?_, fun k b => ?_⟩
  · show c.across (e (k, xor b (g (e (k, false))))) = e (k, xor (!b) (g (e (k, false))))
    rw [h.across_eq]
    cases b <;> simp
  · obtain ⟨a, i⟩ := k
    show c.turn (e ((a, i), xor b (g (e ((a, i), false))))) = e ((a, !i),
      xor (xor b (!(R.switch _ (h.isSide_jump hg)).twist a)) (g (e ((a, !i), false))))
    rw [h.turn_eq, hx, htw, hlab a i false]
    cases R.twist a <;> cases g (e ((a, i), false)) <;> cases b <;>
      cases t' (e ((a, false), false)) <;> rfl
  · show c.link (e (k, xor false (g (e (k, false))))) =
      e (switchPerm R.next (fun k => g (e (k, false))) (h.isSide_jump hg) k,
        xor true (g (e (switchPerm R.next (fun k => g (e (k, false))) (h.isSide_jump hg) k,
            false))))
    rw [apply_switchPerm (fun k => g (e (k, false))) (h.isSide_jump hg) k, switchPerm_apply]
    cases hk : g (e (k, false))
    · exact h.link_eq k
    · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, if_true]
      have := h.link_eq (R.next.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this, c.link_link]
  · obtain ⟨a, i⟩ := k
    show t' (e ((a, i), xor b (g (e ((a, i), false))))) = _
    rw [hlab, htw]

variable [Finite A] [Finite H]

/-- When the twisted arcs are the marked ones, the frame of the complex is that of the marked
part of the chain. -/
theorem exists_isFrame (ht : c.IsLabel t) :
    ∃ e' : (Ribbon.Mem R.twist × Bool) × Bool ≃ {x // t x = true},
      (c.restrict t ht).IsFrame R.frame e' ∧ ∀ z, (e' z : H) = e (Ribbon.incl _ z.1, z.2) := by
  have hmem : ∀ z : (Ribbon.Mem R.twist × Bool) × Bool,
      t (e (Ribbon.incl _ z.1, z.2)) = true := fun z => (h.label_eq _ _).trans z.1.1.2
  let e' : (Ribbon.Mem R.twist × Bool) × Bool ≃ {x // t x = true} :=
    { toFun := fun z => ⟨_, hmem z⟩
      invFun := fun x => ((⟨(e.symm x.1).1.1, by
        rw [← h.label_eq (e.symm x.1).1 (e.symm x.1).2, Prod.mk.eta, e.apply_symm_apply]
        exact x.2⟩, (e.symm x.1).1.2), (e.symm x.1).2)
      left_inv := fun z => by simp [Ribbon.incl, Prod.map]
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
  refine ⟨e', ⟨fun k b => Subtype.ext (h.across_eq _ _), fun k b => Subtype.ext ?_, fun k => ?_⟩,
    fun z => rfl⟩
  · show c.turn (e (Ribbon.incl _ k, b)) = _
    rw [h.turn_eq, show R.twist (Ribbon.incl _ k).1 = true from k.1.2]
    simp [e']
    rfl
  · rw [Ribbon.frame_whiteNext]
    let φ : A × Bool → H := fun x => e (Ribbon.glue R.twist x, false)
    have hturn : ∀ x, R.twist x.1 = false → c.turn (e (x, true)) = φ x := fun x hx => by
      rw [h.turn_eq, hx]
      simp [φ, Ribbon.glue_apply, hx]
    obtain ⟨n, hn, hn', hj⟩ := (R.isFirstReturn_order R.twist).exists_iterate k
    have hφ : φ (Ribbon.incl _ k) = e (Ribbon.incl _ k, false) := by
      simp only [φ, Ribbon.glue_incl]
    have hstep : ∀ j, j < n → (c.link.trans c.turn)^[j] (e (Ribbon.incl _ k, false)) =
        φ ((R.walk R.twist)^[j] (Ribbon.incl _ k)) := fun j hjn => by
      induction j with
      | zero => exact hφ.symm
      | succ j ih =>
        have hnm : R.twist ((R.walk R.twist)^[j + 1] (Ribbon.incl _ k)).1 = false := by
          by_contra hc
          exact hj (j + 1) (by omega) hjn (Ribbon.mem_range_incl.2 (by simpa using hc))
        rw [iterate_succ_apply', ih (by omega), ← hturn _ hnm, iterate_succ_apply']
        show c.turn (c.link (e (Ribbon.glue _ _, false))) = _
        rw [h.link_eq]
        rfl
    have hlast : (c.link.trans c.turn)^[n] (e (Ribbon.incl _ k, false)) =
        c.turn (e (Ribbon.incl _ (R.order R.twist k), true)) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [iterate_succ_apply', hstep m (by omega), ← hn', iterate_succ_apply']
      show c.turn (c.link (e (Ribbon.glue _ _, false))) = _
      rw [h.link_eq]
      rfl
    rw [restrict_link]
    refine passLink_eq_of_iterate _ _ _ _ _ _ (x := e' (k, false))
      (y := e' (R.order R.twist k, true)) hlast hn fun j hj0 hjn => ?_
    change t ((c.link.trans c.turn)^[j] (e (Ribbon.incl _ k, false))) = false
    rw [hstep j hjn, h.label_eq, Ribbon.glue_apply]
    by_contra hc
    exact hj j hj0 hjn (Ribbon.mem_range_incl.2 (by simpa using hc))

end IsRibbon

end ArcChain

end Canon.Flyping

import Canon.Other.Proofs.Lemmas.Knot.Flyping.Chain
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Rigidity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The chain of a system of arcs

The link passes the endpoints of a system of arcs and the two points over and under each
crossing. The halves at these points are the two sides of each endpoint and the four ends of
edges at each crossing. Following the sides of an arc through its chords and events joins each
side of an endpoint to a side of the other endpoint. At a band the over end of an edge lies on
the side of the under end in the same white corner. So the endpoints and bands form a chain, in
which the link passes over the open crossings.

## Main definitions

* `Canon.Flyping.ArcSystem.Half`, `Canon.Flyping.ArcSystem.dartEquiv`
* `Canon.Flyping.ArcSystem.chain`
-/

open Function Finset

namespace Canon.Flyping

variable {C : Type} {F : Frame C}

namespace ArcSystem

variable (S : ArcSystem F)

/-- The halves at endpoints, on the side towards the under end (`false`) or the over end, and the
ends of edges at crossings, by white corner and whether the end is under. -/
abbrev Half : Type := (S.Endpoint × Bool) ⊕ ((C × Bool) × Bool)

/-- The ends of the gaps on the link. -/
abbrev Dart : Type := ((e : C × Bool) × Fin (S.numEnds e + 1)) × Bool

/-- Each half is one end of one gap: the end towards the under end (`true`) or the over end. -/
def dartEquiv : S.Half ≃ S.Dart where
  toFun
    | .inl (⟨e, j⟩, true) => (⟨e, j.castSucc⟩, true)
    | .inl (⟨e, j⟩, false) => (⟨e, j.succ⟩, false)
    | .inr (k, true) => (⟨F.under.symm k, Fin.last _⟩, true)
    | .inr (k, false) => (⟨k, 0⟩, false)
  invFun
    | (⟨e, i⟩, true) => Fin.lastCases (.inr (F.under e, true)) (fun j => .inl (⟨e, j⟩, true)) i
    | (⟨e, i⟩, false) => i.cases (.inr (e, false)) fun j => .inl (⟨e, j⟩, false)
  left_inv := by rintro (⟨⟨e, j⟩, _ | _⟩ | ⟨k, _ | _⟩) <;> simp
  right_inv := by
    rintro ⟨⟨e, i⟩, _ | _⟩
    · induction i using Fin.cases <;> simp
    · induction i using Fin.lastCases with
      | last =>
        have : ∀ e' (_ : e' = e), ((⟨e', Fin.last _⟩, true) : S.Dart) = (⟨e, Fin.last _⟩, true) :=
          by rintro _ rfl; rfl
        simpa using this _ (F.under.symm_apply_apply e)
      | cast j => simp

/-- The gap on the white side at which a half lies. -/
def halfGap (h : S.Half) : S.Gap :=
  .whiteSide (S.dartEquiv h).1.1 (S.dartEquiv h).1.2

/-- The other half at the same point. -/
def halfTurn : Equiv.Perm S.Half :=
  Involutive.toPerm (Sum.map (fun x => (x.1, !x.2)) fun x => (Frame.flip x.1, x.2))
    (by rintro (⟨p, b⟩ | ⟨k, o⟩) <;> simp)

/-- The other end of a gap. -/
def halfLink : Equiv.Perm S.Half :=
  Involutive.toPerm (fun h => S.dartEquiv.symm ((S.dartEquiv h).1, !(S.dartEquiv h).2))
    fun h => by simp

theorem dartEquiv_halfLink (h : S.Half) :
    S.dartEquiv (S.halfLink h) = ((S.dartEquiv h).1, !(S.dartEquiv h).2) :=
  S.dartEquiv.apply_symm_apply _

theorem halfGap_halfLink (h : S.Half) : S.halfGap (S.halfLink h) = S.halfGap h := by
  rw [halfGap, dartEquiv_halfLink]
  rfl

/-- Across a chord a side of an item goes to the other side of its mate. -/
def sideMate (x : S.FaceItem × Bool) : S.FaceItem × Bool := (S.faceMate x.1, !x.2)

/-- Across an event a side stays, endpoints staying in place. -/
def sideFlip (x : S.FaceItem × Bool) : S.FaceItem × Bool := (S.flipItem x.1, x.2)

theorem sideFlip_eq_self_iff (x : S.FaceItem × Bool) :
    S.sideFlip x = x ↔ ∃ p, x.1 = .inl p := by
  obtain ⟨p | v, b⟩ := x
  · simp [sideFlip, flipItem]
  · simp [sideFlip, flipItem, Marks.eventFlip, Sigma.ext_iff, Prod.ext_iff]

/-- Two sides of items lie on one side of one arc. -/
def SameSide : S.FaceItem × Bool → S.FaceItem × Bool → Prop :=
  Relation.EqvGen fun a b => S.sideMate a = b ∨ S.sideFlip a = b

theorem SameSide.arcOf_eq {x y : S.FaceItem × Bool} (h : S.SameSide x y) :
    S.arcOf x.1 = S.arcOf y.1 := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact (S.arcOf_faceMate a.1).symm
    · obtain ⟨p | v, b⟩ := a
      · rfl
      · exact (S.arcOf_eventFlip v).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ i₁ i₂ => exact i₁.trans i₂

theorem sameSide_not {x y : S.FaceItem × Bool} (h : S.SameSide x y) :
    S.SameSide (x.1, !x.2) (y.1, !y.2) := by
  induction h with
  | rel a b hab =>
    refine Relation.EqvGen.rel _ _ ?_
    rcases hab with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ i₁ i₂ => exact i₁.trans _ _ _ i₂

variable [Finite C]

/-- A side of an endpoint has one other side of an endpoint on its side of the arc, at the other
endpoint. -/
theorem existsUnique_sameSide (x : S.Endpoint × Bool) :
    ∃ y : S.Endpoint × Bool, y.1 ≠ x.1 ∧ S.SameSide (.inl x.1, x.2) (.inl y.1, y.2) ∧
      ∀ z : S.Endpoint × Bool, S.SameSide (.inl x.1, x.2) (.inl z.1, z.2) → z = x ∨ z = y := by
  obtain ⟨t, ht₁, ht₂, ht₃, ht₄, e', hne, he', hte', huniq⟩ :=
    exists_alternating (X := S.FaceItem × Bool) (μ := S.sideMate) (ρ := S.sideFlip)
      (fun a => by simp [sideMate, S.faceMate_mate])
      (fun a h => S.faceMate_ne a.1 (congrArg Prod.fst h))
      (fun a => Prod.ext (S.flipItem_involutive a.1) rfl) (e := (.inl x.1, x.2)) rfl
  obtain ⟨p, hp⟩ := (S.sideFlip_eq_self_iff e').1 he'
  obtain ⟨i, b⟩ := e'
  obtain rfl : i = .inl p := hp
  have hside : S.SameSide (.inl x.1, x.2) (.inl p, b) := (ht₃ _).1 hte'
  refine ⟨(p, b), fun hpx => ?_, hside, fun z hz => ?_⟩
  · obtain ⟨x, i⟩ := x
    obtain rfl : p = x := hpx
    obtain ⟨τ, hτ₁, hτ₂, hτ₃, hτ₄, -⟩ := exists_alternating (X := S.FaceItem)
      (μ := S.faceMate) (ρ := S.flipItem) S.faceMate_mate S.faceMate_ne S.flipItem_involutive
      (e := .inl p) rfl
    have hφ : ∀ a c, S.SameSide a c →
        xor (decide (τ a.1 = 1)) a.2 = xor (decide (τ c.1 = 1)) c.2 ∨ τ a.1 = 0 ∧ τ c.1 = 0 := by
      intro a c hac
      induction hac with
      | rel a c hac =>
        rcases hac with rfl | rfl
        · rcases eq_or_ne (τ a.1) 0 with h0 | h0
          · exact Or.inr ⟨h0, by simp [sideMate, hτ₁, h0]⟩
          · rcases hτ₄ _ h0 with h1 | h1 <;> exact Or.inl (by simp [sideMate, hτ₁, h1])
        · exact Or.inl (by simp [sideFlip, hτ₂])
      | refl a => exact Or.inl rfl
      | symm a c _ ih => exact ih.imp Eq.symm And.symm
      | trans a c d _ _ i₁ i₂ =>
        rcases i₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases i₂ with h₂ | ⟨h₂, h₂'⟩
        · exact Or.inl (h₁.trans h₂)
        · rcases eq_or_ne (τ a.1) 0 with h0 | h0
          · exact Or.inr ⟨h0, h₂'⟩
          · exfalso
            apply h0
            by_contra h0'
            have hac : S.arcOf a.1 = S.arcOf c.1 := SameSide.arcOf_eq S ‹S.SameSide a c›
            exact ((hτ₃ c.1).2 (((hτ₃ a.1).1 h0').trans _ _ _
              ((S.eqvGen_flipItem_iff _ _).2 hac))) h₂
        · rcases eq_or_ne (τ d.1) 0 with h0 | h0
          · exact Or.inr ⟨h₁, h0⟩
          · exfalso
            have hcd : S.arcOf d.1 = S.arcOf c.1 := (SameSide.arcOf_eq S ‹S.SameSide c d›).symm
            exact ((hτ₃ c.1).2 (((hτ₃ d.1).1 h0).trans _ _ _
              ((S.eqvGen_flipItem_iff _ _).2 hcd))) h₁'
        · exact Or.inr ⟨h₁, h₂'⟩
    rcases hφ _ _ hside with h | ⟨h, -⟩
    · exact hne (Prod.ext rfl (Bool.xor_right_inj.1 h).symm)
    · exact (hτ₃ _).2 (Relation.EqvGen.refl _) h
  · have h := huniq (.inl z.1, z.2) rfl ((ht₃ _).2 hz)
    simpa [Prod.ext_iff] using h

/-- The side at the other endpoint of the arc of a side of an endpoint. -/
noncomputable def otherSide (x : S.Endpoint × Bool) : S.Endpoint × Bool :=
  (S.existsUnique_sameSide x).choose

theorem otherSide_spec (x : S.Endpoint × Bool) :
    (S.otherSide x).1 ≠ x.1 ∧
      S.SameSide (.inl x.1, x.2) (.inl (S.otherSide x).1, (S.otherSide x).2) ∧
      ∀ z : S.Endpoint × Bool, S.SameSide (.inl x.1, x.2) (.inl z.1, z.2) →
        z = x ∨ z = S.otherSide x :=
  (S.existsUnique_sameSide x).choose_spec

theorem otherSide_eq {x y : S.Endpoint × Bool} (hne : y ≠ x)
    (h : S.SameSide (.inl x.1, x.2) (.inl y.1, y.2)) : S.otherSide x = y :=
  (((S.otherSide_spec x).2.2 y h).resolve_left hne).symm

theorem otherSide_otherSide (x : S.Endpoint × Bool) : S.otherSide (S.otherSide x) = x :=
  S.otherSide_eq (fun h => (S.otherSide_spec x).1 (congrArg Prod.fst h).symm)
    (S.otherSide_spec x).2.1.symm

theorem otherSide_not (x : S.Endpoint × Bool) :
    S.otherSide (x.1, !x.2) = ((S.otherSide x).1, !(S.otherSide x).2) :=
  S.otherSide_eq (y := ((S.otherSide x).1, !(S.otherSide x).2))
    (fun h => (S.otherSide_spec x).1 (congrArg Prod.fst h :))
    (S.sameSide_not (S.otherSide_spec x).2.1)

/-- The half on the same side at the other end: of an arc, or of the vertical arc of a crossing
seen from one white corner. -/
noncomputable def halfAcross : Equiv.Perm S.Half :=
  Involutive.toPerm (Sum.map S.otherSide fun x => (Frame.flip x.1, !x.2))
    (by rintro (x | ⟨k, o⟩) <;> simp [otherSide_otherSide])

/-- Whether a half lies at an endpoint or at a band. -/
def IsSystemHalf : S.Half → Bool :=
  Sum.elim (fun _ => true) fun x => S.band x.1.1

omit [Finite C] in
theorem isSystemHalf_halfTurn (h : S.Half) :
    S.IsSystemHalf (S.halfTurn h) = S.IsSystemHalf h := by
  rcases h with x | x <;> rfl

omit [Finite C] in
theorem halfTurn_halfTurn (h : S.Half) : S.halfTurn (S.halfTurn h) = h :=
  Involutive.toPerm_involutive _ h

omit [Finite C] in
theorem halfLink_halfLink (h : S.Half) : S.halfLink (S.halfLink h) = h :=
  Involutive.toPerm_involutive _ h

/-- **The chain of a system**: its endpoints and bands. -/
noncomputable def chain : ArcChain {h // S.IsSystemHalf h = true} where
  turn := S.halfTurn.subtypePerm fun h => by rw [isSystemHalf_halfTurn]
  link := passLink S.halfLink S.halfTurn S.IsSystemHalf S.halfLink_halfLink S.halfTurn_halfTurn
    S.isSystemHalf_halfTurn
  across := S.halfAcross.subtypePerm fun h => by rcases h with x | x <;> rfl
  turn_turn x := Subtype.ext (S.halfTurn_halfTurn x.1)
  link_link x := passFun_passFun _ _ _ S.halfLink_halfLink S.halfTurn_halfTurn
    S.isSystemHalf_halfTurn x
  across_across x := Subtype.ext (Involutive.toPerm_involutive _ x.1)
  turn_ne := by
    rintro ⟨⟨p, b⟩ | ⟨k, o⟩, hx⟩ h <;>
      simpa [halfTurn, Prod.ext_iff] using congrArg Subtype.val h
  across_ne := by
    rintro ⟨x | ⟨k, o⟩, hx⟩ h
    · exact (S.otherSide_spec x).1 (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h)))
    · simpa [halfAcross, Prod.ext_iff] using congrArg Subtype.val h
  across_ne_turn := by
    rintro ⟨x | ⟨k, o⟩, hx⟩ h
    · have he : S.otherSide x = (x.1, !x.2) := Sum.inl.inj (congrArg Subtype.val h)
      exact (S.otherSide_spec x).1 (congrArg Prod.fst he :)
    · simpa [halfAcross, halfTurn, Prod.ext_iff] using congrArg Subtype.val h
  across_turn := by
    rintro ⟨x | ⟨k, o⟩, hx⟩
    · exact Subtype.ext (congrArg Sum.inl (S.otherSide_not x))
    · exact Subtype.ext (congrArg Sum.inr (Prod.ext rfl rfl))

theorem chain_turn_val (x : {h // S.IsSystemHalf h = true}) :
    (S.chain.turn x : S.Half) = S.halfTurn x :=
  rfl

theorem chain_across_val (x : {h // S.IsSystemHalf h = true}) :
    (S.chain.across x : S.Half) = S.halfAcross x :=
  rfl

theorem chain_link : S.chain.link = passLink S.halfLink S.halfTurn S.IsSystemHalf
    S.halfLink_halfLink S.halfTurn_halfTurn S.isSystemHalf_halfTurn :=
  rfl

end ArcSystem

end Canon.Flyping

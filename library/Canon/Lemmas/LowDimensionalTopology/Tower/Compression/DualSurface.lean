/-
The surface made of a set of regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffPlaces

/-!
# The surface of a set of regions

The regions of a pushable set, each with the next one across an inner edge and across the glued
region beside it, make a surface with boundary.  It is connected when the set is.

## Main definitions

* `PatternedComplex.dualEnd`, `IsPushable.dualSide`, `IsPushable.dualAcross`: the involutions.
* `PatternedComplex.IsPushable.IsPure`: the condition on glued edges.

## Main results

* `PatternedComplex.IsPushable.isBorderedSurface_dual`,
  `PatternedComplex.IsPushable.isConnected_dual`: a surface, connected when the set is.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex} {L : Finset (Fin C.size)}

/-- The other end of an edge of a set of regions. -/
def dualEnd (L : Finset (Fin C.size)) : Perm ({d // d ∈ L} × Bool) :=
  (Equiv.refl _).prodCongr (Bool.involutive_not.toPerm not)

namespace IsPushable

/-- Glued edges beside the set have inner edges at corresponding ends alike. -/
def IsPure (L : Finset (Fin C.size)) : Prop :=
  ∀ d ∈ L, C.flip d ∉ L → C.kind (C.flip d) = .glued →
    (C.flip (C.next d) ∈ L ↔ C.flip (C.next⁻¹ (C.flip (C.glue (C.flip d)))) ∈ L)

variable (h : C.IsPushable L)

/-- The next edge of a region at the same corner. -/
def dualSideFun (x : {d // d ∈ L} × Bool) : {d // d ∈ L} × Bool :=
  if x.2 then (⟨C.next x.1, (h.next_mem _).2 x.1.2⟩, false)
  else (⟨C.next⁻¹ x.1, (h.next_mem _).1 (by simp)⟩, true)

/-- The next edge of a region at the same corner, as an involution. -/
def dualSide : Perm ({d // d ∈ L} × Bool) :=
  Function.Involutive.toPerm (h.dualSideFun) (by
    rintro ⟨⟨d, hd⟩, _ | _⟩ <;> simp [dualSideFun, -next_apply])

/-- The edge of the set beyond an edge: across it, or across the glued region there. -/
def dualAcrossFun (x : {d // d ∈ L} × Bool) : {d // d ∈ L} × Bool :=
  if hin : C.flip x.1 ∈ L then (⟨C.flip x.1, hin⟩, !x.2)
  else if C.kind (C.flip x.1) = .glued then
    (⟨C.flip (C.glue (C.flip x.1)), (h.flip_glue_mem _).2 (by rw [C.flip_flip]; exact x.1.2)⟩, !x.2)
  else x

/-- The edge beyond an edge, as an involution. -/
def dualAcross : Perm ({d // d ∈ L} × Bool) :=
  Function.Involutive.toPerm (h.dualAcrossFun) (by
    rintro ⟨⟨d, hd⟩, b⟩
    by_cases hin : C.flip d ∈ L
    · simp [dualAcrossFun, hin, hd, C.flip_flip]
    · by_cases hg : C.kind (C.flip d) = .glued
      · have hn : C.glue (C.flip d) ∉ L := fun hm => h.not_glued _ hm (by rw [C.kind_glue, hg])
        simp [dualAcrossFun, hin, hg, hn, C.flip_flip, C.kind_glue, C.glue_glue]
      · simp [dualAcrossFun, hin, hg])

/-- From the head of an edge to the tail of the next. -/
theorem dualSide_true (d : {d // d ∈ L}) :
    h.dualSide (d, true) = (⟨C.next d, (h.next_mem _).2 d.2⟩, false) :=
  rfl

/-- From the tail of an edge to the head of the one before. -/
theorem dualSide_false (d : {d // d ∈ L}) :
    h.dualSide (d, false) = (⟨C.next⁻¹ d, (h.next_mem _).1 (by simp)⟩, true) :=
  rfl

/-- The side changes the end. -/
theorem dualSide_snd (x : {d // d ∈ L} × Bool) : (h.dualSide x).2 = !x.2 := by
  obtain ⟨d, _ | _⟩ := x <;> rfl

/-- Across an inner edge. -/
theorem dualAcross_of_mem {x : {d // d ∈ L} × Bool} (hx : C.flip x.1 ∈ L) :
    h.dualAcross x = (⟨C.flip x.1, hx⟩, !x.2) :=
  dif_pos hx

/-- Across a glued region. -/
theorem dualAcross_of_glued {x : {d // d ∈ L} × Bool} (hx : C.flip x.1.1 ∉ L)
    (hg : C.kind (C.flip x.1.1) = .glued) :
    h.dualAcross x = (⟨C.flip (C.glue (C.flip x.1)),
      (h.flip_glue_mem _).2 (by rw [C.flip_flip]; exact x.1.2)⟩, !x.2) :=
  (dif_neg hx).trans (if_pos hg)

/-- An edge beside a region that is not glued is in the boundary. -/
theorem dualAcross_eq_self {x : {d // d ∈ L} × Bool} (hx : C.flip x.1.1 ∉ L)
    (hg : C.kind (C.flip x.1.1) ≠ .glued) : h.dualAcross x = x :=
  (dif_neg hx).trans (if_neg hg)

/-- A flag moves unless it is in the boundary. -/
theorem dualAcross_eq_self_iff (x : {d // d ∈ L} × Bool) :
    h.dualAcross x = x ↔ C.flip x.1.1 ∉ L ∧ C.kind (C.flip x.1.1) ≠ .glued := by
  refine ⟨fun e => ?_, fun hx => h.dualAcross_eq_self hx.1 hx.2⟩
  have hne : ∀ b : Bool, (!b) ≠ b := by decide
  refine ⟨fun hin => ?_, fun hg => ?_⟩
  · exact hne _ (congrArg Prod.snd ((h.dualAcross_of_mem hin).symm.trans e))
  · by_cases hin : C.flip x.1.1 ∈ L
    · exact hne _ (congrArg Prod.snd ((h.dualAcross_of_mem hin).symm.trans e))
    · exact hne _ (congrArg Prod.snd ((h.dualAcross_of_glued hin hg).symm.trans e))

/-- **The regions make a surface with boundary.** -/
theorem isBorderedSurface_dual :
    IsBorderedSurface (dualEnd L) h.dualSide h.dualAcross where
  invol₀ := fun ⟨d, b⟩ => Prod.ext rfl (Bool.not_not b)
  invol₁ x := h.dualSide.symm_apply_apply x
  invol₂ x := h.dualAcross.symm_apply_apply x
  ne₀ := fun ⟨d, b⟩ e => absurd (congrArg Prod.snd e) (by simp [dualEnd])
  ne₁ x e := by
    have := congrArg Prod.snd e
    rw [h.dualSide_snd] at this
    exact absurd this (by simp)
  comm := fun ⟨d, b⟩ => by
    show dualEnd L _ = h.dualAcross (d, !b)
    by_cases hin : C.flip d.1 ∈ L
    · rw [h.dualAcross_of_mem (x := (d, b)) hin, h.dualAcross_of_mem (x := (d, !b)) hin]
      rfl
    · by_cases hg : C.kind (C.flip d.1) = .glued
      · rw [h.dualAcross_of_glued (x := (d, b)) hin hg, h.dualAcross_of_glued (x := (d, !b)) hin hg]
        rfl
      · rw [h.dualAcross_eq_self (x := (d, b)) hin hg, h.dualAcross_eq_self (x := (d, !b)) hin hg]
        rfl
  ne₀₂ := fun ⟨d, b⟩ e => by
    have e' : h.dualAcross (d, b) = (d, !b) := e.symm
    by_cases hin : C.flip d.1 ∈ L
    · rw [h.dualAcross_of_mem (x := (d, b)) hin] at e'
      exact C.flip_ne d.1 (congrArg (fun z : {d // d ∈ L} × Bool => z.1.1) e')
    · by_cases hg : C.kind (C.flip d.1) = .glued
      · rw [h.dualAcross_of_glued (x := (d, b)) hin hg] at e'
        refine (C.glue_ne_iff _).2 hg (C.flip.injective ?_)
        rw [C.flip_flip]
        exact congrArg (fun z : {d // d ∈ L} × Bool => z.1.1) e'
      · rw [h.dualAcross_eq_self (x := (d, b)) hin hg] at e'
        simp at e'

/-- **The surface is connected** when the set is joined through its edges and glued regions. -/
theorem isConnected_dual
    (hL : ∀ x y : {d // d ∈ L}, Relation.EqvGen (fun a b : {d // d ∈ L} => b.1 = C.next a.1 ∨
      b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))) x y) :
    FlagSurface.IsConnected (dualEnd L) h.dualSide h.dualAcross := by
  set S := flagSetoid (dualEnd L) h.dualSide h.dualAcross
  have h₀ : ∀ d s t, S (d, s) (d, t) := fun d s t => by
    rcases s with _ | _ <;> rcases t with _ | _
    exacts [Setoid.refl' _ _, flagSetoid_apply₀ _ _ _ (d, false), flagSetoid_apply₀ _ _ _ (d, true),
      Setoid.refl' _ _]
  have key : ∀ x y, S (x, false) (y, false) := fun x y => by
    induction hL x y with
    | rel p q e =>
      have hac : ∀ z s, h.dualAcross (p, true) = (z, s) → S (p, false) (z, false) :=
        fun z s e => Setoid.trans' _ (h₀ p false true) (Setoid.trans' _
          (e ▸ flagSetoid_apply₂ (dualEnd L) h.dualSide h.dualAcross (p, true)) (h₀ z s false))
      rcases e with e | e | e
      · have := flagSetoid_apply₁ (dualEnd L) h.dualSide h.dualAcross (p, true)
        rw [dualSide_true] at this
        rw [show q = ⟨C.next p, (h.next_mem _).2 p.2⟩ from Subtype.ext e]
        exact Setoid.trans' _ (h₀ p false true) this
      · refine hac q false ((h.dualAcross_of_mem (x := (p, true)) (e ▸ q.2)).trans ?_)
        exact Prod.ext (Subtype.ext e.symm) rfl
      · by_cases hg : C.kind (C.flip p.1) = .glued
        · refine hac q false ((h.dualAcross_of_glued (x := (p, true))
            (fun hm => h.not_glued _ hm hg) hg).trans ?_)
          exact Prod.ext (Subtype.ext e.symm) rfl
        · rw [C.glue_eq_self hg, C.flip_flip] at e
          rw [Subtype.ext e]
    | refl p => exact Setoid.refl' _ _
    | symm p q _ ih => exact Setoid.symm' _ ih
    | trans p q r _ _ ih ih' => exact Setoid.trans' _ ih ih'
  rintro ⟨x, s⟩ ⟨y, t⟩
  exact Setoid.trans' _ (h₀ x s false) (Setoid.trans' _ (key x y) (h₀ y false t))

/-- The faces are the regions. -/
theorem numCircles_dualEnd_dualSide :
    numCircles (dualEnd L) h.dualSide = C.regionCount L := by
  let r : Setoid {d // d ∈ L} := (Perm.SameCycle.setoid C.next).comap Subtype.val
  have hto : circleSetoid (dualEnd L) h.dualSide ≤ r.comap Prod.fst :=
    circleSetoid_le (fun x => Setoid.refl' r _) fun x => by
      obtain ⟨d, _ | _⟩ := x
      · exact (⟨-1, by simp⟩ : C.next.SameCycle d.1 (C.next⁻¹ d.1))
      · exact sameRegion_next d.1
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.map' (s₂ := r) Prod.fst fun _ _ e => hto e) ⟨?_, fun q => ?_⟩)
  · intro u v
    induction u, v using Quotient.inductionOn₂ with
    | _ x y =>
      intro e
      have hall : ∀ d s t, circleSetoid (dualEnd L) h.dualSide (d, s) (d, t) := fun d s t => by
        rcases s with _ | _ <;> rcases t with _ | _
        exacts [Setoid.refl' _ _, circleSetoid_left _ _ (d, false), circleSetoid_left _ _ (d, true),
          Setoid.refl' _ _]
      obtain ⟨⟨x, hx⟩, s⟩ := x
      obtain ⟨⟨y, hy⟩, t⟩ := y
      obtain ⟨i, rfl⟩ := (Quotient.exact e : C.next.SameCycle x y).exists_nat_pow_eq
      clear e
      refine Quotient.sound ?_
      induction i generalizing t with
      | zero => exact hall _ _ _
      | succ i ih =>
        have hp : (C.next ^ (i + 1)) x = C.next ((C.next ^ i) x) := by
          rw [pow_succ', Perm.mul_apply]
        have hm : (C.next ^ i) x ∈ L := (h.next_mem _).1 (hp ▸ hy)
        refine Setoid.trans' _ (ih true hm) (Setoid.trans' _ ?_ (hall _ false t))
        have := circleSetoid_right (dualEnd L) h.dualSide (⟨_, hm⟩, true)
        rw [dualSide_true] at this
        convert this using 3
  · induction q using Quotient.inductionOn with
    | _ d => exact ⟨Quotient.mk _ (d, false), rfl⟩

/-- Four times the sides is the flags, those in the boundary twice. -/
theorem four_mul_numCircles_dualEnd_dualAcross :
    4 * numCircles (dualEnd L) h.dualAcross =
      ∑ x : {d // d ∈ L} × Bool, (1 + if h.dualAcross x = x then 1 else 0) := by
  classical
  have hb : IsBorderedSurface (dualEnd L) (dualEnd L) h.dualAcross :=
    { h.isBorderedSurface_dual with
      invol₁ := h.isBorderedSurface_dual.invol₀, ne₁ := h.isBorderedSurface_dual.ne₀ }
  have h1 := numCircles_double_add (a := dualEnd L) hb.invol₂ hb.invol₀ hb.ne₀
  have h2 := hb.isFlagSurface_double.card_eq_four_mul
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card] at h2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one]
  omega

end IsPushable

end NormalSurfaces.Knottedness.PatternedComplex

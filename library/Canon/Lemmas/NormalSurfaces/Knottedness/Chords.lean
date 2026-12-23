/-
Disjoint chords in regions and the exchange of two of them.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.NormalSurfaces.Pattern.FlagStep

/-!
# Chords in regions

The arcs of a pattern are disjoint chords of its regions. When two points of different chords face
one another, so that no chord parts them and their other ends lie on one side of the new chord
between them, the two chords may be exchanged for that one and the one between the other ends.

## Main definitions

* `PatternedComplex.IsChordSystem`, `PatternedComplex.Facing`.

## Main results

* `PatternedComplex.Facing.isChordSystem_repair`: the exchange gives disjoint chords again.
* `PatternedComplex.facing_of_empty`: points with nothing between them face one another.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function FlagMove

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- Disjoint chords of the regions, one at every point. -/
structure IsChordSystem (a : Perm (Point count)) : Prop where
  /-- A chord has two ends, seen from each other. -/
  arc_arc : ∀ p, a (a p) = p
  /-- A chord has two different ends. -/
  arc_ne : ∀ p, a p ≠ p
  /-- A chord stays in its region. -/
  sameRegion : ∀ p, C.SameRegion p.1 (a p).1
  /-- The chords of a region are disjoint. -/
  between : ∀ p q, Between p.place (a p).place q.place → Between p.place (a p).place (a q).place

/-- The two points face one another: no chord parts them, and the other ends of their chords are
on one side of a chord between them. -/
structure Facing (a : Perm (Point count)) (p q : Point count) : Prop where
  /-- The points are of one region. -/
  sameRegion : C.SameRegion p.1 q.1
  /-- The points differ. -/
  ne : p ≠ q
  /-- They are not joined already. -/
  arc_ne : a p ≠ q
  /-- No other chord parts them. -/
  sep : ∀ r, r ≠ p → r ≠ a p → r ≠ q → r ≠ a q →
    (Between r.place (a r).place p.place ↔ Between r.place (a r).place q.place)
  /-- The other ends are on one side. -/
  side : Between p.place q.place (a p).place ↔ Between p.place q.place (a q).place

/-- Swapping the first two of three points turns their cyclic order round. -/
theorem between_swap_iff {x y r : Point count} (hy : C.SameRegion x.1 y.1)
    (hr : C.SameRegion x.1 r.1) (hxy : x ≠ y) (hrx : r ≠ x) (hry : r ≠ y) :
    Between y.place x.place r.place ↔ ¬ Between x.place y.place r.place := by
  have hx : C.SameRegion x.1 x.1 := Perm.SameCycle.refl _ _
  have inj : ∀ {u v : Point count}, C.SameRegion x.1 u.1 → C.SameRegion x.1 v.1 → u ≠ v →
      rimPos x.1 u ≠ rimPos x.1 v := fun hu hv hne e => by
    have := (rimPlace_rimPos hu).symm.trans (e ▸ rimPlace_rimPos hv)
    exact hne (Point.ext_val (congrArg (fun z : Place count => z.1) this)
      (by simpa [Point.place] using congrArg (fun z : Place count => z.2.1) this))
  have := inj hx hy hxy
  have := inj hr hx hrx
  have := inj hr hy hry
  rw [between_place_iff hy hx hr, between_place_iff hx hy hr]
  omega

/-- Two pairs of points of a region part one another or do not, from both sides. -/
theorem between_pair_comm {x x' y y' : Point count} (hx : C.SameRegion x.1 x'.1)
    (hy : C.SameRegion x.1 y.1) (hy' : C.SameRegion x.1 y'.1) (h₁ : y ≠ x) (h₂ : y ≠ x')
    (h₃ : y' ≠ x) (h₄ : y' ≠ x') (h₅ : x ≠ x') (h₆ : y ≠ y')
    (h : Between x.place x'.place y.place ↔ Between x.place x'.place y'.place) :
    Between y.place y'.place x.place ↔ Between y.place y'.place x'.place := by
  have hself : C.SameRegion x.1 x.1 := Perm.SameCycle.refl _ _
  have inj : ∀ {u v : Point count}, C.SameRegion x.1 u.1 → C.SameRegion x.1 v.1 → u ≠ v →
      rimPos x.1 u ≠ rimPos x.1 v := fun hu hv hne e => by
    have := (rimPlace_rimPos hu).symm.trans (e ▸ rimPlace_rimPos hv)
    exact hne (Point.ext_val (congrArg (fun z : Place count => z.1) this)
      (by simpa [Point.place] using congrArg (fun z : Place count => z.2.1) this))
  have := inj hy hself h₁
  have := inj hy hx h₂
  have := inj hy' hself h₃
  have := inj hy' hx h₄
  have := inj hself hx h₅
  have := inj hy hy' h₆
  rw [between_place_iff hself hx hy, between_place_iff hself hx hy'] at h
  rw [between_place_iff hy hy' hself, between_place_iff hy hy' hx]
  omega

namespace IsChordSystem

variable {a : Perm (Point count)} (ha : IsChordSystem a)
include ha

/-- Both ends of a chord are on one side of another. -/
theorem between_arc_iff (r y : Point count) :
    Between r.place (a r).place (a y).place ↔ Between r.place (a r).place y.place :=
  ⟨fun h => by simpa [ha.arc_arc] using ha.between r (a y) h, ha.between r y⟩

end IsChordSystem

namespace Facing

variable {a : Perm (Point count)} {p q : Point count}

/-- Facing is symmetric. -/
theorem symm (ha : IsChordSystem a) (h : Facing a p q) : Facing a q p where
  sameRegion := h.sameRegion.symm
  ne := h.ne.symm
  arc_ne e := h.arc_ne (by rw [← e, ha.arc_arc])
  sep r h₁ h₂ h₃ h₄ := (h.sep r h₃ h₄ h₁ h₂).symm
  side := by
    have hap : a p ≠ p := ha.arc_ne p
    have haq : a q ≠ q := ha.arc_ne q
    have hqp : a q ≠ p := fun e => h.arc_ne (by rw [← e, ha.arc_arc])
    rw [between_swap_iff h.sameRegion (h.sameRegion.trans (ha.sameRegion q)) h.ne hqp haq,
      between_swap_iff h.sameRegion (ha.sameRegion p) h.ne hap h.arc_ne]
    exact not_congr h.side.symm

/-- **The exchange gives disjoint chords again.** -/
theorem isChordSystem_repair (ha : IsChordSystem a) (h : Facing a p q) :
    IsChordSystem (repair a p q) := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply ha.arc_arc ha.arc_ne h.ne
  set b := a p with hb
  set c := a q with hc
  have ab : a b = p := ha.arc_arc p
  have ac : a c = q := ha.arc_arc q
  have hpb : C.SameRegion p.1 b.1 := ha.sameRegion p
  have hpq := h.sameRegion
  have hpc : C.SameRegion p.1 c.1 := hpq.trans (ha.sameRegion q)
  have hbc : C.SameRegion b.1 c.1 := hpb.symm.trans hpc
  have n₁ : p ≠ b := (ha.arc_ne p).symm
  have n₂ : q ≠ c := (ha.arc_ne q).symm
  have n₃ : b ≠ q := h.arc_ne
  have n₄ : c ≠ p := fun e => h.arc_ne ((congrArg a e).symm.trans ac)
  have n₅ : b ≠ c := fun e => h.ne (a.injective e)
  -- the other chords part neither new one
  have old : ∀ {r : Point count}, r ≠ p → r ≠ b → r ≠ q → r ≠ c →
      (Between r.place (a r).place p.place ↔ Between r.place (a r).place q.place) ∧
      (Between r.place (a r).place b.place ↔ Between r.place (a r).place c.place) := by
    intro r r₁ r₂ r₃ r₄
    exact ⟨h.sep r r₁ r₂ r₃ r₄, by
      rw [hb, hc, ha.between_arc_iff, ha.between_arc_iff]
      exact h.sep r r₁ r₂ r₃ r₄⟩
  have other : ∀ {r : Point count}, r ≠ p → r ≠ b → r ≠ q → r ≠ c →
      a r ≠ p ∧ a r ≠ b ∧ a r ≠ q ∧ a r ≠ c := fun {r} r₁ r₂ r₃ r₄ =>
    ⟨fun e => r₂ (by rw [hb, ← e, ha.arc_arc]), fun e => r₁ (a.injective e),
      fun e => r₄ (by rw [hc, ← e, ha.arc_arc]), fun e => r₃ (a.injective e)⟩
  have side' : Between b.place c.place p.place ↔ Between b.place c.place q.place :=
    between_pair_comm hpq hpb hpc n₁.symm n₃ n₄ n₂.symm h.ne n₅ h.side
  -- a new chord seen from another
  have new : ∀ {x x' r : Point count}, C.SameRegion x.1 x'.1 → x ≠ x' → r ≠ x → r ≠ x' →
      a r ≠ x → a r ≠ x' →
      (Between r.place (a r).place x.place ↔ Between r.place (a r).place x'.place) →
      Between x.place x'.place r.place → Between x.place x'.place (a r).place := by
    intro x x' r hx hne h₁ h₂ h₃ h₄ hiff hb'
    have hr : C.SameRegion x.1 r.1 := hb'.sameRegion
    exact (between_pair_comm (ha.sameRegion r) hr.symm (hr.symm.trans hx) h₁.symm h₃.symm
      h₂.symm h₄.symm (ha.arc_ne r).symm hne hiff).1 hb'
  have hreg : ∀ x, C.SameRegion x.1 (repair a p q x).1 := fun x => by
    by_cases c₁ : x = p
    · subst c₁; rw [v1]; exact hpq
    by_cases c₂ : x = b
    · subst c₂; rw [v3]; exact hbc
    by_cases c₃ : x = q
    · subst c₃; rw [v2]; exact hpq.symm
    by_cases c₄ : x = c
    · subst c₄; rw [v4]; exact hbc.symm
    rw [repair_of_ne ha.arc_arc c₁ c₂ c₃ c₄]
    exact ha.sameRegion x
  refine ⟨repair_repair ha.arc_arc, repair_ne ha.arc_ne, hreg, fun x y hxy => ?_⟩
  by_cases ey : y = x
  · subst ey
    have hr := hreg y
    rw [between_place_iff (Perm.SameCycle.refl _ _) hr (Perm.SameCycle.refl _ _)] at hxy
    omega
  by_cases cy : y = repair a p q x
  · subst cy
    obtain ⟨j, -, hje, hj⟩ := hxy
    exact absurd hje (hj j le_rfl)
  by_cases x₁ : x = p
  · subst x₁
    rw [v1] at hxy cy ⊢
    by_cases y₁ : y = b
    · subst y₁; rw [v3]; exact h.side.1 hxy
    by_cases y₂ : y = c
    · subst y₂; rw [v4]; exact h.side.2 hxy
    obtain ⟨o₁, o₂, o₃, o₄⟩ := other ey y₁ cy y₂
    rw [repair_of_ne ha.arc_arc ey y₁ cy y₂]
    exact new hpq h.ne ey cy o₁ o₃ (old ey y₁ cy y₂).1 hxy
  by_cases x₂ : x = q
  · subst x₂
    rw [v2] at hxy cy ⊢
    have hs := (h.symm ha).side
    by_cases y₁ : y = b
    · subst y₁; rw [v3]; exact hs.2 hxy
    by_cases y₂ : y = c
    · subst y₂; rw [v4]; exact hs.1 hxy
    obtain ⟨o₁, o₂, o₃, o₄⟩ := other cy y₁ ey y₂
    rw [repair_of_ne ha.arc_arc cy y₁ ey y₂]
    exact new hpq.symm h.ne.symm ey cy o₃ o₁ (old cy y₁ ey y₂).1.symm hxy
  by_cases x₃ : x = b
  · subst x₃
    rw [v3] at hxy cy ⊢
    by_cases y₁ : y = p
    · subst y₁; rw [v1]; exact side'.1 hxy
    by_cases y₂ : y = q
    · subst y₂; rw [v2]; exact side'.2 hxy
    obtain ⟨o₁, o₂, o₃, o₄⟩ := other y₁ ey y₂ cy
    rw [repair_of_ne ha.arc_arc y₁ ey y₂ cy]
    exact new hbc n₅ ey cy o₂ o₄ (old y₁ ey y₂ cy).2 hxy
  by_cases x₄ : x = c
  · subst x₄
    rw [v4] at hxy cy ⊢
    have hs : Between c.place b.place p.place ↔ Between c.place b.place q.place := by
      rw [between_swap_iff hbc hpb.symm n₅ n₁ n₄.symm,
        between_swap_iff hbc (hpb.symm.trans hpq) n₅ n₃.symm n₂]
      exact not_congr side'
    by_cases y₁ : y = p
    · subst y₁; rw [v1]; exact hs.1 hxy
    by_cases y₂ : y = q
    · subst y₂; rw [v2]; exact hs.2 hxy
    obtain ⟨o₁, o₂, o₃, o₄⟩ := other y₁ cy y₂ ey
    rw [repair_of_ne ha.arc_arc y₁ cy y₂ ey]
    exact new hbc.symm n₅.symm ey cy o₄ o₂ (old y₁ cy y₂ ey).2.symm hxy
  rw [repair_of_ne ha.arc_arc x₁ x₃ x₂ x₄] at hxy ⊢
  by_cases y₁ : y = p
  · subst y₁; rw [v1]; exact (old x₁ x₃ x₂ x₄).1.1 hxy
  by_cases y₂ : y = q
  · subst y₂; rw [v2]; exact (old x₁ x₃ x₂ x₄).1.2 hxy
  by_cases y₃ : y = b
  · subst y₃; rw [v3]; exact (old x₁ x₃ x₂ x₄).2.1 hxy
  by_cases y₄ : y = c
  · subst y₄; rw [v4]; exact (old x₁ x₃ x₂ x₄).2.2 hxy
  rw [repair_of_ne ha.arc_arc y₁ y₃ y₂ y₄]
  exact ha.between x y hxy

end Facing

/-- Two points with nothing between them face one another. -/
theorem facing_of_empty {a : Perm (Point count)} (ha : IsChordSystem a) {p q : Point count}
    (hpq : C.SameRegion p.1 q.1) (hne : p ≠ q) (harc : a p ≠ q)
    (hempty : ∀ x : Point count, ¬ Between p.place q.place x.place) : Facing a p q where
  sameRegion := hpq
  ne := hne
  arc_ne := harc
  sep r r₁ r₂ r₃ r₄ := by
    by_cases hr : C.SameRegion p.1 r.1
    · exact between_pair_comm hpq hr (hr.trans (ha.sameRegion r)) r₁ r₃
        (fun e => r₂ (by rw [← e, ha.arc_arc])) (fun e => r₄ (by rw [← e, ha.arc_arc]))
        hne (ha.arc_ne r).symm (iff_of_false (hempty r) (hempty (a r)))
    · exact iff_of_false (fun h => hr h.sameRegion.symm)
        fun h => hr (hpq.trans h.sameRegion.symm)
  side := iff_of_false (hempty _) (hempty _)

end NormalSurfaces.Knottedness.PatternedComplex

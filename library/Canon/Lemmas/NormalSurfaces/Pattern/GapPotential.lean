/-
Gaps of the regions of a circle with coloured points.
-/
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Basic

/-!
# Gaps of non-crossing regions

Points on a circle, cut open to a line, are coloured by two colours and grouped into regions.
The regions of one colour do not cross one another or those of the other colour, and two points
of one colour lie in one region unless a region of the other colour separates them.  Across two
neighbouring points of different regions one function separates: it is constant on every region
and changes only between neighbours from these two regions.

## Main definitions

* `NormalSurfaces.Separates`: two points separate two others.
* `NormalSurfaces.IsRegionPair`: the regions of the two colours.

## Main results

* `NormalSurfaces.IsRegionPair.exists_potential`: the separating function.
-/

namespace NormalSurfaces

variable {α : Type*} [LinearOrder α]

/-- The point `x` lies strictly between `a` and `b`. -/
def StrictlyBetween (a b x : α) : Prop :=
  a < x ∧ x < b ∨ b < x ∧ x < a

/-- The points `a` and `b` separate `x` from `y`. -/
def Separates (a b x y : α) : Prop :=
  x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ ¬(StrictlyBetween a b x ↔ StrictlyBetween a b y)

/-- Two points are separated in either order. -/
theorem Separates.symm {a b x y : α} (h : Separates a b x y) : Separates a b y x :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, fun e => h.2.2.2.2 e.symm⟩

/-- If two points are separated, one of them is separated from any third point that is neither
of the separating ones. -/
theorem Separates.or_of_ne {a b x y z : α} (h : Separates a b x y) (ha : z ≠ a) (hb : z ≠ b) :
    Separates a b x z ∨ Separates a b z y := by
  by_cases e : StrictlyBetween a b x ↔ StrictlyBetween a b z
  · exact Or.inr ⟨ha, hb, h.2.2.1, h.2.2.2.1, fun e' => h.2.2.2.2 (e.trans e')⟩
  · exact Or.inl ⟨h.1, h.2.1, ha, hb, e⟩

/-- The regions `r` of the points coloured by `c`: a region has one colour, no two regions cross,
and points of one colour in different regions are separated by a region of the other colour. -/
structure IsRegionPair (c : α → Bool) (r : Setoid α) : Prop where
  /-- A region has one colour. -/
  colour_eq : ∀ {x y}, r x y → c x = c y
  /-- No two regions cross. -/
  not_separates : ∀ {a b x y}, r a b → r x y → ¬ r a x → ¬ Separates a b x y
  /-- Different regions of one colour are separated by the other colour. -/
  exists_separates : ∀ {x y}, c x = c y → ¬ r x y → ∃ a b, r a b ∧ c a ≠ c x ∧ Separates a b x y

namespace IsRegionPair

variable {c : α → Bool} {r : Setoid α}

/-- Neighbours of one colour lie in one region. -/
theorem rel_of_not_separates (h : IsRegionPair c r) {x y : α} (hc : c x = c y)
    (hn : ∀ a b, ¬ Separates a b x y) : r x y :=
  of_not_not fun hr => let ⟨a, b, _, _, hs⟩ := h.exists_separates hc hr; hn a b hs

/-- **The separating function** of two neighbouring points `u` and `w` of different regions. -/
theorem exists_potential (h : IsRegionPair c r) {Adj : α → α → Prop}
    (hadj : ∀ {x y}, Adj x y → ∀ a b, ¬ Separates a b x y) {u w : α} (huw : Adj u w)
    (hr : ¬ r u w) :
    ∃ p : α → Prop, ¬ p u ∧ p w ∧ (∀ x y, r x y → (p x ↔ p y)) ∧
      ∀ x y, Adj x y → ¬(p x ↔ p y) → r x u ∧ r y w ∨ r y u ∧ r x w := by
  refine ⟨fun x => ¬ r x u ∧ ∀ a b, r a u → r b u → ¬ Separates a b w x,
    fun hp => hp.1 (Setoid.refl' r u),
    ⟨fun e => hr (Setoid.symm' r e), fun a b _ _ hs => hs.2.2.2.2 Iff.rfl⟩, ?_, ?_⟩
  · have key : ∀ {x y}, r x y → (¬ r x u ∧ ∀ a b, r a u → r b u → ¬ Separates a b w x) →
        ¬ r y u ∧ ∀ a b, r a u → r b u → ¬ Separates a b w y := by
      intro x y hxy hp
      refine ⟨fun e => hp.1 (Setoid.trans' r hxy e), fun a b ha hb hs => ?_⟩
      have hxa : x ≠ a := fun e => hp.1 (e ▸ ha)
      have hxb : x ≠ b := fun e => hp.1 (e ▸ hb)
      rcases hs.or_of_ne hxa hxb with hs' | hs'
      · exact hp.2 a b ha hb hs'
      · exact h.not_separates (Setoid.trans' r ha (Setoid.symm' r hb)) hxy
          (fun e => hp.1 (Setoid.trans' r (Setoid.symm' r e) ha)) hs'
    exact fun x y hxy => ⟨key hxy, key (Setoid.symm' r hxy)⟩
  · have step : ∀ {x y}, Adj x y ∨ Adj y x →
        (¬ r x u ∧ ∀ a b, r a u → r b u → ¬ Separates a b w x) →
        ¬(¬ r y u ∧ ∀ a b, r a u → r b u → ¬ Separates a b w y) → r y u ∧ r x w := by
      intro x y hxy hp hq
      have hn : ∀ a b, ¬ Separates a b x y := fun a b hs => hxy.elim
        (fun e => hadj e a b hs) fun e => hadj e a b hs.symm
      have hy : r y u := by
        by_contra hy
        refine hq ⟨hy, fun a b ha hb hs => ?_⟩
        have hxa : x ≠ a := fun e => hp.1 (e ▸ ha)
        have hxb : x ≠ b := fun e => hp.1 (e ▸ hb)
        exact (hs.or_of_ne hxa hxb).elim (hp.2 a b ha hb) (hn a b)
      refine ⟨hy, ?_⟩
      by_contra hxw
      have hcu : c x ≠ c u := fun e => hp.1 (Setoid.trans' r
        (h.rel_of_not_separates (e.trans (h.colour_eq hy).symm) hn) hy)
      have hcw : c w ≠ c u := fun e => hr (h.rel_of_not_separates e.symm (hadj huw))
      have hc : c x = c w := by
        revert hcu hcw
        cases c x <;> cases c w <;> cases c u <;> simp
      obtain ⟨a, b, hab, hca, hs⟩ := h.exists_separates hc hxw
      by_cases hau : r a u
      · exact hp.2 a b hau (Setoid.trans' r (Setoid.symm' r hab) hau) hs.symm
      have hbu : ¬ r b u := fun e => hau (Setoid.trans' r hab e)
      have hya : y ≠ a := fun e => hau (e ▸ hy)
      have hyb : y ≠ b := fun e => hbu (e ▸ hy)
      rcases hs.or_of_ne hya hyb with hs' | hs'
      · exact hn a b hs'
      · have hua : u ≠ a := fun e => hau (e ▸ Setoid.refl' r u)
        have hub : u ≠ b := fun e => hbu (e ▸ Setoid.refl' r u)
        rcases hs'.or_of_ne hua hub with hs'' | hs''
        · exact h.not_separates hab hy (fun e => hau (Setoid.trans' r e hy)) hs''
        · exact hadj huw a b hs''
    intro x y hxy hne
    by_cases hx : ¬ r x u ∧ ∀ a b, r a u → r b u → ¬ Separates a b w x
    · exact Or.inr (step (Or.inl hxy) hx fun hy => hne ⟨fun _ => hy, fun _ => hx⟩)
    · by_cases hy : ¬ r y u ∧ ∀ a b, r a u → r b u → ¬ Separates a b w y
      · exact Or.inl (step (Or.inr hxy) hy hx)
      · exact absurd ⟨fun e => absurd e hx, fun e => absurd e hy⟩ hne

end IsRegionPair

end NormalSurfaces

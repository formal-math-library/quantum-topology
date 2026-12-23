/-
The boundary of a prism as a combinatorial map.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The boundary of a prism

The boundary sphere of the product of a polygon with an interval, with a square over every side.

## Main definitions

* `TuraevViro.prism`: the combinatorial map of the boundary of a prism.

## Main results

* `TuraevViro.hasGenus_prism`: it is a sphere.
-/

open Function Equiv.Perm

namespace Equiv.Perm

variable {α β : Type*} [Finite α]

/-- A map that carries one permutation into another carries cycles into cycles. -/
theorem SameCycle.map_of_semiconj {σ : Perm α} {τ : Perm β} {g : α → β}
    (h : ∀ x, τ (g x) = g (σ x)) {x y : α} (hxy : σ.SameCycle x y) : τ.SameCycle (g x) (g y) :=
  (congrFun (CombinatorialMapB.apply_eq_of_sameCycle (g := fun x => τ.SameCycle (g x))
    (fun x => funext fun z => propext (by rw [← h, sameCycle_apply_left])) hxy) (g y)).mpr
      (.refl _ _)

/-- An invariant function whose values have representatives names the cycles. -/
theorem apply_eq_iff_sameCycle {σ : Perm α} {f : α → β} (s : β → α) (hf : ∀ a, f (σ a) = f a)
    (hs : ∀ a, σ.SameCycle (s (f a)) a) (a b : α) : f a = f b ↔ σ.SameCycle a b :=
  ⟨fun h => (hs a).symm.trans (h ▸ hs b), CombinatorialMapB.apply_eq_of_sameCycle hf⟩

end Equiv.Perm

namespace TuraevViro

/-- The kinds of darts on the boundary of a prism, one of each for every side of the polygon. A
dart has its face on the left, seen from outside. -/
inductive PrismDart
  /-- Along the side at the bottom, backwards, with the polygon at the bottom on its left. -/
  | bottom
  /-- Along the side at the top, with the polygon at the top on its left. -/
  | top
  /-- Along the side at the bottom, with the square over the side on its left. -/
  | lower
  /-- Along the side at the top, backwards, with the square over the side on its left. -/
  | upper
  /-- Upwards where the side starts. -/
  | up
  /-- Downwards where the side starts. -/
  | down
  deriving DecidableEq

/-- There are six kinds of darts. -/
instance : Fintype PrismDart where
  elems := {.bottom, .top, .lower, .upper, .up, .down}
  complete := by rintro ⟨⟩ <;> decide

/-- The other dart of the same edge. -/
def PrismDart.flip : PrismDart → PrismDart
  | bottom => lower
  | lower => bottom
  | top => upper
  | upper => top
  | up => down
  | down => up

variable {X : Type*} (next : Equiv.Perm X)

/-- The darts that follow each other around the vertices of a prism. -/
def prismRot : Equiv.Perm (PrismDart × X) where
  toFun
    | (.bottom, x) => (.lower, next x)
    | (.lower, x) => (.up, x)
    | (.up, x) => (.bottom, next.symm x)
    | (.top, x) => (.upper, next.symm x)
    | (.upper, x) => (.down, next x)
    | (.down, x) => (.top, x)
  invFun
    | (.lower, x) => (.bottom, next.symm x)
    | (.up, x) => (.lower, x)
    | (.bottom, x) => (.up, next x)
    | (.upper, x) => (.top, next x)
    | (.down, x) => (.upper, next.symm x)
    | (.top, x) => (.down, x)
  left_inv := by rintro ⟨_ | _ | _ | _ | _ | _, x⟩ <;> simp
  right_inv := by rintro ⟨_ | _ | _ | _ | _ | _, x⟩ <;> simp

variable (X) in
/-- The two darts of every edge of a prism. -/
def prismFlip : Equiv.Perm (PrismDart × X) :=
  Involutive.toPerm (fun d => (d.1.flip, d.2)) (by rintro ⟨_ | _ | _ | _ | _ | _, x⟩ <;> rfl)

/-- The vertex at which a dart of a prism starts, at the bottom (`false`) or at the top. -/
def prismVert : PrismDart × X → X × Bool
  | (.bottom, x) => (next x, false)
  | (.lower, x) => (x, false)
  | (.up, x) => (x, false)
  | (.top, x) => (x, true)
  | (.upper, x) => (next x, true)
  | (.down, x) => (x, true)

/-- The edge of a dart of a prism, at the bottom or at the top or vertical. -/
def prismEdge : PrismDart × X → X × Bool ⊕ X
  | (.bottom, x) => .inl (x, false)
  | (.lower, x) => .inl (x, false)
  | (.up, x) => .inr x
  | (.top, x) => .inl (x, true)
  | (.upper, x) => .inl (x, true)
  | (.down, x) => .inr x

/-- The face of a dart of a prism, at the bottom or at the top or the square over a side. -/
def prismFace : PrismDart × X → Bool ⊕ X
  | (.bottom, _) => .inl false
  | (.lower, x) => .inr x
  | (.up, x) => .inr (next.symm x)
  | (.top, _) => .inl true
  | (.upper, x) => .inr x
  | (.down, x) => .inr x

variable {next}

theorem prismVert_eq_iff [Finite X] (d d' : PrismDart × X) :
    prismVert next d = prismVert next d' ↔ (prismRot next).SameCycle d d' := by
  refine apply_eq_iff_sameCycle (fun v => (cond v.2 .top .lower, v.1)) ?_ ?_ d d'
  · rintro ⟨_ | _ | _ | _ | _ | _, x⟩
    · rfl
    · exact congrArg (·, true) (next.apply_symm_apply x)
    · rfl
    · rfl
    · exact congrArg (·, false) (next.apply_symm_apply x)
    · rfl
  · rintro ⟨_ | _ | _ | _ | _ | _, x⟩
    · exact sameCycle_apply_left.2 (.refl _ (PrismDart.bottom, x))
    · exact .refl _ _
    · exact .refl _ _
    · exact sameCycle_apply_left.2 (sameCycle_apply_left.2 (.refl _ (PrismDart.upper, x)))
    · exact sameCycle_apply_right.2 (.refl _ (PrismDart.lower, x))
    · exact sameCycle_apply_left.2 (.refl _ (PrismDart.down, x))

theorem prismFace_eq_iff [Finite X] [Nonempty X] (h : ∀ x y, next.SameCycle x y)
    (d d' : PrismDart × X) :
    prismFace next d = prismFace next d' ↔
      ((prismRot next)⁻¹ * prismFlip X).SameCycle d d' := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine apply_eq_iff_sameCycle
    (Sum.elim (fun b => (cond b .top .bottom, x₀)) fun x => (.lower, x)) ?_ ?_ d d'
  · rintro ⟨_ | _ | _ | _ | _ | _, x⟩
    · rfl
    · rfl
    · exact congrArg Sum.inr (next.symm_apply_apply x)
    · rfl
    · rfl
    · rfl
  · rintro ⟨_ | _ | _ | _ | _ | _, x⟩
    · exact SameCycle.map_of_semiconj (σ := next⁻¹) (g := (PrismDart.bottom, ·)) (fun _ => rfl)
        (sameCycle_inv.2 (h x₀ x))
    · exact SameCycle.map_of_semiconj (g := (PrismDart.top, ·)) (fun _ => rfl) (h x₀ x)
    · exact .refl _ _
    · exact sameCycle_apply_left.2 (sameCycle_apply_left.2 (.refl _ (PrismDart.upper, x)))
    · exact sameCycle_apply_left.2 (sameCycle_apply_left.2 (sameCycle_apply_left.2
        (.refl _ (PrismDart.up, x))))
    · exact sameCycle_apply_left.2 (.refl _ (PrismDart.down, x))

variable (next) in
/-- The boundary of the prism over a polygon, whose sides follow each other by the permutation
`next`. -/
def prism [Finite X] [Nonempty X] (h : ∀ x y, next.SameCycle x y) :
    CombinatorialMapB (PrismDart × X) (X × Bool) (X × Bool ⊕ X) (Bool ⊕ X) where
  rot := prismRot next
  flip := prismFlip X
  vert := prismVert next
  edge := prismEdge
  face := prismFace next
  flip_flip := by rintro ⟨_ | _ | _ | _ | _ | _, x⟩ <;> rfl
  flip_ne := by rintro ⟨_ | _ | _ | _ | _ | _, x⟩ <;> nofun
  vert_surjective := by
    rintro ⟨x, _ | _⟩
    exacts [⟨(.lower, x), rfl⟩, ⟨(.top, x), rfl⟩]
  edge_surjective := by
    rintro (⟨x, _ | _⟩ | x)
    exacts [⟨(.lower, x), rfl⟩, ⟨(.top, x), rfl⟩, ⟨(.up, x), rfl⟩]
  face_surjective := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rintro ((_ | _) | x)
    exacts [⟨(.bottom, x₀), rfl⟩, ⟨(.top, x₀), rfl⟩, ⟨(.lower, x), rfl⟩]
  vert_eq_iff := prismVert_eq_iff
  edge_eq_iff := by
    rintro ⟨_ | _ | _ | _ | _ | _, x⟩ ⟨_ | _ | _ | _ | _ | _, y⟩ <;>
      simp [prismEdge, prismFlip, PrismDart.flip, eq_comm]
  face_eq_iff := prismFace_eq_iff h

/-- The boundary of a prism is a sphere. -/
theorem hasGenus_prism [Finite X] [Nonempty X] (h : ∀ x y, next.SameCycle x y) :
    (prism next h).HasGenus 0 := by
  refine ⟨⟨.lower, Classical.arbitrary X⟩, ?_, ?_⟩
  · let G := Subgroup.closure {(prism next h).rot, (prism next h).flip}
    have hrot : (prism next h).rot ∈ G := Subgroup.subset_closure (.inl rfl)
    have hflip : (prism next h).flip ∈ G := Subgroup.subset_closure (.inr rfl)
    have key : ∀ d : PrismDart × X, ∃ s ∈ G, s (.lower, d.2) = d := by
      rintro ⟨_ | _ | _ | _ | _ | _, x⟩
      · exact ⟨_, hflip, rfl⟩
      · exact ⟨_, G.mul_mem hrot (G.mul_mem hflip hrot), rfl⟩
      · exact ⟨_, G.one_mem, rfl⟩
      · exact ⟨_, G.mul_mem hflip (G.mul_mem hrot (G.mul_mem hflip hrot)), rfl⟩
      · exact ⟨_, hrot, rfl⟩
      · exact ⟨_, G.mul_mem hflip hrot, rfl⟩
    intro d d'
    obtain ⟨s, hs, hd⟩ := key d
    obtain ⟨t, ht, hd'⟩ := key d'
    obtain ⟨i, hi⟩ := SameCycle.map_of_semiconj (τ := (prism next h).rot * (prism next h).flip)
      (g := (PrismDart.lower, ·)) (fun _ => rfl) (h d.2 d'.2)
    refine ⟨t * ((prism next h).rot * (prism next h).flip) ^ i * s⁻¹,
      G.mul_mem (G.mul_mem ht (G.zpow_mem (G.mul_mem hrot hflip) i)) (G.inv_mem hs), ?_⟩
    rw [mul_apply, mul_apply, inv_eq_iff_eq.2 hd.symm, hi, hd']
  · have := Fintype.ofFinite X
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool]
    push_cast
    ring

end TuraevViro

/-
Sides of closed walls on the sphere at infinity of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.VisualSphere.Estimates

/-!
# Wall sides on the sphere at infinity

A wall on the sphere at infinity is given by one of its two sides: an open set `U` that is the
interior of its closure, such that the exterior of `U` is not empty and the frontier of `U` is
connected. The exterior is then a side with the same frontier and with exterior `U`.

* `SurfaceSubgroups.Walls.IsWallSide`: the condition on a side, with its exterior `outside`.
* `SurfaceSubgroups.Walls.inter_frontier_nonempty_of_crosses`: the frontiers of crossing walls
  meet.
* `SurfaceSubgroups.Walls.exists_side_dist_le`: a wall of small diameter has a side whose
  complement is small.
* `SurfaceSubgroups.Walls.IsBigFrom`: the complement of the side looks small from a point.
-/

open Set Metric Topology

namespace SurfaceSubgroups.Walls

open Hyperbolic

variable {U V : Set IdealSphere}

/-- The exterior of a set of the sphere at infinity. -/
def outside (U : Set IdealSphere) : Set IdealSphere :=
  (closure U)ᶜ

/-- An open side of a wall: a regular open set with non-empty exterior and connected frontier. -/
structure IsWallSide (U : Set IdealSphere) : Prop where
  isOpen : IsOpen U
  nonempty : U.Nonempty
  outside_nonempty : (outside U).Nonempty
  interior_closure : interior (closure U) = U
  isPreconnected_frontier : IsPreconnected (frontier U)

/-- The exterior is open. -/
theorem isOpen_outside (U : Set IdealSphere) : IsOpen (outside U) :=
  isClosed_closure.isOpen_compl

/-- A set and its exterior are disjoint. -/
theorem disjoint_outside (U : Set IdealSphere) : Disjoint U (outside U) :=
  disjoint_compl_right.mono_left subset_closure

/-- Exteriors reverse inclusion. -/
theorem outside_subset_outside (h : U ⊆ V) : outside V ⊆ outside U :=
  compl_subset_compl.2 (closure_mono h)

/-- An open set lies in the exterior of the sets disjoint from it. -/
theorem subset_outside_of_disjoint (hU : IsOpen U) (h : Disjoint U V) : U ⊆ outside V :=
  fun _ hx hx' => Set.disjoint_left.1 (h.closure_right hU) hx hx'

namespace IsWallSide

/-- The closure of the exterior is the complement of the side. -/
theorem closure_outside (h : IsWallSide U) : closure (outside U) = Uᶜ := by
  rw [outside, closure_compl, h.interior_closure]

/-- The exterior of the exterior is the side. -/
theorem outside_outside (h : IsWallSide U) : outside (outside U) = U := by
  rw [outside, h.closure_outside, compl_compl]

/-- The exterior of a side has the same frontier. -/
theorem frontier_outside (h : IsWallSide U) : frontier (outside U) = frontier U := by
  have : interior (outside U) = outside U := (isOpen_outside U).interior_eq
  rw [frontier, frontier, this, h.closure_outside, h.isOpen.interior_eq, outside, sdiff_compl,
    inter_comm]
  rfl

/-- The exterior of a side is a side. -/
theorem outside (h : IsWallSide U) : IsWallSide (outside U) where
  isOpen := isOpen_outside U
  nonempty := h.outside_nonempty
  outside_nonempty := by rw [h.outside_outside]; exact h.nonempty
  interior_closure := by rw [h.closure_outside, interior_compl]; rfl
  isPreconnected_frontier := by rw [h.frontier_outside]; exact h.isPreconnected_frontier

/-- The complement of the frontier consists of the two sides. -/
theorem compl_frontier (h : IsWallSide U) :
    (frontier U)ᶜ = U ∪ Walls.outside U := by
  rw [frontier, h.isOpen.interior_eq, compl_sdiff, Walls.outside]

/-- The frontier of a side is not empty. -/
theorem frontier_nonempty (h : IsWallSide U) : (frontier U).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨x, hx⟩ := h.outside_nonempty
  have hsub := isPreconnected_univ_idealSphere.subset_left_of_subset_union h.isOpen
    (isOpen_outside U) (disjoint_outside U)
    (by rw [← h.compl_frontier, hne, compl_empty])
    (by rw [univ_inter]; exact h.nonempty)
  exact Set.disjoint_left.1 (disjoint_outside U) (hsub (mem_univ x)) hx

/-- A side does not lie in its exterior. -/
theorem not_subset_outside (h : IsWallSide U) : ¬U ⊆ Walls.outside U := by
  obtain ⟨x, hx⟩ := h.nonempty
  exact fun hs => Set.disjoint_left.1 (disjoint_outside U) hx (hs hx)

/-- The image of a side under a homeomorphism of the sphere is a side. -/
theorem image (h : IsWallSide U) (f : IdealSphere ≃ₜ IdealSphere) : IsWallSide (f '' U) where
  isOpen := f.isOpenMap _ h.isOpen
  nonempty := h.nonempty.image _
  outside_nonempty := by
    rw [Walls.outside, ← f.image_closure, ← f.image_compl]
    exact h.outside_nonempty.image _
  interior_closure := by rw [← f.image_closure, ← f.image_interior, h.interior_closure]
  isPreconnected_frontier := by
    rw [← f.image_frontier]
    exact h.isPreconnected_frontier.image _ f.continuous.continuousOn

end IsWallSide

/-- Taking exteriors commutes with homeomorphisms of the sphere. -/
theorem image_outside (f : IdealSphere ≃ₜ IdealSphere) (U : Set IdealSphere) :
    f '' outside U = outside (f '' U) := by
  rw [outside, outside, f.image_compl, f.image_closure]

/-- Two disjoint open sets whose union has complement `C` are sides of a wall with frontier `C`
when `C` is connected and lies in both closures. -/
theorem isWallSide_of_disjoint {U V C : Set IdealSphere} (hU : IsOpen U) (hV : IsOpen V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) (hUV : Disjoint U V) (hC : (U ∪ V)ᶜ = C)
    (hCU : C ⊆ closure U) (hCV : C ⊆ closure V) (hconn : IsPreconnected C) :
    IsWallSide U ∧ outside U = V ∧ frontier U = C := by
  have hVout : V ⊆ (closure U)ᶜ := subset_outside_of_disjoint hV hUV.symm
  have hclU : closure U = Vᶜ := by
    refine subset_antisymm (fun x hx hx' => hVout hx' hx) fun x hx => ?_
    by_cases hxU : x ∈ U
    · exact subset_closure hxU
    · exact hCU (hC ▸ fun h => h.elim hxU hx)
  have hclV : closure V = Uᶜ := by
    refine subset_antisymm (fun x hx hx' =>
      subset_outside_of_disjoint hU hUV hx' hx) fun x hx => ?_
    by_cases hxV : x ∈ V
    · exact subset_closure hxV
    · exact hCV (hC ▸ fun h => h.elim hx hxV)
  have hfr : frontier U = C := by
    rw [frontier, hU.interior_eq, hclU, ← hC, compl_union, sdiff_eq, inter_comm]
  have hout : outside U = V := by rw [outside, hclU, compl_compl]
  refine ⟨⟨hU, hUne, hout.symm ▸ hVne, ?_, hfr.symm ▸ hconn⟩, hout, hfr⟩
  rw [hclU, interior_compl, hclV, compl_compl]

/-- If the frontier of each of two sides lies in the other side, their exteriors are disjoint. -/
theorem disjoint_outside_of_frontier_subset (hU : IsWallSide U) (hV : IsWallSide V)
    (h₁ : frontier U ⊆ V) (h₂ : frontier V ⊆ U) : Disjoint (outside U) (outside V) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hopen := (isOpen_outside U).inter (isOpen_outside V)
  have hclosed : IsClosed (outside U ∩ outside V) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxU : x ∉ U := by
      have := closure_mono inter_subset_left hx
      rwa [hU.closure_outside] at this
    have hxV : x ∉ V := by
      have := closure_mono inter_subset_right hx
      rwa [hV.closure_outside] at this
    have hxU' : x ∉ frontier U := fun h => hxV (h₁ h)
    have hxV' : x ∉ frontier V := fun h => hxU (h₂ h)
    rw [← mem_compl_iff, hU.compl_frontier] at hxU'
    rw [← mem_compl_iff, hV.compl_frontier] at hxV'
    exact ⟨hxU'.resolve_left hxU, hxV'.resolve_left hxV⟩
  have : PreconnectedSpace IdealSphere := ⟨isPreconnected_univ_idealSphere⟩
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · exact hne h
  · obtain ⟨x, hx⟩ := hU.nonempty
    have : x ∈ outside U ∩ outside V := h ▸ mem_univ x
    exact Set.disjoint_left.1 (disjoint_outside U) hx this.1

/-- The frontiers of two crossing walls meet. -/
theorem inter_frontier_nonempty_of_crosses (hU : IsWallSide U) (hV : IsWallSide V)
    (h₁ : ¬U ⊆ V) (h₂ : ¬U ⊆ outside V) (h₃ : ¬outside U ⊆ V)
    (h₄ : ¬outside U ⊆ outside V) : (frontier U ∩ frontier V).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
  have key : ∀ {A B : Set IdealSphere}, IsWallSide A → IsWallSide B → frontier A ⊆ B →
      frontier B ⊆ A → outside A ⊆ B := fun hA hB k₁ k₂ => by
    have := subset_outside_of_disjoint (isOpen_outside _)
      (disjoint_outside_of_frontier_subset hA hB k₁ k₂)
    rwa [hB.outside_outside] at this
  have hA : frontier U ⊆ V ∨ frontier U ⊆ outside V :=
    hU.isPreconnected_frontier.subset_or_subset hV.isOpen (isOpen_outside V) (disjoint_outside V)
      (by rw [← hV.compl_frontier]; exact hne.subset_compl_right)
  have hB : frontier V ⊆ U ∨ frontier V ⊆ outside U :=
    hV.isPreconnected_frontier.subset_or_subset hU.isOpen (isOpen_outside U) (disjoint_outside U)
      (by rw [← hU.compl_frontier]; exact hne.subset_compl_left)
  rcases hA with a | a <;> rcases hB with b | b
  · exact h₃ (key hU hV a b)
  · refine h₁ ?_
    have := key hU.outside hV (hU.frontier_outside.symm ▸ a) b
    rwa [hU.outside_outside] at this
  · exact h₄ (key hU hV.outside a (hV.frontier_outside.symm ▸ b))
  · refine h₂ ?_
    have := key hU.outside hV.outside (hU.frontier_outside.symm ▸ a)
      (hV.frontier_outside.symm ▸ b)
    rwa [hU.outside_outside] at this

/-- A wall with frontier of diameter at most `r` has a side whose complement has diameter at most
`2 r`. -/
theorem exists_side_dist_le (hU : IsWallSide U) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ frontier U, ∀ b ∈ frontier U, dist a b ≤ r) :
    ∃ W ∈ ({U, outside U} : Set (Set IdealSphere)),
      ∀ a ∉ W, ∀ b ∉ W, dist a b ≤ 2 * r := by
  obtain ⟨a₀, ha₀⟩ := hU.frontier_nonempty
  have hsub : {b : IdealSphere | r < dist a₀ b} ⊆ U ∪ outside U := by
    rw [← hU.compl_frontier]
    exact fun b hb hb' => absurd (h a₀ ha₀ b hb') (not_le.2 hb)
  rcases (isPreconnected_setOf_lt_dist a₀ hr).subset_or_subset hU.isOpen (isOpen_outside U)
    (disjoint_outside U) hsub with hs | hs
  · refine ⟨U, Or.inl rfl, fun a ha b hb => ?_⟩
    have hb' : dist a₀ b ≤ r := not_lt.1 fun h' => hb (hs h')
    have ha' : dist a₀ a ≤ r := not_lt.1 fun h' => ha (hs h')
    linarith [dist_triangle_left a b a₀]
  · refine ⟨outside U, Or.inr rfl, fun a ha b hb => ?_⟩
    have hb' : dist a₀ b ≤ r := not_lt.1 fun h' => hb (hs h')
    have ha' : dist a₀ a ≤ r := not_lt.1 fun h' => ha (hs h')
    linarith [dist_triangle_left a b a₀]

/-- Seen from `x` the complement of the side has visual diameter less than one half. -/
def IsBigFrom (x : UpperHalfSpace) (U : Set IdealSphere) : Prop :=
  ∀ a ∉ U, ∀ b ∉ U, visualDist x a b < 1 / 2

/-- Two sides that are big from one point meet, so neither lies in the exterior of the other. -/
theorem IsBigFrom.not_subset_outside {x : UpperHalfSpace} (hU : IsBigFrom x U)
    (hV : IsBigFrom x V) : ¬U ⊆ outside V := fun h => by
  obtain ⟨p, hp, hp'⟩ := exists_notMem_of_visualDist_lt x (A := Uᶜ) (B := Vᶜ)
    (fun a ha b hb => hU a ha b hb) (fun a ha b hb => hV a ha b hb)
  exact Set.disjoint_left.1 (disjoint_outside V) (not_not.1 hp') (h (not_not.1 hp))

/-- Isometries carry big sides to big sides. -/
theorem isBigFrom_image {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} {x : UpperHalfSpace} :
    IsBigFrom (g x) (idealHomeo g '' U) ↔ IsBigFrom x U := by
  constructor
  · intro h a ha b hb
    rw [← visualDist_idealMap g]
    exact h _ (fun h' => ha ((idealHomeo g).injective.mem_set_image.1 h')) _
      (fun h' => hb ((idealHomeo g).injective.mem_set_image.1 h'))
  · intro h a ha b hb
    obtain ⟨a', rfl⟩ := (idealHomeo g).surjective a
    obtain ⟨b', rfl⟩ := (idealHomeo g).surjective b
    rw [idealHomeo_apply, idealHomeo_apply, visualDist_idealMap]
    exact h _ (fun h' => ha (mem_image_of_mem _ h')) _ (fun h' => hb (mem_image_of_mem _ h'))

end SurfaceSubgroups.Walls

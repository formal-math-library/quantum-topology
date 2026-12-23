/-
Cochains of complexes with steady bridges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups

/-!
# Cochains with steady bridges

Across an edge at one glued region a crossing has the value of that region, and at an edge without
one the value one. When the bridges are steady and the corners capped a vertex is a corner without
glued region, a pair of corners at one glued region, or the corners round a bridge, so a cochain
is given by values of crossing regions with potentials along the bridges.

## Main definitions

* `PatternedComplex.BridgeValues`: values of regions and potentials along bridges.
* `PatternedComplex.BridgeValues.cochain`: the cochain they give.

## Main results

* `PatternedComplex.BridgeValues.crossing_cochain`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {H : Type*} [Group H]

/-- The crossing of an edge between two regions off the gluing in one cell is trivial. -/
theorem Cochain.crossing_eq_one (c : C.Cochain H) {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hf : C.kind (C.flip d) ≠ .glued) : C.crossing c.corner d = 1 := by
  rw [← c.edge_corner d hd, boundaryMate_eq_flip hd hf, mul_inv_cancel]

/-- Beside one glued region a crossing is the crossing of that region. -/
theorem Cochain.crossing_eq_cross (c : C.Cochain H) {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hf : C.kind (C.flip d) = .glued) (he : C.kind (C.flip (C.glue (C.flip d))) ≠ .glued) :
    C.crossing c.corner d = c.cross (C.flip d) := by
  rw [← c.edge_corner d hd, c.edge_step _ hf, boundaryMate_eq_flip_glue hd hf he,
    mul_inv_cancel_right]

/-- With steady bridges a crossing beside a glued region is that of the region. -/
theorem Cochain.crossing_eq_cross_of_steady (c : C.Cochain H) (hs : C.HasSteadyBridges)
    {d : Fin C.size} (hd : C.kind d ≠ .glued) (hf : C.kind (C.flip d) = .glued) :
    C.crossing c.corner d = c.cross (C.flip d) :=
  c.crossing_eq_cross hd hf (by rw [hs _ hf, C.flip_flip]; exact hd)

variable (C) in
/-- Values in a group of crossing the glued regions with potentials along the bridges. -/
structure BridgeValues (H : Type*) [Group H] where
  /-- The value of crossing the region of a dart. -/
  cross : Fin C.size → H
  /-- The potential along a bridge. -/
  bridge : Fin C.size → H
  /-- A region has one value. -/
  cross_next : ∀ d, cross (C.next d) = cross d
  /-- Crossing back inverts. -/
  cross_glue : ∀ d, C.kind d = .glued → cross (C.glue d) * cross d = 1
  /-- Along a bridge the potential changes by the regions crossed. -/
  bridge_step : ∀ d, C.IsBridge d → bridge d = cross d * bridge (C.flip (C.glue d))

namespace BridgeValues

variable (v : C.BridgeValues H)

open scoped Classical in
/-- The potential along every edge. -/
noncomputable def edge (d : Fin C.size) : H :=
  if C.IsBridge d then v.bridge d else if C.kind d = .glued then v.cross d else 1

/-- The potential at a single glued region of a corner, one at the smaller of a pair. -/
noncomputable def single (d : Fin C.size) : H :=
  if d < C.next (C.glue d) then v.cross d else 1

open scoped Classical in
/-- The potential at a corner: that of its bridge, else of its glued region. -/
noncomputable def corner (d : Fin C.size) : H :=
  if C.IsBridge d then v.edge (C.flip d)
  else if C.IsBridge (C.rot d) then v.edge (C.flip (C.rot d))
  else if C.IsBridge (C.rot (C.rot d)) then v.edge (C.flip (C.rot (C.rot d)))
  else if C.kind d = .glued then v.single d
  else if C.kind (C.rot d) = .glued then v.single (C.rot d)
  else if C.kind (C.rot (C.rot d)) = .glued then v.single (C.rot (C.rot d))
  else 1

/-- Off the bridges a glued region is crossed once. -/
theorem edge_of_glued {d : Fin C.size} (hd : C.kind d = .glued) (hb : ¬ C.IsBridge d) :
    v.edge d = v.cross d := by
  rw [edge, if_neg hb, if_pos hd]

/-- Nothing is crossed from the boundary. -/
theorem edge_of_ne {d : Fin C.size} (hd : C.kind d ≠ .glued) : v.edge d = 1 := by
  rw [edge, if_neg fun h => hd h.1, if_neg hd]

/-- The potentials along the edges change by the regions crossed. -/
theorem edge_step (hs : C.HasSteadyBridges) {d : Fin C.size} (hd : C.kind d = .glued) :
    v.edge d = v.cross d * v.edge (C.flip (C.glue d)) := by
  by_cases hb : C.IsBridge d
  · simp only [edge, if_pos hb, if_pos (SteadyLinks.isBridge_flip_glue hs hb), v.bridge_step d hb]
  · rw [v.edge_of_glued hd hb, v.edge_of_ne fun h => hb ⟨hd, by rwa [hs d hd] at h⟩, mul_one]

variable (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped)
include hc

/-- A corner holds one bridge at most. -/
theorem not_isBridge_rot {d : Fin C.size} (h : C.IsBridge d) :
    ¬ C.IsBridge (C.rot d) ∧ ¬ C.IsBridge (C.rot (C.rot d)) := by
  have h₃ := (SteadyLinks.kinds_of_isBridge hc h).2
  refine ⟨fun h' => h₃ ?_, fun h' => h₃ h'.1⟩
  rw [kind_rot]
  exact h'.2

/-- The potential at a corner with a bridge. -/
theorem corner_of_isBridge {g : Fin C.size} (h : C.IsBridge g) :
    v.corner g = v.edge (C.flip g) ∧ v.corner (C.rot g) = v.edge (C.flip g) ∧
      v.corner (C.rot (C.rot g)) = v.edge (C.flip g) := by
  obtain ⟨h₁, h₂⟩ := not_isBridge_rot hc h
  refine ⟨if_pos h, ?_, ?_⟩
  · rw [corner, if_neg h₁, if_neg h₂, C.rot_rot_rot, if_pos h]
  · rw [corner, if_neg h₂, C.rot_rot_rot, if_pos h]

omit hc in
/-- The potential at a corner with one glued region. -/
theorem corner_of_single {g : Fin C.size} (h : SteadyLinks.IsSingle C g) :
    v.corner g = v.single g ∧ v.corner (C.rot g) = v.single g ∧
      v.corner (C.rot (C.rot g)) = v.single g := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  have hb₀ : ¬ C.IsBridge g := fun h => h₁ ((kind_rot g).trans h.2)
  have hb₁ : ¬ C.IsBridge (C.rot g) := fun h => h₁ h.1
  have hb₂ : ¬ C.IsBridge (C.rot (C.rot g)) := fun h => h₂ h.1
  refine ⟨?_, ?_, ?_⟩ <;> simp [corner, hb₀, hb₁, hb₂, h₀, h₁, h₂, C.rot_rot_rot]

include hs

/-- **Round a vertex the potential changes by the crossings.** -/
theorem corner_turn {x : Fin C.size} (hx : C.kind x ≠ .glued) :
    v.corner x = v.edge (C.flip x) * v.corner (C.turn x) := by
  by_cases hf : C.kind (C.flip x) = .glued
  swap
  · have hxb : ¬ C.IsBridge x := fun h => hx h.1
    rw [v.edge_of_ne hf, one_mul, turn_apply, boundaryMate_eq_flip hx hf, C.next_flip]
    have hr : C.kind (C.rot x) ≠ .glued := (kind_rot x).trans_ne hf
    have h₁ : ¬ C.IsBridge (C.rot x) := fun h => hr h.1
    by_cases h₂ : C.IsBridge (C.rot (C.rot x))
    · have := v.corner_of_isBridge hc h₂
      simp only [C.rot_rot_rot] at this
      rw [this.2.1, this.2.2]
    by_cases h₃ : C.kind (C.rot (C.rot x)) = .glued
    · have := v.corner_of_single (g := C.rot (C.rot x))
        ⟨h₃, by rwa [C.rot_rot_rot], by rwa [C.rot_rot_rot]⟩
      simp only [C.rot_rot_rot] at this
      rw [this.2.1, this.2.2]
    · simp [corner, hxb, h₁, h₂, hx, hr, h₃, C.rot_rot_rot]
  obtain ⟨w, rfl⟩ : ∃ w, C.rot (C.rot w) = x := ⟨C.rot x, C.rot_rot_rot x⟩
  set u := C.flip (C.rot (C.rot w)) with hu
  have hw : C.kind w = .glued := by rw [← C.rot_rot_rot w, kind_rot]; exact hf
  have hnu : C.next u = w := by rw [hu, C.next_flip, C.rot_rot_rot]
  have hrot : C.rot (C.flip (C.glue w)) = C.glue u := by
    rw [← C.next_glue_next u hf, ← next_apply (C := C) u, hnu]
  have hturn : C.turn (C.rot (C.rot w)) = C.rot (C.rot (C.flip (C.glue w))) := by
    rw [turn_apply, hs.boundaryMate_eq_flip_glue_flip hx hf, C.next_flip, hrot]
  have hub : ¬ C.IsBridge u := fun h => hx (by simpa [hu, C.flip_flip] using h.2)
  have hcross : v.cross w = v.cross u := by rw [← hnu, v.cross_next]
  rw [hturn, v.edge_of_glued hf hub]
  by_cases hb : C.IsBridge w
  · rw [(v.corner_of_isBridge hc hb).2.2,
      (v.corner_of_isBridge hc (SteadyLinks.isBridge_flip_glue hs hb)).2.2, C.flip_flip,
      v.edge_step hs ((C.kind_glue w).trans hw), C.glue_glue, ← mul_assoc, ← hcross,
      mul_eq_one_comm.1 (v.cross_glue w hw), one_mul]
  · have hws : SteadyLinks.IsSingle C w :=
      ⟨hw, fun h => hb ⟨hw, by rwa [← kind_rot]⟩, hx⟩
    have hs' := SteadyLinks.isSingle_next_glue hs hws
    have := v.corner_of_single hs'
    rw [next_apply] at this
    rw [(v.corner_of_single hws).2.2, this.2.1, ← hcross, single, single, next_apply,
      ← next_apply (C := C) (C.glue w)]
    have hgg : C.next (C.glue (C.next (C.glue w))) = w := next_glue_next_glue hw
    rw [hgg]
    rcases lt_trichotomy w (C.next (C.glue w)) with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), mul_one]
    · exact absurd h.symm (next_glue_ne hw)
    · rw [if_neg (not_lt.2 h.le), if_pos h, v.cross_next,
        mul_eq_one_comm.1 (v.cross_glue w hw)]

/-- **The cochain** given by the values. -/
noncomputable def cochain : C.Cochain H where
  cross := v.cross
  edge := v.edge
  corner := v.corner
  cross_next := v.cross_next
  cross_glue := v.cross_glue
  edge_step d hd := v.edge_step hs hd
  edge_corner d hd := by
    rw [v.edge_of_ne (kind_boundaryMate_ne hd), inv_one, mul_one, crossing]
    exact eq_mul_inv_of_mul_eq (v.corner_turn hs hc hd).symm

/-- **The value of a crossing** is that of the region beside it. -/
theorem crossing_cochain {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    C.crossing (v.cochain hs hc).corner d =
      if C.kind (C.flip d) = .glued then v.cross (C.flip d) else 1 := by
  split_ifs with hf
  · exact (v.cochain hs hc).crossing_eq_cross_of_steady hs hd hf
  · exact (v.cochain hs hc).crossing_eq_one hd hf

end BridgeValues

end NormalSurfaces.Knottedness.PatternedComplex

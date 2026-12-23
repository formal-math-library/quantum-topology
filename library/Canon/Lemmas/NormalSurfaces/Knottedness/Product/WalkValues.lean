/-
The values of walks in the sides and in the ends of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.EndCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Strip
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Shift

/-!
# Walks of a product part seen in its ends

The universal face cochain, read at the corners of the ends, gives a cochain of the complex. In
it a walk in an end acts on that end by its value in the faces, crossings of rims at lakes do
nothing, and a step round the boundary acts by the value of the fan that is passed. Along the rims
at lakes a crossing slides past the unmarked verticals.

## Main definitions

* `PatternedComplex.endCorner`, `PatternedComplex.fanStep`.
* `PatternedComplex.stripFace`, `PatternedComplex.stripEnd`: the two potentials along a strip.

## Main results

* `IsProductPart.end_walk_apply`, `IsProductPart.strip_walk_apply`, `IsProductPart.slide`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex) {A : Type*} [Group A]

/-- The universal potential at the corners of the ends, indexed by vertical darts. -/
noncomputable def endCorner (v : Fin C.size) : C.FacePi :=
  C.faceCorner (C.endRim v)

/-- The value of the fan of an end passed by a step round the boundary. -/
noncomputable def fanStep (c : Fin C.size → A) (v : Fin C.size) : A :=
  c (C.endNext v) * (c (C.boundaryNext v))⁻¹

/-- The value in the faces up to a side round the boundary. -/
noncomputable def stripFace (w : Fin C.size) : ℤ → C.FacePi :=
  linePotential fun j : ℤ => C.crossing C.faceCorner ((C.boundaryNext ^ j) w)

/-- The value of the fans up to a side round the boundary. -/
noncomputable def stripEnd (c : Fin C.size → A) (w : Fin C.size) : ℤ → A :=
  linePotential fun j : ℤ => C.fanStep c ((C.boundaryNext ^ j) w)

variable {C}

/-- The value in the faces is the product of the crossings. -/
theorem faceValue_eq_prod (l : List (Fin C.size)) :
    C.faceValue l = (l.map (C.crossing C.faceCorner)).prod := rfl

/-- Crossing an unmarked edge back inverts in the faces. -/
theorem crossing_faceCorner_mate {d : Fin C.size} (hk : C.kind d ≠ .glued)
    (hm : C.mark d = false) :
    C.crossing C.faceCorner (C.boundaryMate d) * C.crossing C.faceCorner d = 1 :=
  C.faceCochain.crossing_mate d hk hm

namespace IsProductPart

variable {vert : Finset (Fin C.size)} {top : Fin C.size → Bool}
  (h : C.IsProductPart vert top) {v w : Fin C.size} {c : Fin C.size → A}

include h

/-- Crossing a glued rim of an end, from the potentials at the corners. -/
theorem crossing_endRim (hv : v ∈ vert) (hg : C.kind v = .glued) (q : Fin C.size → A) :
    C.crossing q (C.endRim v) = C.endCrossing (fun x => q (C.endRim x)) v := by
  rw [crossing, turn_apply, h.boundaryMate_endRim_of_glued hv hg,
    h.next_endRim (h.endPartner_mem hv), endCrossing]

/-- The universal potentials of the ends invert on glued rims. -/
theorem endCorner_mate : ∀ v ∈ vert, C.kind v = .glued →
    C.endCrossing C.endCorner (C.endPartner v) * C.endCrossing C.endCorner v = 1 := by
  intro v hv hg
  have hp := h.endPartner_mem hv
  have := crossing_faceCorner_mate (C := C) (d := C.endRim v) (by simp [h.kind_endRim v hv])
    (by rw [h.mark_endRim hv, hg]; rfl)
  rw [h.boundaryMate_endRim_of_glued hv hg, h.crossing_endRim hp ((kind_endPartner v).trans hg),
    h.crossing_endRim hv hg] at this
  exact this

/-- The darts of an end in one region are at one end. -/
theorem top_eq_of_sameRegion {u : Fin C.size} (hv : v ∈ vert)
    (hs : C.SameRegion (C.endRim v) (C.endRim u)) : top u = top v := by
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  suffices ∀ n, ∃ x ∈ vert, top x = top v ∧ (C.next ^ n) (C.endRim v) = C.endRim x by
    obtain ⟨x, -, hx, hxe⟩ := this n
    rw [show u = x from C.endRim.injective (hn.symm.trans hxe), hx]
  intro n
  induction n with
  | zero => exact ⟨v, hv, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx, ht, hxe⟩ := ih
    exact ⟨_, h.endNext_mem hx, (h.top_endNext hx).trans ht,
      by rw [pow_succ', Perm.mul_apply, hxe, h.next_endRim hx]⟩

variable (hc : ∀ v ∈ vert, C.kind v = .glued →
  C.endCrossing c (C.endPartner v) * C.endCrossing c v = 1)

/-- The cochain at a glued rim of an end. -/
theorem crossing_endCochain_endRim (hv : v ∈ vert) (hg : C.kind v = .glued) :
    C.crossing (h.endCochain c hc).corner (C.endRim v) = C.sideStep top c v := by
  have hd : C.kind (C.endRim v) ≠ .glued := by simp [h.kind_endRim v hv]
  rw [← (h.endCochain c hc).edge_corner _ hd, h.boundaryMate_endRim_of_glued hv hg, flip_endRim]
  have hp := h.endPartner_mem hv
  have hk : C.kind (C.next v) = .glued := by
    rw [show C.kind (C.next v) = C.kind v from C.kind_next v, hg]
  simp [endCochain, h.next_not_mem v hv, hv, hk, h.endRim_not_mem _ hp,
    h.not_endRim_eq_next hp, -next_apply]

/-- The cochain at a marked rim from the end. -/
theorem crossing_endCochain_endRim_lake (hv : v ∈ vert) (hg : C.kind v ≠ .glued) :
    C.crossing (h.endCochain c hc).corner (C.endRim v) = 1 := by
  have hd : C.kind (C.endRim v) ≠ .glued := by simp [h.kind_endRim v hv]
  rw [← (h.endCochain c hc).edge_corner _ hd, h.boundaryMate_endRim_of_lake hv hg, flip_endRim]
  exact mul_inv_cancel _

/-- The cochain at a marked rim from the side. -/
theorem crossing_endCochain_next (hv : v ∈ vert) (hg : C.kind v ≠ .glued) :
    C.crossing (h.endCochain c hc).corner (C.next v) = 1 := by
  rw [← (h.endCochain c hc).edge_corner _ ((kind_next_ne_iff v).2 hg), h.boundaryMate_next hv hg,
    show C.endRim v = C.flip (C.next v) from rfl]
  exact mul_inv_cancel _

/-- The cochain at a vertical edge of the boundary moves the end at the head by the fan. -/
theorem crossing_endCochain_vert (hv : v ∈ vert) (hk : C.kind v = .lake) (z : A) :
    C.crossing (h.endCochain c hc).corner v (top (C.boundaryNext v), z) =
      (top v, C.fanStep c v * z) := by
  have hm := h.boundaryMate_mem hv
  rw [← (h.endCochain c hc).edge_corner _ (by simp [hk])]
  simp only [endCochain, h.flip_mem v hv, hm, if_true]
  rw [Perm.mul_apply, Perm.inv_def, boundaryNext_apply, h.top_opposite _ hm]
  simp [headPotential, fanStep, boundaryNext_apply, C.flip_flip, endNext_flip, h.top_flip v hv,
    mul_assoc]

/-- **A walk in the ends acts on its end by its value there.** -/
theorem end_walk_apply {s : List (Fin C.size)} {u u' : Fin C.size} (hu : u ∈ vert)
    (hp : C.IsPath (C.endRim u) s (C.endRim u'))
    (hs : ∀ d ∈ s, ∃ x ∈ vert, C.kind x = .glued ∧ d = C.endRim x) (z : A) :
    (s.map (C.crossing (h.endCochain c hc).corner)).prod (top u', z) =
      (top u, (s.map fun d => C.endCrossing c (C.endRim.symm d)).prod * z) := by
  induction s generalizing u with
  | nil => simp [h.top_eq_of_sameRegion hu hp]
  | cons d s ih =>
    obtain ⟨x, hx, hg, rfl⟩ := hs d List.mem_cons_self
    obtain ⟨hsame, hp⟩ := hp
    rw [h.boundaryMate_endRim_of_glued hx hg] at hp
    simp only [List.map_cons, List.prod_cons, Perm.mul_apply]
    rw [ih (h.endPartner_mem hx) hp fun d hd => hs d (List.mem_cons_of_mem _ hd),
      h.crossing_endCochain_endRim hc hx hg, sideStep_apply, h.top_eq_of_sameRegion hu hsame,
      Equiv.symm_apply_apply, mul_assoc]

/-- The potentials of the steps round the boundary. -/
theorem linePotential_crossing_apply (hw : w ∈ vert) (hk : C.kind w = .lake) (j : ℤ) (z : A) :
    linePotential (fun i : ℤ => C.crossing (h.endCochain c hc).corner ((C.boundaryNext ^ i) w)) j
        (top ((C.boundaryNext ^ j) w), z) = (top w, C.stripEnd c w j * z) := by
  induction j using Int.induction_on generalizing z with
  | zero => simp [stripEnd]
  | succ i ih =>
    obtain ⟨hwi, hki⟩ := h.zpow_lake hw hk i
    rw [linePotential_succ, Perm.mul_apply, boundaryNext_zpow_succ,
      h.crossing_endCochain_vert hc hwi hki, ih, stripEnd, linePotential_succ, mul_assoc]
  | pred i ih =>
    obtain ⟨hwi, hki⟩ := h.zpow_lake hw hk (-i - 1)
    have hs := linePotential_succ
      (fun i : ℤ => C.crossing (h.endCochain c hc).corner ((C.boundaryNext ^ i) w)) (-i - 1)
    have hs' := linePotential_succ (fun i : ℤ => C.fanStep c ((C.boundaryNext ^ i) w)) (-i - 1)
    simp only [sub_add_cancel] at hs hs'
    have hb := h.crossing_endCochain_vert hc hwi hki
      ((C.fanStep c ((C.boundaryNext ^ (-(i : ℤ) - 1)) w))⁻¹ * z)
    rw [← boundaryNext_zpow_succ, sub_add_cancel, mul_inv_cancel_left] at hb
    rw [← hb, ← Perm.mul_apply, ← hs, ih, stripEnd, hs', mul_assoc, mul_inv_cancel_left]

/-- **A walk in the strip acts on the end at the heads by the fans it passes.** -/
theorem strip_walk_apply (hw : w ∈ vert) (hk : C.kind w = .lake) {p q : ℤ}
    {t : List (Fin C.size)} (ht : C.StripPath w p t q) (z : A) :
    (t.map (C.crossing (h.endCochain c hc).corner)).prod (top ((C.boundaryNext ^ q) w), z) =
      (top ((C.boundaryNext ^ p) w), (C.stripEnd c w p)⁻¹ * C.stripEnd c w q * z) := by
  rw [ht.prod_map fun j _ => (h.endCochain c hc).crossing_mate
      (by simp [(h.zpow_lake hw hk j).2]), Perm.mul_apply,
    h.linePotential_crossing_apply hc hw hk q z, Perm.inv_def, Equiv.symm_apply_eq,
    h.linePotential_crossing_apply hc hw hk p]
  simp [mul_assoc]

omit hc in
/-- The value in the faces of a walk in the ends. -/
theorem faceValue_end {s : List (Fin C.size)}
    (hs : ∀ d ∈ s, ∃ x ∈ vert, C.kind x = .glued ∧ d = C.endRim x) :
    (s.map fun d => C.endCrossing C.endCorner (C.endRim.symm d)).prod = C.faceValue s := by
  rw [faceValue_eq_prod]
  congr 1
  refine List.map_congr_left fun d hd => ?_
  obtain ⟨x, hx, hg, rfl⟩ := hs d hd
  rw [Equiv.symm_apply_apply, h.crossing_endRim hx hg]
  rfl

omit hc in
/-- Round a vertex at the boundary: the rim of the side, the fan, and the other rim. -/
theorem sector_next (hv : v ∈ vert) (hk : C.kind v = .lake) :
    C.Sector (C.next v) (C.endRim (C.boundaryNext v)) := by
  obtain ⟨hn, hnk⟩ := h.boundaryNext_lake hv hk
  obtain ⟨n, hturn, hmark⟩ := h.exists_fan hv hk
  have h₁ : C.turn (C.next v) = C.endRim (C.endNext v) := by
    rw [turn_apply, h.boundaryMate_next hv (by simp [hk]), h.next_endRim hv]
  refine ⟨by rw [h.mark_next v hv, hk]; rfl, by rw [h.mark_endRim hn, hnk]; rfl, n + 1,
    Nat.succ_pos n, by rw [pow_succ, Perm.mul_apply, h₁, hturn], fun i hi hi' => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 hi
  rw [pow_succ, Perm.mul_apply, h₁]
  exact hmark i (by omega)

omit hc in
/-- From the rim beyond a vertical edge one turns onto the edge. -/
theorem turn_endRim_boundaryNext (hv : v ∈ vert) (hk : C.kind v = .lake) :
    C.turn (C.endRim (C.boundaryNext v)) = C.boundaryMate v := by
  obtain ⟨hn, hnk⟩ := h.boundaryNext_lake hv hk
  rw [turn_apply, h.boundaryMate_endRim_of_lake hn (by simp [hnk]), ← opposite_apply,
    h.opposite_boundaryNext hv]

omit h hc in
/-- From a vertical edge one turns onto the rim. -/
theorem turn_boundaryMate (v : Fin C.size) : C.turn (C.boundaryMate v) = C.next v := by
  rw [turn_apply, boundaryMate_boundaryMate]

omit hc in
/-- A crossing of the rim at lakes slides past an unmarked vertical edge. -/
theorem slide_step (hv : v ∈ vert) (hk : C.kind v = .lake) (hm : C.mark v = false) :
    C.Slide (C.next v) (C.crossing C.faceCorner v) (C.next (C.boundaryNext v))
      (C.fanStep C.endCorner v)⁻¹ := by
  obtain ⟨hn, hnk⟩ := h.boundaryNext_lake hv hk
  have hmate : C.boundaryMate (C.endRim (C.boundaryNext v)) = C.next (C.boundaryNext v) :=
    h.boundaryMate_endRim_of_lake hn (by simp [hnk])
  have hback : C.Sector (C.endRim (C.boundaryNext v)) (C.next v) := by
    refine ⟨by rw [h.mark_endRim hn, hnk]; rfl, by rw [h.mark_next v hv, hk]; rfl, 2, by omega,
      ?_, fun i hi hi' => ?_⟩
    · rw [pow_two, Perm.mul_apply, h.turn_endRim_boundaryNext hv hk, turn_boundaryMate v]
    · obtain rfl : i = 1 := by omega
      rw [pow_one, h.turn_endRim_boundaryNext hv hk, mark_boundaryMate, hm]
  have hne : C.next v ≠ C.endRim (C.boundaryNext v) := fun e => by
    have := h.endNext_mem hn
    rw [show v = C.next.symm (C.endRim (C.boundaryNext v)) by rw [← e, Equiv.symm_apply_apply]]
      at hv
    exact h.not_endRim_eq_next hn hv
  have key := Slide.vertex (h.sector_next hv hk) hback hne
  rw [hmate, turn_apply (C.next v), h.boundaryMate_next hv (by simp [hk]), h.next_endRim hv,
    h.turn_endRim_boundaryNext hv hk] at key
  convert key using 1
  · have hinv := crossing_faceCorner_mate (C := C) (d := C.boundaryMate v)
      (by simp [(h.boundaryMate_lake hv hk).2]) (by rw [mark_boundaryMate, hm])
    rw [boundaryMate_boundaryMate] at hinv
    rw [eq_inv_of_mul_eq_one_left hinv, crossing, turn_boundaryMate v]
    group
  · simp only [fanStep, endCorner]
    group

omit hc in
/-- **A crossing of the rim at lakes slides along a run of unmarked vertical edges.** -/
theorem slide (hw : w ∈ vert) (hk : C.kind w = .lake) {p q : ℤ}
    (hm : ∀ j, p ≤ j ∧ j < q ∨ q ≤ j ∧ j < p → C.mark ((C.boundaryNext ^ j) w) = false) :
    C.Slide (C.next ((C.boundaryNext ^ p) w)) ((C.stripFace w p)⁻¹ * C.stripFace w q)
      (C.next ((C.boundaryNext ^ q) w))
      ((C.stripEnd C.endCorner w q)⁻¹ * C.stripEnd C.endCorner w p) := by
  wlog hpq : p ≤ q generalizing p q
  · have := (this (p := q) (q := p) (fun j hj => hm j (by omega)) (by omega)).symm
    simpa [mul_inv_rev] using this
  obtain ⟨n, rfl⟩ := Int.le.dest hpq
  induction n with
  | zero => simpa using Slide.refl (C := C) (C.next ((C.boundaryNext ^ p) w))
  | succ n ih =>
    obtain ⟨hv, hvk⟩ := h.zpow_lake hw hk (p + n)
    have h₁ := ih (fun j hj => hm j (by omega)) (by omega)
    have h₂ := h.slide_step hv hvk (hm _ (Or.inl ⟨by omega, by omega⟩))
    have key := h₁.trans h₂
    rw [Nat.cast_succ, ← add_assoc, boundaryNext_zpow_succ]
    convert key using 1
    · rw [stripFace, linePotential_succ, mul_assoc]
    · rw [stripEnd, linePotential_succ]
      group

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex

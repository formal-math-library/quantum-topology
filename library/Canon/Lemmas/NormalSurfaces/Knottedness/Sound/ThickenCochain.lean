/-
Cochains of a complex from those of a thickened one.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.BridgeChain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.SteadyCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenWalk

/-!
# From the thickened complex to the complex

A region of the set is crossed through its band, so its value is that of the two crossings there.
Along a bridge the potential is taken from the hub at the next band on the way. So every cochain
of the thickened complex gives one of the complex with the same values of crossings.

## Main definitions

* `PatternedComplex.IsThickenable.thickValues`, `PatternedComplex.IsThickenable.thickCochain`.

## Main results

* `PatternedComplex.IsThickenable.crossing_thickCochain`: the crossings have the values of their
  lifts.
* `PatternedComplex.IsThickenable.piValue_thickWalk`: a null walk is followed by a null one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)} {H : Type*} [Group H]

namespace IsThickenable

variable (h : C.IsThickenable W) (c : (C.thicken h).Cochain H)

/-- The value of crossing a region: through its band where there is one. -/
noncomputable def thickCross (d : Fin C.size) : H :=
  if d ∈ W then
    c.cross (thickEquiv h (.old d)) * (c.cross (thickEquiv h (.old (C.glue d))))⁻¹
  else c.cross (thickEquiv h (.old d))

/-- The potential of the hub at a bridge of the set. -/
noncomputable def hubValue (d : Fin C.size) : H :=
  if hd : C.IsPinchDart W d then c.edge (thickEquiv h (.hub (h.pinchMate ⟨d, hd⟩))) else 1

/-- The hub before a bridge of the set. -/
theorem hubValue_eq {d : Fin C.size} (x : {d // C.IsPinchDart W d}) (hd : x.1 = d) :
    h.hubValue c d = c.edge (thickEquiv h (.hub (h.pinchMate x))) := by
  subst hd
  exact dif_pos x.2

/-- The potential along a bridge, taken from the hub at the next band. -/
noncomputable def thickBridge (d : Fin C.size) : H :=
  c.edge (thickEquiv h (.old d)) *
    (h.hubValue c ((C.unglue h.isUngluable).chainLast d))⁻¹

/-- A region has one value through the bands. -/
theorem cross_old_next_thicken (d : Fin C.size) :
    c.cross (thickEquiv h (.old (C.next d))) = c.cross (thickEquiv h (.old d)) := by
  conv_rhs => rw [← c.cross_next (thickEquiv h (.old d)), thicken_next]
  rfl

/-- Along a bridge off the set the potential changes by the region crossed. -/
theorem thickBridge_step_not_mem {d : Fin C.size} (hd : C.kind d = .glued) (hW : d ∉ W) :
    h.thickBridge c d = c.cross (thickEquiv h (.old d)) * h.thickBridge c (C.flip (C.glue d)) := by
  set U := C.unglue h.isUngluable
  have hk : U.kind d = .glued := (kind_unglue_of_not_mem _ hW).trans hd
  have hs : U.edgeStep d = C.flip (C.glue d) := by
    show C.flip (h.isUngluable.keptGlue d) = _
    rw [IsUngluable.keptGlue_apply, if_neg hW]
  have he := c.edge_step (thickEquiv h (.old d)) (by rw [thicken_kind]; exact hd)
  rw [thicken_glue, thicken_flip] at he
  simp only [thickGlue, dif_neg hW, thickFlip] at he
  have hlast : h.hubValue c (U.chainLast (C.flip (C.glue d))) = h.hubValue c (U.chainLast d) := by
    by_cases hr : U.ReachesBoundary d
    · rw [← hs, chainLast_edgeStep hk hr]
    · have hn : ∀ z, ¬ U.ReachesBoundary z → h.hubValue c (U.chainLast z) = 1 := fun z hz => by
        have hz₀ : U.chainLength z = 0 :=
          Nat.sInf_eq_zero.2 (Or.inr (Set.not_nonempty_iff_eq_empty.1 hz))
        have hz₁ : U.chainLast z = z := by simp [chainLast, hz₀]
        rw [hz₁]
        exact dif_neg fun hp => hz (reachesBoundary_of_ne (by
          rw [kind_unglue_of_mem _ hp.1]; exact RegionKind.noConfusion))
      rw [hn d hr, hn _ fun h' => hr (reachesBoundary_edgeStep_iff.1 (hs ▸ h'))]
  rw [thickBridge, thickBridge, he, hlast, mul_assoc]

/-- Through a band and round its hub the potential changes by the two crossings. -/
theorem thickBridge_step_mem {d : Fin C.size} (hp : C.IsPinchDart W d) :
    h.thickBridge c d = c.cross (thickEquiv h (.old d)) *
      (c.cross (thickEquiv h (.old (C.glue d))))⁻¹ * h.thickBridge c (C.flip (C.glue d)) := by
  set U := C.unglue h.isUngluable
  let x : {d // C.IsPinchDart W d} := ⟨d, hp⟩
  let g : {d // C.IsPinchDart W d} := h.pinchGlued x
  let xb : {d // d ∈ W} := ⟨d, hp.1⟩
  let gb : {d // d ∈ W} := ⟨C.glue d, g.2.1⟩
  have hne : ∀ z : {d // C.IsPinchDart W d}, U.kind z.1 ≠ .glued := fun z => by
    rw [kind_unglue_of_mem _ z.2.1]; exact RegionKind.noConfusion
  have hK : h.hubValue c (U.chainLast d) = c.edge (thickEquiv h (.hub (h.pinchMate x))) :=
    h.hubValue_eq c x (chainLast_of_ne (hne x)).symm
  have hK' : h.hubValue c (U.chainLast (C.flip (C.glue d))) =
      c.edge (thickEquiv h (.hub g)) := by
    have e : U.chainLast (C.flip (C.glue d)) = (h.pinchMate g).1 :=
      (boundaryMate_eq_chainLast (C := U) (hne g)).symm
    rw [h.hubValue_eq c (h.pinchMate g) e.symm, pinchMate_pinchMate]
  have h₁ : c.edge (thickEquiv h (.old d)) =
      c.cross (thickEquiv h (.old d)) * c.edge (thickEquiv h (.quad xb)) := by
    have := c.edge_step (thickEquiv h (.old d))
      (by rw [thicken_kind]; exact h.isUngluable.kind d hp.1)
    rw [thicken_glue, thicken_flip] at this
    simpa [thickGlue, thickFlip, hp.1, xb] using this
  have h₂ : c.edge (thickEquiv h (.quad xb)) =
      c.cross (thickEquiv h (.quad xb)) * c.edge (thickEquiv h (.hub (h.pinchMate x))) := by
    have := c.edge_step (thickEquiv h (.quad xb)) (by simp [thickKind, xb, hp])
    rw [thicken_glue, thicken_flip] at this
    simpa [thickGlue, thickFlip, hp, xb, x] using this
  have h₃ : c.edge (thickEquiv h (.hub g)) =
      c.cross (thickEquiv h (.hub g)) * c.edge (thickEquiv h (.band gb)) := by
    have := c.edge_step (thickEquiv h (.hub g)) (by rw [thicken_kind]; rfl)
    rw [thicken_glue, thicken_flip] at this
    simpa [thickGlue, thickFlip, g, gb, x] using this
  have h₄ : c.edge (thickEquiv h (.band gb)) =
      c.cross (thickEquiv h (.band gb)) * c.edge (thickEquiv h (.old (C.flip (C.glue d)))) := by
    have := c.edge_step (thickEquiv h (.band gb)) (by rw [thicken_kind]; rfl)
    rw [thicken_glue, thicken_flip] at this
    exact this
  have h₅ : c.cross (thickEquiv h (.hub g)) * c.cross (thickEquiv h (.quad xb)) = 1 := by
    have := c.cross_glue (thickEquiv h (.quad gb)) (by simp [thickKind, gb, h.glue_pinch _ hp])
    rw [thicken_glue] at this
    have hq : c.cross (thickEquiv h (.quad gb)) = c.cross (thickEquiv h (.quad xb)) := by
      conv_rhs => rw [← c.cross_next, thicken_next, ← c.cross_next, thicken_next]
      rfl
    rw [hq] at this
    simpa [thickGlue, gb, g, x, h.glue_pinch _ hp, IsThickenable.pinchGlued] using this
  have h₆ : c.cross (thickEquiv h (.band gb)) * c.cross (thickEquiv h (.old (C.glue d))) = 1 := by
    have := c.cross_glue (thickEquiv h (.old (C.glue d)))
      (by rw [thicken_kind]; exact (C.kind_glue d).trans (h.isUngluable.kind d hp.1))
    rw [thicken_glue] at this
    simpa [thickGlue, gb, g.2.1, h.isUngluable.glue_mem _ hp.1] using this
  rw [thickBridge, thickBridge, hK, hK', h₁, h₂, h₃, h₄, eq_inv_of_mul_eq_one_left h₅,
    eq_inv_of_mul_eq_one_left h₆]
  group

/-- The values of the complex from a cochain of the thickened one. -/
noncomputable def thickValues : C.BridgeValues H where
  cross := h.thickCross c
  bridge := h.thickBridge c
  cross_next d := by
    simp only [thickCross, h.isUngluable.next_mem_iff]
    split_ifs with hd
    · rw [cross_old_next_thicken h c]
      congr 2
      have e : C.next (C.glue (C.next d)) = C.glue d := C.next_glue_next d (h.isUngluable.kind d hd)
      conv_rhs => rw [← e]
      exact (cross_old_next_thicken h c _).symm
    · exact cross_old_next_thicken h c d
  cross_glue d hd := by
    simp only [thickCross, h.isUngluable.glue_mem_iff, C.glue_glue]
    split_ifs with hW
    · group
    · have := c.cross_glue (thickEquiv h (.old d)) (by rw [thicken_kind]; exact hd)
      rw [thicken_glue] at this
      simpa [thickGlue, hW] using this
  bridge_step d hd := by
    by_cases hW : d ∈ W
    · rw [thickCross, if_pos hW]
      exact h.thickBridge_step_mem c ⟨hW, hd.2⟩
    · rw [thickCross, if_neg hW]
      exact h.thickBridge_step_not_mem c hd.1 hW

variable (hs : C.HasSteadyBridges) (hc : C.IsVertexCapped)

/-- **The cochain of the complex** from one of the thickened complex. -/
noncomputable def thickCochain : C.Cochain H :=
  (h.thickValues c).cochain hs hc

/-- **A crossing has the value of its lift**: one crossing, or one into the band and one out. -/
theorem crossing_thickCochain {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    C.crossing (h.thickCochain c hs hc).corner d =
      (C.thicken h).crossing c.corner (thickEquiv h (.old d)) *
        if hW : C.flip d ∈ W then
          (C.thicken h).crossing c.corner (thickEquiv h (.quad ⟨_, h.isUngluable.glue_mem _ hW⟩))
        else 1 := by
  rw [thickCochain, BridgeValues.crossing_cochain (h.thickValues c) hs hc hd]
  have hdk : (C.thicken h).kind (thickEquiv h (.old d)) ≠ .glued := by rw [thicken_kind]; exact hd
  by_cases hf : C.kind (C.flip d) = .glued
  · rw [if_pos hf]
    have hkf : (C.thicken h).kind ((C.thicken h).flip (thickEquiv h (.old d))) = .glued := by
      rw [thicken_flip, thicken_kind]; exact hf
    have hfe : C.kind (C.flip (C.glue (C.flip d))) ≠ .glued := by
      rw [hs _ hf, C.flip_flip]; exact hd
    by_cases hW : C.flip d ∈ W
    · have hgW := h.isUngluable.glue_mem _ hW
      have hnp : ∀ z, z ∈ W → C.kind (C.flip z) ≠ .glued → ¬ C.IsPinchDart W z :=
        fun z _ hz hp => hz hp.2
      rw [dif_pos hW, c.crossing_eq_cross hdk hkf, c.crossing_eq_cross]
      · show h.thickCross c (C.flip d) = _
        rw [thickCross, if_pos hW, thicken_flip, thicken_flip]
        simp only [thickFlip]
        congr 1
        have := c.cross_glue (thickEquiv h (.old (C.glue (C.flip d))))
          (by rw [thicken_kind]; exact (C.kind_glue _).trans hf)
        rw [thicken_glue] at this
        simp only [thickGlue, dif_pos hgW] at this
        exact (eq_inv_of_mul_eq_one_left this).symm
      · rw [thicken_kind]
        simp [thickKind, hnp _ hgW hfe]
      · rw [thicken_flip, thicken_kind]; rfl
      · simp only [thicken_flip, thickFlip, thicken_glue, thickGlue, thicken_kind]
        exact hfe
      · simp only [thicken_flip, thickFlip, thicken_glue, thickGlue, dif_pos hW, thicken_kind]
        simp [thickKind, hnp _ hW (by rw [C.flip_flip]; exact hd)]
    · rw [dif_neg hW, mul_one, c.crossing_eq_cross hdk hkf]
      · show h.thickCross c (C.flip d) = _
        rw [thickCross, if_neg hW, thicken_flip]
        rfl
      · simp only [thicken_flip, thickFlip, thicken_glue, thickGlue, dif_neg hW, thicken_kind]
        exact hfe
  · rw [if_neg hf, dif_neg fun hW => hf (h.isUngluable.kind _ hW), mul_one, c.crossing_eq_one hdk]
    rw [thicken_flip, thicken_kind]
    exact hf

include hs hc in
/-- **A null walk is followed by a null one.** -/
theorem piValue_thickWalk {l : List (Fin C.size)} (hl : ∀ d ∈ l, C.kind d ≠ .glued)
    (hv : C.piValue l = 1) : (C.thicken h).piValue (h.thickWalk l) = 1 := by
  set c := (C.thicken h).piCochain
  have key : (C.thicken h).walkValue c.corner (h.thickWalk l) =
      C.walkValue (h.thickCochain c hs hc).corner l := by
    clear hv
    induction l with
    | nil => rfl
    | cons d l ih =>
      rw [List.forall_mem_cons] at hl
      rw [thickWalk_cons, walkValue_append, walkValue_cons, ih hl.2,
        h.crossing_thickCochain c hs hc hl.1]
      by_cases hW : C.flip d ∈ W
      · simp [thickCrossing, hW, IsThickenable.glued]
      · simp [thickCrossing, hW]
  change (C.thicken h).walkValue c.corner _ = 1
  rw [key, ← (h.thickCochain c hs hc).hom_walkValue]
  exact (congrArg _ hv).trans (map_one _)

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex

import Canon.Lemmas.RibbonDiagram.Sweep.Balanced
import Canon.Lemmas.RibbonDiagram.Sweep.Readout
import Canon.Lemmas.RibbonDiagram.Sweep.TokensStep

/-!
# The label model computes the state sums

If only the last cap of a finished picture joins a region to itself, the read-out of the label
model, cut at a strand, is the state sum of the potential function relative to the arc of that
strand.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

variable {R : Type*} [CommRing R] {es : List (SweepEvent C)} {s : LinkState C}

/-- If only the last cap joins a region to itself, the read-out of the label model cut at a
strand, with the weights of the corners of the crossings of the finished picture, is the state
sum of the potential function relative to the arc of the strand. -/
theorem potentialSum_eq_readout
    (hfit : AllFit (es ++ [SweepEvent.cap 0]) emptyPicture)
    (hdraw : drawAll (es ++ [SweepEvent.cap 0]) emptyPicture = ([], s))
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (h₃ : ∀ d, s.out (s.edge d) = !s.out d)
    (hself : (regionRun es emptyPicture RegionState.init).selfMerges = 0)
    (x : Fin s.crossings.length × ZMod 4 → Rˣ) (wt : ℕ → ZMod 4 → R)
    (hwt : ∀ (c : Fin s.crossings.length) (i : ZMod 4), wt c i =
      LinkPoly.potentialWeight (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x (c, i))
    {t q : ℕ} (ht : t ≤ es.length) (hq : q < (drawAll (es.take t) emptyPicture).1.length)
    (b : Fin s.crossings.length × ZMod 4)
    (hb : s.arcAt b = s.name ((drawAll (es.take t) emptyPicture).1[q]).1) :
    LinkPoly.potentialSum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x (Sum.inl b) =
      readout wt es t q := by
  have hfit' : AllFit es emptyPicture := (allFit_append.mp hfit).1
  have hreach : Reach (drawAll es emptyPicture) (regionRun es emptyPicture RegionState.init) :=
    reach_drawAll Reach.init es hfit'
  -- the finished picture has no circle without crossings
  have hloops : (s.diagram h₁ h₂ hχ).loops = 0 := by
    have hreach' := reach_drawAll (C := C) Reach.init (es ++ [SweepEvent.cap 0]) hfit
    rw [hdraw] at hreach'
    have hcirc : s.circles = [] := hreach'.circles
    change s.circles.length = 0
    rw [hcirc, List.length_nil]
  -- the last cap does not change the crossings
  have hcross : s.crossings = (drawAll es emptyPicture).2.crossings := by
    have hcap : ∀ y : List (LinkStrand C) × LinkState C,
        ((SweepEvent.cap 0).draw y).2.crossings = y.2.crossings := by
      intro y
      rw [SweepEvent.draw]
      split
      · split <;> rfl
      · rfl
    have h := congrArg (fun y => y.2.crossings) hdraw
    rw [drawAll_append, drawAll_cons, drawAll_nil] at h
    exact h.symm.trans (hcap _)
  have hlen : (regionRun es emptyPicture RegionState.init).corners.length =
      s.crossings.length := by
    rw [hreach.length_corners, hcross]
  -- the histories are the balanced ones, once each
  have hexact := exact_labelRun_cut (t := t) hfit' hself hq
  have hn : ∀ h ∈ labelRun (es.drop t) (labelCut q (labelRun (es.take t) [([true], [])])),
      h.2.length = s.crossings.length := by
    intro h hh
    have hc := hexact h
    have hpos := List.count_pos_iff.mpr hh
    split_ifs at hc with hbal
    · exact hbal.2.1.trans hlen
    · omega
  -- the state sum of a diagram without circles
  have hsum : ∀ (D : Diagram.PD) (o : D.Orientation) (y : D.Dart → Rˣ) (d : D.Dart),
      D.loops = 0 → LinkPoly.potentialSum D o y (Sum.inl d) = ∑ f : D.Crossing → ZMod 4,
        if LinkPoly.IsPotentialState D d f then ∏ c, LinkPoly.potentialWeight D o y (c, f c)
        else 0 := by
    intro D o y d h
    rw [LinkPoly.potentialSum, if_pos h]
  refine (hsum (s.diagram h₁ h₂ hχ) (s.orientation h₁ h₂ hχ h₃) x b hloops).trans ?_
  rw [readout_eq_sum _ es t q s.crossings.length hn]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hiff := balanced_iff_isPotentialState hfit hdraw h₁ h₂ hχ hself ht hq b hb f
  rw [hexact]
  by_cases hf : LinkPoly.IsPotentialState (s.diagram h₁ h₂ hχ) b f
  · rw [if_pos hf, if_pos (hiff.mpr hf), Nat.cast_one, one_mul]
    exact Finset.prod_congr rfl fun c _ => (hwt c (f c)).symm
  · rw [if_neg hf, if_neg fun h => hf (hiff.mp h), Nat.cast_zero, zero_mul]

end RibbonDiagramB

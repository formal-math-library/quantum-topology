import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Least
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.HalfDiscSides
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.RimBigons

/-!
# Clean ends at a least frame

At a least frame no bigon in the edge off the sutures and cores lies between the discs and the rim
of the sheet, as pushing it off saves points of the rim. Nor is there a half disc of the sheet at a
disc: it compresses the disc and so lowers the frame, or in a taut piece gives such a bigon.

## Main results

* `Canon.Sutured.Frame.IsLeast.false_of_rimBigon`
* `Canon.Sutured.Frame.IsLeast.false_of_halfDisc`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

/-- **A least frame has no clean bigon at the rim.** -/
theorem IsLeast.false_of_rimBigon (h : F.IsLeast φ) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    {g : ℂ → N} (hg : IsDiscMap g) (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0)
    (hdisc : g '' closedBall 0 1 ∩ discSet P F.core F.disc = g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hsheet : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1})) : False := by
  obtain ⟨F', e, hmeas, hcore, hgerm, htr, htre, hoff, hlt⟩ := exists_moved_of_rimBigon hφ hg
    hedge hneg hdisc hsheet h.transverse h.transverse_edge h.off_sutures
  have hcross : F'.IsCrossed φ := by
    refine ⟨fun i => ?_, fun i => ?_, htr, htre, hoff⟩
    · obtain ⟨η, hη, hs⟩ := h.sectioned (e i)
      rw [← (hcore i).1] at hs
      exact ⟨η, hη, hs⟩
    · obtain ⟨η, hη, hup, hlow⟩ := h.upright (e i)
      refine ⟨η, hη, fun x hx hx0 hi => ?_, fun x h0 hi h1 =>
        hlow x h0 (by rwa [← (hcore i).1]) h1⟩
      rw [(hcore i).1] at hi ⊢
      have hev := hgerm (e i) x hi
      have hxF : x ∈ discSet P F.core F.disc := ⟨⟨hx.1.1, fun j => by
        obtain ⟨j, rfl⟩ := e.surjective j
        exact (hcore j).1 ▸ hx.1.2 j⟩, show F.disc x = 1 from hev.eq_of_nhds ▸ hx.2⟩
      have hpair : (fun y => (P.height y, F.core (e i) y, (F'.disc y).im)) =ᶠ[𝓝 x]
          fun y => (P.height y, F.core (e i) y, (F.disc y).im) := by
        filter_upwards [hev] with y hy
        rw [hy]
      rw [hpair.mfderiv_eq]
      exact hup x hxF hx0 hi
  have hsec : F'.sectionCount φ = F.sectionCount φ := by
    simp only [Frame.sectionCount, (hcore _).1]
    exact e.sum_comp fun j => (P.height '' {x | 0 ≤ P.height x ∧ 0 ≤ F.core j x ∧ φ x = 1}).ncard
  exact h.least φ F' (.refl hφ hm) hmeas hcross (hsec ▸ Prod.Lex.right _ hlt)

/-- **A least frame has no half disc of the sheet at a disc.** -/
theorem IsLeast.false_of_halfDisc [SimplyConnectedSpace N] (h : F.IsLeast φ) (hφ : P.IsSheet φ)
    (hm : P.MeetsEdge φ) (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hE : IsConnected P.edge) {D : Set N} {s : ℝ} {f : ℂ → N}
    (hf : F.IsHalfDisc φ D s f) : False := by
  rcases hf.exists_cleanBigon_or_sides hφ hN hP hne hE with
    ⟨g, hg, hedge, hneg, hdisc, hsheet⟩ | hsides
  · exact h.false_of_rimBigon hφ hm hg hedge hneg hdisc fun w hw => hsheet hw
  · obtain ⟨F', -, hlt⟩ := hf.exists_leadingLT hφ hsides
    exact h.not_lower F' hlt

end Canon.Sutured.Frame

end

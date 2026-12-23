/-
Lemmas only: small guarded fingers are matched for coordinate systems.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.MiddlePairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.SignedTriples
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.FingerTriple

/-!
# Fingers for coordinate systems

Across a small finger at a tangency of guarded cores the two waves make with the first system a
signed triple.  So the homology of the generators of one `Spinᶜ` structure is the same before and
after the finger, for coordinate systems of orientations.

## Main results

* `RefinedNotions.SignedNaturality.isGuardedFingerInvariant_coordinateMatched`: fingers.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory
open FloerTheory.Differences FurtherProofs.ContactClass
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **Pairs before and after a small guarded finger** are matched for coordinate systems. -/
theorem isGuardedFingerInvariant_coordinateMatched (hA : IsSide A.side) :
    IsGuardedFingerInvariant o f s A fun a b a' b' =>
      ∀ (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'), CoordinateMatched f g.stage.diagram
        g'.stage.diagram (g.stage.spinSet s) (g'.stage.spinSet s) := by
  intro a Q G r i₀ u₀ q ρ hQf hQ hG W
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hr : r ≠ 0 := fun h => by simpa [h] using W.birth
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * r| < 1 := nhdsWithin_le_nhds
    ((Continuous.tendsto' (by fun_prop : Continuous fun c : ℝ => |c * r|) 0 0
      (by simp)).eventually_lt_const one_pos)
  filter_upwards [eventually_isSignedTriple_finger hA hQf (isGuard_hat hQ) hG W m, hsmall,
    self_mem_nhdsWithin] with c hc hc1 (hc0 : (0 : ℝ) < c) _ _ g g'
  obtain ⟨hcf, hbc, h3, Q', hQQ', h⟩ := hc g g'
  obtain ⟨Δ⟩ := (upperTriple (D := g.diagram) hcf hbc g'.crosses h3).nonempty_multiAnalyticData
  have hv : |(-(c * r), (0 : ℝ)).1| + |(-(c * r), (0 : ℝ)).2| < 1 := by simpa using hc1
  have hv' : |(c * r, (0 : ℝ)).1| + |(c * r, (0 : ℝ)).2| < 1 := by simpa using hc1
  have hne : (-(c * r), (0 : ℝ)) ≠ (c * r, 0) := fun e => mul_ne_zero hc0.ne' hr
    (by linarith [show -(c * r) = c * r from congrArg Prod.fst e])
  have hGw : IsBandFamily (range A.diagram.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (.inl h)⟩
  have hmove : ∀ {v : ℝ × ℝ}, |v.1| + |v.2| < 1 →
      IsGuard o f s A a (bandCurve G v) Q := fun hv =>
    hQ.move hQf (hG.isSmoothCircleIsotopy_bandCurve (by simp) hv)
  obtain ⟨_, _, _, _, ht, -⟩ := (h Δ).exists_corner
  refine coordinateMatched_of_isSignedTriple g.stage.k_eq_one (h Δ)
    (.single ⟨g.upper, g'.upper, .inl (hGw.isSmoothCircleIsotopy_bandCurve hv hv')⟩)
    (holdsForGenericPath_hatDifferential_eq_zero_of_waves (D := MultiDiagram.pair _ 1 2 _)
      hGw hv hv' hne (fun _ => rfl) (fun _ => rfl) _) ?_
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · exact .inr ⟨((hmove hv).hasStrongLoopGuard (A := g.stage) hA hf).hasStrongDomainAntichain
      (union_subset (subset_offCurves_of_disjoint (D := g.diagram) (hmove hv).1)
        (range_subset_iff.2 g.diagram.w_notMem)),
      ((hmove hv').hasStrongLoopGuard (A := g'.stage) hA hf).mono subset_rfl
        (union_subset hQQ' ((range_w A m).subset.trans (singleton_subset_iff.2 ht.basepoint_mem)))⟩
  · exact .inl (bddBelow_levels_of_neg_one_notMem hf)

end RefinedNotions.SignedNaturality

end

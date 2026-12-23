import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.NullOffBands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusBandRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.BandCases
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.BandCycleExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.CycleAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscRim

/-!
# A class that dies off the discs of index zero

A sheet whose rim is in bands about the filled sutures is constant on each of them, so its class
vanishes there. If the class does not vanish on a taut piece of the three-sphere but dies off the
discs of index zero of a frame, then some disc gives a cancellation, or the piece has a product
sheet with rim in bands: a product disc, or the annulus of a cycle of bands.

## Main results

* `Canon.Sutured.Piece.HasBandRim.hasLiftOn_filled`
* `Canon.Sutured.Frame.IsNullOffBands.exists_cancellation_or_productSheet`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A sheet with rim in bands is constant on each filled suture. -/
theorem Piece.HasBandRim.hasLiftOn_filled {P : Piece N} {φ : N → ℂ} (h : P.HasBandRim φ) :
    HasLiftOn (sheetClass φ) P.filled := by
  obtain ⟨δ, hδ, -, hb, -⟩ := h
  have hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.sutures x, φ y = φ x := by
    intro x hx y hy
    obtain ⟨θ, -, -, -, -, hθ⟩ := hb x hx
    have hsub : connectedComponentIn P.sutures x ⊆
        connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (P.filled_subset hx)) fun z hz => by
          have hz' := connectedComponentIn_subset _ _ hz
          exact ⟨hz'.1, by rw [hz'.2, abs_zero]; exact hδ.le⟩
    rw [hθ y (hsub hy), hθ x (hsub (mem_connectedComponentIn (P.filled_subset hx))),
      (connectedComponentIn_subset _ _ hy).2, (P.filled_subset hx).2]
  refine ⟨fun y => Complex.arg (φ y), fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨U, hU, hxU, hUC⟩ :=
      P.isCurve_sutures.exists_nhds_subset_component (P.filled_subset hx)
    refine (continuousWithinAt_const (b := Complex.arg (φ x))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hy hyF
    rw [hconst x hx y (hUC ⟨P.filled_subset hyF, hy⟩)]
  · rfl

variable {O : Set SphereThree} {P : Piece SphereThree} {φ : SphereThree → ℂ}

/-- If a class that is not zero dies off the discs of index zero of a frame of a taut piece none of
whose product annuli has both rims parallel to filled sutures, then there is a cancellation with a
lower frame or a product sheet with rim in bands. -/
theorem Frame.IsNullOffBands.exists_cancellation_or_productSheet {F : Frame O P}
    (hnull : F.IsNullOffBands φ) (hφ : P.IsSheet φ) (hb : P.HasBandRim φ)
    (hne : ¬ IsNullSheet P φ) (ht : P.IsTaut) (hs : P.sutures.Nonempty)
    (hpar : ∀ ψ, IsProductAnnulus P ψ → ¬ ∀ x ∈ P.rim ψ, P.IsParallelToFilled ψ x) :
    (∃ P', IsCancellation P P' ∧ ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) ∨
      ∃ ψ, IsProductSheet P ψ ∧ P.HasBandRim ψ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨θ, hθ, hθe⟩ := hnull
  rcases F.zeroDisc_cases (g := sheetClass φ) hφ.continuousOn_sheetClass
      (fun h => hne (hφ.isNullSheet_iff.2 h))
      ⟨θ, hθ, fun x hx => Circle.ext (by
        rw [Circle.coe_exp, hθe x hx, coe_sheetClass (hφ.norm_eq_one x hx.1)])⟩ with
    hc | ⟨D, hD, -, ψ, hψ, hsheet, hrim, -, -, hbψ, hneψ⟩ | ⟨B, ψ, hB, -, hψ, hm, hind⟩
  · exact .inl hc
  · obtain ⟨x, hx, rfl⟩ := hD.1.1
    have hdisc : Nonempty (P.sheet ψ ≃ₜ closedBall (0 : ℂ) 1) := hsheet ▸ F.isDisc x hx
    have htwo : (P.rim ψ ∩ P.sutures).ncard = 2 := by
      have he : P.rim ψ ∩ P.sutures =
          connectedComponentIn (discSet P F.core F.disc) x ∩ P.sutures := by
        rw [hrim]
        exact Set.ext fun z => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
      rw [he]
      exact le_antisymm (not_lt.1 fun h => hD.2 ⟨hD.1, h⟩) (F.two_le_crossings x hx fun i =>
        disjoint_left.2 fun y hy h0 => hD.1.2 ⟨mem_image_of_mem _ hx, i, y, hy, h0⟩)
    have hconn : IsConnected (P.sheet ψ) := hsheet ▸ isConnected_connectedComponentIn_iff.2 hx
    exact .inr ⟨ψ, ⟨hψ.hasNormalRim_disc hN ht hdisc htwo hneψ,
      .inr ⟨hψ, hconn, hneψ, hdisc, htwo⟩⟩, hbψ⟩
  · obtain ⟨k, D, a, b, n, hcyc⟩ := F.exists_bandCycle hb.hasLiftOn_filled
      (fun h => hne (hφ.isNullSheet_iff.2 h)) hB hψ hm hind
    obtain ⟨α, hα, hc, hnα, hA, hd, hp, hq, hflat⟩ := hcyc.exists_annulus
    have hαA := hα.isProductAnnulus hN ht hs hc hnα hA hd hp hq
    obtain ⟨α', hα', hb', -⟩ := hαA.exists_normal_bandRim hflat (hpar α hαA)
    exact .inr ⟨α', hα', hb'⟩

end Canon.Sutured

end

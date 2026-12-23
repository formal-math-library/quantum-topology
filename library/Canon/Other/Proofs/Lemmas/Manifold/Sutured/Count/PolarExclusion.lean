import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Concentric
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FilledEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.KnotPoints
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.NoReturn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Nudge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PositionRounds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.Transport

/-!
# Returns at the levels of a polar piece in a window

A polar piece with planar edge whose ordinary sutures are several circles is, in a window, filled
to a sphere in zero surgery. So a middle level of index below twice the points of the knot on it
has, once the sutures are off their bigons with it, a return on the edge: a disc between the level
and the filled sutures. A piece with levels in a window of a thin knotted knot has such a level
without one, so there its ordinary sutures are connected.

## Main results

* `Canon.Sutured.IsInWindow.comap`
* `Canon.Sutured.IsInWindow.exists_return_of_isPolar`
* `Canon.Sutured.HasLevels.isPreconnected_of_isPolar`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P : Piece SphereThree}

/-- A diffeomorphism that keeps the height and is the identity near the filled sutures keeps a
piece in the window. -/
theorem IsInWindow.comap (h : IsInWindow W P) {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (he : ∀ x, P.height (e x) = P.height x) (hef : ∀ x ∈ P.filled, e =ᶠ[𝓝 x] id) :
    IsInWindow W (P.comap e) := by
  obtain ⟨points, V, H, S, hV, hsub, hfilled, hprod, hH, hout, he'⟩ := h
  set O := interior {x | e x = x}
  set V' := {w ∈ V | ∀ θ ∈ (univ : Set Circle), W.tube (θ, w) ∈ O}
  have hV' : IsOpen V' := hV.inter <| isOpen_iff_eventually.2 fun w hw =>
    isCompact_univ.eventually_forall_of_forall_eventually fun θ hθ =>
      (W.contMDiff_tube.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
        |>.preimage_mem_nhds (isOpen_interior.mem_nhds (hw θ hθ))
  have hfix : ∀ θ, ∀ w ∈ V', e (W.tube (θ, w)) = W.tube (θ, w) := fun θ w hw =>
    (interior_subset : O ⊆ {x | e x = x}) (hw.2 θ trivial)
  refine ⟨points, V', H, S, hV', fun w hw => ⟨⟨(hsub hw).1, fun θ _ =>
      mem_interior_iff_mem_nhds.2 (hef _ (hfilled ▸ mem_image_of_mem W.tube ⟨trivial, hw⟩))⟩,
    (hsub hw).2⟩, ?_, fun θ w hw => ?_, hH, fun θ w hw s hs hmem => hout θ w hw s hs ?_, he'⟩
  · rw [← hfilled]
    ext x
    refine ⟨fun hx : e x ∈ P.filled => ?_, fun hx => ?_⟩
    · rwa [e.injective (hef _ hx).self_of_nhds] at hx
    · show e x ∈ P.filled
      rwa [(hef x hx).self_of_nhds]
  · show P.height (e _) = H w ∧ P.sign (e _) = S w
    rw [hfix θ w hw]
    exact hprod θ w hw.1
  · show 0 ≤ P.height _
    rw [← he]
    exact hmem

/-- **Returns at a level of a polar piece.** A middle level of a taut polar piece in a window,
with planar edge and several ordinary sutures, of index below twice the points of the knot on it,
has a return on the edge. -/
theorem IsInWindow.exists_return_of_isPolar (hW : IsInWindow W P) (ht : P.IsTaut)
    (hne : P.filled.Nonempty) (hp : IsPolar P) (hj : ¬ IsPreconnected (P.sutures \ P.filled))
    (hplanar : ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥(F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ))
    {r : ℝ} (hr : r ∈ Ioo W.bottom W.top) (hl : P.IsRegularLevel levelHeight r)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → levelHeight x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, levelHeight y)) x))
    (hlt : P.levelIndex levelHeight r <
      2 * ((K.1.sphereImage ∩ levelHeight ⁻¹' {r}).ncard : ℤ)) :
    ∃ g : ℂ → SphereThree, P.IsReturn levelHeight r g := by
  -- the filled sutures are straight against the level
  have hF : P.IsStraightAgainst levelHeight {r} P.filled :=
    ⟨P.isClosed_filled, fun x hx => (P.filled_subset hx).1, subset_rfl, disjoint_sdiff_left,
      fun x hx => ⟨{x}, singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, ⟨x, rfl, hx⟩, by
        rw [singleton_subset_iff, disjoint_singleton_left]
        exact em _⟩⟩
  obtain ⟨e, he, hef, -, -, hpos⟩ := Piece.exists_sutures_position (L := {r})
    PropertyR.SurgerySphere.contMDiff_sphereHeight
    (fun r' hr' => Finset.mem_singleton.1 hr' ▸ hl)
    (fun x hx hs' hxr => hs x hx hs' (Finset.mem_singleton.1 hxr)) hF isOpen_univ (subset_univ _)
  obtain ⟨hl', hs', hidx, hno⟩ := hpos r (Finset.mem_singleton_self r)
  have hedge : (P.comap e).edge = P.edge := Set.ext fun x => by
    show P.height (e x) = 0 ↔ P.height x = 0
    rw [he]
  have hfilled : (P.comap e).filled = P.filled := Set.ext fun x =>
    ⟨fun hx : e x ∈ P.filled => by rwa [e.injective (hef _ hx).self_of_nhds] at hx,
      fun hx => by show e x ∈ P.filled; rwa [(hef x hx).self_of_nhds]⟩
  have hne' : (P.comap e).filled.Nonempty := hfilled ▸ hne
  rw [← hedge, ← hfilled] at hplanar
  obtain ⟨j, band, inner, outer, h3, hcap, hin, hout, houter⟩ :=
    (hp.comap e).exists_isConcentric hne' (fun h => hj <| by
      rw [Piece.comap_sutures, Piece.comap_filled, ← preimage_sdiff] at h
      exact e.toHomeomorph.isPreconnected_preimage.1 h) hplanar
  obtain ⟨S, pull, rim, hS⟩ :=
    (hW.comap he hef).exists_isFilledBy hne' hcap (σ := 1) (by simpa using hin)
      (by simpa using hout) houter hplanar
  obtain ⟨hfill, hcore, hreg⟩ := hS r hr
  obtain ⟨hpiece, hlevel⟩ := hreg hl'
  obtain ⟨u, hu, -⟩ := hfill.exists_mark
  obtain ⟨B⟩ := S.exists_blowup ⟨u, hu⟩
  obtain ⟨g, hg, hgE, hgF, -⟩ := Piece.exists_return_of_levelIndex_lt
    ⟨by linarith [W.neg_one_lt_low, W.low_lt_bottom, hr.1],
      by linarith [W.top_lt_high, W.high_lt_one, hr.2]⟩
    (ht.comap e) h3 hcap hfill hl' hs' hno hcore hpiece B (hlevel B)
    (by rwa [hidx, ← ncard_sphereImage_inter_level])
  exact ⟨g, ⟨hfilled ▸ hedge ▸ hg, hedge ▸ hgE, fun w hw hwF => hgF w hw (hfilled.ge hwF)⟩⟩

/-- A polar piece with levels in a window of a thin knotted knot has connected ordinary
sutures. -/
theorem HasLevels.isPreconnected_of_isPolar
    (h : HasLevels W P) (hK : IsThin K) (hunk : ¬ IsUnknotInSphere K.1.sphereImage)
    (ht : P.IsTaut) (hne : P.filled.Nonempty)
    (hp : IsPolar P) (hplanar : ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥(F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ)) :
    IsPreconnected (P.sutures \ P.filled) := by
  by_contra hj
  obtain ⟨r, hr, hl, hs, hidx, hno⟩ := h.exists_forall_not_isReturn hK hunk hne hplanar
  obtain ⟨g, hg⟩ :=
    h.inWindow.exists_return_of_isPolar ht hne hp hj hplanar hr hl hs (by omega)
  exact hno g hg

end Canon.Sutured

end

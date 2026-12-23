/-
The slid tangle of a link is the tangle of the link with its ends moved off the marked points.
-/
import Canon.Lemmas.Links5.Proofs.EndShift.SlideTangle
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack

/-!
# The slid tangle of a link

The proofs about the skein algebras of marked surfaces slide the curves of a link off the marked
points and lift them to framed curves with all states `+`.  The bands that thicken this tangle of
framed curves are, up to isotopy, the tangle of the link with its ends moved off the marked points
by an isotopy of the surface.

## Main definitions

* `Links5.slidLoop`, `Links5.slidArc`: the vertical bands over the slid curves.

## Main results

* `Links5.exists_thickens_shiftTangle`: squeezed into the heights between `0` and `1` they thicken
  the slid tangle.
* `Links5.isotopicB_thickens_shiftTangle`: the thickenings of the slid tangle are isotopic to the
  tangle of the link with moved ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes
open Published5.EndShift

noncomputable section

namespace Links5

variable {S : Canon.MarkedSurface} (B : ShiftBoxes S) {L : Link S} {h : Fin L.numCurves → ℝ → ℝ}
  {r : ℝ}

/-- The vertical bands over the slid loops of a link. -/
def slidLoop (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ)
    (i : Fin (Fintype.card (LoopIndex L))) : ℝ × ℝ → S.punctured × ℝ :=
  Skein.verticalBand (B.slidePunctured L.toCurveDiagram (loopOf L i)) (h (loopOf L i)) r

/-- The vertical bands over the slid arcs of a link. -/
def slidArc (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ)
    (j : Fin (Fintype.card (ArcIndex L))) : ℝ × ℝ → S.punctured × ℝ :=
  Skein.verticalBand (B.slidePunctured L.toCurveDiagram (arcOf L j)) (h (arcOf L j)) r

/-- The bands over the slid loops, read in the surface. -/
theorem val_slidLoop (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ)
    (i : Fin (Fintype.card (LoopIndex L))) (p : ℝ × ℝ) :
    (((slidLoop B L h r i p).1 : S.carrier), (slidLoop B L h r i p).2) = stageLoop B L h r 1 i p :=
  Prod.ext (slideStage_one B L _ (IsLiftHeight.mem_univ_param L i p.1)).symm rfl

/-- The bands over the slid arcs, read in the surface. -/
theorem val_slidArc (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ)
    (j : Fin (Fintype.card (ArcIndex L))) {p : ℝ × ℝ} (hp : p ∈ Skein.bandRect) :
    (((slidArc B L h r j p).1 : S.carrier), (slidArc B L h r j p).2) = stageArc B L h r 1 j p :=
  Prod.ext (slideStage_one B L _ (IsLiftHeight.mem_icc_param L j hp.1)).symm rfl

/-- The vertical bands over the slid curves are a tangle of the punctured surface. -/
theorem isTangleParam_slid (H : IsLiftHeight L h r) :
    Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) (slidLoop B L h r)
      (slidArc B L h r) := by
  refine Skein.IsTangleParam.of_preimage_val inter_subset_left inter_subset_right
    (fun x y => connectedComponentIn_inter_boundary_eq) (Skein.IsTangleParam.of_thickened_val ?_)
  rw [show (fun i p => (((slidLoop B L h r i p).1 : S.carrier), (slidLoop B L h r i p).2)) =
    stageLoop B L h r 1 from funext₂ (val_slidLoop B L h r)]
  exact (isTangleParam_stage B H zero_lt_one).congr_arcs fun j p hp => val_slidArc B L h r j hp

/-- The function that squeezes the heights has a positive derivative. -/
theorem hasDerivAt_squash (y : ℝ) : HasDerivAt squash (1 / (1 + y ^ 2) / 4) y :=
  ((Real.hasDerivAt_arctan y).div_const 4).const_add (1 / 2)

/-- The width of a squeezed vertical band. -/
theorem exists_bandWidth_squash (hr : 0 < r) (x : ℝ → S.punctured) (η : ℝ → ℝ) (t : ℝ) :
    ∃ k : ℝ, 0 < k ∧ bandWidth (Prod.map id squash ∘ Skein.verticalBand x η r) t =
      k • ((0, 1 / 4) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have hd : HasDerivAt (fun s => squash (η t + r * s)) (1 / (1 + (η t + r * 0) ^ 2) / 4 * (r * 1))
      0 :=
    HasDerivAt.comp (h₂ := squash) (h := fun s => η t + r * s) (0 : ℝ) (hasDerivAt_squash _)
      (((hasDerivAt_id (0 : ℝ)).const_mul r).const_add (η t))
  refine ⟨1 / (1 + (η t + r * 0) ^ 2) * r, by positivity, ?_⟩
  rw [bandWidth_of_vertical (fun s => rfl) hd.differentiableAt]
  refine Prod.ext (smul_zero _).symm (hd.deriv.trans ?_)
  simp only [Prod.smul_snd, smul_eq_mul]
  ring

/-- The bands over the slid curves, squeezed into the heights between `0` and `1`, run along the
slid tangle. -/
theorem isAlong_slid (H : IsLiftHeight L h r) :
    IsAlong (B.shiftTangle L h H.toIsLinkHeight).loop (B.shiftTangle L h H.toIsLinkHeight).arc
      (fun i => Prod.map id squash ∘ slidLoop B L h r i)
      (fun j => Prod.map id squash ∘ slidArc B L h r j) := by
  have hb := (B.shiftTangle L h H.toIsLinkHeight).isTangleBand
  have hc : ∀ (x : ℝ → S.punctured) (η : ℝ → ℝ) t,
      Prod.map id squash (Skein.verticalBand x η r (t, 0)) = (x t, squash (η t)) := fun x η t => by
    simp [Skein.verticalBand]
  refine ⟨fun i t => hc _ _ t, fun j t _ => hc _ _ t, fun i t => ?_, fun j t ht => ?_⟩
  · obtain ⟨k, hk, e⟩ := exists_bandWidth_squash H.width_pos
      (B.slidePunctured L.toCurveDiagram (loopOf L i)) (h (loopOf L i)) t
    exact e ▸ (isBeside_self.2 (hb.loops.independent i t)).smul_right hk
  · obtain ⟨k, hk, e⟩ := exists_bandWidth_squash H.width_pos
      (B.slidePunctured L.toCurveDiagram (arcOf L j)) (h (arcOf L j)) t
    exact e ▸ (isBeside_self.2 (hb.independent j t ht)).smul_right hk

/-- **The bands over the slid curves** are isotopic to a thickening of the slid tangle. -/
theorem exists_thickens_shiftTangle (H : IsLiftHeight L h r) :
    ∃ T T₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured, Export.IsPlusStated T ∧
      (fun p : S.punctured × ℝ => ((p.1 : S.carrier), p.2)) '' T.1.1 =
        Skein.bandSystemSet (stageLoop B L h r 1) (stageArc B L h r 1) ∧
      Thickens (B.shiftTangle L h H.toIsLinkHeight) T₁ ∧ T.IsotopicB T₁ := by
  have hd : ∀ z, 0 < deriv squash z := fun z => by
    rw [(hasDerivAt_squash z).deriv]
    positivity
  have hp := isTangleParam_slid B H
  have hp₁ := Skein.TangleStack.isTangleParam_push hp contDiff_squash hd
  have e0 : heightPath squash 1 0 0 = squash := funext fun z => by simp [heightPath]
  have e1 : heightPath squash 1 0 1 = id := funext fun z => by simp [heightPath]
  let T := Skein.StatedTangle.ofParam hp fun _ _ => (1 : ℤˣ)
  refine ⟨T, Skein.StatedTangle.ofParam hp₁ fun _ _ => 1, Skein.bandEnds_const_one_neg _, ?_,
    ⟨_, _, hp₁, isAlong_slid B H, rfl⟩, .symm (Skein.TangleStack.isotopic_push T _ _
      (contDiff_heightPath contDiff_squash 1 0) (deriv_heightPath_pos contDiff_squash hd one_pos 0)
      ?_ ?_)⟩
  · exact Skein.image_bandSystemSet_of_eqOn (fun i s t _ => val_slidLoop B L h r i (s, t))
      fun j p hp => val_slidArc B L h r j hp
  · rw [e0]
    exact Prod.ext (Skein.TangleStack.bandSystemSet_comp _ _ _)
      (funext fun l => Skein.TangleStack.bandEnds_comp _ (slidArc B L h r) (fun _ _ => 1) l)
  · rw [e1]
    exact Prod.ext (by simp) (funext fun l => by simp)

/-- **The slid tangle of a link is the tangle of the link with moved ends.**  The thickenings of the
slid tangle are isotopic to the image of the tangle of the link under an isotopy of the surface that
carries the marked points against the boundary orientation. -/
theorem isotopicB_thickens_shiftTangle (hS : S.BoundaryMarked) (H : IsLiftHeight L h r)
    {Ψ : (ℝ × S.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S.carrier)}
    (hΨ : MovesForward (-Manifold.Orientation.ofOther S.orientation)
      (S.marked : Set S.carrier) Ψ)
    {T T₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Export.IsPlusStated T)
    (e : (fun p : S.punctured × ℝ => ((p.1 : S.carrier), p.2)) '' T.1.1 =
      (fun p : S.carrier × ℝ => ((Ψ (1, p.1)).2, p.2)) '' (liftTangle hS H).1.1)
    (h₁ : Thickens (B.shiftTangle L h H.toIsLinkHeight) T₁) : T.IsotopicB T₁ := by
  obtain ⟨V, V₁, hV, hVe, hV₁, hi⟩ := exists_thickens_shiftTangle B H
  exact ((isotopicB_slide B hS H hΨ hV hT hVe e).symm.trans hi).trans (hV₁.isotopicB_self h₁)

end Links5

/-
Digging along the arcs of a tangle in a cobordism of squares.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.TopReparametrisation
import Canon.Lemmas.FiniteTypeFoundations.Topology.AttachHandles
import Canon.Lemmas.StatementNotions.RelativeCobordism.FacePoints

/-!
# Digging

Every tangle of top and bottom arcs in a cobordism of squares has an exterior that is a cobordism
of surfaces with handles: the squares with holes are the horizontal faces and each handle is the
side of a tunnel.  Every cobordism of such surfaces is the exterior of a tangle.

## Main results

* `StatementNotions.exists_digging`: digging along every tangle is possible.
* `StatementNotions.exists_tangle_digging`: every cobordism is dug from a tangle.
-/

open Set Topology FiniteTypeFoundations FiniteTypeFoundations.BottomTopTangle
open scoped unitInterval

noncomputable section

namespace StatementNotions

variable {s t : ℕ}

/-- A point of the square at the bottom that is an end of a tube is over the foot with the same disc
coordinate. -/
theorem coe_eq_of_bottom_eq_tube (B : BottomTopTangle t s) {i : Fin s} {l : Bool}
    {w : Metric.closedBall (0 : ℂ) 2} {q : standardSurface 0}
    (h : B.bottom q = B.tube (.inr i) (if l then 1 else 0, w)) :
    (q : Space) 0 = handlePoint i ((if l then -1 else 1) * (1 / 4 + (w : ℂ).im / 12)) 0 0 0 := by
  rw [bottom_eq_faceUnder B (x := q) rfl, B.tube_end, endPoint_inr] at h
  have h' := congrArg (fun p : modelSurface 0 0 => (p : Space) 0) (B.isEmbedding_param.injective h)
  rw [coe_faceUnder, coe_footFacePoint false i l (mem_closedBall_zero_iff.1 w.2)] at h'
  simpa [handlePoint] using h'

/-- A point of the square at the top that is an end of a tube is over the foot with the same disc
coordinate. -/
theorem coe_eq_of_top_eq_tube (B : BottomTopTangle t s) {i : Fin t} {l : Bool}
    {w : Metric.closedBall (0 : ℂ) 2} {q : standardSurface 0}
    (h : B.top q = B.tube (.inl i) (if l then 1 else 0, w)) :
    (q : Space) 0 = handlePoint i ((if l then 1 else -1) * (1 / 4 + (w : ℂ).im / 12)) 0 0 0 := by
  rw [top_eq_faceUnder B (x := q) rfl, B.tube_end, endPoint_inl] at h
  have h' := congrArg (fun p : modelSurface 0 0 => (p : Space) 0) (B.isEmbedding_param.injective h)
  rw [coe_faceUnder, coe_footFacePoint true i (!l) (mem_closedBall_zero_iff.1 w.2)] at h'
  cases l <;> simpa [handlePoint] using h'

/-- **Digging is possible along the arcs of every tangle.** -/
theorem exists_digging (B : BottomTopTangle t s) :
    ∃ (M : Cobordism t s) (j : C(M.carrier, B.carrier)),
      IsEmbedding j ∧ range j = B.exterior ∧ (∀ p, j (M.side p) = B.side p) ∧
      (∀ (q : standardSurface s) (q' : standardSurface 0),
        (q' : Space) = q → j (M.bottom q) = B.bottom q') ∧
      (∀ (q : standardSurface t) (q' : standardSurface 0),
        (q' : Space) = q → j (M.top q) = B.top q') ∧
      (∀ (i : Fin s) (x : I) (θ : ℝ) (q : standardSurface s),
        (q : Space) = handleTubePoint i x θ →
          j (M.bottom q) = B.tube (.inr i) (sideParam x (Circle.exp θ))) ∧
      ∀ (i : Fin t) (x : I) (θ : ℝ) (q : standardSurface t),
        (q : Space) = handleTubePoint i x θ →
          j (M.top q) = B.tube (.inl i) (sideParam (σ x) (Circle.exp θ)) := by
  obtain ⟨M, j, hj, hr, hs, hjf, hjt, hjT, -⟩ := B.exists_presents
  obtain ⟨D, hDi, hDf, hDt, -, hDR⟩ := B.isFaceArcs_top.exists_map B
  have : CompactSpace (standardSurface t) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface t)
  have := B.isTopologicalManifold.t2Space
  have hemb : IsEmbedding (j.comp M.top) := hj.comp (M.isEmbedding_param.comp
    ((modelTop t s).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  let a : standardSurface t ≃ₜ B.dugFace true := hemb.toHomeomorph.trans (Homeomorph.setCongr hjT)
  let b : standardSurface t ≃ₜ B.dugFace true :=
    ((continuous_subtype_val.comp D.continuous).isClosedEmbedding
      (Subtype.val_injective.comp hDi)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hDR)
  have hk : ∀ x, j (M.top (a.symm (b x))) = D x := fun x =>
    (congrArg Subtype.val (a.apply_symm_apply (b x)) :)
  have hrim : ∀ x : standardSurface t, max |(x : Space) 0| |(x : Space) 1| = 1 →
      b.trans a.symm x = x := fun x hx => by
    have hx2 := apply_two_eq_zero_of_rim x.2 hx
    let y : sideFaces := ⟨!₂[(x : Space) 0, (x : Space) 1, 1], hx, abs_one.le⟩
    refine M.isEmbedding_param.injective.comp modelTop_injective (hj.injective ?_)
    show j (M.top (a.symm (b x))) = j (M.top x)
    rw [hk, hDf x hx2, show M.top x = M.side y from
      congrArg M.param (modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, rfl⟩), hs]
    refine congrArg B.param (Subtype.ext ?_)
    rw [coe_faceUnder]
    rfl
  refine ⟨M.reparametrise (b.trans a.symm) hrim, j, hj, hr, fun p => ?_, fun q q' e => ?_,
    fun q q' e => ?_, fun i x θ q e => ?_, fun i x θ q e => ?_⟩
  · rw [M.reparametrise_side]; exact hs p
  · rw [M.reparametrise_bottom]; exact hjf q q' e
  · rw [M.reparametrise_top, top_eq_faceUnder B e]
    exact (hk q).trans (hDf q (mem_flatPart_of_coe_eq e))
  · rw [M.reparametrise_bottom]; exact hjt i x θ q e
  · rw [M.reparametrise_top, eq_handleTube e]
    exact (hk _).trans (hDt i x (Circle.exp θ))

/-- **Every cobordism is dug from a tangle.** -/
theorem exists_tangle_digging (M : Cobordism t s) :
    ∃ (B : BottomTopTangle t s) (j : C(M.carrier, B.carrier)),
      IsEmbedding j ∧ range j = B.exterior ∧ (∀ p, j (M.side p) = B.side p) ∧
      (∀ (q : standardSurface s) (q' : standardSurface 0),
        (q' : Space) = q → j (M.bottom q) = B.bottom q') ∧
      (∀ (q : standardSurface t) (q' : standardSurface 0),
        (q' : Space) = q → j (M.top q) = B.top q') ∧
      (∀ (i : Fin s) (x : I) (θ : ℝ) (q : standardSurface s),
        (q : Space) = handleTubePoint i x θ →
          j (M.bottom q) = B.tube (.inr i) (sideParam x (Circle.exp θ))) ∧
      ∀ (i : Fin t) (x : I) (θ : ℝ) (q : standardSurface t),
        (q : Space) = handleTubePoint i x θ →
          j (M.top q) = B.tube (.inl i) (sideParam (σ x) (Circle.exp θ)) := by
  obtain ⟨X, _, j, τ, hX, _, hn, ho, h⟩ := M.exists_isAttached (Homeomorph.refl (standardSurface t))
  have := hX.t2Space
  obtain ⟨m, hmi, hmr, hend, hms, hflatT, hflatB⟩ := h.exists_param fun _ _ _ => rfl
  have hm : IsEmbedding m := (m.continuous.isClosedEmbedding hmi).isEmbedding
  obtain ⟨o, hop⟩ := exists_preservesBoundaryOrientation hX hm hmr ho
  let B : BottomTopTangle t s :=
    { carrier := X
      isTopologicalManifold := hX
      compactSpace := inferInstance
      connectedSpace := hn
      orientation := o
      param := m
      isEmbedding_param := hm
      range_param := hmr
      preservesBoundaryOrientation := hop
      tube := τ
      isEmbedding_tube := h.isEmbedding_tube
      tube_zero := fun a w => hend a false w
      tube_one := fun a w => hend a true w
      tube_notMem := fun a x w h0 h1 h' => ((h.tube_mem_boundary_iff a _).1 h').elim h0 h1 }
  refine ⟨B, j, h.isEmbedding, h.range_eq, fun p => (hms p).symm, fun q q' e => ?_,
    fun q q' e => ?_, fun i x θ q e => ?_, fun i x θ q e => ?_⟩
  · rw [bottom_eq_faceUnder B e]
    exact (hflatB q (mem_flatPart_of_coe_eq e)).symm
  · rw [top_eq_faceUnder B e]
    exact (hflatT q (mem_flatPart_of_coe_eq e)).symm
  · rw [eq_handleTube e]
    exact (h.tube_bottom i x (Circle.exp θ)).symm
  · rw [eq_handleTube e]
    exact (h.tube_top i x (Circle.exp θ)).symm

end StatementNotions

end

import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArcProper
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Manifold.Surface.Cutting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Velocities along the edges

A differentiable curve in an open ideal arc has its velocity along the arc, and one through a
boundary point, at an inner time, along the boundary. So in a cut surface a vector at a point of
an edge of a piece whose image is transverse to the edge below is transverse to the boundary of
the piece.

## Main results

* `Canon.IdealArc.exists_mfderiv_eq_smul`: velocities of curves in an ideal arc.
* `Canon.SurfaceGluing.apply_zero_ne_zero_of_linearIndependent`: transversality in the piece.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- A differentiable curve, read in the chart at its point, has its velocity as derivative. -/
lemma hasDerivAt_extChartAt_curve {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {c : ℝ → F} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) c t) :
    HasDerivAt (fun u => extChartAt (𝓡∂ 2) (c t) (c u))
      (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) c t (1 : ℝ)) t := by
  have h := hc.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id] at h
  exact HasFDerivAt.hasDerivAt (f' := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
    mfderiv 𝓘(ℝ) (𝓡∂ 2) c t)) (h.hasFDerivAt univ_mem)

/-- The velocity at an inner time of a curve through a boundary point runs along the boundary. -/
lemma mfderiv_apply_zero_of_curve {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {c : ℝ → F} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) c t) (hb : (𝓡∂ 2).IsBoundaryPoint (c t)) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) c t (1 : ℝ)) 0 = 0 := by
  have hl := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_extChartAt_curve hc)
  have hmin : IsLocalMin (fun u => extChartAt (𝓡∂ 2) (c t) (c u) 0) t :=
    Filter.Eventually.of_forall fun u => by
      show extChartAt (𝓡∂ 2) (c t) (c t) 0 ≤ _
      rw [Skein.extChartAt_zero_of_isBoundaryPoint hb]
      exact (chartAt (EuclideanHalfSpace 2) (c t) (c u)).2
  exact hmin.hasDerivAt_eq_zero hl

variable {S : MarkedSurface}

namespace IdealArc

/-- A curve in an open ideal arc, differentiable at a time, moves along the arc there. -/
theorem exists_mfderiv_eq_smul (a : IdealArc S) {c : ℝ → S.carrier} {t₀ s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hc : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) c t₀) (h₀ : c t₀ = a s₀)
    (hmap : ∀ᶠ t in 𝓝 t₀, c t ∈ a.inner) :
    ∃ r : ℝ, (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) c t₀ (1 : ℝ)) =
      r • (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) a.toFun s₀ (1 : ℝ)) := by
  classical
  -- the parameter on the arc is continuous
  let s : ℝ → ℝ := fun t => invFunOn a.toFun (Ioo 0 1) (c t)
  have hs : ∀ᶠ t in 𝓝 t₀, s t ∈ Ioo (0 : ℝ) 1 ∧ a (s t) = c t := hmap.mono fun t ht =>
    ⟨invFunOn_mem ht, invFunOn_eq ht⟩
  have hst₀ : s t₀ = s₀ := by
    obtain ⟨h1, h2⟩ := hs.self_of_nhds
    exact a.injOn h1 hs₀ (h2.trans h₀)
  have hsc : Tendsto s (𝓝 t₀) (𝓝 s₀) := by
    let s' : ℝ → Ioo (0 : ℝ) 1 := fun t => if h : s t ∈ Ioo (0 : ℝ) 1 then ⟨s t, h⟩ else ⟨s₀, hs₀⟩
    have h' : Tendsto s' (𝓝 t₀) (𝓝 ⟨s₀, hs₀⟩) := by
      rw [a.isClosedEmbedding_openPart.isInducing.tendsto_nhds_iff, tendsto_subtype_rng]
      refine (show Tendsto c (𝓝 t₀) (𝓝 (a s₀)) from h₀ ▸ hc.continuousAt).congr' ?_
      filter_upwards [hs] with t ht
      simp only [comp_apply, s', dif_pos ht.1]
      exact ht.2.symm
    refine ((continuous_subtype_val.tendsto _).comp h').congr' ?_
    filter_upwards [hs] with t ht
    simp [s', mem_Ioo.1 ht.1]
  -- the arc and the curve in the chart
  set φ := extChartAt (𝓡∂ 2) (a s₀)
  have ha₀ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ a.toFun s₀ :=
    a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hs₀)
  have he : ContDiffAt ℝ ∞ (fun u => φ (a u)) s₀ :=
    ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt' (by simp)).comp s₀ ha₀)
  set E : EuclideanSpace ℝ (Fin 2) :=
    show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) a.toFun s₀ (1 : ℝ)
  have hE : HasDerivAt (fun u => φ (a u)) E s₀ :=
    hasDerivAt_extChartAt_curve (ha₀.mdifferentiableAt (by simp))
  have hC : HasDerivAt (fun t => φ (c t))
      (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) c t₀ (1 : ℝ)) t₀ := by
    simpa only [φ, ← h₀] using hasDerivAt_extChartAt_curve hc
  -- a functional that is one on the velocity inverts the arc
  have hE0 : E ≠ 0 := a.immersion s₀ hs₀
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (‖E‖ ^ 2)⁻¹ • innerSL ℝ E
  have hpE : p E = 1 := by
    simp [p, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hE0))]
  have hq : HasStrictDerivAt (fun u => p (φ (a u))) 1 s₀ := by
    have h := ((p.contDiff.contDiffAt.comp s₀ he).hasStrictDerivAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    have hd : HasDerivAt (fun u => p (φ (a u))) 1 s₀ := hpE ▸ p.hasFDerivAt.comp_hasDerivAt s₀ hE
    exact hd.deriv ▸ h
  set inv := hq.localInverse _ _ _ one_ne_zero
  have hinv : HasDerivAt inv 1⁻¹ (p (φ (a s₀))) :=
    (hq.to_localInverse one_ne_zero).hasDerivAt
  have hleft : ∀ᶠ u in 𝓝 s₀, inv (p (φ (a u))) = u :=
    (hq.hasStrictFDerivAt_equiv one_ne_zero).eventually_left_inverse
  have hsd : HasDerivAt s (1⁻¹ * p (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ) (𝓡∂ 2) c t₀ (1 : ℝ))) t₀ := by
    refine ((hinv.comp_of_eq t₀ (p.hasFDerivAt.comp_hasDerivAt t₀ hC) (by simp [h₀]))
      ).congr_of_eventuallyEq ?_
    filter_upwards [hs, hsc.eventually hleft] with t ht hl
    simp only [comp_apply]
    rw [← ht.2]
    exact hl.symm
  refine ⟨1⁻¹ * p (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) c t₀ (1 : ℝ)),
    hC.unique (((hE.scomp_of_eq t₀ hsd hst₀.symm)).congr_of_eventuallyEq ?_)⟩
  filter_upwards [hs] with t ht
  simp only [comp_apply, ht.2]

end IdealArc

namespace SurfaceGluing

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- A vector at a point of a boundary edge of a piece that projects to one independent of the
velocity of the edge below is transverse to the boundary. -/
theorem apply_zero_ne_zero_of_linearIndependent (hG : G.IsCompatible T Tp π)
    {k : Fin G.numPieces} {e : Fin (Tp k).numEdges} (hb : ((Tp k).edge e).IsBoundary)
    {z : (G.piece k).punctured} (hz : (z : (G.piece k).carrier) ∈ ((Tp k).edge e).inner)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hs : T.edge (π k e) s₀ = (G.proj k z : S.carrier))
    (v : EuclideanSpace ℝ (Fin 2))
    (hli : LinearIndependent ℝ ![(show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ) (𝓡∂ 2) (T.edge (π k e)).toFun s₀ (1 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => (G.proj k x : S.carrier)) z v)]) :
    v 0 ≠ 0 := by
  classical
  intro hv
  obtain ⟨u₀, hu₀, hu⟩ := hz
  let a := (Tp k).edge e
  let q : ℝ → (G.piece k).punctured := fun u =>
    if h : a u ∈ (G.piece k).punctured then ⟨a u, h⟩ else z
  have hqv : ∀ u ∈ Ioo (0 : ℝ) 1, (q u : (G.piece k).carrier) = a u := fun u hu => by
    have h : a u ∈ (G.piece k).punctured := a.notMem_marked u hu
    simp [q, h]
  have hqz : q u₀ = z := Subtype.ext ((hqv u₀ hu₀).trans hu)
  have hqd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) q u₀ := by
    refine ((ContMDiffAt.subtypeVal_comp_iff _ q u₀).1 ?_).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine (a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hu₀)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu using hqv u hu
  set w : EuclideanSpace ℝ (Fin 2) :=
    show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡∂ 2) q u₀ (1 : ℝ) with hw
  have hw0 : w 0 = 0 := mfderiv_apply_zero_of_curve hqd
    ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
      (hb ⟨u₀, hu₀, (hqv u₀ hu₀).symm⟩))
  have hwne : w ≠ 0 := fun h => a.immersion u₀ hu₀ <| by
    rw [show mfderiv 𝓘(ℝ) (𝓡∂ 2) a.toFun u₀ = mfderiv 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ q) u₀ from
      Filter.EventuallyEq.mfderiv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu using (hqv u hu).symm),
      mfderiv_comp u₀ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hqd]
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : (G.piece k).punctured →
      _) (q u₀)) h).trans
      (map_zero _)
  have hp : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun x => (G.proj k x : S.carrier)) (q u₀) :=
    ((contMDiff_subtype_val (n := ∞)).comp (G.proj_contMDiff k)).mdifferentiableAt (by simp)
  obtain ⟨r, hr⟩ := (T.edge (π k e)).exists_mfderiv_eq_smul hs₀ (hp.comp u₀ hqd)
    (by simp [hqz, hs]) (by
      filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu
      exact (hG.1 k e).subset ⟨q u, ⟨u, hu, (hqv u hu).symm⟩, rfl⟩)
  rw [mfderiv_comp u₀ hp hqd] at hr
  -- both vectors lie on the line along the boundary
  have hw1 : w 1 ≠ 0 := fun h => hwne (PiLp.ext fun i => by fin_cases i <;> assumption)
  have hvw : v = (v 1 / w 1) • w := PiLp.ext fun i => by
    fin_cases i
    · simp [hv, hw0]
    · simp [div_mul_cancel₀ _ hw1]
  have key : (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x => (G.proj k x : S.carrier)) z v) = (v 1 / w 1 * r) •
        (show EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ) (𝓡∂ 2) (T.edge (π k e)).toFun s₀ (1 : ℝ)) := by
    rw [← smul_smul, ← hr, ← hqz]
    conv_lhs => rw [hvw]
    exact map_smul _ _ _
  obtain ⟨-, h⟩ := LinearIndependent.pair_iff.1 hli (v 1 / w 1 * r) (-1)
    (by rw [key, neg_one_smul, add_neg_cancel])
  norm_num at h

end SurfaceGluing

end Canon

end

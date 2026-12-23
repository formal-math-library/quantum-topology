/-
Smooth families of one-forms on a closed three-manifold are co-closed up to differentials.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions
import Canon.Lemmas.SpectralFlow.RegularScale.PartialInverse

/-!
# Co-closed families

The one-forms of a smooth family on a closed three-manifold are co-closed up to the differentials of
a smooth family of functions.  The functions are the first components of sections `v` for which
`T² v = -T (0, a, 0)`, for the free operator `T`.

## Main result

* `MonopoleFloer.exists_coclosed_family`: the functions.
-/

open scoped ContDiff
open Set Manifold FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction spinorSMul)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **The one-forms of a smooth family are co-closed** up to the differentials of a smooth family of
functions. -/
theorem exists_coclosed_family (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {a : ℝ → Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2) :
    ∃ f : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) ∧
      ∀ t, orbitAdjoint he u 0 (a t - (orbitDirection he u 0 (f t)).1, 0) = 0 := by
  obtain ⟨o, e, rfl⟩ := FrameHodge.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨R, hR0, hR, -, hRb⟩ := hT.exists_partialInverse
  have hz : IsSmoothFamily fun t => ((a t, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  set p : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    pairSection e.isFrame (isSmoothField_slice hz t)
  have hps : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t) :=
    isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hz⟩
  have hp := (hj.isSmoothFamily_iff hc).1 hps
  have hb (n : ℕ) := (hT.isScaleBounded_id (n.le_add_right 2)).comp
    ((hRb (n + 1)).comp ((hRb n).comp (hT.isScaleBounded_self n)))
  set v : ℝ → FrameFields e.isFrame SpinorPair := fun t => -R (R (freeOperator hn (p t)))
  have hv := isSmoothFamily_triple ((hj.isSmoothFamily_iff (p := v) hc).2 fun n => by
    have h1 (t : ℝ) : hT.embed n (v t) =
        -SolvableOperator.scaleMap (hb n) (hT.embed (n + 1) (p t)) := by
      rw [SolvableOperator.scaleMap_embed, map_neg]
      rfl
    simp only [h1]
    exact ((SolvableOperator.scaleMap (hb n)).contDiff.comp (hp (n + 1))).neg)
  have h1 (t : ℝ) : -freeOperator hn (-freeOperator hn (v t)) = -freeOperator hn (p t) := by
    rw [map_neg, neg_neg, map_neg, map_neg, hR _ fun z hz => hR0 _ z hz,
      hR _ fun z hz => by rw [hT.isSymmetric, hz, inner_zero_right]]
  have h2 (w : FrameFields e.isFrame SpinorPair) : extendedSection.symm ⇑(-freeOperator hn w) =
      pairHessian e.isFrame u 0 0 (extendedSection.symm ⇑w) :=
    (congrArg (fun x : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑x)
      (neg_neg _)).trans (LinearEquiv.symm_apply_apply _ _)
  refine ⟨fun t => (extendedSection.symm ⇑(v t)).1, hv.1, fun t => funext fun y => ?_⟩
  set w := extendedSection.symm ⇑(v t) with hwv
  have hw : IsSmoothExtended w := isSmoothExtended_symm (v t).contMDiff
  have hq : IsTame e.isFrame u 0 := isTame_zero_of_frame hu hu0
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) h0 hw.2
  have ho := isSmoothField_orbitDirection (he := e.isFrame) hw.1 hn h0
  have h3 : orbitAdjoint e.isFrame u 0 (fieldDerivative (gradient e.isFrame u 0) ![w.2] 0) y =
      0 := by
    rw [orbitAdjoint_fieldDerivative hu hu0 hq h0 hw.2, show (gradient e.isFrame u 0 0).2 = 0 from
      gradient_reducible_snd hu hu0 hq contMDiff_const]
    simp [spinorSMul]
  have h4 := congrFun (congrArg Prod.fst ((h2 _).symm.trans
    ((congrArg (fun w : FrameFields e.isFrame SpinorPair => extendedSection.symm ⇑w)
      (h1 t)).trans (h2 _)))) y
  rw [h2, ← hwv, show extendedSection.symm ⇑(p t) = (0, (a t, 0)) from
    LinearEquiv.symm_apply_apply _ _] at h4
  have h5 := orbitAdjoint_add hn h0 hD ho y
  have h6 := orbitAdjoint_add hn h0 (h := (a t - (orbitDirection e.isFrame u 0 w.1).1, 0))
    ⟨(hz.1.comp (contMDiff_const.prodMk contMDiff_id)).sub ho.1, contMDiff_const⟩ ho y
  have h7 : ((a t - (orbitDirection e.isFrame u 0 w.1).1, 0) : Field Y) +
      orbitDirection e.isFrame u 0 w.1 = (a t, 0) :=
    Prod.ext (sub_add_cancel _ _) (funext fun y => by simp [orbitDirection, spinorSMul])
  rw [h7] at h6
  rw [h3, zero_add] at h5
  exact right_eq_add.1 (h5.symm.trans (h4.trans h6))

end MonopoleFloer

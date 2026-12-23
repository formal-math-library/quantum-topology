/-
Derivatives of tree coordinates and of the parametrization of the last point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Chart
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.FillInsert
import Canon.Lemmas.QuantisationTheory.BVBFV.TopFormIntegrable

/-!
# Derivatives in tree coordinates

The derivative of the positions is injective where no relative scale vanishes.  So the position
of the last point, over a parametrization of the fibre of forgetting it, has a derivative in
its own coordinates whose determinant has one sign.  In a chart the coordinates followed by
positions and the immersion are the identity on configurations, and so are their derivatives.

## Main definitions

* `QuantisationTheory.BVBFV.embeddingTangent`: the derivative of the embedding at several points.
* `QuantisationTheory.BVBFV.blowupTangent`: that of the blow-up.

## Main results

* `QuantisationTheory.BVBFV.ClusterTree.exists_sign_det`
* `QuantisationTheory.BVBFV.TreeChart.toCoords_spec`
* `QuantisationTheory.BVBFV.TreeChart.fderiv_comp_toCoords`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

namespace ClusterTree

variable {n m : ℕ} (T : ClusterTree n m)

theorem contDiff_axisScale (S : T.Node) : ContDiff ℝ ∞ fun x => T.axisScale x S :=
  contDiff_const.mul
    (((EuclideanSpace.proj (T.axisComp S)).contDiff.comp
      (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) (T.axisPoint S))).sub
    ((EuclideanSpace.proj (T.axisComp S)).contDiff.comp
      (contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) (T.lead S))))

/-- The coordinates are smooth where no scale vanishes. -/
theorem contDiffAt_coordinates {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ S, T.axisScale x S ≠ 0) : ContDiffAt ℝ ∞ T.coordinates x := by
  refine contDiffAt_pi.2 fun i => ?_
  have happ : ∀ k, ContDiffAt ℝ ∞ (fun x : Fin m → EuclideanSpace ℝ (Fin n) => x k) x :=
    fun k => (contDiff_apply ℝ _ k).contDiffAt
  simp only [coordinates]
  rcases T.parent i with _ | P
  · exact happ i
  have hu : ContDiffAt ℝ ∞
      (fun x => (T.axisScale x P)⁻¹ • (x i - x (T.lead P))) x :=
    ((T.contDiff_axisScale P).contDiffAt.inv (hx P)).smul ((happ i).sub (happ _))
  have hr : ContDiffAt ℝ ∞ (fun x => T.axisRelScale x P) x := by
    unfold axisRelScale
    rcases T.next P with _ | U
    · exact (T.contDiff_axisScale P).contDiffAt
    · exact (T.contDiff_axisScale P).contDiffAt.div (T.contDiff_axisScale U).contDiffAt (hx U)
  by_cases hj : i = T.axisPoint P <;> simp only [hj, if_true, if_false]
  · subst hj
    exact hu.add ((hr.sub ((EuclideanSpace.proj (T.axisComp P)).contDiff.contDiffAt.comp x hu)).smul
      contDiffAt_const)
  · exact hu

/-- **The derivative of the positions is injective** where no relative scale vanishes. -/
theorem injective_fderiv_position {q : Fin m → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ S, T.relScale q S ≠ 0) : Injective (fderiv ℝ T.position q) := by
  have hx : ∀ S, T.axisScale (T.position q) S ≠ 0 := fun S => by
    rw [T.axisScale_position]
    exact scale_ne_zero hq S
  have hev : T.coordinates ∘ T.position =ᶠ[𝓝 q] id := by
    filter_upwards [(isOpen_iInter_of_finite fun S => isOpen_ne.preimage
      (T.contDiff_relScale S).continuous).mem_nhds (mem_iInter.2 fun S => hq S)] with q' hq'
    exact coordinates_position fun S => mem_iInter.1 hq' S
  have h := (fderiv_comp q ((T.contDiffAt_coordinates hx).differentiableAt (by simp))
    (T.contDiff_position.differentiable (by simp) q)).symm
  rw [hev.fderiv_eq, fderiv_id] at h
  intro v w hvw
  have h1 := congrArg (fun L => L v) h
  have h2 := congrArg (fun L => L w) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hvw]

/-- Coordinates of positions with positive scales have positive relative scales. -/
theorem coordinates_mem_posCoords {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ S, 0 < T.axisScale x S) : T.coordinates x ∈ T.posCoords := fun S => by
  rw [relScale_coordinates, axisRelScale]
  rcases T.next S with _ | U
  · exact hx S
  · exact div_pos (hx S) (hx U)

end ClusterTree

namespace ClusterTree

variable {n m : ℕ} {T : ClusterTree n (m + 1)} {hT : T.IsForgettable}
  {par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
    Fin (m + 1) → EuclideanSpace ℝ (Fin n)}

/-- Forgetting keeps positive scales positive. -/
theorem forgetCoords_mem_posCoords {q : Fin (m + 1) → EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ T.posCoords) : T.forgetCoords hT q ∈ (T.forget hT).posCoords := fun S => by
  rw [T.relScale_forgetCoords hT]
  exact Finset.prod_pos fun U _ => hq U

/-- The derivative of the last position in the coordinates of the last point. -/
def lastDeriv (T : ClusterTree n (m + 1))
    (par : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
      Fin (m + 1) → EuclideanSpace ℝ (Fin n))
    (z : (Fin m → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ (fun z => T.position (par z) (Fin.last m)) z).comp
    (ContinuousLinearMap.inr ℝ _ _)

/-- **The determinant of this derivative has one sign.** -/
theorem exists_sign_det (hpar : T.IsFill hT par) :
    ∃ σ : ℝ, ∀ z, par z ∈ T.posCoords → (SignType.sign (T.lastDeriv par z).det : ℝ) = σ := by
  set U := par ⁻¹' T.posCoords
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ par z := fun z hz =>
    ((hpar.contDiffOn z hz).contDiffAt (hpar.isOpen_preimage.mem_nhds hz)).differentiableAt
      (by simp)
  have hne : ∀ z ∈ U, (T.lastDeriv par z).det ≠ 0 := by
    intro z hz
    refine fun h0 => (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot'.2 ?_)
    intro v hv
    have hd := fderiv_comp z (T.contDiff_position.differentiable (by simp) (par z)) (hdiff z hz)
    have hpos : ∀ᶠ z' in 𝓝 z, z' ∈ U := hpar.isOpen_preimage.mem_nhds hz
    have hlast : (ContinuousLinearMap.proj (Fin.last m)).comp (fderiv ℝ par z) =
        ContinuousLinearMap.snd ℝ (Fin m → EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      by
      have h1 := (hasFDerivAt_pi'.1 (hdiff z hz).hasFDerivAt (Fin.last m)).congr_of_eventuallyEq
        (f₁ := Prod.snd) (hpos.mono fun z' hz' => (hpar.last_eq z' hz').symm)
      exact h1.unique hasFDerivAt_snd
    have hold : ∀ i : Fin m, fderiv ℝ (fun z' => T.position (par z') i.castSucc) z (0, v) = 0 := by
      intro i
      have h2 : (fun z' => T.position (par z') i.castSucc) =ᶠ[𝓝 z]
          (fun z' => (T.forget hT).position z'.1 i) := hpos.mono fun z' hz' => by
        show T.position (par z') i.castSucc = (T.forget hT).position z'.1 i
        rw [← T.position_forgetCoords hT (par z') i, hpar.forget_eq z' hz']
      rw [h2.fderiv_eq]
      have h3 := ((contDiff_pi.1 (T.forget hT).contDiff_position i).differentiable
        (by simp) z.1).hasFDerivAt.comp z (hasFDerivAt_fst (p := z))
      rw [show fderiv ℝ (fun z' => (T.forget hT).position z'.1 i) z = _ from h3.fderiv]
      simp
    have hall : fderiv ℝ T.position (par z) (fderiv ℝ par z (0, v)) = 0 := by
      funext i
      have h4 : DifferentiableAt ℝ (fun z' => T.position (par z')) z :=
        (T.contDiff_position.differentiable (by simp) (par z)).comp z (hdiff z hz)
      have h5 := congrArg (fun L => L (0, v) i) hd
      simp only [ContinuousLinearMap.comp_apply] at h5
      rw [Pi.zero_apply, ← h5,
        show fderiv ℝ (T.position ∘ par) z (0, v) i =
          fderiv ℝ (fun z' => T.position (par z') i) z (0, v) from
          (congrArg (fun L => L (0, v)) ((hasFDerivAt_pi'.1 h4.hasFDerivAt i).fderiv)).symm]
      induction i using Fin.lastCases with
      | last => exact hv
      | cast i => exact hold i
    have h6 := T.injective_fderiv_position (fun S => (hz S).ne') (hall.trans (map_zero _).symm)
    have h7 := congrArg (fun L => L (0, v)) hlast
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h6,
      ContinuousLinearMap.coe_snd'] at h7
    exact h7.symm
  have hcont : ContinuousOn (fun z => (T.lastDeriv par z).det) U := by
    have h1 : ContDiffOn ℝ ∞ (fun z => T.position (par z) (Fin.last m)) U :=
      (contDiff_pi.1 T.contDiff_position (Fin.last m)).comp_contDiffOn hpar.contDiffOn
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      ((h1.continuousOn_fderiv_of_isOpen hpar.isOpen_preimage (by simp)).clm_comp
        continuousOn_const)
  have hconn : IsPreconnected U := by
    have himage : U = (fun q => (T.forgetCoords hT q, q (Fin.last m))) '' T.posCoords := by
      ext z
      refine ⟨fun hz => ⟨par z, hz, Prod.ext (hpar.forget_eq z hz) (hpar.last_eq z hz)⟩, ?_⟩
      rintro ⟨q, hq, rfl⟩
      show par _ ∈ T.posCoords
      rw [hpar.eq_self q hq]
      exact hq
    rw [himage]
    exact T.convex_posCoords.isPreconnected.image _ ((T.contDiff_forgetCoords hT).continuous.prodMk
      (continuous_apply _)).continuousOn
  by_cases hneg : ∃ z₁ ∈ U, (T.lastDeriv par z₁).det < 0
  · refine ⟨-1, fun z hz => ?_⟩
    obtain ⟨z₁, hz₁, h₁⟩ := hneg
    have hlt : (T.lastDeriv par z).det < 0 := by
      refine lt_of_not_ge fun hge => ?_
      obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value hz₁ hz hcont
        (⟨h₁.le, hge⟩ : (0 : ℝ) ∈ Icc _ _)
      exact hne w hw hw0
    rw [sign_neg hlt]
    simp
  · push Not at hneg
    exact ⟨1, fun z hz => by
      rw [sign_pos (lt_of_le_of_ne (hneg z hz) (hne z hz).symm)]
      simp⟩

end ClusterTree

variable {n m D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- The derivative of `ε` at several points. -/
def embeddingTangent (ε : N → EuclideanSpace ℝ (Fin D)) (y : Fin m → N) :
    (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin D) :=
  ContinuousLinearMap.pi fun i =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin D) from
      mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i)).comp (ContinuousLinearMap.proj i)

/-- The derivative of the blow-up of the configuration in the embedding. -/
def blowupTangent (ε : N → EuclideanSpace ℝ (Fin D)) (y : Fin m → N) :
    (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] BlowupSpace D m :=
  (fderiv ℝ blowupMap (ε ∘ y)).comp (embeddingTangent ε y)

variable {ε : N → EuclideanSpace ℝ (Fin D)}

namespace TreeChart

variable (C : TreeChart (n := n) ε m)

/-- The configuration in the immersions with given coordinates. -/
def immersed (q : Fin m → EuclideanSpace ℝ (Fin n)) : Fin m → EuclideanSpace ℝ (Fin D) :=
  fun i => chartImmersion ε (C.centre i) (C.tree.position q i)

/-- **Coordinates of a configuration in the domain.** -/
theorem toCoords_spec {y : Fin m → N} (hy : Injective y) (hz : blowupMap (ε ∘ y) ∈ C.domain) :
    C.toCoords (blowupMap (ε ∘ y)) ∈ C.coords ∧
      C.toCoords (blowupMap (ε ∘ y)) ∈ C.tree.posCoords ∧
      (∀ i, y i ∈ (extChartAt (𝓡 n) (C.centre i)).source ∧
        C.tree.position (C.toCoords (blowupMap (ε ∘ y))) i =
          extChartAt (𝓡 n) (C.centre i) (y i)) ∧
      C.immersed (C.toCoords (blowupMap (ε ∘ y))) = ε ∘ y ∧
      C.blowup (C.toCoords (blowupMap (ε ∘ y))) = blowupMap (ε ∘ y) := by
  obtain ⟨hsrc, hq, hpos⟩ := C.toCoords_blowupMap y hy hz
  have hmem : C.toCoords (blowupMap (ε ∘ y)) ∈ C.coords := C.mapsTo_toCoords hz
  have hp : C.toCoords (blowupMap (ε ∘ y)) ∈ C.tree.posCoords :=
    hq ▸ C.tree.coordinates_mem_posCoords hpos
  have hposition : C.tree.position (C.toCoords (blowupMap (ε ∘ y))) =
      fun i => extChartAt (𝓡 n) (C.centre i) (y i) :=
    hq ▸ C.tree.position_coordinates fun S => (hpos S).ne'
  have him : C.immersed (C.toCoords (blowupMap (ε ∘ y))) = ε ∘ y := funext fun i => by
    simp only [immersed, hposition, chartImmersion, comp_apply]
    rw [(extChartAt (𝓡 n) (C.centre i)).left_inv (hsrc i)]
  refine ⟨hmem, hp, fun i => ⟨hsrc i, congrFun hposition i⟩, him, ?_⟩
  rw [(C.blowup_eq _ hmem hp).2]
  exact congrArg blowupMap him

/-- The immersed configuration is smooth in the coordinates. -/
theorem contDiffOn_immersed [IsManifold (𝓡 n) ∞ N]
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) :
    ContDiffOn ℝ ∞ C.immersed C.coords :=
  contDiffOn_pi.2 fun i => (contDiffOn_chartImmersion h₁ _).comp
    (contDiff_pi.1 C.tree.contDiff_position i).contDiffOn fun q hq => C.position_mem q hq i

variable [IsManifold (𝓡 n) ∞ N]

/-- **Coordinates followed by the immersed configuration differentiate to the identity.** -/
theorem fderiv_comp_toCoords (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) {y : Fin m → N} (hy : Injective y)
    (hz : blowupMap (ε ∘ y) ∈ C.domain) :
    (fderiv ℝ C.immersed (C.toCoords (blowupMap (ε ∘ y)))).comp
        ((fderiv ℝ C.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent (n := n) ε y)) =
      embeddingTangent ε y := by
  obtain ⟨hcoords, -, hsrc, him, -⟩ := C.toCoords_spec hy hz
  set z := blowupMap (ε ∘ y)
  set u₀ : Fin m → EuclideanSpace ℝ (Fin n) := fun i => extChartAt (𝓡 n) (C.centre i) (y i)
  set U : (Fin m → EuclideanSpace ℝ (Fin n)) → Fin m → EuclideanSpace ℝ (Fin D) :=
    fun u i => chartImmersion ε (C.centre i) (u i)
  have hU0 : U u₀ = ε ∘ y := funext fun i => congrArg ε
    ((extChartAt (𝓡 n) (C.centre i)).left_inv (hsrc i).1)
  have htarget : ∀ i, u₀ i ∈ (extChartAt (𝓡 n) (C.centre i)).target := fun i =>
    (extChartAt (𝓡 n) (C.centre i)).map_source (hsrc i).1
  have himmd : ∀ i, DifferentiableAt ℝ (chartImmersion (n := n) ε (C.centre i)) (u₀ i) := fun i =>
    ((contDiffOn_chartImmersion h₁ (C.centre i)).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (htarget i))).differentiableAt (by simp)
  have hdU : DifferentiableAt ℝ U u₀ :=
    differentiableAt_pi.2 fun i => DifferentiableAt.comp (g := chartImmersion ε (C.centre i)) u₀
      (himmd i) (differentiableAt_apply i u₀)
  have hεy : Injective (ε ∘ y) := h₂.comp hy
  have hblow : ContDiffAt ℝ ∞ blowupMap (U u₀) := hU0.symm ▸ contDiffAt_blowupMap hεy
  have hopen : IsOpen {x : Fin m → EuclideanSpace ℝ (Fin D) | Injective x} := by
    rw [show {x : Fin m → EuclideanSpace ℝ (Fin D) | Injective x} =
        ⋂ a, ⋂ b, ⋂ (_ : a ≠ b), {x | x a ≠ x b} from
      Set.ext fun x => by simp [Injective, not_imp_not]]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply a) (continuous_apply b)
  have hev : (fun u => C.immersed (C.toCoords (blowupMap (U u)))) =ᶠ[𝓝 u₀] U := by
    filter_upwards [hdU.continuousAt.preimage_mem_nhds (hopen.mem_nhds (hU0.symm ▸ hεy :
        Injective (U u₀))),
      (hblow.continuousAt.comp hdU.continuousAt).preimage_mem_nhds (C.isOpen_domain.mem_nhds
        (show blowupMap (U u₀) ∈ C.domain from hU0.symm ▸ hz))] with u hu hu'
    set y' : Fin m → N := fun i => (extChartAt (𝓡 n) (C.centre i)).symm (u i)
    have hy' : Injective y' := fun a b h => hu (congrArg ε h)
    exact (C.toCoords_spec hy' hu').2.2.2.1
  have hdtoC : DifferentiableAt ℝ C.toCoords z :=
    (C.contDiffOn_toCoords.contDiffAt (C.isOpen_domain.mem_nhds hz)).differentiableAt (by simp)
  have hdim : DifferentiableAt ℝ C.immersed (C.toCoords z) :=
    ((C.contDiffOn_immersed h₁).contDiffAt (C.isOpen_coords.mem_nhds hcoords)).differentiableAt
      (by simp)
  have hdblow : DifferentiableAt ℝ blowupMap (U u₀) := hblow.differentiableAt (by simp)
  have hz' : blowupMap (U u₀) = z := congrArg blowupMap hU0
  have hchain : ((fderiv ℝ C.immersed (C.toCoords z)).comp ((fderiv ℝ C.toCoords z).comp
      (fderiv ℝ blowupMap (ε ∘ y)))).comp (fderiv ℝ U u₀) = fderiv ℝ U u₀ := by
    have h5 : HasFDerivAt (fun u => blowupMap (U u))
        ((fderiv ℝ blowupMap (U u₀)).comp (fderiv ℝ U u₀)) u₀ :=
      hdblow.hasFDerivAt.comp u₀ hdU.hasFDerivAt
    have h6 : HasFDerivAt (fun u => C.toCoords (blowupMap (U u)))
        ((fderiv ℝ C.toCoords z).comp ((fderiv ℝ blowupMap (U u₀)).comp (fderiv ℝ U u₀))) u₀ :=
      HasFDerivAt.comp u₀ (hz'.symm ▸ hdtoC.hasFDerivAt) h5
    have h7 : HasFDerivAt (fun u => C.immersed (C.toCoords (blowupMap (U u))))
        ((fderiv ℝ C.immersed (C.toCoords z)).comp ((fderiv ℝ C.toCoords z).comp
          ((fderiv ℝ blowupMap (U u₀)).comp (fderiv ℝ U u₀)))) u₀ :=
      HasFDerivAt.comp (g := C.immersed) u₀ (hz'.symm ▸ hdim.hasFDerivAt) h6
    have h8 := (h7.congr_of_eventuallyEq hev.symm).unique hdU.hasFDerivAt
    rw [hU0] at h8
    exact h8
  refine ContinuousLinearMap.ext fun w => ?_
  set w' : Fin m → EuclideanSpace ℝ (Fin n) := fun i =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      tangentCoordChange (𝓡 n) (y i) (C.centre i) (y i)) (w i)
  have hw : fderiv ℝ U u₀ w' = embeddingTangent ε y w := by
    have h9 : HasFDerivAt U (ContinuousLinearMap.pi fun i =>
        (fderiv ℝ (chartImmersion ε (C.centre i)) (u₀ i)).comp (ContinuousLinearMap.proj i)) u₀ :=
      hasFDerivAt_pi.2 fun i => HasFDerivAt.comp (g := chartImmersion ε (C.centre i)) u₀
        (himmd i).hasFDerivAt (hasFDerivAt_apply (𝕜 := ℝ) i u₀)
    rw [h9.fderiv]
    funext i
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, embeddingTangent, w']
    rw [show chartImmersion ε (C.centre i) = ε ∘ (extChartAt (𝓡 n) (C.centre i)).symm from rfl,
      fderiv_comp_extChartAt_symm h₁ (C.centre i) (htarget i)]
    have hleft : (extChartAt (𝓡 n) (C.centre i)).symm (u₀ i) = y i :=
      (extChartAt (𝓡 n) (C.centre i)).left_inv (hsrc i).1
    rw [hleft]
    refine congrArg (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y i)) ?_
    exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, (hsrc i).1⟩,
      mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source _))
  have h10 := congrArg (fun L => L w') hchain
  simp only [ContinuousLinearMap.comp_apply, hw] at h10
  simpa [blowupTangent] using h10

end TreeChart

end QuantisationTheory.BVBFV

end

/-
The oriented loop round a puncture.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Surface.PunctureDisc
import Canon.Lemmas.Surface.PunctureLoop
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The oriented loop round a puncture

Coordinates about a point `p` of an oriented surface that preserve the orientation at their centre
send the anticlockwise unit circle to one class of the extension read in `S ∖ p`, whatever the
coordinates and the path to the base point.

## Main results

* `Surface.PunctureMarking.mk_loopClass_eq_of_homotopic`: freely homotopic loops that die in the
  surface have one class.
* `Surface.PunctureMarking.mk_loopClass_eq_of_preservesAt`: they all give the same class.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface.PunctureMarking

variable {S : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)}

/-- Freely homotopic loops of the punctured surface that die in the surface have one class in the
extension, whatever the paths to the base point. -/
theorem mk_loopClass_eq_of_homotopic {c c' : C(Circle, ({p}ᶜ : Set S))} (δ : Path (c 1) q)
    (δ' : Path (c' 1) q) (hc : loopClass c δ ∈ punctureKernel p q) (hom : c.Homotopic c') :
    (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) =
      QuotientGroup.mk (loopClass c' δ') := by
  obtain ⟨H⟩ := hom
  let gen : FundamentalGroup Circle 1 := FundamentalGroup.circleClass (ContinuousMap.id Circle)
  set ε : Path (c 1) q := (H.evalAt 1).trans δ' with hε
  have hcls : ∀ f : C(Circle, ({p}ᶜ : Set S)),
      FundamentalGroup.circleClass f = FundamentalGroup.map f 1 gen := fun f => rfl
  have h : (loopClass c' δ').unop =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ε (FundamentalGroup.circleClass c) := by
    change FundamentalGroup.fundamentalGroupMulEquivOfPath δ' (FundamentalGroup.circleClass c') = _
    rw [hε, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hcls, hcls,
      ← FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy H 1 gen]
  have hl : FundamentalGroup.fundamentalGroupMulEquivOfPath ε (FundamentalGroup.circleClass c) =
      MulAut.conj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans ε)))
        (loopClass c δ).unop := by
    rw [← FundamentalGroup.fundamentalGroupMulEquivOfPath_loop,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans δ.symm ε]
    exact congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath ε)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply δ _).symm
  set l : FundamentalGroup.Concat ({p}ᶜ : Set S) q :=
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.symm.trans ε)))
  have hz : loopClass c' δ' = l⁻¹ * loopClass c δ * l := by
    refine MulOpposite.unop_injective ?_
    rw [h, hl, MulAut.conj_apply]
    simp only [MulOpposite.unop_mul, MulOpposite.unop_inv, l, MulOpposite.unop_op, mul_assoc]
  rw [hz, QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_assoc,
    commute_mk_of_mem_punctureKernel hc, ← mul_assoc, ← QuotientGroup.mk_mul, inv_mul_cancel,
    QuotientGroup.mk_one, one_mul]

/-- In a disc about the puncture the unit circle is freely homotopic to every smaller one. -/
theorem homotopic_circle_scale {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D)
    (h0 : D 0 = p) {ρ : ℝ} (hρ : 0 < ρ) {c c' : C(Circle, ({p}ᶜ : Set S))}
    (hc : ∀ z, (c z : S) = D (circlePlane z))
    (hc' : ∀ z, (c' z : S) = D (ρ • circlePlane z)) : c.Homotopic c' := by
  let r : I → ℝ := fun t => 1 - (t : ℝ) + (t : ℝ) * ρ
  have hr : ∀ t, r t ≠ 0 := fun t => by
    have h1 := t.2.1
    have h2 := t.2.2
    rcases eq_or_lt_of_le h2 with h | h
    · simp [r, h, hρ.ne']
    · simp only [r]
      nlinarith [mul_nonneg h1 hρ.le]
  have hne : ∀ tz : I × Circle, D (r tz.1 • circlePlane tz.2) ∈ ({p}ᶜ : Set S) := fun tz h => by
    rw [mem_singleton_iff, ← h0] at h
    have h' := (smul_eq_zero.1 (hD.injective h)).resolve_left (hr _)
    have := norm_circlePlane tz.2
    rw [h', norm_zero] at this
    exact zero_ne_one this
  refine ⟨⟨⟨fun tz => ⟨_, hne tz⟩, Continuous.subtype_mk (hD.continuous.comp
    ((Continuous.comp (by fun_prop : Continuous r) continuous_fst).smul
      (continuous_circlePlane.comp continuous_snd))) _⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact Subtype.ext (by simp [r, hc])
  · exact Subtype.ext (by simp [r, hc'])

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A map of the plane preserving orientation at `0` has, in the chart at the image of `0`, a
derivative that carries the standard orientation to the given one. -/
theorem exists_hasFDerivAt_chart [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}
    {D : EuclideanSpace ℝ (Fin 2) → S} (h0 : D 0 = p)
    (hD : (Manifold.Orientation.euclidean 2).PreservesAt o D 0) :
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun v => chartAt (EuclideanSpace ℝ (Fin 2)) p (D v))
          (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 ∧
        Orientation.map _ A.toLinearEquiv ((Manifold.Orientation.euclidean 2).toFun 0) =
          (o.toFun p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
            (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) := by
  subst h0
  obtain ⟨A, hA, hAo⟩ := hD
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) D 0 := by
    by_contra h
    have h1 := hA (EuclideanSpace.single 0 1)
    rw [mfderiv_zero_of_not_mdifferentiableAt h] at h1
    have h2 : A' (EuclideanSpace.single 0 (1 : ℝ)) = 0 := h1
    simpa using congrArg (fun v => v 0) (A'.map_eq_zero_iff.1 h2)
  have hm := hd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
    chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, Function.comp_id] at hm
  refine ⟨A'.toContinuousLinearEquiv, ?_, ?_⟩
  · refine (hasFDerivWithinAt_univ.1 (by exact hm)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v => (hA v).symm
  · have h : Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr A'.finrank_eq)
        (Orientation.map _ A' ((Manifold.Orientation.euclidean 2).toFun 0)) = o.toFun (D 0) := hAo
    simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at h
    exact h

/-- Two systems of coordinates that preserve the orientation at the puncture send the unit circle
to freely homotopic loops of the punctured surface. -/
theorem homotopic_of_preservesAt [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}
    {D D' : EuclideanSpace ℝ (Fin 2) → S}
    (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (ho : (Manifold.Orientation.euclidean 2).PreservesAt o D 0)
    (hD' : IsOpenEmbedding D') (h0' : D' 0 = p)
    (ho' : (Manifold.Orientation.euclidean 2).PreservesAt o D' 0)
    {c c' : C(Circle, ({p}ᶜ : Set S))} (hc : ∀ z, (c z : S) = D (circlePlane z))
    (hc' : ∀ z, (c' z : S) = D' (circlePlane z)) : c.Homotopic c' := by
  obtain ⟨A, hA, hAω⟩ := exists_hasFDerivAt_chart h0 ho
  obtain ⟨A', hA', hA'ω⟩ := exists_hasFDerivAt_chart h0' ho'
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) p
  set E := hD'.toOpenPartialHomeomorph D'
  have hpE : p ∈ E.target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, h0'⟩
  have hEp : E.symm p = 0 := by
    rw [← h0']
    exact hD'.toOpenPartialHomeomorph_left_inv D'
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hginv : HasFDerivAt (fun y => E.symm (e.symm y))
      (A'.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (e p) := by
    refine HasFDerivAt.of_local_left_inverse ?_ (by rw [e.left_inv hpe, hEp]; exact hA') ?_
    · exact (E.continuousAt_symm hpE).comp_of_eq
        (e.continuousAt_symm (e.map_source hpe)) (e.left_inv hpe)
    · have : ∀ᶠ y in 𝓝 (e p), y ∈ e.target ∧ e.symm y ∈ E.target :=
        (e.open_target.eventually_mem (e.map_source hpe)).and
          ((e.continuousAt_symm (e.map_source hpe)).eventually_mem
            (by rw [e.left_inv hpe]; exact E.open_target.mem_nhds hpE))
      filter_upwards [this] with y hy
      have h := E.right_inv hy.2
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h
      rw [h, e.right_inv hy.1]
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => E.symm (D v)
  have hφ : HasFDerivAt φ
      ((A.trans A'.symm : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    have h := HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2))
      (show HasFDerivAt (fun y => E.symm (e.symm y))
        (A'.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (e (D 0)) by
          rw [h0]; exact hginv) hA
    refine h.congr_of_eventuallyEq ?_
    have : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), D v ∈ e.source :=
      hD.continuous.continuousAt.eventually_mem (by rw [h0]; exact e.open_source.mem_nhds hpe)
    filter_upwards [this] with v hv
    simp only [φ, Function.comp_apply, e.left_inv hv]
  have hφ0 : φ 0 = 0 := by simp only [φ, h0, hEp]
  have hdet : 0 < LinearMap.det
      (((A.trans A'.symm : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    let ω₀ : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      (Manifold.Orientation.euclidean 2).toFun 0
    have hfix : Orientation.map _ (A.toLinearEquiv.trans A'.toLinearEquiv.symm) ω₀ = ω₀ := by
      have h := Manifold.Orientation.PreservesAt.reindex_map_trans A.toLinearEquiv
        A'.toLinearEquiv.symm rfl rfl rfl ω₀
      simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at h
      refine h.trans ?_
      rw [← Orientation.map_symm]
      exact (Equiv.symm_apply_eq _).2 (hAω.trans hA'ω.symm)
    exact (Orientation.map_eq_iff_det_pos ω₀ _ (Fintype.card_fin _)).1 hfix
  have hU : IsOpen (D ⁻¹' E.target) := E.open_target.preimage hD.continuous
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU 0 (by rw [mem_preimage, h0]; exact hpE)
  have hφc : ContinuousOn φ (ball 0 R) :=
    E.continuousOn_symm.comp hD.continuous.continuousOn fun v hv => hRU hv
  obtain ⟨r, hr, hsmall⟩ := exists_radius_homotopy hφ hφ0 hdet hR hφc
  set ρ := min r (R / 2)
  have hρ : 0 < ρ := lt_min hr (half_pos hR)
  obtain ⟨c₀, c₁, hom, hc₀, hc₁⟩ := hsmall ρ hρ (min_le_left _ _)
  have hne : ∀ w : (ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0} :
      Set (EuclideanSpace ℝ (Fin 2))), D' w ∈ ({p}ᶜ : Set S) := fun w h => by
    rw [mem_singleton_iff, ← h0'] at h
    exact w.2.2 (hD'.injective h)
  let j : C((ball (0 : EuclideanSpace ℝ (Fin 2)) R \ {0} : Set (EuclideanSpace ℝ (Fin 2))),
      ({p}ᶜ : Set S)) :=
    ⟨fun w => ⟨D' w, hne w⟩, (hD'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hball : ∀ z, ρ • circlePlane z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := fun z => by
    rw [mem_ball_zero_iff, norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg hρ.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hR)
  have hj₁ : ∀ z, ((j.comp c₁) z : S) = D (ρ • circlePlane z) := fun z => by
    change D' (c₁ z) = _
    rw [hc₁, zero_add]
    have h := E.right_inv (hRU (hball z))
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h
    exact h
  have hj₀ : ∀ z, ((j.comp c₀) z : S) = D' (ρ • circlePlane z) := fun z => by
    change D' (c₀ z) = _
    rw [hc₀, zero_add]
  exact (homotopic_circle_scale hD h0 hρ hc hj₁).trans
    (((ContinuousMap.Homotopic.refl j).comp hom).symm.trans
      (homotopic_circle_scale hD' h0' hρ hc' hj₀).symm)

/-- The class of the boundary circle of coordinates that preserve the orientation at the puncture
depends neither on the coordinates nor on the path to the base point. -/
theorem mk_loopClass_eq_of_preservesAt [IsManifold (𝓡 2) ∞ S] [T2Space S]
    [PathConnectedSpace ({p}ᶜ : Set S)] {o : Manifold.Orientation (𝓡 2) S}
    {D D' : EuclideanSpace ℝ (Fin 2) → S}
    (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (ho : (Manifold.Orientation.euclidean 2).PreservesAt o D 0)
    (hD' : IsOpenEmbedding D') (h0' : D' 0 = p)
    (ho' : (Manifold.Orientation.euclidean 2).PreservesAt o D' 0)
    {c c' : C(Circle, ({p}ᶜ : Set S))} (hc : ∀ z, (c z : S) = D (circlePlane z))
    (hc' : ∀ z, (c' z : S) = D' (circlePlane z)) (δ : Path (c 1) q) (δ' : Path (c' 1) q) :
    (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) =
      QuotientGroup.mk (loopClass c' δ') :=
  mk_loopClass_eq_of_homotopic δ δ'
    (punctureKernel_eq_normalClosure hD h0 c hc δ ▸ Subgroup.subset_normalClosure rfl)
    (homotopic_of_preservesAt hD h0 ho hD' h0' ho' hc hc')

end Surface.PunctureMarking

end

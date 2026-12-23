/-
The linearised equation along a trajectory in the boundary stays invertible while it is decoupled.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Continuity
import Canon.Lemmas.MonopoleFloer.Decoupling.Estimate
import Canon.Lemmas.MonopoleFloer.Push.PathProducts
import Canon.Lemmas.MonopoleFloer.Signs.KernelPaths

/-!
# Decoupled equations are invertible

Along a trajectory in the boundary of the blow-up between boundary stable points we remove the terms
which couple forms and spinors in the linearised equation.  If the equation is invertible with
conditions on one-forms, then it stays so.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isInvertible_decoupled`
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction RealInnerProductSpace Topology
open Filter Manifold Manifold.FrameHodge MeasureTheory MonopoleFloer Set UniformSpace
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

/-- The method of continuity with conditions which hold on the invariant part. -/
private theorem isInvertible_withForms_add_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {L J : E →L[ℝ] F} {A : F →L[ℝ] F} {ℓ : E →L[ℝ] Fin k → ℝ} (hi : (withForms L ℓ).IsInvertible)
    {T : Submodule ℝ E} (h0 : ∀ v ∈ T, ℓ v = 0) (hA : ∀ f, A f ∈ closure (L '' T)) {K : ℝ}
    (hK : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v ∈ T, ‖A (J v)‖ ≤ K * ‖L v + z • A (J v)‖) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : (withForms (L + z • (A ∘L J)) ℓ).IsInvertible := by
  have h1 : withForms (L + z • (A ∘L J)) ℓ = withForms L ℓ + z • withForms (A ∘L J) 0 :=
    ContinuousLinearMap.ext fun v => Prod.ext rfl (by simp [withForms])
  rw [h1]
  refine isInvertible_add_smul hi (T := T.comap (LinearMap.fst ℝ _ _)) (fun v => ?_) (C := |K|)
    (fun z hz v hv => ?_) hz
  · exact map_mem_closure (f := fun f => (f, (0 : Fin k → ℝ))) (by fun_prop) (hA (J v.1)) (by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(w, 0), hw, Prod.ext rfl (h0 w hw)⟩)
  · have h2 : ‖(A (J v.1), (0 : Fin k → ℝ))‖ = ‖A (J v.1)‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact h2.trans_le ((hK z hz v.1 hv).trans (mul_le_mul (le_abs_self K)
      (norm_fst_le (L v.1 + z • A (J v.1), ℓ v.1 + z • (0 : Fin k → ℝ))) (norm_nonneg _)
        (abs_nonneg K)))

/-- Operators carry square integrable paths into a closed subspace if they carry the products of
test functions with the vectors of a dense set there. -/
private theorem map_mem_closure_of_smul {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set H}
    (hX : Dense X) (A : Lp H 2 (volume : Measure ℝ) →L[ℝ] E) {S : Submodule ℝ E}
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ v ∈ X,
      ∃ x, A x ∈ S.topologicalClosure ∧ x =ᵐ[volume] fun t => θ t • v)
    (x : Lp H 2 (volume : Measure ℝ)) : A x ∈ S.topologicalClosure := by
  have h1 : DenseRange (S.topologicalClosure.comap A.toLinearMap).subtype :=
    denseRange_of_smul hX fun θ hθ hc v hv =>
      let ⟨x, hx, hx'⟩ := h θ hθ hc v hv
      ⟨⟨x, hx⟩, hx'⟩
  have h2 := h1 x
  rw [Submodule.coe_subtype, Subtype.range_coe] at h2
  exact (S.isClosed_topologicalClosure.preimage A.continuous).closure_subset h2

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- Paths which decay in square mean. -/
private theorem norm_sq_pathLp {w : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice) :
    ‖D.pathLp w‖ ^ 2 = ∫ t, ∫ y, ‖extendedSection (w t) y‖ ^ 2 ∂frameVolume D.frame := by
  rw [← real_inner_self_eq_norm_sq, ← inner_pairLp, pairLp_pathLp hw,
    ← D.pairs.sliceEquiv.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const ⟨w, hw⟩]
    with t h
  refine (congrArg₂ _ h h).trans ?_
  simp only [Real.exp_zero, one_smul]
  refine (Completion.inner_coe _ _).trans ((D.sectionEquiv.inner_map_map _ _).trans ?_)
  rw [FrameFields.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y => real_inner_self_eq_norm_sq _)

/-- Sums of paths which decay. -/
private theorem pathLp_add_smul {v w : ExtendedPath D.Slice} (hv : v ∈ decayingPaths D.Slice)
    (hw : w ∈ decayingPaths D.Slice) (z : ℝ) :
    D.pathLp (v + z • w) = D.pathLp v + z • D.pathLp w := by
  refine D.pairLp.injective ?_
  rw [map_add, map_smul, pairLp_pathLp hv, pairLp_pathLp hw, ← map_smul, ← map_add]
  exact pairLp_pathLp (add_mem hv (Submodule.smul_mem _ z hw))

/-- Terms of order zero on square integrable fields. -/
private def termLp (N : ℝ →ᵇ D.ZeroTerm) : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ]
    Lp PairSpace 2 D.metric.cylinder.volume :=
  D.pairLp.symm.toContinuousLinearMap ∘L D.pairs.sliceTerm N ∘L D.pairLp.toContinuousLinearMap

/-- The equation with other terms of order zero. -/
private theorem line_add_smul (c N : ℝ →ᵇ D.ZeroTerm) (z : ℝ) :
    D.line (c + z • N) = D.line c + z • (termLp N ∘L D.spinc.pairs.jetValue) :=
  ContinuousLinearMap.ext fun v => by
    have h1 := (evolution_pairJets (c + z • N) v).symm.trans
      (evolution_add (B := c) (P := z • N) (D.pairJets v))
    have h2 := h1.trans (congrArg (· + _) (evolution_pairJets c v))
    have h3 := DFunLike.congr_fun (map_smul D.pairs.sliceTerm z N)
      (D.pairs.cylinder.jetValue (D.pairJets v))
    have h4 := h2.trans (congrArg (_ + ·) (h3.trans
      (congrArg (fun f => z • D.pairs.sliceTerm N f) (jetValue_pairJets v))))
    refine D.pairLp.injective (h4.trans ((map_add D.pairLp _ _).trans
      (congrArg (_ + ·) ((map_smul D.pairLp _ _).trans (congrArg (z • ·) ?_)))).symm)
    exact D.pairLp.apply_symm_apply _

/-- **The terms which decouple the equation** over the cylinder. -/
private theorem termLp_pathLp {γ : ℝ → BlownUp D.Slice} {ε : ℝ} {c c' : ℝ →ᵇ D.ZeroTerm}
    (hc : ∀ t, D.IsPointTerm (γ t) (c t)) (hc' : ∀ t, D.IsDecoupledTerm ε (γ t) (c' t))
    {w g : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice) (hg : g ∈ decayingPaths D.Slice)
    (h : ∀ t, decoupledHessian D.isLocalFrameOn D.field D.perturbation ε (γ t) (w t) =
      extendedHessian D.isLocalFrameOn D.field D.perturbation (γ t) (w t) + g t) :
    termLp (c' - c) (D.pathLp w) = D.pathLp g := by
  refine D.pairLp.injective ((D.pairLp.apply_symm_apply _).trans
    ((congrArg (D.pairs.sliceTerm (c' - c)) (pairLp_pathLp hw)).trans
      (Eq.trans (D.pairs.sliceEquiv.injective (Lp.ext ?_)) (pairLp_pathLp hg).symm)))
  filter_upwards [coeFn_sliceEquiv_sliceTerm (c' - c) (D.decayingSpaces.value ⟨w, hw⟩),
    isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const ⟨w, hw⟩,
    isSquareSpace_decayingPaths.coeFn_sliceEquiv_value contDiff_const ⟨g, hg⟩] with t h1 h2 h3
  refine h1.trans ((congrArg ((c' - c) t) h2).trans (Eq.trans ?_ h3.symm))
  simp only [Real.exp_zero, one_smul]
  obtain ⟨x, hx, hx'⟩ := hc t (slowSections D.isLocalFrameOn 0 ⟨w, hw.1⟩ t)
  obtain ⟨y, hy, hy'⟩ := hc' t (slowSections D.isLocalFrameOn 0 ⟨w, hw.1⟩ t)
  have h4 : y - x = slowSections D.isLocalFrameOn 0 ⟨g, hg.1⟩ t := FrameFields.ext' (by
    rw [FrameFields.coe_sub, hy, hx, coe_slowSections, coe_slowSections,
      LinearEquiv.symm_apply_apply, h, map_add, add_sub_cancel_left])
  refine (congrArg₂ (· - ·) hy' hx').trans ((Completion.coe_sub _ _).symm.trans
    (congrArg _ ((sub_sub_sub_cancel_right _ _ _).trans ?_)))
  exact (map_sub D.sectionEquiv y x).symm.trans (congrArg D.sectionEquiv h4)

/-- Sums of variations over the cylinder. -/
private theorem pathLp_planeVariation {γ : ℝ → BlownUp D.Slice}
    (hγ : IsSmoothTangentPath (coordinates γ)) {F G : ℝ × D.Slice → ℝ} {s s' r r' : ℝ → ℝ}
    (hF : F ∈ testFunctions D.Slice) (hG : G ∈ testFunctions D.Slice) (hs : s ∈ timeFunctions)
    (hs' : s' ∈ timeFunctions) (hr : r ∈ timeFunctions) (hr' : r' ∈ timeFunctions) (c : ℝ) :
    D.pathLp (planeVariation D.isLocalFrameOn D.field γ (F + c • G) (s + c • s') (r + c • r')) =
      D.pathLp (planeVariation D.isLocalFrameOn D.field γ F s r) +
        c • D.pathLp (planeVariation D.isLocalFrameOn D.field γ G s' r') := by
  rw [planeVariation_add_smul hF.1 hG.1]
  exact pathLp_add_smul (planeVariation_mem_decayingPaths D.contMDiff_field D.field_ne_zero hγ hF hs
    hr) (planeVariation_mem_decayingPaths D.contMDiff_field D.field_ne_zero hγ hG hs' hr') c

/-- The variations which the equation keeps, over the cylinder. -/
private def planeJets {γ : ℝ → BlownUp D.Slice} (hγ : IsSmoothTangentPath (coordinates γ)) :
    Submodule ℝ D.spinc.pairs.jets :=
  have h0 : D.pathLp (planeVariation D.isLocalFrameOn D.field γ 0 0 0) = 0 := by
    simpa using pathLp_planeVariation hγ (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
      (zero_mem _) (zero_mem _) (-1)
  { carrier := {v | ∃ F ∈ testFunctions D.Slice, ∃ s ∈ timeFunctions, ∃ r ∈ timeFunctions,
      D.spinc.pairs.jetValue v = D.pathLp (planeVariation D.isLocalFrameOn D.field γ F s r)}
    zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, (map_zero _).trans h0.symm⟩
    add_mem' := by
      rintro v w ⟨F, hF, s, hs, r, hr, hv⟩ ⟨G, hG, s', hs', r', hr', hw⟩
      refine ⟨_, add_mem hF hG, _, add_mem hs hs', _, add_mem hr hr', ?_⟩
      rw [map_add, hv, hw]
      simpa using (pathLp_planeVariation hγ hF hG hs hs' hr hr' 1).symm
    smul_mem' := by
      rintro c v ⟨F, hF, s, hs, r, hr, hv⟩
      refine ⟨_, Submodule.smul_mem _ c hF, _, Submodule.smul_mem _ c hs, _,
        Submodule.smul_mem _ c hr, ?_⟩
      rw [map_smul, hv]
      simpa [h0] using (pathLp_planeVariation hγ (zero_mem _) hF (zero_mem _) hs (zero_mem _) hr
        c).symm }

private theorem mem_planeJets {γ : ℝ → BlownUp D.Slice} {hγ : IsSmoothTangentPath (coordinates γ)}
    {v : D.spinc.pairs.jets} : v ∈ planeJets hγ ↔ ∃ F ∈ testFunctions D.Slice, ∃ s ∈ timeFunctions,
      ∃ r ∈ timeFunctions, D.spinc.pairs.jetValue v =
        D.pathLp (planeVariation D.isLocalFrameOn D.field γ F s r) := .rfl

section Trajectory

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
  {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
  {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))

include hD hγ h₀ h₁ hc

/-- **The equation** for paths which decay. -/
private theorem line_eq_pathLp {w f : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice)
    (hf : f ∈ decayingPaths D.Slice)
    (h : pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0) w = f) :
    ∃ v : D.spinc.pairs.jets, D.spinc.pairs.jetValue v = D.pathLp w ∧ D.line c v = D.pathLp f := by
  obtain ⟨v, hv, hv0⟩ := (realises_decayingSpaces hD hγ h₀ h₁ hc).exists_weak ⟨w, hw⟩ ⟨f, hf⟩ h
  obtain ⟨v, rfl⟩ := D.pairJets.surjective v
  refine ⟨v, D.pairLp.injective ?_, D.pairLp.injective ?_⟩
  · exact (jetValue_pairJets v).symm.trans (hv.trans (pairLp_pathLp hw).symm)
  · exact (evolution_pairJets c v).symm.trans (hv0.trans (pairLp_pathLp hf).symm)

variable (hr : ∀ t, (γ t).radius = 0)

include hr

omit hc in
/-- The equation carries the variations to paths which decay. -/
private theorem pathOperator_planeVariation_mem {F : ℝ × D.Slice → ℝ} {s r : ℝ → ℝ}
    (hF : F ∈ testFunctions D.Slice) (hs : s ∈ timeFunctions) (hr' : r ∈ timeFunctions) :
    planeVariation D.isLocalFrameOn D.field γ F s r ∈ decayingPaths D.Slice ∧
      pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0)
        (planeVariation D.isLocalFrameOn D.field γ F s r) ∈ decayingPaths D.Slice := by
  refine ⟨planeVariation_mem_decayingPaths D.contMDiff_field D.field_ne_zero hγ.1 hF hs hr', ?_⟩
  rw [pathOperator_planeVariation D.contMDiff_field D.field_ne_zero D.isTame hγ hr (hD.1 _ x.2)
    (hD.1 _ y.2) h₀ h₁ hF hs hr']
  exact planePath_mem_decayingPaths D.contMDiff_field D.field_ne_zero hγ.1
    (gaugeTerm_mem_testFunctions hγ.1 hF hs) hs (rateTerm_mem_timeFunctions D.contMDiff_field
      D.field_ne_zero D.isTame hγ hr')

/-- The terms which decouple the equation, on fields which are cut off in time. -/
private theorem termLp_smul_mem_closure
    (hy : 0 < rate D.isLocalFrameOn D.field D.perturbation y.1) {ε : ℝ} {c' : ℝ →ᵇ D.ZeroTerm}
    (hc' : ∀ t, D.IsDecoupledTerm ε (γ t) (c' t)) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) {w : Extended D.Slice} (hw : IsSmoothExtended w) :
    termLp (c' - c) (D.pathLp fun t => θ t • w) ∈ closure (D.line c '' planeJets hγ.1) := by
  have k1 := hθ.contMDiff.comp (contMDiff_fst (M := ℝ) (N := D.Slice) (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3))
  have k2 := hw.1.comp (contMDiff_snd (M := ℝ) (N := D.Slice) (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3))
  have k3 : IsSmoothFamily fun _ : ℝ => w.2 :=
    ⟨hw.2.1.comp contMDiff_snd, hw.2.2.comp contMDiff_snd⟩
  have hz := smul_mem_decayingPaths hθ hθc (v := fun _ => w) k2 k3
  obtain ⟨η, hη, α, hα, β, hβ, h⟩ := exists_decoupledHessian_eq (he := D.isLocalFrameOn)
    D.contMDiff_field D.field_ne_zero D.isTame hγ ε (w := fun t => θ t • w) (k1.smul k2)
      ⟨k1.smul k3.1, k1.smul k3.2⟩ hθc.isCompact fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]
  have hg := planePath_mem_decayingPaths (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero hγ.1 hη hα hβ
  rw [termLp_pathLp hc hc' hz hg h]
  refine Metric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨F, hF, r, hr', hle⟩ := exists_integral_sub_planeVariation_le D.contMDiff_field
    D.field_ne_zero D.isTame hγ hr (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁ hy hη hα hβ
      (δ := (δ / 2) ^ 2) (by positivity)
  obtain ⟨hv, hf⟩ := pathOperator_planeVariation_mem hD hγ h₀ h₁ hr hF hα hr'
  obtain ⟨v, hvw, hvf⟩ := line_eq_pathLp hD hγ h₀ h₁ hc hv hf rfl
  refine ⟨D.line c v, ⟨v, ⟨F, hF, α, hα, r, hr', hvw⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, hvf, ← pathLp_sub hg hf]
  rw [← norm_sq_pathLp (sub_mem hg hf)] at hle
  exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle).trans_lt
    (half_lt_self hδ)

/-- **The terms which decouple the equation** have values which the equation reaches on the
variations, up to small errors. -/
private theorem termLp_mem_closure (hy : 0 < rate D.isLocalFrameOn D.field D.perturbation y.1)
    {ε : ℝ} {c' : ℝ →ᵇ D.ZeroTerm} (hc' : ∀ t, D.IsDecoupledTerm ε (γ t) (c' t))
    (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    termLp (c' - c) f ∈ closure (D.line c '' planeJets hγ.1) := by
  have h1 (f : Lp PairSpace 2 D.metric.cylinder.volume) :
      D.pairLp.symm (D.pairs.sliceEquiv.symm (D.pairs.sliceEquiv (D.pairLp f))) = f := by
    rw [LinearIsometryEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  have h2 := map_mem_closure_of_smul
    (X := range ((↑) : SmoothSection D.pairs → Completion (SmoothSection D.pairs)))
    Completion.denseRange_coe (termLp (c' - c) ∘L D.pairLp.symm.toContinuousLinearMap ∘L
      D.pairs.sliceEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (S := (planeJets hγ.1).map (D.line c).toLinearMap) (fun θ hθ hθc v hv => by
      obtain ⟨v, rfl⟩ := hv
      have h3 := sliceEquiv_pathLp_of_eq_smul (z := fun t => θ t • extendedSection.symm
        ⇑(D.sectionEquiv.symm v)) (extendedSection.apply_symm_apply _).symm hθ hθc fun _ => rfl
      rw [LinearIsometryEquiv.apply_symm_apply] at h3
      have h4 := termLp_smul_mem_closure hD hγ h₀ h₁ hc hr hy hc' hθ hθc
        (isSmoothExtended_symm (D.sectionEquiv.symm v).contMDiff)
      rw [← congrArg (termLp (c' - c)) (h1 _)] at h4
      exact ⟨_, h4, h3⟩) (D.pairs.sliceEquiv (D.pairLp f))
  exact congrArg (termLp (c' - c)) (h1 f) ▸ h2

omit hD h₀ h₁ hc hr in
/-- The terms which decouple the equation carry the variations to paths which decay. -/
private theorem exists_decoupledHessian_planeVariation (ε : ℝ) {F : ℝ × D.Slice → ℝ} {s r : ℝ → ℝ}
    (hF : F ∈ testFunctions D.Slice) (hs : s ∈ timeFunctions) (hr' : r ∈ timeFunctions) :
    ∃ g ∈ decayingPaths D.Slice, ∀ t,
      decoupledHessian D.isLocalFrameOn D.field D.perturbation ε (γ t)
        (planeVariation D.isLocalFrameOn D.field γ F s r t) =
      extendedHessian D.isLocalFrameOn D.field D.perturbation (γ t)
        (planeVariation D.isLocalFrameOn D.field γ F s r t) + g t := by
  have hp := contMDiff_density hγ.1
  have hm := sliceMean_mem_timeFunctions D.isLocalFrameOn hp hF
  refine ⟨_, planePath_mem_decayingPaths (he := D.isLocalFrameOn) D.contMDiff_field
    D.field_ne_zero hγ.1 ?_ ?_ ?_, decoupledHessian_planeVariation (he := D.isLocalFrameOn)
      D.contMDiff_field D.field_ne_zero hγ ε hF.1 s r⟩
  · exact sub_mem (mul_mem_testFunctions hp (comp_fst_mem_testFunctions hm))
      (add_mem (frameDeriv_mem_testFunctions D.isLocalFrameOn hF) (comp_fst_mem_testFunctions hs))
  · exact neg_mem (timeFunctions.smul_mem ε hm)
  · exact add_mem (mul_mem_timeFunctions (contDiff_const.sub (contDiff_rate D.contMDiff_field
      D.field_ne_zero D.isTame hγ.1)) hr') (timeFunctions.smul_mem 2 (sliceMean_mem_timeFunctions
        D.isLocalFrameOn (contMDiff_phaseSpeed D.isLocalFrameOn D.contMDiff_field
          D.field_ne_zero hγ.1) hF))

/-- The estimate over the cylinder, for one variation. -/
private theorem norm_termLp_sq_le {ε : ℝ} {c' : ℝ →ᵇ D.ZeroTerm}
    (hc' : ∀ t, D.IsDecoupledTerm ε (γ t) (c' t)) {F : ℝ × D.Slice → ℝ} {s r : ℝ → ℝ}
    (hF : F ∈ testFunctions D.Slice) (hs : s ∈ timeFunctions) (hr' : r ∈ timeFunctions)
    {v : D.spinc.pairs.jets} (hv : D.spinc.pairs.jetValue v =
      D.pathLp (planeVariation D.isLocalFrameOn D.field γ F s r)) {z K : ℝ}
    (hK : ∀ g : ExtendedPath D.Slice, (∀ t,
      decoupledHessian D.isLocalFrameOn D.field D.perturbation ε (γ t)
        (planeVariation D.isLocalFrameOn D.field γ F s r t) =
      extendedHessian D.isLocalFrameOn D.field D.perturbation (γ t)
        (planeVariation D.isLocalFrameOn D.field γ F s r t) + g t) →
      ∫ t, ∫ y, ‖extendedSection (g t) y‖ ^ 2 ∂frameVolume D.frame ≤
        K * ∫ t, ∫ y, ‖extendedSection ((pathOperator D.isLocalFrameOn D.field D.perturbation γ
          (fun _ => 0) (planeVariation D.isLocalFrameOn D.field γ F s r) + z • g) t) y‖ ^ 2
            ∂frameVolume D.frame) :
    ‖termLp (c' - c) (D.spinc.pairs.jetValue v)‖ ^ 2 ≤
      K * ‖D.line c v + z • termLp (c' - c) (D.spinc.pairs.jetValue v)‖ ^ 2 := by
  obtain ⟨hw, hf⟩ := pathOperator_planeVariation_mem hD hγ h₀ h₁ hr hF hs hr'
  obtain ⟨v', hvw, hvf⟩ := line_eq_pathLp hD hγ h₀ h₁ hc hw hf rfl
  obtain rfl := D.spinc.pairs.injective_jetValue (hvw.trans hv.symm)
  obtain ⟨g, hg, h1⟩ := exists_decoupledHessian_planeVariation hγ ε hF hs hr'
  have h2 := hK g h1
  rw [← norm_sq_pathLp hg, ← norm_sq_pathLp (add_mem hf (Submodule.smul_mem _ z hg)),
    pathLp_add_smul hf hg, ← hvf, ← termLp_pathLp hc hc' hw hg h1, ← hv] at h2
  exact h2

omit hc in
/-- **The estimate** over the cylinder. -/
private theorem exists_norm_termLp_le (hx : 0 < rate D.isLocalFrameOn D.field D.perturbation x.1)
    (hy : 0 < rate D.isLocalFrameOn D.field D.perturbation y.1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ K : ℝ, ∀ {c c' : ℝ →ᵇ D.ZeroTerm},
      (∀ t, D.IsPointTerm (γ t) (c t)) → (∀ t, D.IsDecoupledTerm ε (γ t) (c' t)) →
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ v ∈ planeJets hγ.1,
        ‖termLp (c' - c) (D.spinc.pairs.jetValue v)‖ ≤
          K * ‖D.line c v + z • termLp (c' - c) (D.spinc.pairs.jetValue v)‖ := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_planeVariation_le D.contMDiff_field D.field_ne_zero D.isTame hγ hr
    (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁ hx hy
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := h ε hε
  refine ⟨√|K|, fun {c c'} hc hc' z hz v hv => ?_⟩
  obtain ⟨F, hF, s, hs, r, hr', hv⟩ := mem_planeJets.1 hv
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    ((norm_termLp_sq_le hD hγ h₀ h₁ hc hr hc' hF hs hr' hv (hK z hz F hF s hs r hr')).trans ?_)
  rw [mul_pow, Real.sq_sqrt (abs_nonneg K)]
  exact mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)

omit hD h₀ h₁ hc hr in
/-- The variations are orthogonal to harmonic forms. -/
private theorem inner_pathLp_planeVariation {h : D.Slice → Fin 3 → ℝ}
    (hh : h ∈ harmonicForms D.isLocalFrameOn) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) {F : ℝ × D.Slice → ℝ} {s r : ℝ → ℝ}
    (hF : F ∈ testFunctions D.Slice) (hs : s ∈ timeFunctions) (hr' : r ∈ timeFunctions) :
    ⟪D.pathLp fun t => (0, (χ t • h, 0)),
      D.pathLp (planeVariation D.isLocalFrameOn D.field γ F s r)⟫ = 0 := by
  have h3 := smul_mem_decayingPaths hχ hχc (Y := D.Slice) (v := fun _ => (0, (h, 0)))
    contMDiff_const ⟨((mem_harmonicForms D.isLocalFrameOn).1 hh).1.comp contMDiff_snd,
      contMDiff_const⟩
  have h4 : (fun t => χ t • ((0, (h, 0)) : Extended D.Slice)) = fun t => (0, (χ t • h, 0)) :=
    funext fun t => Prod.ext (smul_zero _) (Prod.ext rfl (smul_zero _))
  rw [h4] at h3
  rw [inner_pathLp h3 (planeVariation_mem_decayingPaths D.contMDiff_field D.field_ne_zero hγ.1 hF hs
    hr') fun _ => rfl]
  exact integral_eq_zero_of_ae (ae_of_all _ fun t => fieldInner_planeVariation D.contMDiff_field
    D.field_ne_zero (hγ.2.1 t) hh hF.1 s r (χ t))

end Trajectory

/-- **Decoupled equations are invertible** along a trajectory in the boundary, with conditions on
one-forms, if the equation is. -/
theorem exists_isInvertible_decoupled
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {a b : D.BlownUpClass}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ) (hr : ∀ t, (γ t).radius = 0)
    {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
    (hx : 0 < rate D.isLocalFrameOn D.field D.perturbation x.1)
    (hy : 0 < rate D.isLocalFrameOn D.field D.perturbation y.1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ {c c' : ℝ →ᵇ D.ZeroTerm}, (∀ t, D.IsPointTerm (γ t) (c t)) →
      (∀ t, D.IsDecoupledTerm ε (γ t) (c' t)) → ∀ {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
      {h : D.Slice → Fin 3 → ℝ} {χ : Fin k → ℝ → ℝ}, h ∈ harmonicForms D.isLocalFrameOn →
      (∀ i, ContDiff ℝ ∞ (χ i)) → (∀ i, HasCompactSupport (χ i)) →
      (∀ v i, ℓ v i = ⟪D.pathLp fun t => (0, (χ i t • h, 0)), D.spinc.pairs.jetValue v⟫) →
      (withForms (D.line c) ℓ).IsInvertible →
        ∀ z ∈ Icc (0 : ℝ) 1, (withForms (D.line ((1 - z) • c + z • c')) ℓ).IsInvertible := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_norm_termLp_le hD hγ h₀ h₁ hr hx hy
  refine ⟨ε₀, hε₀, fun ε hε {c c'} hc hc' {k ℓ h' χ} hh hχ hχc hℓ hi z hz => ?_⟩
  obtain ⟨K, hK⟩ := h ε hε
  have h1 (v : D.spinc.pairs.jets) (hv : v ∈ planeJets hγ.1) : ℓ v = 0 := funext fun i => by
    obtain ⟨F, hF, s, hs, r, hr', hv⟩ := mem_planeJets.1 hv
    rw [hℓ, hv, inner_pathLp_planeVariation hγ hh (hχ i) (hχc i) hF hs hr', Pi.zero_apply]
  rw [show (1 - z) • c + z • c' = c + z • (c' - c) by module, line_add_smul]
  exact isInvertible_withForms_add_smul (L := D.line c) (J := D.spinc.pairs.jetValue)
    (A := termLp (c' - c)) hi (T := planeJets hγ.1) h1
    (termLp_mem_closure hD hγ h₀ h₁ hc hr hy hc') (hK hc hc') hz

end FurtherProofs.MonopoleKnot.SliceDatum

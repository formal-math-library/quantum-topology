/-
Conformal diffeomorphisms of surfaces with metrics give isomorphic curves.
-/
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Surface

/-!
# Invariance of the curve of a metric

Isothermal functions pull back along maps that preserve orientation, and do not see positive
factors of the metric.  So a homeomorphism of surfaces that is continuously differentiable,
preserves orientation and multiplies the metrics by positive numbers carries isothermal
coordinates to isothermal coordinates: it is a biholomorphism, and the class of the curve of a
metric and marks is invariant.

## Main definitions

* `StableMappingClass.Recon.IsConformal`: the homeomorphisms considered.

## Main results

* `StableMappingClass.Recon.IsIsothermalAt.comp`: pullback of isothermal functions.
* `StableMappingClass.Recon.IsConformal.mdifferentiable`,
  `StableMappingClass.Recon.IsConformal.mdifferentiable_symm`: holomorphy both ways.
* `StableMappingClass.Recon.IsConformal.mk_structCurve_eq`: the invariance.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  {o : Manifold.Orientation (𝓡 2) X} {g : MetricField X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold (𝓡 2) ∞ Y]
  {o' : Manifold.Orientation (𝓡 2) Y} {g' : MetricField Y}

/-- The signs of the orientations against the preferred charts at a point and its image have the
product of the sign of the differential of a map preserving orientation. -/
theorem chartSign_mul_det_pos {f : X → Y} {x : X} (h : o.PreservesAt o' f x) :
    0 < chartSign o' (f x) * chartSign o x * (planeDeriv f x).det := by
  classical
  set w₀ : _root_.Orientation ℝ Plane (Fin (Module.finrank ℝ Plane)) :=
    (Manifold.Orientation.euclidean 2).toFun (0 : Plane)
  have e := (Manifold.carriesOrientation_iff_sign_det (E := Plane) w₀ (o.toFun x) (o'.toFun (f x))
    (planeDeriv f x)).1 h
  have hdet : (planeDeriv f x).det = LinearMap.det (planeDeriv f x : Plane →ₗ[ℝ] Plane) := rfl
  rw [hdet]
  change 0 < o'.sign w₀ (f x) * o.sign w₀ x * LinearMap.det _
  rw [Manifold.Orientation.sign, Manifold.Orientation.sign]
  rcases lt_trichotomy (LinearMap.det (planeDeriv f x : Plane →ₗ[ℝ] Plane)) 0 with hd | hd | hd
  · rw [sign_neg hd] at e
    split_ifs at e ⊢ <;> linarith
  · rw [hd, sign_zero, mul_zero] at e
    split_ifs at e
  · rw [sign_pos hd] at e
    split_ifs at e ⊢ <;> linarith

/-- **Isothermal functions pull back.** -/
theorem IsIsothermalAt.comp {F : Y → ℂ} {f : X → Y} {x : X}
    (h : IsIsothermalAt o' g' F (f x)) (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f x)
    (ho : o.PreservesAt o' f x) : IsIsothermalAt o (pullbackField f g') (F ∘ f) x := by
  obtain ⟨hF, hdet, c, hc, hform⟩ := h
  set τ := orientedModel o x
  set τ' := orientedModel o' (f x)
  set T : ℂ →L[ℝ] ℂ :=
    ((τ' : Plane →L[ℝ] ℂ).comp (planeDeriv f x)).comp (τ.symm : ℂ →L[ℝ] Plane)
  have hT : 0 < T.det := by
    simp only [T, τ, τ']
    rw [det_model_comp]
    exact chartSign_mul_det_pos ho
  have hdF : coordDeriv o (F ∘ f) x = (coordDeriv o' F (f x)).comp T := by
    have e : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (F ∘ f) x : Plane →L[ℝ] ℂ) =
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F (f x) : Plane →L[ℝ] ℂ).comp (planeDeriv f x) :=
      mfderiv_comp x hF hf
    ext1 v
    change (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (F ∘ f) x : Plane →L[ℝ] ℂ) (τ.symm v) =
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) F (f x) : Plane →L[ℝ] ℂ)
        (τ'.symm (τ' (planeDeriv f x (τ.symm v))))
    rw [e, τ'.symm_apply_apply]
    rfl
  refine ⟨hF.comp x hf, ?_, c, hc, fun u v => ?_⟩
  · rw [hdF]
    refine lt_of_lt_of_eq (mul_pos hdet hT) ?_
    exact (LinearMap.det_comp (coordDeriv o' F (f x) : ℂ →ₗ[ℝ] ℂ) (T : ℂ →ₗ[ℝ] ℂ)).symm
  · rw [hdF]
    refine Eq.trans ?_ (hform (T u) (T v))
    change g' (f x) (planeDeriv f x (τ.symm u)) (planeDeriv f x (τ.symm v)) =
      g' (f x) (τ'.symm (τ' (planeDeriv f x (τ.symm u))))
        (τ'.symm (τ' (planeDeriv f x (τ.symm v))))
    rw [τ'.symm_apply_apply, τ'.symm_apply_apply]

/-- Isothermal functions do not see positive factors of the metric. -/
theorem IsIsothermalAt.of_smul {g₁ : MetricField X} {F : X → ℂ} {x : X} {c : ℝ}
    (h : IsIsothermalAt o g F x) (hc : 0 < c) (he : g₁ x = c • g x) :
    IsIsothermalAt o g₁ F x := by
  obtain ⟨hF, hdet, c', hc', hform⟩ := h
  refine ⟨hF, hdet, c * c', mul_pos hc hc', fun u v => ?_⟩
  rw [mul_assoc, ← hform]
  change g₁ x _ _ = c * g x _ _
  rw [he]
  rfl

variable (o o') in
/-- A homeomorphism is conformal when it is continuously differentiable, preserves orientation
and carries the second metric to positive multiples of the first. -/
structure IsConformal (g : MetricField X) (g' : MetricField Y) (f : X ≃ₜ Y) : Prop where
  /-- The map is continuously differentiable. -/
  contMDiff : ContMDiff (𝓡 2) (𝓡 2) 1 f
  /-- It preserves orientation. -/
  preserves : o.Preserves o' f
  /-- The metric is a positive multiple of the metric pulled back. -/
  scale : ∀ x, ∃ c > (0 : ℝ), g x = c • pullbackField f g' x

namespace IsConformal

variable {f : X ≃ₜ Y} (h : IsConformal o o' g g' f)
include h

/-- Isothermal coordinates pull back to isothermal coordinates. -/
theorem isIsothermalChart_trans {e : OpenPartialHomeomorph Y ℂ}
    (he : IsIsothermalChart o' g' e) :
    IsIsothermalChart o g (f.toOpenPartialHomeomorph.trans e) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz.2)).comp z
      (h.contMDiff z)).contMDiffWithinAt
  · obtain ⟨c, hc, hcz⟩ := h.scale z
    exact ((he.isIsothermalAt (f z) hz.2).comp ((h.contMDiff z).mdifferentiableAt one_ne_zero)
      (h.preserves z)).of_smul hc hcz

/-- **A conformal homeomorphism is holomorphic** for the complex structures of the metrics. -/
theorem mdifferentiable {hg : IsMetric g} {hg' : IsMetric g'} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (isothermalMap o hg o' hg' f) := fun p => by
  obtain ⟨x, rfl⟩ := (toIsothermal o hg).surjective p
  obtain ⟨-, hx, he⟩ := isIsothermalChart_chartAt (o := o) (hg := hg) x
  obtain ⟨-, hfx, he'⟩ := isIsothermalChart_chartAt (o := o') (hg := hg') (f x)
  refine (mdifferentiableAt_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) _ _).2
    ⟨(contMDiffAt_isothermalMap (h.contMDiff x)).continuousAt, ?_⟩
  have hz : isothermalChartAt o hg x x ∈ ((isothermalChartAt o hg x).symm.trans
      (f.toOpenPartialHomeomorph.trans (isothermalChartAt o' hg' (f x)))).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
      mem_preimage, Homeomorph.toOpenPartialHomeomorph_source, mem_univ, true_and,
      (isothermalChartAt o hg x).left_inv hx, Homeomorph.toOpenPartialHomeomorph_apply]
    exact ⟨(isothermalChartAt o hg x).map_source hx, hfx⟩
  exact (he.differentiableAt_transition (h.isIsothermalChart_trans he')
    hz).differentiableWithinAt

/-- **Its inverse is holomorphic.** -/
theorem mdifferentiable_symm {hg : IsMetric g} {hg' : IsMetric g'} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (isothermalMap o' hg' o hg f.symm) := fun p => by
  obtain ⟨y, rfl⟩ := (toIsothermal o' hg').surjective p
  obtain ⟨-, hy, he'⟩ := isIsothermalChart_chartAt (o := o') (hg := hg') y
  obtain ⟨-, hx, he⟩ := isIsothermalChart_chartAt (o := o) (hg := hg) (f.symm y)
  refine (mdifferentiableAt_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) _ _).2
    ⟨f.symm.continuous.continuousAt, ?_⟩
  have hz : isothermalChartAt o' hg' y y ∈ ((f.toOpenPartialHomeomorph.trans
      (isothermalChartAt o' hg' y)).symm.trans (isothermalChartAt o hg (f.symm y))).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
      Homeomorph.toOpenPartialHomeomorph_target, mem_univ, and_true]
    refine ⟨(isothermalChartAt o' hg' y).map_source hy, ?_⟩
    change f.symm ((isothermalChartAt o' hg' y).symm (isothermalChartAt o' hg' y y)) ∈ _
    rwa [(isothermalChartAt o' hg' y).left_inv hy]
  exact ((h.isIsothermalChart_trans he').differentiableAt_transition he hz).differentiableWithinAt

/-- **The class of the curve is invariant** under conformal homeomorphisms carrying the marks. -/
theorem mk_structCurve_eq [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] {hg : IsMetric g} {hg' : IsMetric g'} {G n : ℕ}
    {hgen : Surface.genus X = G} {hgen' : Surface.genus Y = G} {m : Fin n → X} {m' : Fin n → Y}
    {hm : Injective m} {hm' : Injective m'} (hmm : ∀ i, f (m i) = m' i) {hst : 3 ≤ 2 * G + n} :
    StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst) =
      StableNodalCurve.Moduli.mk (structCurve o' hg' hgen' m' hm' hst) :=
  Quot.sound ⟨{
    toEquiv := (((toIsothermal o hg).symm.trans f).trans (toIsothermal o' hg')).toEquiv
    mdifferentiable_toFun := h.mdifferentiable
    mdifferentiable_invFun := h.mdifferentiable_symm }, Equiv.refl (Fin 0), fun k => Fin.elim0 k,
    fun i => congrArg (toIsothermal o' hg') (hmm i).symm⟩

end IsConformal

end StableMappingClass.Recon

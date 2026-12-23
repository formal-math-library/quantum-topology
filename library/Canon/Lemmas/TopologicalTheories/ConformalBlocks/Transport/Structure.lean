/-
The complex structure of a Beltrami coefficient.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Coefficient
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Isothermal

/-!
# The complex structure of a Beltrami coefficient

Near each point a smooth family of Beltrami coefficients has solutions which are positive
coordinates and depend smoothly on the parameter, so each coefficient is that of a complex
structure, which it determines.

## Main results

* `FarTopology.ConformalBlocks.exists_solvesBeltrami_family`: local coordinates of a family.
* `FarTopology.ConformalBlocks.exists_complexStructure_coefficient`: the complex structure.
* `FarTopology.ConformalBlocks.ComplexStructure.mdifferentiable_id_of_coefficient_eqOn`: it is
  determined by the coefficient.
-/

open BordismB Complex Set Filter Topology Function
open StableMappingClass.Moduli FarTopology.Beltrami
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} {C₀ : ComplexStructure S}
  {μ : atlas ℂ C₀.Curve → ℂ → ℂ}

/-- Beltrami fields form a convex set. -/
theorem IsBeltramiField.convexComb {ν : atlas ℂ C₀.Curve → ℂ → ℂ} (hμ : IsBeltramiField μ)
    (hν : IsBeltramiField ν) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IsBeltramiField ((1 - r) • μ + r • ν) := by
  refine ⟨fun e e' => ⟨?_, fun z hz => ?_⟩, fun e z hz => ?_⟩
  · exact ((hμ.isCoefficient e e).1.const_smul (1 - r)).add
      ((hν.isCoefficient e e).1.const_smul r)
  · simp only [Pi.add_apply, Pi.smul_apply, real_smul]
    linear_combination ((1 - r : ℝ) : ℂ) * (hμ.isCoefficient e e').2 z hz +
      (r : ℂ) * (hν.isCoefficient e e').2 z hz
  · have h := convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (hμ.norm_lt e z hz))
      (mem_ball_zero_iff.2 (hν.norm_lt e z hz)) (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    exact mem_ball_zero_iff.1 h

/-- A solution with nonzero derivative in a chart preserves the orientation. -/
theorem SolvesBeltrami.preservesAt (hμ : IsBeltramiField μ) {g : S.carrier → ℂ} {x : S.carrier}
    (h : SolvesBeltrami μ g x) (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x)
    (e : atlas ℂ C₀.Curve) (hx : x ∈ (C₀.carrierChart e).source)
    (hne : wirtinger (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) ≠ 0) :
    S.orientation.PreservesAt planeOrientation g x := by
  set ψ := C₀.carrierChart e
  have hd : DifferentiableAt ℝ (g ∘ ψ.symm) (ψ x) :=
    C₀.differentiableAt_comp_chart_symm e (ψ.map_source hx) (by rwa [ψ.left_inv hx])
  have hdet : 0 < (fderiv ℝ (g ∘ ψ.symm) (ψ x)).det := by
    rw [det_fderiv, h e hx, normSq_mul, normSq_eq_norm_sq (μ e _), sub_pos]
    exact mul_lt_of_lt_one_left (normSq_pos.2 hne)
      (pow_lt_one₀ (norm_nonneg _) (hμ.norm_lt e _ (ψ.map_source hx)) two_ne_zero)
  have h1 : planeOrientation.PreservesAt planeOrientation (g ∘ ψ.symm) (ψ x) :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos (o := planeOrientation)
      (o₂ := planeOrientation) rfl rfl (D := fderiv ℝ (g ∘ ψ.symm) (ψ x))
      (by rw [mfderiv_eq_fderiv]) hdet
  refine (h1.comp (C₀.preservesAt_chart _ e.2 x hx) hd.mdifferentiableAt
    ((C₀.contMDiffAt_chart e hx).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hx] with y hy
  exact congrArg g (ψ.left_inv hy)

/-- The differentials of two solutions are complex multiples of each other. -/
theorem SolvesBeltrami.exists_eq_mul {g g' : S.carrier → ℂ} {x : S.carrier}
    (h : SolvesBeltrami μ g x) (h' : SolvesBeltrami μ g' x)
    (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x) (hg' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g' x)
    (e : atlas ℂ C₀.Curve) (hx : x ∈ (C₀.carrierChart e).source)
    (hne : wirtinger (g ∘ (C₀.carrierChart e).symm) (C₀.carrierChart e x) ≠ 0) :
    ∃ a : ℂ, ∀ v, coordinateDifferential g' x v = a * coordinateDifferential g x v := by
  set ψ := C₀.carrierChart e
  have key : ∀ {u : S.carrier → ℂ}, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) u x → SolvesBeltrami μ u x →
      ∀ v, coordinateDifferential u x v = wirtinger (u ∘ ψ.symm) (ψ x) *
        (coordinateDifferential ψ x v + μ e (ψ x) * conj (coordinateDifferential ψ x v)) := by
    intro u hu hs v
    have hd : DifferentiableAt ℝ (u ∘ ψ.symm) (ψ x) :=
      C₀.differentiableAt_comp_chart_symm e (ψ.map_source hx) (by rwa [ψ.left_inv hx])
    have hev : u =ᶠ[𝓝 x] (u ∘ ψ.symm) ∘ ψ := by
      filter_upwards [ψ.open_source.mem_nhds hx] with y hy
      exact congrArg u (ψ.left_inv hy).symm
    conv_lhs => rw [coordinateDifferential, hev.mfderiv_eq]
    refine (DFunLike.congr_fun (hd.hasFDerivAt.hasMFDerivAt.comp x
      ((C₀.contMDiffAt_chart e hx).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v).trans ?_
    refine (fderiv_apply_eq (u ∘ ψ.symm) (ψ x) (coordinateDifferential ψ x v)).trans ?_
    rw [hs e hx]
    ring
  refine ⟨wirtinger (g' ∘ ψ.symm) (ψ x) / wirtinger (g ∘ ψ.symm) (ψ x), fun v => ?_⟩
  rw [key hg' h', key hg h, div_mul_eq_mul_div, eq_div_iff hne]
  ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {M : P → atlas ℂ C₀.Curve → ℂ → ℂ}

/-- **Coordinates of a family of coefficients**: near each parameter and point, solutions which
preserve the orientation and are smooth in parameter and point. -/
theorem exists_solvesBeltrami_family (hM : ∀ p, IsBeltramiField (M p))
    (hs : Beltrami.IsSmoothFamilyOn M univ) (p₀ : P) (x₀ : S.carrier) :
    ∃ (f : P → S.carrier → ℂ) (U : Set (P × S.carrier)), IsOpen U ∧ (p₀, x₀) ∈ U ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => f q.1 q.2) U ∧
      ∀ q ∈ U, SolvesBeltrami (M q.1) (f q.1) q.2 ∧
        S.orientation.PreservesAt planeOrientation (f q.1) q.2 ∧
        ∀ g : S.carrier → ℂ, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g q.2 →
          SolvesBeltrami (M q.1) g q.2 →
            ∃ a : ℂ, ∀ v,
              coordinateDifferential g q.2 v = a * coordinateDifferential (f q.1) q.2 v := by
  set e : atlas ℂ C₀.Curve := ⟨_, chart_mem_atlas ℂ (M := C₀.Curve) x₀⟩
  set ψ := C₀.carrierChart e
  have hx₀ : x₀ ∈ ψ.source := C₀.mem_preferredChart_source x₀
  obtain ⟨F, hF, hev⟩ := exists_isothermal_solution (isOpen_univ.prod ψ.open_target)
    ((hs e).congr fun _ _ => rfl) (p₀ := (p₀, ψ x₀)) ⟨trivial, ψ.map_source hx₀⟩
    ((hM p₀).norm_lt e _ (ψ.map_source hx₀))
  obtain ⟨V, hV, hVo, hVm⟩ := _root_.eventually_nhds_iff.1 hev
  set U : Set (P × S.carrier) := (univ ×ˢ ψ.source) ∩ (fun q => (q.1, ψ q.2)) ⁻¹' V
  have hψc : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, P × ℂ) ∞ (fun q : P × S.carrier => (q.1, ψ q.2))
      (univ ×ˢ ψ.source) :=
    contMDiffOn_fst.prodMk_space
      ((C₀.contMDiffOn_chart _ e.2).comp contMDiffOn_snd fun q hq => hq.2)
  have hUo : IsOpen U :=
    hψc.continuousOn.isOpen_inter_preimage (isOpen_univ.prod ψ.open_source) hVo
  have hsm : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : P × S.carrier => F (q.1, ψ q.2)) U :=
    (hF.contMDiff.comp_contMDiffOn hψc).mono inter_subset_left
  refine ⟨fun p y => F (p, ψ y), U, hUo, ⟨⟨trivial, hx₀⟩, hVm⟩, hsm, fun q hq => ?_⟩
  obtain ⟨p, x⟩ := q
  have hx : x ∈ ψ.source := hq.1.2
  obtain ⟨-, heq, hne⟩ := hV _ hq.2
  have hFd : HasFDerivAt (fun w => F (p, w))
      ((fderiv ℝ F (p, ψ x)).comp (ContinuousLinearMap.inr ℝ P ℂ)) (ψ x) :=
    (hF.differentiable (by simp) _).hasFDerivAt.comp (ψ x) (hasFDerivAt_prodMk_right p (ψ x))
  have hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => F (p, ψ y)) x :=
    hFd.differentiableAt.mdifferentiableAt.comp x
      ((C₀.contMDiffAt_chart e hx).mdifferentiableAt (by simp))
  have hev' : (fun y => F (p, ψ y)) ∘ ψ.symm =ᶠ[𝓝 (ψ x)] fun w => F (p, w) := by
    filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hx)] with w hw
    exact congrArg (fun y => F (p, y)) (ψ.right_inv hw)
  have hfd : fderiv ℝ ((fun y => F (p, ψ y)) ∘ ψ.symm) (ψ x) =
      (fderiv ℝ F (p, ψ x)).comp (ContinuousLinearMap.inr ℝ P ℂ) :=
    hev'.fderiv_eq.trans hFd.fderiv
  have hdz : wirtinger ((fun y => F (p, ψ y)) ∘ ψ.symm) (ψ x) = dzParam F (p, ψ x) := by
    rw [wirtinger, hfd]
    rfl
  have hdb : wirtingerBar ((fun y => F (p, ψ y)) ∘ ψ.symm) (ψ x) = dbarParam F (p, ψ x) := by
    rw [wirtingerBar, hfd]
    rfl
  have hsol : SolvesBeltrami (M p) (fun y => F (p, ψ y)) x :=
    solvesBeltrami_of_chart (hM p) hg e hx (by rw [hdz, hdb]; exact heq)
  exact ⟨hsol, hsol.preservesAt (hM p) hg e hx (hdz ▸ hne),
    fun g hg' hg's => hsol.exists_eq_mul hg's hg hg' e hx (hdz ▸ hne)⟩

omit [FiniteDimensional ℝ P] in
/-- A constant family is a smooth one. -/
theorem IsBeltramiField.isSmoothFamilyOn_const (hμ : IsBeltramiField μ) (U : Set P) :
    Beltrami.IsSmoothFamilyOn (fun _ : P => μ) U := fun e =>
  (hμ.isCoefficient e e).1.comp contDiffOn_snd fun _ hq => hq.2

/-- **Every Beltrami field is the coefficient of a complex structure.** -/
theorem exists_complexStructure_coefficient (hμ : IsBeltramiField μ) :
    ∃ C : ComplexStructure S, ∀ e : atlas ℂ C₀.Curve,
      EqOn (coefficientOf (C₀.change C) e) (μ e) (C₀.carrierChart e).target := by
  choose f U hUo hxU hsm hU using fun x : S.carrier =>
    exists_solvesBeltrami_family (P := ℝ) (M := fun _ => μ) (fun _ => hμ)
      (hμ.isSmoothFamilyOn_const univ) 0 x
  have hsl : ∀ x, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f x 0) {y | ((0 : ℝ), y) ∈ U x} := fun x =>
    (hsm x).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy => hy
  have ho : ∀ x, IsOpen {y : S.carrier | ((0 : ℝ), y) ∈ U x} := fun x =>
    (hUo x).preimage (Continuous.prodMk_right (0 : ℝ))
  have hd : ∀ x y, ((0 : ℝ), y) ∈ U x → MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (f x 0) y := fun x y hy =>
    ((hsl x).contMDiffAt ((ho x).mem_nhds hy)).mdifferentiableAt (by simp)
  obtain ⟨C, hC⟩ := ComplexStructure.exists_of_coordinates (fun x => {y | ((0 : ℝ), y) ∈ U x})
    (fun x => f x 0) ho (fun y => ⟨y, hxU y⟩) hsl (fun x y hy => (hU x _ hy).2.1)
    fun i j y hi hj => (hU i _ hi).2.2 _ (hd j y hj) (hU j _ hj).1
  refine ⟨C, fun e z hz => ?_⟩
  set ψ := C₀.carrierChart e
  set x := ψ.symm z
  have hx : x ∈ ψ.source := ψ.map_target hz
  have hzx : ψ x = z := ψ.right_inv hz
  have hs := (hU x _ (hxU x)).1 e hx
  have hh := (C₀.mdifferentiableAt_iff_beltrami C (hd x x (hxU x)) e hx).1 (hC x x (hxU x))
  have hne : wirtinger (f x 0 ∘ ψ.symm) (ψ x) ≠ 0 := by
    intro h0
    have hb : wirtingerBar (f x 0 ∘ ψ.symm) (ψ x) = 0 := by rw [hs, h0, mul_zero]
    obtain ⟨A, hA, -⟩ := (hU x _ (hxU x)).2.1
    have hev : f x 0 =ᶠ[𝓝 x] (f x 0 ∘ ψ.symm) ∘ ψ := by
      filter_upwards [ψ.open_source.mem_nhds hx] with y hy
      exact congrArg (f x 0) (ψ.left_inv hy).symm
    have hdd : DifferentiableAt ℝ (f x 0 ∘ ψ.symm) (ψ x) :=
      C₀.differentiableAt_comp_chart_symm e (ψ.map_source hx)
        (by rw [ψ.left_inv hx]; exact hd x x (hxU x))
    obtain ⟨v, hv⟩ := A.surjective (1 : ℂ)
    refine one_ne_zero (α := ℂ) (hv.symm.trans ((hA v).trans ?_))
    rw [hev.mfderiv_eq]
    refine (DFunLike.congr_fun (hdd.hasFDerivAt.hasMFDerivAt.comp x
      ((C₀.contMDiffAt_chart e hx).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v).trans ?_
    refine (fderiv_apply_eq (f x 0 ∘ ψ.symm) (ψ x) _).trans ?_
    rw [h0, hb]
    exact (congrArg₂ (· + ·) (zero_mul _) (zero_mul _)).trans (add_zero _)
  rw [hzx] at hs hh hne
  exact mul_right_cancel₀ hne (hh.symm.trans hs)

/-- The complex structure of a Beltrami field. -/
def IsBeltramiField.toComplexStructure (hμ : IsBeltramiField μ) : ComplexStructure S :=
  (exists_complexStructure_coefficient hμ).choose

/-- Its coefficient is the field. -/
theorem IsBeltramiField.coefficient_toComplexStructure (hμ : IsBeltramiField μ)
    (e : atlas ℂ C₀.Curve) :
    EqOn (coefficientOf (C₀.change hμ.toComplexStructure) e) (μ e) (C₀.carrierChart e).target :=
  (exists_complexStructure_coefficient hμ).choose_spec e

/-- Holomorphy for the complex structure of a field is the Beltrami equation of the field. -/
theorem ComplexStructure.mdifferentiableAt_iff_of_eqOn {C : ComplexStructure S}
    (hC : ∀ e : atlas ℂ C₀.Curve, EqOn (coefficientOf (C₀.change C) e) (μ e)
      (C₀.carrierChart e).target)
    {g : S.carrier → ℂ} {x : S.carrier} (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) g x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) g x ↔ SolvesBeltrami μ g x := by
  rw [C₀.mdifferentiableAt_iff_solvesBeltrami C hg]
  refine forall₂_congr fun e hx => ?_
  rw [hC e ((C₀.carrierChart e).map_source hx)]

namespace ComplexStructure

/-- Complex structures with the same coefficient have the same holomorphic functions. -/
theorem mdifferentiableAt_congr_of_coefficient_eqOn (C₀ : ComplexStructure S)
    {C C' : ComplexStructure S}
    (h : ∀ e : atlas ℂ C₀.Curve,
      EqOn (coefficientOf (C₀.change C) e) (coefficientOf (C₀.change C') e)
      (C₀.carrierChart e).target) {g : S.carrier → ℂ} {x : S.carrier}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C'.Curve) g x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) g x :=
  (mdifferentiableAt_iff_of_eqOn h (C'.mdifferentiableAt_of_mdifferentiableAt_curve hg)).2
    ((mdifferentiableAt_iff_of_eqOn (fun _ => eqOn_refl _ _)
      (C'.mdifferentiableAt_of_mdifferentiableAt_curve hg)).1 hg)

/-- **The coefficient determines the complex structure.** -/
theorem mdifferentiable_id_of_coefficient_eqOn (C₀ : ComplexStructure S)
    {C C' : ComplexStructure S}
    (h : ∀ e : atlas ℂ C₀.Curve,
      EqOn (coefficientOf (C₀.change C) e) (coefficientOf (C₀.change C') e)
      (C₀.carrierChart e).target) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (M' := C'.Curve) (id : S.carrier → S.carrier) := by
  intro x
  set χ := chartAt ℂ (M := C'.Curve) x
  have hx : x ∈ χ.source := mem_chart_source ℂ (M := C'.Curve) x
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) χ x :=
    mdifferentiableAt_congr_of_coefficient_eqOn C₀ h
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (M := C'.Curve) x) hx)
  refine ((mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (M := C'.Curve) x)
    (χ.map_source hx)).comp (M := C.Curve) x h1).congr_of_eventuallyEq ?_
  exact mem_of_superset (χ.open_source.mem_nhds hx) fun y hy => (χ.left_inv hy).symm

/-- Complex structures with a holomorphic identity have the same coefficient. -/
theorem coefficient_eqOn_of_mdifferentiable_id (C₀ : ComplexStructure S)
    {C C' : ComplexStructure S}
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (M' := C'.Curve) (id : S.carrier → S.carrier))
    (e : atlas ℂ C₀.Curve) :
    EqOn (coefficientOf (C₀.change C) e) (coefficientOf (C₀.change C') e)
      (C₀.carrierChart e).target := by
  intro z hz
  set ψ := C₀.carrierChart e
  set x := ψ.symm z
  set κ : atlas ℂ C'.Curve := chartMem (C₀.change C' ((C₀.carrierChart e).symm z))
  have hx : x ∈ ψ.source := ψ.map_target hz
  have hκ : x ∈ (C'.carrierChart κ).source := mem_chart_source ℂ (M := C'.Curve) x
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (C'.carrierChart κ) x :=
    MDifferentiableAt.comp (M := C.Curve) (M' := C'.Curve) (M'' := ℂ) x
      (mdifferentiableAt_atlas κ.2 hκ) (h x)
  have h2 := (C₀.mdifferentiableAt_iff_beltrami C
    ((C'.contMDiffAt_chart κ hκ).mdifferentiableAt (by simp)) e hx).1 h1
  have hzs : z ∈ (changeMap (C₀.change C') e κ).source := mem_changeMap_source.2 ⟨hz, hκ⟩
  have h3 := coefficientOf_mul_wirtinger (C₀.isPositiveChange_change C') hzs
  have hne := (C₀.isPositiveChange_change C').wirtinger_ne_zero hzs
  rw [show ψ x = z from ψ.right_inv hz] at h2
  exact mul_right_cancel₀ hne (h2.symm.trans h3.symm)

end ComplexStructure

end FarTopology.ConformalBlocks

end

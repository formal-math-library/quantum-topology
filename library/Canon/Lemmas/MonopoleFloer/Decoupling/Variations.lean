/-
Variations along a trajectory in the boundary which the decoupled operators keep.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Basic
import Canon.Lemmas.MonopoleFloer.Decoupling.SliceMean
import Canon.Lemmas.MonopoleFloer.Opposite.DecayingPaths
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.Velocity

/-!
# Variations which the decoupled operators keep

Let `φ` be the spinors of a trajectory in the boundary of the blow-up.  The terms which decouple the
linearised equation have values in the paths `(η, 0, α i φ + β φ)` with functions `η` on the
cylinder and `α`, `β` of the time.  The equation carries infinitesimal gauge transformations,
functions of the time and multiples of `φ` to such paths.

## Main definitions

* `MonopoleFloer.planePath`: the paths `(η, 0, α i φ + β φ)`.
* `MonopoleFloer.planeVariation`: the variations which the equation carries to them.
* `MonopoleFloer.phaseSpeed`: the speed of the spinors `φ` in the direction `i φ`.

## Main results

* `MonopoleFloer.pathOperator_planeVariation`: the equation.
* `MonopoleFloer.exists_decoupledHessian_eq`: the terms which decouple it.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_zero)
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (γ : ℝ → BlownUp Y)

/-- The path `(η, 0, α i φ + β φ)`, where `φ` are the spinors of the path `γ`. -/
def planePath (η : ℝ × Y → ℝ) (α β : ℝ → ℝ) : ExtendedPath Y := fun t =>
  (fun y => η (t, y), (0, fun y =>
    α t • spinorSMul (direction he u y) Complex.I ((γ t).spinor y) + β t • (γ t).spinor y))

/-- The infinitesimal gauge transformation `F` with the function `s` and the multiple `r` of the
spinors of the path `γ`. -/
def planeVariation (F : ℝ × Y → ℝ) (s r : ℝ → ℝ) : ExtendedPath Y :=
  gaugeVariation he u γ (fun t y => F (t, y)) + planePath he u γ (fun x => s x.1) 0 r

/-- The speed of the spinors `φ` of the path `γ` in the direction `i φ`. -/
def phaseSpeed (x : ℝ × Y) : ℝ := ⟪(tangentTimeDeriv (coordinates γ) x.1).2.2 x.2,
  spinorSMul (direction he u x.2) Complex.I ((γ x.1).spinor x.2)⟫

variable {he u γ}

/-- Sums of paths. -/
theorem planePath_add (η η' : ℝ × Y → ℝ) (α α' β β' : ℝ → ℝ) : planePath he u γ (η + η') (α + α')
    (β + β') = planePath he u γ η α β + planePath he u γ η' α' β' := funext fun t => by
  refine Prod.ext rfl (Prod.ext (add_zero _).symm (funext fun y => ?_))
  simp only [planePath, Pi.add_apply, Prod.snd_add]
  module

/-- Multiples of paths. -/
theorem planePath_smul (c : ℝ) (η : ℝ × Y → ℝ) (α β : ℝ → ℝ) :
    planePath he u γ (c • η) (c • α) (c • β) = c • planePath he u γ η α β := funext fun t => by
  refine Prod.ext rfl (Prod.ext (smul_zero _).symm (funext fun y => ?_))
  simp only [planePath, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
  module

/-- Sums of variations. -/
theorem planeVariation_add_smul {F G : ℝ × Y → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F) (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ G)
    (s s' r r' : ℝ → ℝ) (c : ℝ) : planeVariation he u γ (F + c • G) (s + c • s') (r + c • r') =
      planeVariation he u γ F s r + c • planeVariation he u γ G s' r' := by
  have h1 : planePath he u γ (fun x => (s + c • s') x.1) 0 (r + c • r') =
      planePath he u γ (fun x => s x.1) 0 r + c • planePath he u γ (fun x => s' x.1) 0 r' := by
    rw [← planePath_smul, ← planePath_add, smul_zero, add_zero]
    rfl
  have h2 := gaugeVariation_add_smul (he := he) (u := u) (γ := γ) (F := fun t y => F (t, y))
    (G := fun t y => G (t, y)) hF hG c
  refine (congrArg₂ (· + ·) h2 h1).trans ?_
  rw [planeVariation, planeVariation, smul_add]
  exact add_add_add_comm _ _ _ _

/-- The smooth functions of the time with compact support. -/
def timeFunctions : Submodule ℝ (ℝ → ℝ) where
  carrier := {s | ContDiff ℝ ∞ s ∧ HasCompactSupport s}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hs hr => ⟨hs.1.add hr.1, hs.2.add hr.2⟩
  smul_mem' := fun c _ hs => ⟨contDiff_const.smul hs.1, hs.2.smul_left (f := fun _ => c)⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Products of test functions and smooth functions. -/
theorem mul_mem_testFunctions {p F : ℝ × Y → ℝ} (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p)
    (hF : F ∈ testFunctions Y) : (fun x => p x * F x) ∈ testFunctions Y :=
  ⟨hp.mul hF.1, hF.2.mul_left⟩

/-- Products of functions of the time. -/
theorem mul_mem_timeFunctions {l r : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hr : r ∈ timeFunctions) :
    (fun t => l t * r t) ∈ timeFunctions := ⟨hl.mul hr.1, hr.2.mul_left⟩

/-- Derivatives of functions of the time. -/
theorem deriv_mem_timeFunctions {r : ℝ → ℝ} (hr : r ∈ timeFunctions) : deriv r ∈ timeFunctions :=
  ⟨(contDiff_infty_iff_deriv.1 hr.1).2, hr.2.deriv⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Smooth paths which vanish at the times outside a compact set decay at both ends. -/
theorem mem_decayingPaths_of_isCompact [CompactSpace Y] {w : ExtendedPath Y}
    (h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (w p.1).1 p.2)
    (h2 : IsSmoothFamily fun t => (w t).2) {K : Set ℝ} (hK : IsCompact K)
    (h0 : ∀ t ∉ K, w t = 0) : w ∈ decayingPaths Y := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have h3 (t : ℝ) (ht : R ≤ |t|) : w t = 0 := h0 t fun h => by
    simpa using ht.trans_lt (mem_ball_zero_iff.1 (hR h))
  exact mem_decayingPaths_of_eq_zero (mem_slowPaths_of_eq_zero h1 h2 h3 0) (R := -|R|) fun t ht =>
    h3 t ((le_abs_self R).trans ((le_neg_of_le_neg ht).trans (neg_le_abs t)))

variable (he) in
include he in
/-- The means of test functions over the slices. -/
theorem sliceMean_mem_timeFunctions [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {p F : ℝ × Y → ℝ} (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) (hF : F ∈ testFunctions Y) :
    sliceMean e p F ∈ timeFunctions := by
  have h := contDiff_fieldInner he
    (z := fun t => ((0, fun y => (p (t, y) * F (t, y)) • 1) : Field Y)) (w := fun _ => (0, 1))
      ⟨contMDiff_const, (hp.mul hF.1).smul contMDiff_const⟩ ⟨contMDiff_const, contMDiff_const⟩
  simp only [fieldInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.one_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] at h
  refine ⟨h, .intro (hF.2.isCompact.image continuous_fst) fun t ht => ?_⟩
  have h0 (y : Y) : F (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => ht ⟨_, h, rfl⟩
  simp [sliceMean, h0]

variable (he) in
include he in
/-- The derivatives of test functions in time. -/
theorem frameDeriv_mem_testFunctions {F : ℝ × Y → ℝ} (hF : F ∈ testFunctions Y) :
    frameDeriv (cylinderFrame e) 0 F ∈ testFunctions Y :=
  ⟨contMDiff_frameDeriv_cylinderFrame he hF.1 0, hF.2.mono' fun _ hx => by_contra fun h =>
    hx (frameDeriv_eq_zero_of_notMem_tsupport _ _ h)⟩

section Smooth

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hγ : IsSmoothTangentPath (coordinates γ)) {η F : ℝ × Y → ℝ} {α β s r : ℝ → ℝ}

include hu hu0 hγ

/-- The paths are smooth. -/
theorem isSmoothFamily_planePath (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ η)
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × Y => (planePath he u γ η α β p.1).1 p.2) ∧
      IsSmoothFamily fun t => (planePath he u γ η α β t).2 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h := isSmoothFamily_orbitDirection (SeibergWitten.contMDiff_direction e.isFrame u hu hu0)
    (z := fun t => ((γ t).form, (γ t).spinor)) hγ.1 (F := fun t _ => α t)
      (hα.contMDiff.comp contMDiff_fst)
  exact ⟨hη, contMDiff_const, h.2.add ((hβ.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩

variable (he) in
/-- The speed is smooth. -/
theorem contMDiff_phaseSpeed :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (phaseSpeed he u γ) := by
  have h1 := (isSmoothFamily_planePath (he := he) hu hu0 hγ (η := 0) contMDiff_const
    (contDiff_const (c := (1 : ℝ))) (contDiff_const (c := (0 : ℝ)))).2.2
  have h2 := (isSmoothTangentPath_tangentTimeDeriv hγ).1.2
  refine ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ])).contMDiff.comp (h2.prodMk_space h1)).congr
    fun x => ?_
  simp [phaseSpeed, planePath]

variable [CompactSpace Y]

omit [IsManifold (𝓡 3) ∞ Y] hu hu0 hγ in
/-- Functions of the time on the cylinder. -/
theorem comp_fst_mem_testFunctions [T2Space Y] (hs : s ∈ timeFunctions) :
    (fun x => s x.1) ∈ testFunctions Y :=
  ⟨hs.1.contMDiff.comp contMDiff_fst, .intro (hs.2.isCompact.prod isCompact_univ) fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨h, mem_univ _⟩⟩

omit hu hu0 in
/-- The function of the equation for infinitesimal gauge transformations and functions of the
time. -/
theorem gaugeTerm_mem_testFunctions [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hF : F ∈ testFunctions Y) (hs : s ∈ timeFunctions) : (fun x => cylinderLaplacian he F x -
      density γ x * sliceMean e (density γ) F x.1 + deriv s x.1) ∈ testFunctions Y := by
  have hp := contMDiff_density hγ
  have h1 : cylinderLaplacian he F ∈ testFunctions Y := ⟨contMDiff_cylinderLaplacian he hF.1,
    hF.2.mono' fun _ hx => by_contra fun h => hx (cylinderLaplacian_eq_zero he h)⟩
  exact add_mem (sub_mem h1 (mul_mem_testFunctions hp (comp_fst_mem_testFunctions
    (sliceMean_mem_timeFunctions he hp hF)))) (comp_fst_mem_testFunctions
      (deriv_mem_timeFunctions hs))

/-- The paths decay at both ends, if the functions have compact support. -/
theorem planePath_mem_decayingPaths (hη : η ∈ testFunctions Y) (hα : α ∈ timeFunctions)
    (hβ : β ∈ timeFunctions) : planePath he u γ η α β ∈ decayingPaths Y := by
  obtain ⟨h1, h2⟩ := isSmoothFamily_planePath (he := he) hu hu0 hγ hη.1 hα.1 hβ.1
  refine mem_decayingPaths_of_isCompact h1 h2 (((hη.2.isCompact.image continuous_fst).union
    hα.2.isCompact).union hβ.2.isCompact) fun t ht => ?_
  simp only [mem_union, not_or] at ht
  have h3 (y : Y) : η (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h => ht.1.1 ⟨_, h, rfl⟩
  simp only [planePath, h3, image_eq_zero_of_notMem_tsupport ht.1.2,
    image_eq_zero_of_notMem_tsupport ht.2, zero_smul, add_zero]
  rfl

/-- The infinitesimal gauge transformations decay at both ends. -/
theorem gaugeVariation_mem_decayingPaths (hF : F ∈ testFunctions Y) :
    gaugeVariation he u γ (fun t y => F (t, y)) ∈ decayingPaths Y := by
  obtain ⟨h1, h2⟩ := isSmoothFamily_gaugeVariation (he := he) hu hu0 hγ
    (F := fun t y => F (t, y)) hF.1
  refine mem_decayingPaths_of_isCompact h1 h2 (hF.2.isCompact.image continuous_fst)
    fun t ht => extendedSection.injective (funext fun y => ?_)
  have h3 (y : Y) : (t, y) ∉ tsupport F := fun h => ht ⟨_, h, rfl⟩
  have h4 := norm_sq_gaugeVariation (he := he) (γ := γ) hu0 (F := fun t y => F (t, y)) hF.1 (t, y)
  have h5 (i : Fin 4) : frameDeriv (cylinderFrame e) i F (t, y) = 0 :=
    frameDeriv_eq_zero_of_notMem_tsupport _ _ (h3 y)
  rw [map_zero]
  simpa [h5, image_eq_zero_of_notMem_tsupport (h3 y)] using h4

/-- The variations decay at both ends. -/
theorem planeVariation_mem_decayingPaths [T2Space Y] (hF : F ∈ testFunctions Y)
    (hs : s ∈ timeFunctions) (hr : r ∈ timeFunctions) :
    planeVariation he u γ F s r ∈ decayingPaths Y :=
  add_mem (gaugeVariation_mem_decayingPaths hu hu0 hγ hF)
    (planePath_mem_decayingPaths hu hu0 hγ (comp_fst_mem_testFunctions hs) (zero_mem _) hr)

end Smooth

/-- The variations are orthogonal to harmonic forms at each time. -/
theorem fieldInner_planeVariation [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {t : ℝ} (hγ : IsConfiguration e (γ t)) {h : Y → Fin 3 → ℝ}
    (hh : h ∈ FrameHodge.harmonicForms he) {F : ℝ × Y → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F) (s r : ℝ → ℝ) (χ : ℝ) :
    fieldInner e (χ • h, 0) (planeVariation he u γ F s r t).2 = 0 := by
  obtain ⟨h1, -, h2⟩ := (FrameHodge.mem_harmonicForms he).1 hh
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h3 := fieldInner_orbitDirection (SeibergWitten.contMDiff_direction e.isFrame u hu hu0)
    hγ.1 (h := (h, 0)) ⟨h1, contMDiff_const⟩
    (FarTopology.InstantonClosed.contMDiff_slice (F := fun t y => F (t, y)) hF t)
  have h4 (y : Y) : orbitAdjoint e.isFrame u ((γ t).form, (γ t).spinor) (h, 0) y = 0 := by
    rw [orbitAdjoint, neg_eq_zero.1 (h2 y), mul_zero, zero_add]
    exact inner_zero_right _
  simp only [h4, mul_zero, integral_zero] at h3
  rw [fieldInner] at h3
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
    ((integral_const_mul (-χ) _).trans ((congrArg _ h3).trans (mul_zero _)))
  simp [planeVariation, planePath, gaugeVariation, Fin.sum_univ_three]
  ring

/-- The paths in square mean. -/
theorem integral_norm_sq_planePath [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (hu0 : ∀ x, u x ≠ 0) (hγ : ∀ t, IsConfiguration e (γ t)) {η : ℝ × Y → ℝ} {α β : ℝ → ℝ}
    (hη : η ∈ testFunctions Y) (hα : α ∈ timeFunctions) (hβ : β ∈ timeFunctions) :
    ∫ t, ∫ y, ‖extendedSection (planePath he u γ η α β t) y‖ ^ 2 ∂frameVolume e =
      ∫ x, η x ^ 2 ∂frameVolume (cylinderFrame e) + ((∫ t, α t ^ 2) + ∫ t, β t ^ 2) := by
  have h1 (t : ℝ) (y : Y) : ‖extendedSection (planePath he u γ η α β t) y‖ ^ 2 =
      η (t, y) ^ 2 + (α t ^ 2 + β t ^ 2) * ‖(γ t).spinor y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_extendedSection]
    simp only [planePath, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      FurtherProofs.MonopoleKnot.inner_spinorSMul_I, real_inner_comm ((γ t).spinor y),
      real_inner_self_eq_norm_sq, norm_smul, SeibergWitten.norm_spinorSMul
        (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have i1 (t : ℝ) : Integrable (fun y => η (t, y) ^ 2) (frameVolume e) :=
    integrable_frameVolume he ((hη.1.continuous.comp (Continuous.prodMk_right t)).pow 2)
  have i2 (t : ℝ) : Integrable (fun y => ‖(γ t).spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he ((hγ t).1.2.continuous.norm.pow 2)
  have i3 {s : ℝ → ℝ} (hs : s ∈ timeFunctions) : Integrable fun t => s t ^ 2 := by
    simp only [sq]
    exact (hs.1.continuous.mul hs.1.continuous).integrable_of_hasCompactSupport hs.2.mul_right
  have i4 : Integrable (fun x => η x ^ 2) (frameVolume (cylinderFrame e)) := by
    simp only [sq]
    exact (hη.1.continuous.mul hη.1.continuous).integrable_of_hasCompactSupport hη.2.mul_right
  obtain ⟨i5, h2⟩ := integral_cylinderFrame he i4
  have h3 (t : ℝ) : ∫ y, ‖extendedSection (planePath he u γ η α β t) y‖ ^ 2 ∂frameVolume e =
      ∫ y, η (t, y) ^ 2 ∂frameVolume e + (α t ^ 2 + β t ^ 2) := by
    simp only [h1]
    rw [integral_add (i1 t) ((i2 t).const_mul _), integral_const_mul, (hγ t).2.2, mul_one]
  simp only [h3]
  rw [integral_add i5 ((i3 hα).fun_add (i3 hβ)), integral_add (i3 hα) (i3 hβ), h2]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {q : Field Y → Field Y} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} (hγ : IsTrajectory he u q a b γ) (hr0 : ∀ t, (γ t).radius = 0)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') {F : ℝ × Y → ℝ} {s r : ℝ → ℝ}

include hu hu0 hq hγ hr0

omit [ConnectedSpace Y] in
/-- The operator on multiples of the spinors. -/
private theorem pathOperator_smul_spinor (hr : ContDiff ℝ ∞ r) (t : ℝ) :
    pathOperator he u q γ (fun _ => 0) (planePath he u γ 0 0 r) t =
      planePath he u γ 0 0 (fun t => deriv r t + rate he u q (γ t) * r t) t := by
  have hv : IsTangentAlong e γ fun t => ((0, r t, 0) : Tangent Y) :=
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩, hr⟩, fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by
      simp⟩⟩
  have h1 := pathOperator_pair (u := u) (q := q) hγ.1 hγ.2.1 hγ.2.2.1 hv t
  have h2 : hessian he u q (γ t) (0, r t, 0) = (0, rate he u q (γ t) * r t, 0) := by
    have h3 := hessian_boundary hu hu0 hq (hγ.2.1 t).1.1 (b := 0) contMDiff_const (hγ.2.1 t).1.2
      (η := 0) contMDiff_const
    rw [← show γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ from BlownUp.ext rfl (hr0 t) rfl] at h3
    have h4 : hessian he u q (γ t) 0 = 0 := by
      simpa using hessian_smul (he := he) (u := u) (q := q) (γ t) 0 0
    have h5 := h4.symm.trans (h3 0)
    rw [h3]
    exact Prod.ext (congrArg Prod.fst h5).symm
      (Prod.ext rfl (congrArg (fun V : Tangent Y => V.2.2) h5).symm)
  have h3 : linearisedFlow he u q γ (fun t => ((0, r t, 0) : Tangent Y)) t =
      (0, deriv r t + rate he u q (γ t) * r t, 0) := by
    rw [linearisedFlow, h2]
    exact Prod.ext (funext fun y => funext fun k => (add_zero _).trans (deriv_const _ _))
      (Prod.ext rfl (funext fun y => (add_zero _).trans (deriv_const _ _)))
  have h4 (y : Y) : ⟪spinorSMul (direction he u y) Complex.I ((γ t).spinor y),
      r t • (γ t).spinor y⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, FurtherProofs.MonopoleKnot.inner_spinorSMul_I,
      mul_zero]
  have h5 (r : ℝ → ℝ) : planePath he u γ 0 0 r =
      fun t => (0, (0, fun y => 0 + r t • (γ t).spinor y)) :=
    funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [planePath]))
  rw [h5, h5]
  refine h1.trans ?_
  rw [h3]
  refine Prod.ext (funext fun y => ?_) rfl
  simp [gaugeFixing, h4, frameDeriv_fun_const]

omit [ConnectedSpace Y] hr0 in
/-- The multiple of the spinors in the equation. -/
theorem rateTerm_mem_timeFunctions (hr : r ∈ timeFunctions) :
    (fun t => deriv r t + rate he u q (γ t) * r t) ∈ timeFunctions :=
  add_mem (deriv_mem_timeFunctions hr)
    (mul_mem_timeFunctions (contDiff_rate hu hu0 hq hγ.1) hr)

include hc hc' h₀ h₁ in
/-- **The operator** on the variations. -/
theorem pathOperator_planeVariation (hF : F ∈ testFunctions Y) (hs : s ∈ timeFunctions)
    (hr : r ∈ timeFunctions) : pathOperator he u q γ (fun _ => 0) (planeVariation he u γ F s r) =
      planePath he u γ (fun x => cylinderLaplacian he F x -
        density γ x * sliceMean e (density γ) F x.1 + deriv s x.1) s
          (fun t => deriv r t + rate he u q (γ t) * r t) := by
  have h1 : (fun t => (fun _ => s t, 0)) = planePath he u γ (fun x => s x.1) 0 0 :=
    funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [planePath]))
  have h2 : planeVariation he u γ F s r = gaugeVariation he u γ (fun t y => F (t, y)) +
      ((fun t => (fun _ => s t, 0)) + planePath he u γ 0 0 r) := by
    rw [h1, ← planePath_add, add_zero, add_zero, zero_add]
    rfl
  have h3 := (isLinearMap_pathOperator_trajectory hu hu0 hq hγ hc hc' h₀ h₁).map_add
  have k1 := (gaugeVariation_mem_decayingPaths (he := he) hu hu0 hγ.1 hF).1
  have k2 := (planePath_mem_decayingPaths (he := he) hu hu0 hγ.1 (comp_fst_mem_testFunctions hs)
    (zero_mem _) (zero_mem _)).1
  have k3 := (planePath_mem_decayingPaths (he := he) hu hu0 hγ.1 (zero_mem _) (zero_mem _) hr).1
  rw [← h1] at k2
  have h4 := (h3 ⟨_, k1⟩ (⟨_, k2⟩ + ⟨_, k3⟩)).trans (congrArg (_ + ·) (h3 ⟨_, k2⟩ ⟨_, k3⟩))
  rw [h2]
  refine h4.trans (funext fun t => ?_)
  simp only [Pi.add_apply]
  rw [pathOperator_smul_spinor hu hu0 hq hγ hr0 hr.1, pathOperator_function hu hu0 hq hγ.1 hγ.2.1
    hγ.2.2.1, pathOperator_gaugeVariation hu hu0 hq hγ.1 hF.1 hγ.2.1 hγ.2.2.1]
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp [planePath, gaugeVariation, gaugeOperator, hr0, sliceMean]
    exact neg_add_eq_sub _ _
  · simp [planePath, gaugeVariation, orbitDirection, frameDeriv_fun_const]
  · simp [planePath, gaugeVariation, orbitDirection]

omit [ConnectedSpace Y] hr0 in
/-- **The terms which decouple the operator** have values in the paths `(η, 0, α i φ + β φ)`. -/
theorem exists_decoupledHessian_eq (ε : ℝ) {w : ExtendedPath Y}
    (h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (w p.1).1 p.2)
    (h2 : IsSmoothFamily fun t => (w t).2) {K : Set ℝ} (hK : IsCompact K)
    (h0 : ∀ t ∉ K, w t = 0) : ∃ η ∈ testFunctions Y, ∃ α ∈ timeFunctions, ∃ β ∈ timeFunctions,
      ∀ t, decoupledHessian he u q ε (γ t) (w t) =
        extendedHessian he u q (γ t) (w t) + planePath he u γ η α β t := by
  have hv := isSmoothTangentPath_tangentTimeDeriv hγ.1
  have hJ := (isSmoothFamily_planePath (he := he) hu hu0 hγ.1 (η := 0) contMDiff_const
    (contDiff_const (c := (1 : ℝ))) (contDiff_const (c := (0 : ℝ)))).2
  have key {z : ℝ → Field Y} (hz : IsSmoothFamily z) :
      (fun t => ∫ y, ⟪(z t).2 y, (w t).2.2 y⟫ ∂frameVolume e) ∈ timeFunctions := by
    refine ⟨?_, .intro hK fun t ht => by simp [h0 t ht]⟩
    simpa [fieldInner] using contDiff_fieldInner he (z := fun t => ((0, (z t).2) : Field Y))
      (w := fun t => (0, (w t).2.2)) ⟨contMDiff_const, hz.2⟩ ⟨contMDiff_const, h2.2⟩
  have k1 := key hJ
  have k2 := key (z := fun t => ((γ t).form, (γ t).spinor)) hγ.1.1
  have k3 := key (z := fun t => ((tangentTimeDeriv (coordinates γ) t).1,
    (tangentTimeDeriv (coordinates γ) t).2.2)) hv.1
  have hΛ := contDiff_rate hu hu0 hq hγ.1
  refine ⟨fun x => -(w x.1).1 x.2 - density γ x * _, ⟨h1.neg.sub ((contMDiff_density hγ.1).mul
    (k1.1.contMDiff.comp contMDiff_fst)), .intro (hK.prod isCompact_univ) fun x hx => ?_⟩, _,
    timeFunctions.smul_mem ε k1, _, sub_mem (⟨(contDiff_const (c := ε)).sub hΛ |>.mul k2.1,
      k2.2.mul_left⟩) (timeFunctions.smul_mem 2 k3), fun t => ?_⟩
  · have h3 := h0 x.1 fun h => hx ⟨h, mem_univ _⟩
    simp [h3]
  · have h3 : (blownGradient he u q (γ t)).2.2 = -(tangentTimeDeriv (coordinates γ) t).2.2 := by
      rw [hγ.2.2.1 t]
      simp
    refine congrArg (extendedHessian he u q (γ t) (w t) + ·)
      (Prod.ext (funext fun y => ?_) (Prod.ext rfl (funext fun y => ?_)))
    · simp [planePath, density]
    · simp [planePath, h3, integral_neg, ← sub_eq_add_neg]

omit [T2Space Y] [ConnectedSpace Y] hq hr0 in
/-- **The terms which decouple the operator** on the variations. -/
theorem decoupledHessian_planeVariation (ε : ℝ) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)
    (s r : ℝ → ℝ) (t : ℝ) : decoupledHessian he u q ε (γ t) (planeVariation he u γ F s r t) =
      extendedHessian he u q (γ t) (planeVariation he u γ F s r t) + planePath he u γ
        (fun x => density γ x * sliceMean e (density γ) F x.1 -
          (frameDeriv (cylinderFrame e) 0 F x + s x.1))
        (fun t => -(ε * sliceMean e (density γ) F t)) (fun t => (ε - rate he u q (γ t)) * r t +
          2 * sliceMean e (phaseSpeed he u γ) F t) t := by
  have hv := isTangent_tangentTimeDeriv he hγ.1 hγ.2.1 t
  have h3 : blownGradient he u q (γ t) = -tangentTimeDeriv (coordinates γ) t := by
    rw [hγ.2.2.1 t, neg_neg]
  obtain ⟨v, h0⟩ : ∃ v, tangentTimeDeriv (coordinates γ) t = v := ⟨_, rfl⟩
  rw [h0] at hv h3
  set J := fun y => spinorSMul (direction he u y) Complex.I ((γ t).spinor y)
  have hJ : Continuous J := by
    have h := (isSmoothFamily_planePath (he := he) hu hu0 hγ.1 (η := 0) contMDiff_const
      (contDiff_const (c := (1 : ℝ))) (contDiff_const (c := (0 : ℝ)))).2.2.continuous
    exact (h.comp (Continuous.prodMk_right t)).congr fun y => by simp [planePath, J]
  have h4 (y : Y) : (planeVariation he u γ F s r t).2.2 y =
      r t • (γ t).spinor y - F (t, y) • J y := by
    simp [planeVariation, planePath, gaugeVariation, orbitDirection, J]
    abel
  have h5 {ψ : Y → ℍ[ℝ]} (hψ : Continuous ψ) :
      ∫ y, ⟪ψ y, (planeVariation he u γ F s r t).2.2 y⟫ ∂frameVolume e =
        r t * ∫ y, ⟪(γ t).spinor y, ψ y⟫ ∂frameVolume e -
          ∫ y, ⟪ψ y, J y⟫ * F (t, y) ∂frameVolume e := by
    have i1 := integrable_frameVolume he ((hγ.2.1 t).1.2.continuous.inner hψ)
    have i2 := integrable_frameVolume he ((hψ.inner hJ).mul
      (hF.continuous.comp (Continuous.prodMk_right t)))
    rw [← integral_const_mul]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (integral_sub (i1.const_mul _) i2)
    simp only [h4, inner_sub_right, real_inner_smul_right, real_inner_comm (ψ y)]
    ring
  have h6 (y : Y) : ⟪(γ t).spinor y, J y⟫ = 0 := FurtherProofs.MonopoleKnot.inner_spinorSMul_I ..
  have h7 (y : Y) : ⟪J y, J y⟫ = density γ (t, y) := by
    rw [real_inner_self_eq_norm_sq, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I]
    rfl
  have h8 := h5 hJ
  have h9 := h5 (hγ.2.1 t).1.2.continuous
  have h10 := h5 hv.1.2.continuous
  simp only [h6, h7, integral_zero, mul_zero, zero_sub] at h8
  simp only [h6, zero_mul, integral_zero, sub_zero, real_inner_self_eq_norm_sq, (hγ.2.1 t).2.2,
    mul_one] at h9
  rw [hv.2, mul_zero, zero_sub] at h10
  refine congrArg (extendedHessian he u q (γ t) (planeVariation he u γ F s r t) + ·)
    (Prod.ext (funext fun y => ?_) (Prod.ext rfl (funext fun y => ?_)))
  · dsimp only
    rw [h8]
    simp only [planePath, planeVariation, gaugeVariation, Pi.add_apply, Prod.fst_add,
      frameDeriv_cylinderFrame_zero (hF.mdifferentiable (by simp) (t, y)), sliceMean, density]
    ring
  · dsimp only
    rw [h8, h9, h3]
    simp [planePath, sliceMean, phaseSpeed, h0, J, h10, integral_neg]

end MonopoleFloer

/-
The official signs of trajectories after gauge transformations which depend on the time.
-/
import Canon.Lemmas.MonopoleFloer.Push.PathProducts
import Canon.Lemmas.MonopoleFloer.Push.PhaseSigns
import Canon.Lemmas.MonopoleFloer.Signs.OfficialKernels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelBases

/-!
# Official signs and phases

The official signs of trajectories between irreducible critical points are the signs of the
linearised equation over the cylinder, with an orientation of its kernel.  They can be read off
after a gauge transformation `exp (i η)` of the cylinder, for a phase `η` which vanishes at early
times.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPhased`: trajectories, and their equations after gauge
  transformations of the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPhased.isRigidSign_iff`: **rigid trajectories.**
* `FurtherProofs.MonopoleKnot.SliceDatum.IsPhased.isCutSign_iff`: **trajectories at zeros of a
  section.**
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot
open SeibergWitten (direction)

/-- Linear maps carry linear combinations to each other. -/
private theorem eq_sum_smul {U E F ι : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] [Fintype ι] {f : U →ₗ[ℝ] F}
    (hf : Function.Injective f) (g : E →ₗ[ℝ] F) {b : ι → ℝ} {x : U} {x₀ : ι → U} {v : E}
    {v₀ : ι → E} (hv : v = ∑ i, b i • v₀ i) (h : f x = g v) (h₀ : ∀ i, f (x₀ i) = g (v₀ i)) :
    x = ∑ i, b i • x₀ i :=
  hf (by simp only [h, hv, map_sum, map_smul, h₀])

/-- The orientation of the plane by two combinations of vectors. -/
private theorem im_conj_mul_eq (B : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    (starRingEnd ℂ (∑ i, B i 0 • z i) * ∑ i, B i 1 • z i).im =
      B.det * (starRingEnd ℂ (z 0) * z 1).im := by
  simp only [Fin.sum_univ_two, Matrix.det_fin_two, map_add, Complex.real_smul, map_mul,
    Complex.conj_ofReal, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

attribute [local instance] normedSections innerSections

/-- The path `γ` is a trajectory whose linearised equation has the terms `c`.  The gauge
transformation `exp (i η)` of the cylinder carries its equation to the one with the terms `c'`.  The
limits are `x`, and after the gauge transformation `g • y`. -/
structure IsPhased (D : SliceDatum) (a b : D.BlownUpClass) (x y : D.Point) (g : D.turns)
    (γ : ℝ → BlownUp D.Slice) (η : D.Phase) (c c' : ℝ →ᵇ D.ZeroTerm) : Prop where
  isTrajectory : IsTrajectory _ _ _ a b γ
  early_eq : η.early = 0
  tendsToPoint_atBot : TendsToPoint D.frame atBot γ x.1
  tendsToPoint_atTop : TendsToPoint D.frame atTop (fun t => turnPhase η.late (γ t)) (g • y).1
  isPointTerm (t : ℝ) : D.IsPointTerm (γ t) (c t)
  line_turnJets v : D.line c' (turnJets D.spinc η.gauge v) = turnLp η.gauge (D.line c v)
  norm_sub_le (t C : ℝ) : (∀ y, |deriv (fun s => η.toFun s y) t| ≤ C) →
    ‖c' t - turnTerm (η.turn t) (c t)‖ ≤ C

namespace IsPhased

variable {D : SliceDatum}

variable {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} {x y : D.Point} {g : D.turns}
  {η : D.Phase} {c c' : ℝ →ᵇ D.ZeroTerm}

/-- The late limit of a path whose gauge transform converges. -/
private theorem tendsToPoint_of_turnPhase (hγ : ∀ t, IsConfiguration D.frame (γ t))
    (h₁ : TendsToPoint D.frame atTop (fun t => turnPhase η.late (γ t)) (g • y).1) :
    TendsToPoint D.frame atTop γ ((η.lateTurn⁻¹ * g) • y).1 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have h2 (c : BlownUp D.Slice) : turnPhase η.late c =
      c.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (η.lateTurn.1 y : ℂ) :=
    congrArg (fun k : D.Slice → ℂ => c.gauge (e := D.frame) D.isLocalFrameOn D.field k)
      (funext fun y => (Circle.coe_exp (η.late y)).symm)
  have h3 := TendsToPoint.gauge (he := D.isLocalFrameOn) (u := D.field) hn
    (coe_mem_gaugeGroup η.lateTurn⁻¹) (fun t => (h2 (γ t) ▸ ((hγ t).gauge hn
      (coe_mem_gaugeGroup η.lateTurn) D.field_ne_zero).1 : _)) (g • y).2.1.1 h₁
  have h4 (c : BlownUp D.Slice) : (c.gauge (e := D.frame) D.isLocalFrameOn D.field
      fun y => (η.lateTurn.1 y : ℂ)).gauge (e := D.frame) D.isLocalFrameOn D.field
        (fun y => (η.lateTurn⁻¹.1 y : ℂ)) = c :=
    (congrArg (fun k : D.Slice → ℂ => BlownUp.gauge (e := D.frame) D.isLocalFrameOn D.field k _)
      (funext fun y => Circle.coe_inv (η.lateTurn.1 y))).trans
        (gauge_inv_gauge D.field_ne_zero (coe_mem_gaugeGroup η.lateTurn) c)
  simp only [h2, h4] at h3
  rw [mul_smul]
  exact h3

/-- Trajectories with limits after gauge transformations of the cylinder. -/
theorem _root_.FurtherProofs.MonopoleKnot.SliceDatum.exists_isPhased
    (hγ : IsTrajectory _ _ _ a b γ) (hη : η.early = 0) (h₀ : TendsToPoint D.frame atBot γ x.1)
    (h₁ : TendsToPoint D.frame atTop (fun t => turnPhase η.late (γ t)) (g • y).1) :
    ∃ c c', D.IsPhased a b x y g γ η c c' :=
  let ⟨c, hc⟩ := exists_forall_isPointTerm hγ h₀ (tendsToPoint_of_turnPhase hγ.2.1 h₁)
  let ⟨c', h1, h2⟩ := η.exists_line_turnJets c
  ⟨c, c', hγ, hη, h₀, h₁, hc, h1, h2⟩

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (h : D.IsPhased a b x y g γ η c c')

include h

/-- The late limit of the trajectory itself. -/
private theorem tendsToPoint : TendsToPoint D.frame atTop γ ((η.lateTurn⁻¹ * g) • y).1 :=
  tendsToPoint_of_turnPhase h.isTrajectory.2.1 h.tendsToPoint_atTop

include hD in
/-- The velocity after the gauge transformation. -/
theorem exists_velocity : ∃ v : D.spinc.pairs.jets,
    D.spinc.pairs.jetValue v = turnLp η.gauge (D.pathLp (velocity γ)) ∧ D.line c' v = 0 := by
  have hγ := h.isTrajectory
  obtain ⟨w, hw, hw0⟩ := exists_jet hD hγ h.tendsToPoint_atBot h.tendsToPoint h.isPointTerm
    (velocity_mem_decayingPaths D.contMDiff_field D.field_ne_zero D.isTame hγ (hD.1 _ x.2)
      (hD.1 _ (_ • y).2) h.tendsToPoint_atBot h.tendsToPoint)
    (pathOperator_velocity D.contMDiff_field D.field_ne_zero D.isTame hγ.1 hγ.2.1 hγ.2.2.1)
  exact ⟨turnJets D.spinc η.gauge w, (jetValue_turnJets _ _).trans (congrArg _ hw), by
    rw [h.line_turnJets, hw0, map_zero]⟩

include hD in
/-- The kernel after the gauge transformation consists of solutions of the linearised equation. -/
theorem exists_path {v : D.spinc.pairs.jets} (hv : D.line c' v = 0) :
    ∃ w ∈ decayingPaths D.Slice,
      pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0) w = 0 ∧
      D.spinc.pairs.jetValue v = turnLp η.gauge (D.pathLp w) := by
  have h1 : turnJets D.spinc η.gauge ((turnJets D.spinc η.gauge).symm v) = v :=
    (turnJets D.spinc η.gauge).apply_symm_apply v
  obtain ⟨w, hw, hw0, h2⟩ := SliceDatum.exists_path hD h.isTrajectory h.tendsToPoint_atBot
    h.tendsToPoint h.isPointTerm (v := (turnJets D.spinc η.gauge).symm v)
      ((turnLp η.gauge).injective ((h.line_turnJets _).symm.trans
        ((congrArg (D.line c') h1).trans (hv.trans (map_zero _).symm))))
  exact ⟨w, hw, hw0, h1 ▸ (jetValue_turnJets _ _).trans (congrArg _ h2)⟩

omit h in
/-- The late limits of the operators which are carried along. -/
private theorem lateTurn_smul : η.lateTurn • placed hD ((η.lateTurn⁻¹ * g) • y) =
    g • placed hD y := by
  rw [placed_smul, smul_smul, mul_inv_cancel_left]

/-- The early limits of the operators which are carried along. -/
private theorem earlyTurn_smul : η.earlyTurn • placed hD x = placed hD x := by
  have h1 : η.earlyTurn = 1 := Subtype.ext (funext fun y => by
    show Circle.exp (η.early y) = 1
    rw [h.early_eq, Pi.zero_apply, Circle.exp_zero])
  rw [h1, one_smul]

/-- **The terms which are carried along converge.** -/
theorem tendsto : Tendsto c' atTop (𝓝 (g • placed hD y).1.2) ∧
    Tendsto c' atBot (𝓝 (placed hD x).1.2) := by
  obtain ⟨h1, h2⟩ := tendsto_of_forall_isPointTerm h.isTrajectory h.tendsToPoint_atBot
    h.tendsToPoint h.isPointTerm
  refine ⟨?_, ?_⟩
  · rw [← lateTurn_smul hD (η := η)]
    exact (((continuous_turnTerm η.lateTurn).tendsto _).comp h2).congr'
      (η.eventually_eq_late h.norm_sub_le)
  · rw [← h.earlyTurn_smul hD]
    exact (((continuous_turnTerm η.earlyTurn).tendsto _).comp h1).congr'
      (η.eventually_eq_early h.norm_sub_le)

/-- Conditions on the operator which is carried along. -/
private theorem isInvertible_withForms {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
    (hi : (withForms (D.line c') ℓ).IsInvertible) : (withForms (D.line c)
      (ℓ ∘L (turnJets D.spinc η.gauge).toContinuousLinearMap)).IsInvertible := by
  have h1 := isInvertible_carried (a := (turnJets D.spinc η.gauge).symm)
    (b := (turnLp η.gauge).toContinuousLinearEquiv.symm) hi
  have h2 : InstantonKnot.carried (turnJets D.spinc η.gauge).symm
      (turnLp η.gauge).toContinuousLinearEquiv.symm (withForms (D.line c') ℓ) =
        withForms (D.line c) (ℓ ∘L (turnJets D.spinc η.gauge).toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun x => Prod.ext
      ((congrArg (turnLp η.gauge).symm (h.line_turnJets x.1)).trans
        ((turnLp η.gauge).symm_apply_apply _)) rfl
  exact h2 ▸ h1

/-- **The limits of the operators** to which phases carry the linearised equation. -/
theorem line_mem_lines :
    D.line c' ∈ D.lines (-1) (by norm_num) (g • placed hD y).1.2 (placed hD x).1.2 := by
  have h1 := η.comp_comp_mem_lines (line_mem_lines_of_forall_isPointTerm h.isTrajectory
    h.tendsToPoint_atBot h.tendsToPoint h.isPointTerm)
  have h2 : (turnLp η.gauge).toContinuousLinearEquiv.toContinuousLinearMap ∘L D.line c ∘L
      (turnJets D.spinc η.gauge).symm.toContinuousLinearMap = D.line c' :=
    ContinuousLinearMap.ext fun v => (h.line_turnJets _).symm.trans
      (congrArg (D.line c') ((turnJets D.spinc η.gauge).apply_symm_apply v))
  rw [h2] at h1
  rw [← lateTurn_smul hD (η := η), ← h.earlyTurn_smul hD]
  exact h1

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ)

include hρ

/-- Phases keep the signs of the linearised equation. -/
private theorem hasKernelSign {m k : ℕ}
    {ψ : Fin m → Lp PairSpace 2 D.metric.cylinder.volume} {v : Fin k → D.spinc.pairs.jets} {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (placed hD ((η.lateTurn⁻¹ * g) • y))) (.inl (placed hD x)))
      (D.line c) ψ v s) :
    HasKernelSign (ρ (.inl (g • placed hD y)) (.inl (placed hD x))) (D.line c')
      (fun j => turnLp η.gauge (ψ j)) (fun j => turnJets D.spinc η.gauge (v j)) s := by
  rw [← lateTurn_smul hD (η := η), ← h.earlyTurn_smul hD]
  exact hs.carried (a := turnJets D.spinc η.gauge) (b := (turnLp η.gauge).toContinuousLinearEquiv)
    h.line_turnJets fun _ hR hi => hρ.eq_carried (s := .inl (placed hD ((η.lateTurn⁻¹ * g) • y)))
      (t := .inl (placed hD x)) η (hR ▸ line_mem_lines_of_forall_isPointTerm h.isTrajectory
        h.tendsToPoint_atBot h.tendsToPoint h.isPointTerm) hi

variable {d : D.OrientationData} {μ : D.BlownUpClass → ℤ}
  (hd : GivesSigns (fun s t => ρ (Sum.map (placed hD) id s) (Sum.map (placed hD) id t)) d μ)
  (hx : x.1 = d.representative a) (hy : y.1 = d.representative b)
  (hab : ¬ (a ∈ stableClasses _ _ _ ∨ b ∈ unstableClasses _ _ _))

omit h hρ in
include hy in
/-- The late limit is a gauge transform of the representative. -/
private theorem coe_smul_eq : ((η.lateTurn⁻¹ * g) • y).1 = (d.representative b).gauge
    (e := D.frame) D.isLocalFrameOn D.field (fun z => ((η.lateTurn⁻¹ * g).1 z : ℂ)) :=
  hy ▸ rfl

include hd hx hy hab

/-- **The official signs of rigid trajectories** between irreducible critical points are the signs
of the operators to which phases carry the linearised equation. -/
theorem isRigidSign_iff {v : D.spinc.pairs.jets}
    (hv : D.spinc.pairs.jetValue v = turnLp η.gauge (D.pathLp (velocity γ)))
    (hv0 : D.line c' v = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (g • placed hD y)) (.inl (placed hD x))) (D.line c')
      (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) ![v] s) (t : ℤ) :
    D.IsRigidSign d a b (unparametrisedOrbit D.isLocalFrameOn D.field γ) t ↔ t = μ a * μ b * s := by
  obtain ⟨ℓ, hi, -, -⟩ := hs.exists_withForms
  have h1 := hasDimension_of_isInvertible hD h.isTrajectory h.tendsToPoint_atBot h.tendsToPoint
    h.isPointTerm (h.isInvertible_withForms hi)
  set v₀ := (turnJets D.spinc η.gauge).symm v
  have h2 : turnJets D.spinc η.gauge v₀ = v := (turnJets D.spinc η.gauge).apply_symm_apply v
  have h3 : D.spinc.pairs.jetValue v₀ = D.pathLp (velocity γ) :=
    (turnLp η.gauge).injective ((jetValue_turnJets _ _).symm.trans ((congrArg _ h2).trans hv))
  obtain ⟨m, ψ, s₀, hm, h4, h5⟩ := exists_hasKernelSign_rigid hD h.isTrajectory
    h.tendsToPoint_atBot h.tendsToPoint h.isPointTerm hd hx (coe_smul_eq hy) (.inl ⟨h1, hab⟩) h3
  obtain rfl : m = 0 := hm.elim (fun h => absurd (.inl h.1) hab) (·.2)
  have h6 := h.line_mem_lines hD
  have h7 := h.hasKernelSign hD hρ h4
  have h8 : (fun j => turnJets D.spinc η.gauge (![v₀] j)) = ![v] := by
    funext j
    fin_cases j
    exact h2
  rw [h8, Subsingleton.elim (fun j => turnLp η.gauge (D.pathLp (ψ j))) ![]] at h7
  rw [h5, h7.eq (hρ.orients _ _) h6 (Fin.forall_fin_one.2 hv0) hs]

/-- **The official signs of trajectories at zeros of a section** are the signs of the operators to
which phases carry the linearised equation. -/
theorem isCutSign_iff {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) (h0 : σ (γ 0) = 0)
    {w : Fin 2 → ExtendedPath D.Slice} {v : Fin 2 → D.spinc.pairs.jets}
    (hw : ∀ j, w j ∈ decayingPaths D.Slice ∧
      D.spinc.pairs.jetValue (v j) = turnLp η.gauge (D.pathLp (w j)))
    (hp : 0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w 0 t).2) *
      sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w 1 t).2).im)
    (hv0 : ∀ j, D.line c' (v j) = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (g • placed hD y)) (.inl (placed hD x))) (D.line c')
      (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) v s) (t : ℤ) :
    D.IsCutSign d a b (gaugeOrbit D.isLocalFrameOn D.field γ) t σ ↔ t = μ a * μ b * s := by
  obtain ⟨ℓ, hi, -, -⟩ := hs.exists_withForms
  have h1 := hasDimension_of_isInvertible hD h.isTrajectory h.tendsToPoint_atBot h.tendsToPoint
    h.isPointTerm (h.isInvertible_withForms hi)
  obtain ⟨m, ψ, s₀, w₀, v₀, hm, hw₀, hp₀, h4, h5⟩ := exists_hasKernelSign_cut hD h.isTrajectory
    h.tendsToPoint_atBot h.tendsToPoint h.isPointTerm hd hx (coe_smul_eq hy) (.inl ⟨h1, hab⟩) hσ h0
  obtain rfl : m = 0 := hm.elim (fun h => absurd (.inl h.1) hab) (·.2)
  have h6 := h.line_mem_lines hD
  have h7 := h.hasKernelSign hD hρ h4
  have h8 (j : Fin 2) : D.line c' (turnJets D.spinc η.gauge (v₀ j)) = 0 := by
    obtain ⟨u, hu, hu0⟩ := exists_jet hD h.isTrajectory h.tendsToPoint_atBot h.tendsToPoint
      h.isPointTerm (hw₀ j).1 (hw₀ j).2.1
    rw [h.line_turnJets, ← D.spinc.pairs.injective_jetValue (hu.trans (hw₀ j).2.2.symm), hu0,
      map_zero]
  obtain ⟨B, hB⟩ := h7.exists_matrix h8 hv0
  let W (j : Fin 2) : decayingPaths D.Slice := ⟨w j, (hw j).1⟩
  let W₀ (j : Fin 2) : decayingPaths D.Slice := ⟨w₀ j, (hw₀ j).1⟩
  have hW (u : decayingPaths D.Slice) : D.pathLp u =
      D.pairLp.symm (D.decayingSpaces.value u) := dif_pos u.2
  let f : decayingPaths D.Slice →ₗ[ℝ] Lp PairSpace 2 D.metric.cylinder.volume :=
    (turnLp η.gauge).toLinearEquiv.toLinearMap ∘ₗ D.pairLp.symm.toLinearMap ∘ₗ
      D.decayingSpaces.value
  have hf : Function.Injective f := (turnLp η.gauge).injective.comp
    (D.pairLp.symm.injective.comp D.decayingSpaces.value_injective)
  have h9 (j : Fin 2) : W j = ∑ i, B i j • W₀ i :=
    eq_sum_smul hf D.spinc.pairs.jetValue.toLinearMap (hB j)
      ((congrArg (turnLp η.gauge) (hW (W j))).symm.trans (hw j).2.symm)
      fun i => (congrArg (turnLp η.gauge) (hW (W₀ i))).symm.trans
        ((congrArg (turnLp η.gauge) (hw₀ i).2.2).symm.trans (jetValue_turnJets _ _).symm)
  have h10 : 0 < B.det := by
    have h11 : IsBasepointSection D.frame (direction D.isLocalFrameOn D.field) p σ := hσ.1
    let Λ : decayingPaths D.Slice →ₗ[ℝ] ℂ :=
      (h11.isLinearMap_sectionDeriv h.isTrajectory.2.1).mk' _ ∘ₗ
        Submodule.inclusion (inf_le_left : decayingPaths D.Slice ≤ slowPaths D.Slice 0)
    have h12 (j : Fin 2) : Λ (W j) = ∑ i, B i j • Λ (W₀ i) := by
      simp only [h9, map_sum, map_smul]
    have h13 : 0 < (starRingEnd ℂ (Λ (W 0)) * Λ (W 1)).im := hp
    rw [h12, h12, im_conj_mul_eq] at h13
    exact (mul_pos_iff_of_pos_right hp₀).1 h13
  have h11 := h7.comp_matrix h10
  rw [← funext hB, Subsingleton.elim (fun j => turnLp η.gauge (D.pathLp (ψ j))) ![]] at h11
  rw [h5, h11.eq (hρ.orients _ _) h6 hv0 hs, pow_zero, one_mul]

end IsPhased

end FurtherProofs.MonopoleKnot.SliceDatum

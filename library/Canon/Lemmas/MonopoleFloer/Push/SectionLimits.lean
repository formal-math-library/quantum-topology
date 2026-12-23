/-
The derivatives of sections on solutions near shrinking hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.Subsequence
import Canon.Lemmas.MonopoleFloer.Push.TermBounds
import Canon.Lemmas.MonopoleFloer.Sections.DerivativeLimit
import Canon.Lemmas.MonopoleFloer.Signs.PhasedPaths

/-!
# Sections near shrinking hills

Let paths of the blow-up converge to a trajectory, after gauge transformations which depend slowly
on the time, while hills shrink.  Let solutions of the linearised equations along the paths converge
in square mean to a path.  Then the derivatives at the time zero of the sections for the hills
converge.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.tendsto_sectionDeriv`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold Filter MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

/-- Square means over an interval are bounded by the norm over the cylinder. -/
private theorem integral_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N]
    [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {X : Type*}
    [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F}
    (h : IsSquareSpace Φ fun _ => 0) (u : U₀) :
    ∫ t in (-1)..1, ‖Φ u t‖ ^ 2 ≤ ‖(h.weakSpaces contDiff_const).value u‖ ^ 2 := by
  set f := F.sliceEquiv ((h.weakSpaces contDiff_const).value u)
  have h1 : (fun t => ‖f t‖ ^ 2) =ᵐ[volume] fun t => ‖Φ u t‖ ^ 2 :=
    (h.coeFn_sliceEquiv_value contDiff_const u).mono fun t ht => by
      simp only [f, ht, Real.exp_zero, one_smul, Completion.norm_coe]
  have h2 : ‖(h.weakSpaces contDiff_const).value u‖ ^ 2 = ∫ t, ‖Φ u t‖ ^ 2 := by
    rw [← F.sliceEquiv.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_congr_ae h1]
    simp only [real_inner_self_eq_norm_sq, f]
  rw [h2, intervalIntegral.integral_of_le (by norm_num)]
  exact setIntegral_le_integral (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1
    (Lp.memLp f)).congr h1) (ae_of_all _ fun t => sq_nonneg _)

variable {D : SliceDatum}

/-- Decaying paths which converge over the cylinder converge in square mean for bounded times. -/
private theorem tendsto_integral_norm_sub {w : ExtendedPath D.Slice}
    (hw : w ∈ decayingPaths D.Slice) {W : ℕ → ExtendedPath D.Slice}
    (hW : ∀ n, W n ∈ decayingPaths D.Slice)
    (h : Tendsto (fun n => D.pathLp (W n)) atTop (𝓝 (D.pathLp w))) :
    Tendsto (fun n => ∫ t in (-1)..1, ‖slowSections D.isLocalFrameOn 0 ⟨W n, (hW n).1⟩ t -
      slowSections D.isLocalFrameOn 0 ⟨w, hw.1⟩ t‖ ^ 2) atTop (𝓝 0) := by
  have h1 {v : ExtendedPath D.Slice} (hv : v ∈ decayingPaths D.Slice) :
      D.pairLp (D.pathLp v) = D.decayingSpaces.value ⟨v, hv⟩ := by
    rw [pathLp, dif_pos hv]
    exact D.pairLp.apply_symm_apply _
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 ((D.pairLp.continuous.tendsto _).comp h)).pow 2
  rw [zero_pow two_ne_zero] at h2
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (by norm_num)
    fun t _ => sq_nonneg _) (fun n => ?_) h2
  have h3 : D.decayingSpaces.value (⟨W n, hW n⟩ - ⟨w, hw⟩) =
      D.pairLp (D.pathLp (W n)) - D.pairLp (D.pathLp w) := by
    rw [h1 hw, h1 (hW n)]
    exact map_sub _ _ _
  refine le_trans (le_of_eq (intervalIntegral.integral_congr fun t _ => ?_))
    ((integral_norm_sq_le isSquareSpace_decayingPaths (⟨W n, hW n⟩ - ⟨w, hw⟩)).trans_eq
      (congrArg (fun f => ‖f‖ ^ 2) h3))
  have h4 := congrFun (map_sub (slowSections D.isLocalFrameOn 0) ⟨W n, (hW n).1⟩ ⟨w, hw.1⟩) t
  rw [Pi.sub_apply] at h4
  beta_reduce
  rw [← h4, ← D.sectionEquiv.norm_map]
  rfl

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

namespace Push

variable (P : D.Push p σ k) {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
  (hγ : IsTrajectory _ _ _ a b γ)

include hγ

/-- The terms of order zero along paths near a trajectory are bounded in any order but one. -/
private theorem exists_norm_embed_le {C K : ℝ} (hk : IsHillProfile k C K)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    {hT : SolvableOperator (freeOperator (he := D.isLocalFrameOn) hn)} {m : ℕ} (hm : m ≠ 1)
    {x : ℕ → ℝ → BlownUp D.Slice} (hx : ∀ n t, IsConfiguration D.frame (x n t))
    (h : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      MonopoleFloer.IsNear D.frame m r (γ t) (x n t)) :
    ∃ M, ∀ᶠ n in atTop, ∀ t, ∀ V w : FrameFields D.isLocalFrameOn SpinorPair,
      ⇑w = extendedSection (extendedHessian D.isLocalFrameOn D.field (P.datum n).perturbation
        (x n t) (extendedSection.symm ⇑V)) →
          ‖hT.embed m (w + freeOperator hn V)‖ ≤ M * ‖hT.embed m V‖ := by
  by_contra! H
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently fun j : ℕ => H j
  choose t V w hw hlt using h1
  obtain ⟨c, hc, ψ, hψ, h2⟩ := hγ.exists_subseq_tendsToPair t
  have h3 : TendsToPair D.frame (fun j => x (φ (ψ j)) (t (ψ j))) c :=
    h2.of_isNear D.isLocalFrameOn (fun _ => hγ.2.1 _) (fun _ => hx _ _) hc fun m r hr =>
      ((hφ.comp hψ).tendsto_atTop.eventually (h m r hr)).mono fun j hj => hj _
  obtain ⟨M, hM⟩ := (P.comp (hφ.comp hψ)).exists_norm_le_of_isScaleTerm (hT := hT) hk hm h3 hc
    (.of_forall fun _ => hx _ _)
  obtain ⟨j, h4, h5⟩ := (hM.and (hψ.tendsto_atTop.eventually (eventually_ge_atTop ⌈M⌉₊))).exists
  obtain ⟨B, hB⟩ := exists_isScaleTerm hT D.contMDiff_field D.field_ne_zero (P.isTame _)
    (hx (φ (ψ j)) (t (ψ j))) hm
  refine absurd (hlt (ψ j)) (not_lt.2 ?_)
  rw [← hB _ _ (hw (ψ j))]
  exact B.le_of_opNorm_le ((h4 B hB).trans ((Nat.le_ceil M).trans (Nat.cast_le.2 h5))) _

/-- Sections on solutions along a sequence of paths. -/
private theorem tendsto_sectionDeriv_of_forall {C K : ℝ} (hk : IsHillProfile k C K)
    {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ' : ∀ n t, IsConfiguration D.frame (γ' n t))
    {η : ℕ → D.Phase} (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
        MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
    {w : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice) {w' : ℕ → ExtendedPath D.Slice}
    (hw' : ∀ n, w' n ∈ decayingPaths D.Slice ∧ pathOperator D.isLocalFrameOn D.field
      (P.datum n).perturbation (γ' n) (fun _ => 0) (w' n) = 0)
    (h : Tendsto (fun n => D.pathLp fun t => ((w' n t).1, turnField D.isLocalFrameOn D.field
      (fun y => Complex.exp ((η n).toFun t y * Complex.I)) (w' n t).2)) atTop (𝓝 (D.pathLp w))) :
    Tendsto (fun n => Complex.exp ((η n).toFun 0 p * Complex.I) *
      sectionDeriv (P.cut n).1 (γ' n) fun t => toTangent D.frame (γ' n t) (w' n t).2) atTop
        (𝓝 (sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w t).2)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn _ hu hu0
  have hT := solvable_freeOperator hn hu hu0
  have hg (n : ℕ) (t : ℝ) :
      (fun y => Complex.exp ((η n).toFun t y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup
      (FarTopology.InstantonClosed.contMDiff_slice (η n).contMDiff t) 1
  have h1 (n : ℕ) (t : ℝ) : IsConfiguration D.frame (turnPhase ((η n).toFun t) (γ' n t)) :=
    (hγ' n t).gauge hn (hg n t) hu0
  have hW (n : ℕ) := turnField_mem_decayingPaths (he := D.isLocalFrameOn) hu hu0 (η n).contMDiff
    (hw' n).1
  have h2 := tendsto_embed_of_solutions (hT := hT) hu hu0 P.isTame hγ' (fun n => (η n).contMDiff)
    (fun m => (hη m 1 one_pos).mono fun n hn t => (hn t).1) (fun n => (hw' n).1.1)
    (fun n => (hw' n).2) (fun m hm => P.exists_norm_embed_le hγ hk hm h1 fun m r hr =>
      (hη m r hr).mono fun n hn t => (hn t).2)
    (V := fun n => slowSections D.isLocalFrameOn 0 ⟨_, (hW n).1⟩) (fun n t => rfl)
    (tendsto_integral_norm_sub hw hW h)
  have h3 := (tendsToPair_const (he := D.isLocalFrameOn) (hγ.2.1 0).1).of_isNear D.isLocalFrameOn
    (fun _ => hγ.2.1 0) (fun n => h1 n 0) (hγ.2.1 0) fun m r hr =>
      (hη m r hr).mono fun n hn => (hn 0).2
  have h4 := P.isSectionFamily.tendsto_deriv_move hu hu0 (hT := hT) P.tendsto_parameter
    (fun n => h1 n 0) (hγ.2.1 0) h3 h2
  rw [P.sections_zero] at h4
  simp only [coe_slowSections, LinearEquiv.symm_apply_apply] at h4
  refine h4.congr fun n => ?_
  rw [sectionDeriv, ← deriv_const_mul_field]
  refine congrArg (fun f : ℝ → ℂ => deriv f 0) (funext fun s => ?_)
  rw [toTangent_turn hu0 (hg n 0), ← gauge_move]
  have h5 := (isTangent_toTangent D.isLocalFrameOn (hγ' n 0)
    (isSmoothField_slice (hw' n).1.1.2.1 0)).1
  have h6 := isSmoothField_smul h5 s
  exact (P.isSectionFamily.isBasepointSection _).apply_gauge (hg n 0)
    ⟨(hγ' n 0).1.1.add h6.1, (hγ' n 0).1.2.add h6.2⟩

end Push

/-- **The derivatives of the sections** for the hills converge on solutions which converge. -/
theorem Push.tendsto_sectionDeriv (hk : D.IsHillFor 0 k) (P : D.Push p σ k) {a b : D.BlownUpClass}
    {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice} {γ' : ℕ → ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ a b γ) (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n))
    {η : ℕ → D.Phase} (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
        MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
    {w : ExtendedPath D.Slice} (hw : w ∈ decayingPaths D.Slice) {w' : ℕ → ExtendedPath D.Slice}
    (hw' : ∀ᶠ n in atTop, w' n ∈ decayingPaths D.Slice ∧ pathOperator D.isLocalFrameOn D.field
      (P.datum n).perturbation (γ' n) (fun _ => 0) (w' n) = 0)
    (h : Tendsto (fun n => D.pathLp fun t => ((w' n t).1, turnField D.isLocalFrameOn D.field
      (fun y => Complex.exp ((η n).toFun t y * Complex.I)) (w' n t).2)) atTop (𝓝 (D.pathLp w))) :
    Tendsto (fun n => Complex.exp ((η n).toFun 0 p * Complex.I) *
      sectionDeriv (P.cut n).1 (γ' n) fun t => toTangent D.frame (γ' n t) (w' n t).2) atTop
        (𝓝 (sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w t).2)) := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hγ'.and hw')
  have h1 := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 ((P.comp fun _ _ h => Nat.add_lt_add_right h N
    ).tendsto_sectionDeriv_of_forall hγ hk' (γ' := fun n => γ' (n + N)) (η := fun n => η (n + N))
      (w' := fun n => w' (n + N)) (fun n t => (hN _ (Nat.le_add_left N n)).1.2.1 t)
        (fun m r hr => h1.eventually (hη m r hr)) hw (fun n => (hN _ (Nat.le_add_left N n)).2)
          (h.comp h1))

end FurtherProofs.MonopoleKnot.SliceDatum

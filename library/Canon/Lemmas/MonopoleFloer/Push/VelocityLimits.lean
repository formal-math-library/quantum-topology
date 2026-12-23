/-
The velocities of trajectories which converge.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalTerm
import Canon.Lemmas.MonopoleFloer.Push.PairGradient
import Canon.Lemmas.MonopoleFloer.TameMultiple

/-!
# The velocities of converging trajectories

The gradients at converging points converge, also near smaller and smaller hills.  If trajectories
near a hill converge to a trajectory of the datum without a hill, uniformly in the time and up to
gauge transformations, then so do their velocities.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.tendsto_gradientPair`: the gradients converge.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_fieldNorm_velocity_lt`: the velocities
  converge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory MonopoleFloer
open SeibergWitten (direction contMDiff_direction spinorSMul_smul)

noncomputable section

namespace MonopoleFloer

/-- The gradient of the function of a hill is small where the hill is. -/
theorem IsHillProfile.exists_abs_mul_le {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K) :
    ∃ M, ∀ r δ : ℝ, 0 < δ → 0 ≤ r → |k (r ^ 2 / δ ^ 2) * r| ≤ M * δ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hk.contDiff.continuous.continuousOn
  refine ⟨M, fun r δ hδ hr => ?_⟩
  have hM0 := (norm_nonneg _).trans (hM 0 (by simp))
  rcases le_total 1 (r ^ 2 / δ ^ 2) with h | h
  · rw [hk.eq_zero _ h, zero_mul, abs_zero]
    positivity
  · rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul (hM _ ⟨by positivity, h⟩)
      (abs_le_of_sq_le_sq' ((div_le_one (by positivity)).1 h) hδ.le).2 hr hM0

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The gradients of one functional at converging points converge. -/
theorem TendsToPair.tendsto_gradientPair_of_isTame
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ i, IsConfiguration e (c i)) (hc₀ : IsConfiguration e c₀) (m : ℕ) :
    Tendsto (fun i => fieldNorm e m (gradientPair he u q (c i) - gradientPair he u q c₀)) atTop
      (𝓝 0) := by
  obtain ⟨Q, -⟩ := hq.exists_tameFamily
  refine (h.tendsto_gradientPair hu hu0 hq Q (ε := 0) tendsto_const_nhds (κ := 0)
    (fun _ => contDiff_const) hc hc₀ (by simp) m).congr fun i => ?_
  have h1 : q + Q.map ((0 : ℕ → ℝ) i) + radialTerm e ((0 : ℕ → ℝ → ℝ) i) = q := by
    rw [Pi.zero_apply, map_zero, add_zero]
    funext x
    simp [radialTerm]
  exact congrArg (fun q => fieldNorm e m (gradientPair he u q (c i) - _)) h1

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- **The gradients at converging points converge**, also near smaller and smaller hills. -/
theorem Push.tendsto_gradientPair (hk : D.IsHillFor 0 k) (P : D.Push p σ k) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {c : ℕ → BlownUp D.Slice} {c₀ : BlownUp D.Slice}
    (h : TendsToPair D.frame c c₀) (hc : ∀ i, IsConfiguration D.frame (c i))
    (hc₀ : IsConfiguration D.frame c₀) (m : ℕ) :
    Tendsto (fun i => fieldNorm D.frame m
      (gradientPair D.isLocalFrameOn D.field (P.datum (n i)).perturbation (c i) -
        gradientPair D.isLocalFrameOn D.field D.perturbation c₀)) atTop (𝓝 0) := by
  obtain ⟨C, K, -, -, hkp⟩ := hk.exists_isHillProfile
  obtain ⟨M, hM⟩ := hkp.exists_abs_mul_le
  have hδ := (P.isPush.tendsto.comp hn).const_mul M
  rw [mul_zero] at hδ
  refine (h.tendsto_gradientPair D.contMDiff_field D.field_ne_zero D.isTame P.family
    (P.tendsto_small.comp hn) (κ := fun i x => k (x / P.radius (n i) ^ 2))
    (fun i => hkp.contDiff.comp (contDiff_id.div_const _)) hc hc₀ (squeeze_zero_norm
      (fun i => hM _ _ (P.isPush.pos _) (hc i).2.1) hδ) m).congr fun i => ?_
  have h1 : D.perturbation + P.family.map (P.small (n i)) +
      (radialTerm D.frame fun x => k (x / P.radius (n i) ^ 2)) = (P.datum (n i)).perturbation :=
    (add_right_comm _ _ _).trans
      (congrArg (· + P.family.map (P.small (n i))) (P.isPush.eq_add _)).symm
  exact congrArg (fun q => fieldNorm D.frame m
    (gradientPair D.isLocalFrameOn D.field q (c i) - _)) h1

/-- **The velocities of converging trajectories converge.** -/
theorem Push.eventually_fieldNorm_velocity_lt (hk : D.IsHillFor 0 k) (P : D.Push p σ k)
    {a b : D.BlownUpClass} {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) {η : ℕ → D.Phase}
    (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
      MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ t, fieldNorm D.frame m (turnField D.isLocalFrameOn D.field
      (fun y => Complex.exp ((η n).toFun t y * Complex.I)) (velocity (γ' n) t).2 -
        (velocity γ t).2) < r := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hg (f : D.Phase) (t : ℝ) :
      (fun y => Complex.exp (f.toFun t y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup (f := f.toFun t)
      (f.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) 1
  -- otherwise there are times at which the velocities stay apart, and the points there converge
  by_contra h
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 h).and_eventually hγ')
  simp only [not_forall, not_lt] at h1
  choose h1 h2 using h1
  choose t ht using h1
  obtain ⟨c, hc, ψ, hψ, h3⟩ := hγ.exists_subseq_tendsToPair t
  set n : ℕ → ℕ := fun i => φ (ψ i)
  set s : ℕ → ℝ := fun i => t (ψ i)
  have h4 : Tendsto n atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hc' (i : ℕ) : IsConfiguration D.frame (turnPhase ((η (n i)).toFun (s i)) (γ' (n i) (s i))) :=
    ((h2 (ψ i)).2.1 _).gauge hn (hg _ _) hu0
  have h5 : TendsToPair D.frame (fun i => turnPhase ((η (n i)).toFun (s i)) (γ' (n i) (s i))) c :=
    h3.of_isNear D.isLocalFrameOn (fun i => hγ.2.1 _) hc' hc
      fun m r hr => (h4.eventually (hη m r hr)).mono fun i hi => (hi _).2
  -- so the gradients at them have the same limit
  have h6 := (P.tendsto_gradientPair hk h4 h5 hc' hc m).add
    (h3.tendsto_gradientPair_of_isTame hu hu0 D.isTame (fun i => hγ.2.1 _) hc m)
  rw [add_zero] at h6
  refine absurd (ge_of_tendsto' h6 fun i => (ht (ψ i)).trans ?_) hr.not_ge
  have h9 (x : MonopoleFloer.Field D.Slice) (g : D.Slice → ℂ) :
      turnField D.isLocalFrameOn D.field g (-x) = -turnField D.isLocalFrameOn D.field g x :=
    Prod.ext rfl (funext fun y => by
      simpa [turnField] using
        spinorSMul_smul (direction D.isLocalFrameOn D.field y) (g y) (-1) (x.2 y))
  have h10 {x y z : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y)
      (hz : IsSmoothField z) : fieldNorm D.frame m (-x - -y) ≤
        fieldNorm D.frame m (x - z) + fieldNorm D.frame m (y - z) := by
    have h := fieldNorm_add_le D.isLocalFrameOn m (x := z - x) (y := y - z)
      ⟨hz.1.sub hx.1, hz.2.sub hx.2⟩ ⟨hy.1.sub hz.1, hy.2.sub hz.2⟩
    rwa [fieldNorm_sub_comm D.isLocalFrameOn hz hx, show z - x + (y - z) = -x - -y by abel] at h
  have h11 := gradientPair_gauge hu hu0 (P.isTame (n i)) (hg (η (n i)) (s i))
    ((h2 (ψ i)).2.1 (s i)).1
  rw [velocity_eq_neg_gradientPair ((h2 (ψ i)).2.2.1 (s i)),
    velocity_eq_neg_gradientPair (hγ.2.2.1 (s i)), h9]
  exact (congrArg (fieldNorm D.frame m) (congrArg₂ (fun x y => -x - -y) h11.symm rfl)).trans_le
    (h10 (isSmoothField_gradientPair hu hu0 (P.isTame (n i)) (hc' i).1)
      (isSmoothField_gradientPair hu hu0 D.isTame (hγ.2.1 (s i)).1)
      (isSmoothField_gradientPair hu hu0 D.isTame hc.1))

end FurtherProofs.MonopoleKnot.SliceDatum

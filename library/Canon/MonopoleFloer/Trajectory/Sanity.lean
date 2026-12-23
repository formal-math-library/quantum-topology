/-
Tests for trajectories on the blow-up, their regularity, the dimension of their moduli spaces and
regular perturbations.
-/
import Canon.MonopoleFloer.Trajectory
import Canon.MonopoleFloer.CriticalPoint.Sanity
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.EdgeDimensions
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.IrreduciblePaths
import Canon.Lemmas.MonopoleFloer.DimensionUnique
import Canon.Lemmas.MonopoleFloer.FlatTorusFlowSolutions
import Canon.Lemmas.MonopoleFloer.MeanFlow
import Canon.Lemmas.MonopoleFloer.PillowTorus
import Canon.Lemmas.MonopoleFloer.Reducible.Ends
import Canon.Lemmas.MonopoleFloer.Tower.Numbers
import Canon.Lemmas.MonopoleFloer.Tower.SphereDatum
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Tests for trajectories of monopole Floer theory

* A critical point is a constant trajectory, translates of trajectories are trajectories, and the
  dimension of a moduli space is unique.
* A path of variations decays exactly if at each end it tends to zero after an infinitesimal gauge
  transformation constant in time.
* The ends of a path converge with all derivatives: ever finer waves on the flat three-torus do not.
* On the flat three-torus with `torusPerturbation 1` the path `flowPath` runs from the boundary
  stable class of `j` to the boundary unstable class of `1`; it is no trajectory backwards or
  between other ends, and neither is the jump from the one to the other.
* For the diagonal model with the same flow on constant spinors this trajectory is boundary
  obstructed: regular inside the boundary and not in the blow-up, and its moduli space, a cylinder
  inside the projective line of the two eigenlines, has dimension two.  The constant trajectory
  at `1` is regular of dimension zero, although constant phases give decaying solutions.
* The boundary obstruction holds for `torusPerturbation 1` itself, and without perturbation the
  constant trajectory at the degenerate point `1` is regular in neither sense.
* For a tame perturbation the trajectories out of boundary stable and into boundary unstable classes
  are reducible, and the reducible part of a moduli space is its boundary.  An explicit trajectory
  from a boundary unstable to a boundary stable class has dimension two and reducible dimension one,
  and its mirror image, with negative radii, is no trajectory.
* The round three-sphere has a regular perturbation whose critical classes form a tower: they are
  numbered by the integers, and the moduli space from `i` to `j ≤ i` has the dimension `2 (i - j)`.
* A perturbation without critical points is regular, and one with a degenerate point is not.
* The form and the radius of a trajectory converge too, the radius does not jump, and a trajectory
  off the boundary has to be regular in the blow-up: where the radius may take any value, it is not.
* Each condition on a regular perturbation counts: `meanPerturbation u id` satisfies the first two,
  and the third exactly if the first Chern class is torsion; `meanPerturbation u saddleField` has
  only non-degenerate critical points and a trajectory that is not regular.
-/

namespace MonopoleFloer

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherTheory.TorusCube hiding mem_stableClasses_iff mem_unstableClasses_iff

noncomputable section

section General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- A critical point is a constant trajectory from its class to itself. -/
theorem isTrajectory_const {c : BlownUp Y} (h : IsCriticalPoint he u q c) :
    IsTrajectory he u q (Quot.mk _ ⟨c, h⟩) (Quot.mk _ ⟨c, h⟩) fun _ => c := by
  have hs : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : Filter ℝ) (g : Y → V),
      TendsSmoothly e l (fun _ => g) g := fun l g w ε hε =>
    Eventually.of_forall fun _ x => by simpa using hε
  refine ⟨⟨⟨h.1.1.1.comp contMDiff_snd, h.1.1.2.comp contMDiff_snd⟩, contDiff_const⟩,
    fun _ => h.1, fun t => ?_, ⟨c, ⟨h, rfl⟩, hs _ _, tendsto_const_nhds, hs _ _⟩,
    ⟨c, ⟨h, rfl⟩, hs _ _, tendsto_const_nhds, hs _ _⟩⟩
  show tangentTimeDeriv (coordinates fun _ => c) t = -blownGradient he u q c
  rw [h.2, neg_zero]
  refine Prod.ext (funext fun y => funext fun k => deriv_const t _) (Prod.ext (deriv_const t _) ?_)
  exact funext fun y => deriv_const t _

/-- A translate in time of a trajectory is a trajectory between the same classes. -/
theorem IsTrajectory.translate {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (h : IsTrajectory he u q a b γ) (s : ℝ) :
    IsTrajectory he u q a b fun t => γ (t + s) := by
  obtain ⟨⟨⟨hb, hη⟩, hr⟩, hc, heq, ⟨c, hca, hcl⟩, ⟨c', hcb, hcl'⟩⟩ := h
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (p.1 + s, p.2) :=
    ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hbot : Tendsto (fun t : ℝ => t + s) atBot atBot :=
    tendsto_atBot_add_const_right _ s tendsto_id
  have htop : Tendsto (fun t : ℝ => t + s) atTop atTop :=
    tendsto_atTop_add_const_right _ s tendsto_id
  refine ⟨⟨⟨hb.comp hs, hη.comp hs⟩, hr.comp (contDiff_id.add contDiff_const)⟩,
    fun t => hc _, fun t => ?_,
    ⟨c, hca, fun w ε hε => hbot.eventually (hcl.1 w ε hε), hcl.2.1.comp hbot,
      fun w ε hε => hbot.eventually (hcl.2.2 w ε hε)⟩,
    ⟨c', hcb, fun w ε hε => htop.eventually (hcl'.1 w ε hε), hcl'.2.1.comp htop,
      fun w ε hε => htop.eventually (hcl'.2.2 w ε hε)⟩⟩
  rw [← heq (t + s)]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · exact deriv_comp_add_const (fun r => (γ r).form y k) s t
  · exact deriv_comp_add_const (fun r => (γ r).radius) s t
  · exact deriv_comp_add_const (fun r => (γ r).spinor y) s t

/-- The dimension within a set of paths is unique. -/
theorem hasDimensionWithin_unique {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y} {n m : ℕ}
    (hn : HasDimensionWithin he u q T γ n) (hm : HasDimensionWithin he u q T γ m) : n = m :=
  HasDimensionWithin.eq_of_hasDimensionWithin he u q hn hm

/-- The dimension of the moduli space is unique. -/
theorem HasDimension.unique {γ : ℝ → BlownUp Y} {n m : ℕ} (hn : HasDimension he u q γ n)
    (hm : HasDimension he u q γ m) : n = m :=
  hasDimensionWithin_unique he u q hn hm

/-- The reducible dimension is unique. -/
theorem HasReducibleDimension.unique {γ : ℝ → BlownUp Y} {n m : ℕ}
    (hn : HasReducibleDimension he u q γ n) (hm : HasReducibleDimension he u q γ m) : n = m :=
  hasDimensionWithin_unique he u q hn hm

end General

section Decay

open FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- Infinitesimal gauge transformations constant in time converge with the points. -/
theorem tendsToTangent_gaugeDirection (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {l : Filter ℝ} {γ : ℝ → BlownUp Y} {c : BlownUp Y}
    (hs : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) (hc : IsSmoothField (c.form, c.spinor))
    (h : TendsToPoint e l γ c) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    TendsToTangent e l (fun t => gaugeDirection (e := e) he u (γ t) f)
      (gaugeDirection (e := e) he u c f) := by
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun y =>
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (f y • spinorSMul (direction he u y) Complex.I 1) :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp
      (hf.smul (contMDiff_spinorSMul hn contMDiff_const contMDiff_const))
  have hφ (c : BlownUp Y) : (gaugeDirection (e := e) he u c f).2.2 = fun y =>
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (f y • spinorSMul (direction he u y) Complex.I 1)
        (c.spinor y) := funext fun y => by
    simp [gaugeDirection, spinorSMul]
  refine ⟨fun w ε hε => .of_forall fun t x => ?_, tendsto_const_nhds, ?_⟩
  · simpa [gaugeDirection] using hε
  · simp only [hφ]
    exact tendsSmoothly_clm_apply he (fun t => (hs t).2) hc.2 hA h.2.2

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Decay modulo gauge is decay to zero on the quotient by gauge**: at each end a decaying path of
variations tends to zero after an infinitesimal gauge transformation constant in time. -/
theorem IsTrajectory.isDecaying_iff
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
    {v : ℝ → Tangent Y} :
    IsDecaying he u γ v ↔ IsTangentAlong e γ v ∧
      ∀ l ∈ ({atBot, atTop} : Set (Filter ℝ)), ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        TendsToTangent e l (fun t => v t + gaugeDirection (e := e) he u (γ t) f) 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hs (t : ℝ) := (hγ.2.1 t).1
  have hadd {l : Filter ℝ} {v w : ℝ → Tangent Y} {v₀ w₀ : Tangent Y}
      (hv : ∀ t, IsSmoothField ((v t).1, (v t).2.2)) (hw : ∀ t, IsSmoothField ((w t).1, (w t).2.2))
      (hv₀ : IsSmoothField (v₀.1, v₀.2.2)) (hw₀ : IsSmoothField (w₀.1, w₀.2.2))
      (h : TendsToTangent e l v v₀) (h' : TendsToTangent e l w w₀) :
      TendsToTangent e l (fun t => v t + w t) (v₀ + w₀) :=
    ⟨tendsSmoothly_add he (fun t => (hv t).1) (fun t => (hw t).1) hv₀.1 hw₀.1 h.1 h'.1,
      h.2.1.add h'.2.1,
      tendsSmoothly_add he (fun t => (hv t).2) (fun t => (hw t).2) hv₀.2 hw₀.2 h.2.2 h'.2.2⟩
  have hneg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (-f) :=
    hf.neg
  have hz (c : BlownUp Y) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      gaugeDirection (e := e) he u c f + gaugeDirection (e := e) he u c (-f) = 0 := by
    refine Prod.ext (funext fun y => funext fun k => ?_)
      (Prod.ext (add_zero _) (funext fun y => ?_))
    · have h := frameDeriv_fun_add e k (hf.mdifferentiableAt (x := y) (by simp))
        ((hneg hf).mdifferentiableAt (by simp))
      simp only [Pi.neg_apply, add_neg_cancel, frameDeriv_fun_const] at h
      exact (mul_add _ _ _).symm.trans (by rw [← h, mul_zero]; rfl)
    · simp [gaugeDirection]
  refine and_congr_right fun hv => ?_
  have key {l : Filter ℝ} [l.NeBot] {c₀ : BlownUp Y} (hc₀ : IsConfiguration e c₀)
      (h₀ : TendsToPoint e l γ c₀) :
      (∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧ TendsToTangent e l v w) ↔
        ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
          TendsToTangent e l (fun t => v t + gaugeDirection (e := e) he u (γ t) f) 0 := by
    have hg {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :=
      tendsToTangent_gaugeDirection hn hs hc₀.1 h₀ hf
    have hgs {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) {f : Y → ℝ}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) := isSmoothField_gaugeDirection he hn hc hf
    constructor
    · rintro ⟨c, -, hc, ⟨f, hf, rfl⟩, h⟩
      obtain rfl := hc.unique h₀
      exact ⟨-f, hneg hf, hz c hf ▸ hadd (fun t => (hv.2 t).1) (fun t => hgs (hs t) (hneg hf))
        (hgs hc₀.1 hf) (hgs hc₀.1 (hneg hf)) h (hg (hneg hf))⟩
    · rintro ⟨f, hf, h⟩
      refine ⟨c₀, _, h₀, ⟨-f, hneg hf, rfl⟩, ?_⟩
      have h1 := hadd (fun t => ?_) (fun t => hgs (hs t) (hneg hf))
        ⟨contMDiff_const, contMDiff_const⟩ (hgs hc₀.1 (hneg hf)) h (hg (hneg hf))
      · simpa [add_assoc, hz _ hf] using h1
      · exact ⟨(hv.2 t).1.1.add (hgs (hs t) hf).1, (hv.2 t).1.2.add (hgs (hs t) hf).2⟩
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
  exact and_congr (key hc.1.1 h1) (key hc'.1.1 h2)

end Decay

section Paths

/-- The time derivative of an affine path of variations is its slope. -/
theorem tangentTimeDeriv_affine {Y : Type} (v₀ v₁ : Tangent Y) (t : ℝ) :
    tangentTimeDeriv (fun s => v₀ + s • v₁) t = v₁ := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · exact (((hasDerivAt_id t).mul_const (v₁.1 y k)).const_add (v₀.1 y k)).deriv.trans (one_mul _)
  · exact (((hasDerivAt_id t).mul_const v₁.2.1).const_add v₀.2.1).deriv.trans (one_mul _)
  · exact (((hasDerivAt_id t).smul_const (v₁.2.2 y)).const_add (v₀.2.2 y)).deriv.trans
      (one_smul _ _)

/-- A constant path of smooth variations is a smooth path. -/
theorem isSmoothTangentPath_const {v : Tangent (FlatTorus 3)} (h : IsSmoothField (v.1, v.2.2)) :
    IsSmoothTangentPath fun _ => v :=
  ⟨⟨h.1.comp contMDiff_snd, h.2.comp contMDiff_snd⟩, contDiff_const⟩

/-- A constant family tends smoothly to itself along every filter. -/
theorem tendsSmoothly_self {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : Filter ℝ)
    (g : FlatTorus 3 → V) : TendsSmoothly (torusFrame (d := 3)) l (fun _ => g) g :=
  fun _ _ hε => Eventually.of_forall fun _ _ => by simpa using hε

/-- A constant path of variations tends to itself along every filter. -/
theorem tendsToTangent_self (l : Filter ℝ) (v : Tangent (FlatTorus 3)) :
    TendsToTangent (torusFrame (d := 3)) l (fun _ => v) v :=
  ⟨tendsSmoothly_self l v.1, tendsto_const_nhds, tendsSmoothly_self l v.2.2⟩

/-- **Convergence is with all derivatives**: on the flat torus the waves of frequency `n = ⌊t⌋₊` and
amplitude `n⁻ᵏ` do not tend smoothly to zero, although their derivatives of order less than `k` are
uniformly small. -/
theorem not_tendsSmoothly_wave (k : ℕ) :
    ¬ TendsSmoothly (torusFrame (d := 3)) atTop
      (fun t x => ((⌊t⌋₊ : ℂ) ^ k)⁻¹ * torusPhase (Pi.single 0 (⌊t⌋₊ : ℤ)) x) 0 := by
  intro h
  have hd (c : ℂ) (n : Fin 3 → ℤ) (j : ℕ) :
      iteratedFrameDeriv (torusFrame (d := 3)) (List.replicate j 0) (fun x => c * torusPhase n x) =
        fun x => (c * (2 * Real.pi * n 0 * Complex.I) ^ j) * torusPhase n x := by
    induction j with
    | zero => simp [iteratedFrameDeriv]
    | succ j ih =>
      show frameDeriv torusFrame 0 (iteratedFrameDeriv torusFrame (List.replicate j 0) _) = _
      rw [ih]
      funext x
      refine (frameDeriv_torusFrame_clm_comp
        (ContinuousLinearMap.mul ℝ ℂ (c * (2 * Real.pi * n 0 * Complex.I) ^ j))
        ((contDiff_torusPhase n).of_le (by simp)) 0 x).trans ?_
      rw [frameDeriv_torusPhase, ContinuousLinearMap.mul_apply']
      ring
  have h0 (j : ℕ) : iteratedFrameDeriv (torusFrame (d := 3)) (List.replicate j 0)
      (0 : FlatTorus 3 → ℂ) = 0 := by
    have h := hd 0 0 j
    simp only [zero_mul] at h
    exact h
  obtain ⟨t, h1, ht⟩ := ((h (List.replicate k 0) 1 one_pos).and (eventually_ge_atTop 1)).exists
  have h2 := h1 0
  have hn : (⌊t⌋₊ : ℂ) ≠ 0 := by exact_mod_cast (Nat.floor_pos.2 ht).ne'
  have h3 : ((⌊t⌋₊ : ℂ) ^ k)⁻¹ * (2 * Real.pi * ((⌊t⌋₊ : ℤ) : ℂ) * Complex.I) ^ k =
      (2 * Real.pi * Complex.I) ^ k := by
    rw [← inv_pow, ← mul_pow]
    congr 1
    push_cast
    field_simp
  rw [hd, h0, Pi.zero_apply, sub_zero, Pi.single_eq_same, h3, norm_mul, norm_torusPhase, mul_one,
    norm_pow] at h2
  refine h2.not_ge (one_le_pow₀ ?_)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  linarith [Real.pi_gt_three]

end Paths

section Trajectories

/-- The smoothness, configurations and equation of the flow path, for any perturbation with the
vector field of `torusPerturbation 1` on constant points. -/
theorem flowPath_solves {q : Field (FlatTorus 3) → Field (FlatTorus 3)}
    (hq : ∀ p, blownGradient isLocalFrameOn_torus (torusFrame 0) q (constantPoint p) =
      blownGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1) (constantPoint p))
    (t : ℝ) :
    IsSmoothTangentPath (coordinates flowPath) ∧
      tangentTimeDeriv (coordinates flowPath) t =
        -blownGradient isLocalFrameOn_torus (torusFrame 0) q (flowPath t) := by
  refine ⟨⟨⟨contMDiff_const, flowEigenPath.contDiff_eigenSum.contMDiff.comp contMDiff_fst⟩,
    contDiff_const⟩, ?_⟩
  rw [flowPath, hq, blownGradient_eigenSum (flowUnstable_sq_add t)]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · show deriv (fun _ : ℝ => (0 : ℝ)) t = -0
    rw [deriv_const, neg_zero]
  · show deriv (fun _ : ℝ => (0 : ℝ)) t = -0
    rw [deriv_const, neg_zero]
  · exact (hasDerivAt_flowPath t).deriv

/-- The flow path is a trajectory of `torusPerturbation 1` from `j` to `1`. -/
theorem isTrajectory_flowPath :
    ∀ (ha : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (constantPoint unitJ))
      (hb : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (constantPoint 1)),
      IsTrajectory isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (Quot.mk _ ⟨constantPoint unitJ, ha⟩) (Quot.mk _ ⟨constantPoint 1, hb⟩) flowPath :=
  fun ha hb => ⟨(flowPath_solves (fun _ => rfl) 0).1, isConfiguration_flowPath,
    fun t => (flowPath_solves (fun _ => rfl) t).2,
    ⟨_, ⟨ha, rfl⟩, tendsToPoint_flowPath_atBot⟩, ⟨_, ⟨hb, rfl⟩, flowEigenPath.tendsToPoint_atTop⟩⟩

/-- Backwards it is no trajectory. -/
theorem not_isTrajectory_reversed :
    ∀ a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1),
      ¬ IsTrajectory isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1) a b
        fun t => flowPath (-t) := by
  intro a b h
  have h0 := congrFun (congrArg (fun v => v.2.2) (h.2.2.1 0)) 0
  simp only [neg_zero, flowPath, blownGradient_eigenSum (flowUnstable_sq_add 0)] at h0
  have hd : deriv (fun s => eigenSum (flowUnstable (-s)) (flowStable (-s))) 0 =
      eigenSum (-(2 * flowUnstable 0 * flowStable 0 ^ 2))
        (2 * flowUnstable 0 ^ 2 * flowStable 0) := by
    rw [deriv_comp_neg (f := fun s => eigenSum (flowUnstable s) (flowStable s)), neg_zero,
      (hasDerivAt_flowPath 0).deriv, neg_neg]
  have hre := congrArg (fun x : ℍ[ℝ] => x.re) (hd.symm.trans h0)
  simp [eigenSum, unitJ, imQ_re] at hre
  nlinarith [flowUnstable_pos 0, flowStable_pos 0,
    mul_pos (flowUnstable_pos 0) (pow_pos (flowStable_pos 0) 2)]

/-- It does not start at the class of `1`. -/
theorem not_isTrajectory_flowPath_one :
    ∀ (hb : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (constantPoint 1)),
      ¬ IsTrajectory isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
        (Quot.mk _ ⟨constantPoint 1, hb⟩) (Quot.mk _ ⟨constantPoint 1, hb⟩) flowPath := by
  intro hb h
  obtain ⟨c, ⟨hc, hce⟩, hf, hr, hs⟩ := h.2.2.2.1
  have e : c = constantPoint unitJ := by
    refine BlownUp.ext (funext fun y => tendsto_nhds_unique (hf.tendsto y)
      (tendsto_const_nhds (x := (0 : Fin 3 → ℝ)))) (tendsto_nhds_unique hr tendsto_const_nhds)
      (funext fun y => tendsto_nhds_unique (hs.tendsto y)
        (tendsToPoint_flowPath_atBot.2.2.tendsto y))
  subst e
  have h1 := congrArg (classRate 1) hce
  simp only [classRate, rate_one, rate_unitJ] at h1
  norm_num at h1

/-- **A trajectory does not jump**: the path that stands at the critical point `j` before the time
`0` and at the critical point `1` from then on is no trajectory. -/
theorem not_isTrajectory_jump :
    ∀ a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1),
      ¬ IsTrajectory isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1) a b
        fun t => if t < 0 then constantPoint unitJ else constantPoint 1 := by
  intro a b h
  have h1 : Continuous fun t : ℝ => (if t < 0 then unitJ else 1 : ℍ[ℝ]) := by
    have h2 := h.1.1.2.continuous.comp (Continuous.prodMk_left (0 : FlatTorus 3))
    refine h2.congr fun t => ?_
    simp only [Function.comp_apply, coordinates]
    split_ifs <;> rfl
  have h3 : Tendsto (fun t : ℝ => (if t < 0 then unitJ else 1 : ℍ[ℝ])) (𝓝[<] 0) (𝓝 1) := by
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun t : ℝ => (if t < 0 then unitJ else 1 : ℍ[ℝ])) (𝓝[<] 0) (𝓝 unitJ) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (if_pos ht).symm)
  have h5 := congrArg (fun x : ℍ[ℝ] => x.re) (tendsto_nhds_unique h3 h4)
  simp [unitJ, imQ_re] at h5

/-- The point `1` is critical for the model. -/
theorem isCriticalPoint_model_one :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) modelPerturbation (constantPoint 1) :=
  ⟨isConfiguration_constantPoint norm_one, blownGradient_model_eigen norm_one unitI_conj_one⟩

/-- The point `j` is critical for the model. -/
theorem isCriticalPoint_model_unitJ :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) modelPerturbation
      (constantPoint unitJ) :=
  ⟨isConfiguration_constantPoint norm_unitJ, blownGradient_model_eigen norm_unitJ unitI_conj_unitJ⟩

/-- For the model the flow path runs from a boundary stable to a boundary unstable class. -/
theorem isTrajectory_model_flowPath :
    ∀ (ha : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (constantPoint unitJ))
      (hb : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (constantPoint 1)),
      IsTrajectory isLocalFrameOn_torus (torusFrame 0) modelPerturbation
          (Quot.mk _ ⟨constantPoint unitJ, ha⟩) (Quot.mk _ ⟨constantPoint 1, hb⟩) flowPath ∧
        Quot.mk _ ⟨constantPoint unitJ, ha⟩ ∈
          stableClasses isLocalFrameOn_torus (torusFrame 0) modelPerturbation ∧
        Quot.mk _ ⟨constantPoint 1, hb⟩ ∈
          unstableClasses isLocalFrameOn_torus (torusFrame 0) modelPerturbation := by
  intro ha hb
  have hrate : ∀ p, rate isLocalFrameOn_torus (torusFrame 0) modelPerturbation (constantPoint p) =
      rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1) (constantPoint p) := by
    intro p
    rw [rate_model (c := constantPoint p) contMDiff_const, rate]
    simp only [spinorGradient_constantPoint, one_smul]
    simp [constantPoint, modelSpinor_const, frameVolume_torusFrame_eq_haar]
  refine ⟨⟨(flowPath_solves blownGradient_model_constantPoint 0).1, isConfiguration_flowPath,
    fun t => (flowPath_solves blownGradient_model_constantPoint t).2,
    ⟨_, ⟨ha, rfl⟩, tendsToPoint_flowPath_atBot⟩, ⟨_, ⟨hb, rfl⟩, flowEigenPath.tendsToPoint_atTop⟩⟩,
    ⟨_, ⟨ha, rfl⟩, rfl, ?_⟩, ⟨_, ⟨hb, rfl⟩, rfl, ?_⟩⟩
  · rw [hrate, rate_unitJ]
    exact one_pos
  · rw [hrate, rate_one]
    norm_num

end Trajectories

section Regularity

/-- The obstructed trajectory is regular inside the boundary. -/
theorem isRegularWithin_boundary_flowPath :
    IsRegularWithin isLocalFrameOn_torus (torusFrame 0) modelPerturbation boundaryVariations
      flowPath := by
  intro w hwT hw ⟨R, hR⟩
  obtain ⟨v, hv0, hv, hflow⟩ := flowEigenPath.exists_solution tendsToPoint_flowPath_atBot hw hR
    (r := fun _ => 0) contDiff_const
    (fun t => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [hwT t]))
    tendsto_const_nhds tendsto_const_nhds
  exact ⟨v, fun t => congrFun hv0 t, hv, hflow⟩

/-- The equation `r' + Λ r = f` along the flow path has no solution vanishing at both ends when
`0 ≤ f` does not vanish at time zero. -/
theorem radial_obstruction {r f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (hf0 : f 0 ≠ 0)
    (hr : ContDiff ℝ ∞ r)
    (he : ∀ t, deriv r t + (flowStable t ^ 2 - flowUnstable t ^ 2) * r t = f t)
    (hbot : Tendsto r atBot (𝓝 0)) (htop : Tendsto r atTop (𝓝 0)) : False := by
  have hd : ∀ t, HasDerivAt (fun s => r s / flowNorm s) (f t / flowNorm t) t := fun t => by
    refine (((hr.differentiable (by simp) t).hasDerivAt).fun_div (hasDerivAt_flowNorm t)
      (flowNorm_pos t).ne').congr_deriv ?_
    field_simp [(flowNorm_pos t).ne']
    linear_combination he t
  have hmono : Monotone fun s => r s / flowNorm s :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      exact div_nonneg (hf t) (flowNorm_pos t).le
  have hlim : ∀ l : Filter ℝ, Tendsto r l (𝓝 0) → Tendsto (fun s => r s / flowNorm s) l (𝓝 0) :=
    fun l hl => squeeze_zero_norm (fun t => by
      rw [norm_div, Real.norm_eq_abs (flowNorm t), abs_of_pos (flowNorm_pos t)]
      exact div_le_self (norm_nonneg _) (one_le_flowNorm t))
      (tendsto_zero_iff_norm_tendsto_zero.1 hl)
  have hz : (fun s => r s / flowNorm s) = fun _ => 0 := funext fun s =>
    le_antisymm (hmono.ge_of_tendsto (hlim _ htop) s) (hmono.le_of_tendsto (hlim _ hbot) s)
  have h0 := (hd 0).deriv
  rw [hz, deriv_const, eq_comm, div_eq_zero_iff] at h0
  exact h0.elim hf0 (flowNorm_pos 0).ne'

/-- The obstructed trajectory is regular: between its classes only regularity inside the boundary
is asked. -/
theorem isRegularAt_flowPath :
    ∀ (ha : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (constantPoint unitJ))
      (hb : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (constantPoint 1)),
      IsRegularAt isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (Quot.mk _ ⟨constantPoint unitJ, ha⟩) (Quot.mk _ ⟨constantPoint 1, hb⟩) flowPath :=
  fun ha hb => ⟨fun _ => isRegularWithin_boundary_flowPath,
    fun h => absurd (isTrajectory_model_flowPath ha hb).2 h⟩

/-- The linearised equation along it is not onto in the blow-up: a normal push cannot be
absorbed. -/
theorem not_isRegularWithin_flowPath :
    ¬ IsRegularWithin isLocalFrameOn_torus (torusFrame 0) modelPerturbation univ flowPath := by
  intro h
  set f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨v, -, hv, hflow⟩ := h (fun t => (0, f t, 0)) (mem_univ _)
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩, f.contDiff⟩,
      fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
    ⟨2, fun t ht => by
      have h0 : f t = 0 := f.zero_of_le_dist (by simpa using ht)
      simp [h0]⟩
  obtain ⟨⟨⟨-, hr⟩, hT⟩, ⟨c, w₀, -, ⟨f₀, -, rfl⟩, hbot⟩, ⟨c', w₁, -, ⟨f₁, -, rfl⟩, htop⟩⟩ := hv
  refine radial_obstruction (f := f) (fun _ => f.nonneg)
    (by rw [f.one_of_mem_closedBall (by simp [f])]; exact one_ne_zero) hr (fun t => ?_) hbot.2.1
      htop.2.1
  have e0 := congrArg (fun v : Tangent (FlatTorus 3) => v.2.1) (congrFun hflow t)
  simp only [linearisedFlow, tangentTimeDeriv, Prod.snd_add, Prod.fst_add] at e0
  rw [hessian_model (c := flowPath t) contMDiff_const (hT t).1.2] at e0
  simp only [flowPath, constantPoint, modelSpinor_const, unitI_conj_eigenSum, integral_const,
    probReal_univ, one_smul, mul_zero, add_zero, BlownUp.radius_mk, BlownUp.spinor_mk] at e0
  have hi : ⟪eigenSum (flowUnstable t) (flowStable t),
      eigenSum (-flowUnstable t) (flowStable t)⟫ = flowStable t ^ 2 - flowUnstable t ^ 2 := by
    simp [Quaternion.inner_def, eigenSum, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rwa [hi] at e0

/-- The linearised equation along the constant trajectory at `1` is onto in the blow-up. -/
theorem isRegularWithin_one :
    IsRegularWithin isLocalFrameOn_torus (torusFrame 0) modelPerturbation univ
      fun _ => constantPoint 1 := by
  intro w _ hw ⟨R, hR⟩
  rw [← restEigenPath_path] at hw ⊢
  set T : ℝ := max R 0
  set g : ℝ × FlatTorus 3 → ℝ := fun p => (w p.1).2.1
  have hzero : ∀ s, T ≤ |s| → (w s).2.1 = 0 := fun s hs => by
    rw [hR s ((le_max_left R 0).trans hs)]
    rfl
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ g := contMDiff_family_of_contDiff hw.1.2
  have h0 : ∀ t, Real.exp t ≠ 0 := fun t => (Real.exp_pos t).ne'
  set r : ℝ → ℝ := fun t => timeSolution Real.exp T g t 0
  have hrbot : ∀ᶠ t in atBot, r t = Real.exp t * ((Real.exp (-T))⁻¹ * r (-T)) := by
    filter_upwards [eventually_le_atBot (-T)] with t ht
    refine timeSolution_eq_smul h0 Real.continuous_exp hg.continuous (fun s hs y => hzero s ?_) 0
    rw [uIcc_of_ge ht] at hs
    exact le_trans (by linarith [hs.2]) (neg_le_abs s)
  have hrtop : ∀ᶠ t in atTop, r t = 0 := by
    filter_upwards [eventually_ge_atTop T] with t ht
    refine timeSolution_eq_zero (fun s hs y => hzero s ?_) 0
    rw [uIcc_of_le ht] at hs
    exact hs.1.trans (le_abs_self s)
  obtain ⟨v, -, hv, hflow⟩ := restEigenPath.exists_solution (c := constantPoint 1) (by
      rw [restEigenPath_path]
      exact ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun t => rfl)
          tendsto_const_nhds, tendsto_const_nhds,
        tendsSmoothly_const_family (d := fun _ => 1) (Eventually.of_forall fun t => rfl)
          tendsto_const_nhds⟩) hw hR (r := r)
    (contDiff_family_time (contMDiff_timeSolution Real.contDiff_exp h0 T hg) 0)
    (fun t => (hasDerivAt_timeSolution h0 Real.continuous_exp T hg.continuous
        ((Real.hasDerivAt_exp t).congr_deriv (one_mul _).symm) 0).congr_deriv
      (by simp [EigenPath.rateAt, restEigenPath, r, g]))
    (Tendsto.congr' (hrbot.mono fun t ht => ht.symm)
      (by simpa using Real.tendsto_exp_atBot.mul_const ((Real.exp (-T))⁻¹ * r (-T))))
    (tendsto_const_nhds.congr' (hrtop.mono fun t ht => ht.symm))
  exact ⟨v, mem_univ _, hv, hflow⟩

/-- It is regular inside the boundary as well. -/
theorem isRegularWithin_boundary_one :
    IsRegularWithin isLocalFrameOn_torus (torusFrame 0) modelPerturbation boundaryVariations
      fun _ => constantPoint 1 := by
  intro w hwT hw ⟨R, hR⟩
  rw [← restEigenPath_path] at hw ⊢
  obtain ⟨v, hv0, hv, hflow⟩ := restEigenPath.exists_solution (c := constantPoint 1) (by
      rw [restEigenPath_path]
      exact ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun t => rfl)
          tendsto_const_nhds, tendsto_const_nhds,
        tendsSmoothly_const_family (d := fun _ => 1) (Eventually.of_forall fun t => rfl)
          tendsto_const_nhds⟩) hw hR (r := fun _ => 0) contDiff_const
    (fun t => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [hwT t]))
    tendsto_const_nhds tendsto_const_nhds
  exact ⟨v, fun t => congrFun hv0 t, hv, hflow⟩

/-- The constant trajectory at `1` is regular, whichever kinds its two classes have. -/
theorem isRegularAt_one
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) modelPerturbation) :
    IsRegularAt isLocalFrameOn_torus (torusFrame 0) modelPerturbation a b
      fun _ => constantPoint 1 :=
  ⟨fun _ => isRegularWithin_boundary_one, fun _ => isRegularWithin_one⟩

/-- A push along a degenerate direction cannot be absorbed. -/
theorem degenerate_not_solvable {v : ℝ → Tangent (FlatTorus 3)}
    (hv : IsDecaying isLocalFrameOn_torus (torusFrame 0) (fun _ => constantPoint 1) v)
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (hf0 : f 0 ≠ 0) :
    linearisedFlow isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0)
      (fun _ => constantPoint 1) v ≠ fun t => (0, 0, fun _ => f t • unitJ) := by
  intro hflow
  obtain ⟨⟨⟨⟨hb, hη⟩, -⟩, hT⟩, ⟨c, w₀, hc, ⟨g, hg, rfl⟩, hbot⟩,
    ⟨c', w₁, hc', ⟨g', hg', rfl⟩, htop⟩⟩ := hv
  have hcoord : ∀ q : ℍ[ℝ] →L[ℝ] ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × FlatTorus 3 => q ((v p.1).2.2 p.2) := fun q => q.contMDiff.comp hη
  have hb2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × FlatTorus 3 => (v p.1).1 p.2 2 := contMDiff_pi_space.1 hb 2
  set β : ℝ → ℝ := fun t => ∫ y, (v t).1 y 2 ∂haar 3
  set J : ℝ → ℝ := fun t => ∫ y, ((v t).2.2 y).imJ ∂haar 3
  have ho : ∀ t, ∫ y, ⟪(1 : ℍ[ℝ]), (v t).2.2 y⟫ ∂haar 3 = 0 := fun t => by
    have h := (hT t).2
    rwa [frameVolume_torusFrame_eq_haar] at h
  have hsm : ∀ t, IsSmoothField ((v t).1, (v t).2.2) := fun t => (hT t).1
  have hβ : ∀ t, HasDerivAt β (-(1 / 2) * β t) t := fun t => by
    refine (hasDerivAt_integral_family hb2 t).congr_deriv ?_
    have hbs : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => (v t).1 y j :=
      contMDiff_pi_space.1 (hsm t).1
    have hi : ∀ i j, Integrable (fun y => frameDeriv torusFrame i (fun z => (v t).1 z j) y)
        (haar 3) := fun i j => integrable_of_continuous_torus
      (contMDiff_frameDeriv_torusFrame (hbs j) i).continuous
    have e : ∀ y, deriv (fun s => (v s).1 y 2) t =
        -(frameDeriv torusFrame 0 (fun z => (v t).1 z 1) y -
          frameDeriv torusFrame 1 (fun z => (v t).1 z 0) y + β t / 2) := fun y => by
      have e0 := congrFun (congrFun (congrArg Prod.fst (congrFun hflow t)) y) 2
      simp only [linearisedFlow, tangentTimeDeriv, Prod.fst_add, Pi.add_apply,
        hessian_constantPoint] at e0
      rw [lineDerivative_fst (hsm t) 0 1 y 2] at e0
      exact eq_neg_of_add_eq_zero_left e0
    simp only [e]
    rw [integral_neg, integral_add ((hi 0 1).sub' (hi 1 0)) (integrable_const _),
      integral_sub (hi 0 1) (hi 1 0), integral_frameDeriv_eq_zero (hbs 1),
      integral_frameDeriv_eq_zero (hbs 0)]
    simp
    ring
  have hgfst : ∀ (h : FlatTorus 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h →
      Continuous (fun y => -2 * frameDeriv torusFrame 2 h y) ∧
        ∫ y, -2 * frameDeriv torusFrame 2 h y ∂haar 3 = 0 := fun h hh =>
    ⟨continuous_const.mul (contMDiff_frameDeriv_torusFrame hh 2).continuous, by
      rw [integral_const_mul, integral_frameDeriv_eq_zero hh, mul_zero]⟩
  have hβ0 : ∀ t, β t = 0 := fun t => by
    have he : ∀ s, HasDerivAt (fun r => Real.exp (-(1 / 2) * r))
        (-(1 / 2) * Real.exp (-(1 / 2) * s)) s := fun s =>
      ((hasDerivAt_id s).const_mul (-(1 / 2) : ℝ)).exp.congr_deriv (by
        simp only [id_eq, mul_one]
        ring)
    have hs := exists_eq_smul_of_hasDerivAt (fun s => (Real.exp_pos (-(1 / 2) * s)).ne') he hβ
    have hlim : Tendsto β atBot (𝓝 (∫ y, -2 * frameDeriv torusFrame 2 g y ∂haar 3)) := by
      refine TendsSmoothly.tendsto_integral (fun w ε hε => (hbot.1 w ε hε).mono ?_)
        (fun s => (contMDiff_pi_space.1 (hsm s).1 2).continuous) (hgfst g hg).1
      intro s hs x
      have h1 := iteratedFrameDeriv_apply_two (hsm s).1 (w := w) (x := x)
      have h2 := iteratedFrameDeriv_apply_two
        (F := fun y k => -2 * frameDeriv torusFrame k g y) (contMDiff_pi_space.2 fun k =>
          contMDiff_const.mul (contMDiff_frameDeriv_torusFrame hg k)) (w := w) (x := x)
      refine lt_of_eq_of_lt (congrArg norm (congrArg₂ (· - ·) h1 h2)) ?_
      exact (norm_le_pi_norm (iteratedFrameDeriv (torusFrame (d := 3)) w (v s).1 x -
        iteratedFrameDeriv (torusFrame (d := 3)) w
          (fun y k => -2 * frameDeriv torusFrame k g y) x) 2).trans_lt (hs x)
    have hc0 := eq_zero_of_tendsto_smul (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atBot_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0)))
      (hlim.congr fun s => hs s)
    rw [hs t, hc0, smul_zero]
  have hJ : ∀ t, HasDerivAt J (f t) t := fun t => by
    refine (hasDerivAt_integral_family (hcoord imJCLM) t).congr_deriv ?_
    have hd : ∀ y, HasDerivAt (fun s => (v s).2.2 y) (deriv (fun s => (v s).2.2 y) t) t := fun y =>
      ((contDiff_family_time (f := fun p => (v p.1).2.2 p.2) hη y).differentiable
        (by simp) t).hasDerivAt
    set δ : ℝ := ∫ z, ⟪(1 : ℍ[ℝ]), spinorLinearisation 0 1 (v t) z⟫ ∂haar 3
    have hx : ∀ i (q : ℍ[ℝ] →L[ℝ] ℝ), Integrable
        (fun y => frameDeriv torusFrame i (fun z => q ((v t).2.2 z)) y) (haar 3) := fun i q =>
      integrable_of_continuous_torus
        (contMDiff_frameDeriv_torusFrame (q.contMDiff.comp (hsm t).2) i).continuous
    have hη' : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (v t).2.2 y := fun y =>
      ContMDiff.mdifferentiableAt (hsm t).2 (by simp)
    have e : ∀ y, deriv (fun s => imJCLM ((v s).2.2 y)) t =
        f t + (-frameDeriv torusFrame 0 (fun z => imKCLM ((v t).2.2 z)) y +
          frameDeriv torusFrame 1 (fun z => reCLM ((v t).2.2 z)) y +
          frameDeriv torusFrame 2 (fun z => imICLM ((v t).2.2 z)) y) - (v t).1 y 2 / 2 := by
      intro y
      show deriv (imJCLM ∘ fun s => (v s).2.2 y) t = _
      rw [(imJCLM.hasFDerivAt.comp_hasDerivAt t (hd y)).deriv]
      have e0 := congrFun (congrArg (fun v => v.2.2) (congrFun hflow t)) y
      simp only [linearisedFlow, tangentTimeDeriv, Prod.snd_add, Pi.add_apply,
        hessian_constantPoint] at e0
      rw [lineDerivative_spinor (hsm t) 0 (-1) norm_one unitI_conj_one (ho t) y] at e0
      rw [eq_sub_of_add_eq e0]
      simp only [frameDeriv_clm_apply torusFrame _ _ (hη' y), spinorLinearisation,
        Fin.sum_univ_three]
      simp [unitI, unitJ, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    simp only [e]
    have hb2' : Integrable (fun y => (v t).1 y 2 / 2) (haar 3) :=
      (integrable_of_continuous_torus (contMDiff_family_slice hb2 t).continuous).div_const 2
    have hK : Integrable (fun y => -frameDeriv torusFrame 0 (fun z => imKCLM ((v t).2.2 z)) y +
        frameDeriv torusFrame 1 (fun z => reCLM ((v t).2.2 z)) y +
        frameDeriv torusFrame 2 (fun z => imICLM ((v t).2.2 z)) y) (haar 3) :=
      ((hx 0 imKCLM).neg.add (hx 1 reCLM)).add (hx 2 imICLM)
    rw [integral_sub ((integrable_const _).fun_add hK) hb2', integral_add (integrable_const _) hK,
      integral_add ((hx 0 imKCLM).fun_neg.fun_add (hx 1 reCLM)) (hx 2 imICLM),
      integral_add (hx 0 imKCLM).fun_neg (hx 1 reCLM), integral_neg, integral_div,
      integral_frameDeriv_eq_zero (f := fun z => imKCLM ((v t).2.2 z))
        (imKCLM.contMDiff.comp (hsm t).2),
      integral_frameDeriv_eq_zero (f := fun z => reCLM ((v t).2.2 z))
        (reCLM.contMDiff.comp (hsm t).2),
      integral_frameDeriv_eq_zero (f := fun z => imICLM ((v t).2.2 z))
        (imICLM.contMDiff.comp (hsm t).2)]
    simp [show ∫ y, (v t).1 y 2 ∂haar 3 = 0 from hβ0 t]
  have hJlim : ∀ (l : Filter ℝ) [l.NeBot] (c : BlownUp (FlatTorus 3)) (h : FlatTorus 3 → ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h →
      TendsToPoint (torusFrame (d := 3)) l (fun _ => constantPoint 1) c →
      TendsToTangent (torusFrame (d := 3)) l v
        (gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) c h) →
      Tendsto J l (𝓝 0) := by
    intro l _ c h hh hc hl
    have hce : c.spinor = fun _ => 1 := funext fun y =>
      tendsto_nhds_unique (hc.2.2.tendsto y) tendsto_const_nhds
    have h1 := TendsSmoothly.tendsto_integral hl.2.2 (fun s => (hsm s).2.continuous) (by
      simp only [gaugeDirection, spinorSMul_I_torus, hce]
      exact hh.continuous.smul continuous_const)
    have h2 := (imJCLM.continuous.tendsto _).comp h1
    rw [← imJCLM.integral_comp_comm (integrable_of_continuous_torus (by
      simp only [gaugeDirection, spinorSMul_I_torus, hce]
      exact hh.continuous.smul continuous_const))] at h2
    convert h2 using 1
    · funext s
      exact (imJCLM.integral_comp_comm
        (integrable_of_continuous_torus (hsm s).2.continuous))
    · simp [gaugeDirection, spinorSMul_I_torus, hce, unitI, imQ_imJ]
  have hmono : Monotone J := monotone_of_deriv_nonneg (fun t => (hJ t).differentiableAt) fun t => by
    rw [(hJ t).deriv]
    exact hf t
  have hz : J = fun _ => 0 := funext fun s =>
    le_antisymm (hmono.ge_of_tendsto (hJlim _ c' g' hg' hc' htop) s)
      (hmono.le_of_tendsto (hJlim _ c g hg hc hbot) s)
  have h0 := (hJ 0).deriv
  rw [hz, deriv_const] at h0
  exact hf0 h0.symm
where
  iteratedFrameDeriv_apply_two {F : FlatTorus 3 → Fin 3 → ℝ}
      (hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F) {w : List (Fin 3)} {x : FlatTorus 3} :
      iteratedFrameDeriv (torusFrame (d := 3)) w (fun y => F y 2) x =
        iteratedFrameDeriv (torusFrame (d := 3)) w F x 2 := by
    induction w generalizing x with
    | nil => rfl
    | cons i w ih =>
      show frameDeriv torusFrame i
        (iteratedFrameDeriv (torusFrame (d := 3)) w fun y => F y 2) x = _
      rw [funext fun y => ih (x := y)]
      exact frameDeriv_clm_apply torusFrame i (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3))
        ((contMDiff_iteratedFrameDeriv hF w).mdifferentiableAt (by simp))

/-- Without perturbation the constant trajectory at `1` is regular in no sense: its end is
degenerate, as the source says for positive first Betti number. -/
theorem not_isRegularWithin_degenerate :
    ¬ IsRegularWithin isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) univ
        (fun _ => constantPoint 1) ∧
      ¬ IsRegularWithin isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) boundaryVariations
        (fun _ => constantPoint 1) := by
  set f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hne : f (0 : ℝ) ≠ 0 := by
    rw [f.one_of_mem_closedBall (by simp [f])]
    exact one_ne_zero
  have hw : IsTangentAlong (torusFrame (d := 3)) (fun _ => constantPoint 1)
      fun t => (0, 0, fun _ => f t • unitJ) :=
    ⟨⟨⟨contMDiff_const, (f.contDiff.smul contDiff_const).contMDiff.comp contMDiff_fst⟩,
        contDiff_const⟩,
      fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by
        simp [constantPoint, Quaternion.inner_def, unitJ, imQ_re]⟩⟩
  have hR : ∃ R : ℝ, ∀ t, R ≤ |t| →
      ((0, 0, fun _ => f t • unitJ) : Tangent (FlatTorus 3)) = 0 := ⟨2, fun t ht => by
    have h0 : f t = 0 := f.zero_of_le_dist (by simpa using ht)
    simp [h0, Pi.zero_def]⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, -, hv, hflow⟩ := h _ (mem_univ _) hw hR
    exact degenerate_not_solvable hv (f := f) (fun t => f.nonneg) hne hflow
  · obtain ⟨v, -, hv, hflow⟩ := h _ (fun _ => rfl) hw hR
    exact degenerate_not_solvable hv (f := f) (fun t => f.nonneg) hne hflow

/-- So it is regular between no classes. -/
theorem not_isRegularAt_degenerate
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0)) :
    ¬ IsRegularAt isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) a b
      (fun _ => constantPoint 1) := fun h =>
  (em _).elim (fun ho => not_isRegularWithin_degenerate.2 (h.1 ho))
    fun ho => not_isRegularWithin_degenerate.1 (h.2 ho)

/-- Its moduli space is not regular: the constant trajectory is one of its points. -/
theorem not_isRegular_degenerate :
    ¬ IsRegular isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0)
      (Quot.mk _ ⟨constantPoint 1, isCriticalPoint_one 0⟩)
      (Quot.mk _ ⟨constantPoint 1, isCriticalPoint_one 0⟩) := fun h =>
  not_isRegularAt_degenerate _ _ (h _ (isTrajectory_const _ _ _ (isCriticalPoint_one 0)))

/-- The moduli spaces of a regular perturbation are regular at each of their trajectories. -/
theorem isRegularAt_of_isAdmissible {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
    (hq : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (h : IsTrajectory he u q a b γ) : IsRegularAt he u q a b γ :=
  hq.2.1 a b γ h

/-- Along the flow path of `torusPerturbation 1` the radial derivative of the vector field is
`Λ`. -/
theorem hessian_flowPath_radius {v : Tangent (FlatTorus 3)} (hv : IsSmoothField (v.1, v.2.2))
    (t : ℝ) :
    (hessian isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1) (flowPath t) v).2.1 =
      (flowStable t ^ 2 - flowUnstable t ^ 2) * v.2.1 := by
  set p := eigenSum (flowUnstable t) (flowStable t) with hp
  have hη : ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) v.2.2 y := fun y =>
    ContMDiff.mdifferentiableAt hv.2 (by simp)
  have e : ∀ s y, spinorGradient isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
      ((flowPath t).move s v) y =
        -(s • ∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i v.2.2 y) +
        (1 / 2 : ℝ) • (s • imQ (v.1 y) * (p + s • v.2.2 y) * unitI) +
        (1 : ℝ) • (unitI * (p + s • v.2.2 y) * unitI) := fun s y => by
    have hd : ∀ i, frameDeriv torusFrame i (fun z => p + s • v.2.2 z) y =
        s • frameDeriv torusFrame i v.2.2 y := fun i => by
      rw [frameDeriv_fun_add (e := torusFrame) (i := i) (f := fun _ => p)
        (g := fun z => s • v.2.2 z) mdifferentiableAt_const ((hη y).const_smul s),
        frameDeriv_fun_const, zero_add]
      exact frameDeriv_clm_apply torusFrame i (s • ContinuousLinearMap.id ℝ ℍ[ℝ]) (hη y)
    simp only [spinorGradient, blownPerturbation_torus, diracOperator_torus, BlownUp.move,
      flowPath, constantPoint, Pi.add_def, Pi.smul_def, zero_add, hd, ← hp, mul_smul_comm,
      Finset.smul_sum, BlownUp.form_mk, BlownUp.radius_mk, BlownUp.spinor_mk]
    congr 3
    rw [show (fun i => s • v.1 y i) = s • v.1 y from rfl, imQ_smul]
  have hc : Continuous fun s => rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
      ((flowPath t).move s v) := by
    simp only [rate, e]
    simp only [BlownUp.move, flowPath, constantPoint, Pi.add_apply, Pi.smul_apply, ← hp,
      frameVolume_torusFrame_eq_haar, BlownUp.form_mk, BlownUp.radius_mk, BlownUp.spinor_mk]
    have h1 : Continuous fun y => imQ (v.1 y) := continuous_imQ_comp hv.1.continuous
    have h2 : Continuous v.2.2 := hv.2.continuous
    have h3 := continuous_sum_imQ_mul_frameDeriv (η := v.2.2) hv.2
    set G := fun y => ∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i v.2.2 y with hG
    have hQ : Continuous fun t : ℝ × FlatTorus 3 => imQ (v.1 t.2) := h1.comp continuous_snd
    set Q : ℝ × FlatTorus 3 → ℍ[ℝ] := fun t => imQ (v.1 t.2) with hQdef
    have h := continuous_parametric_integral_of_continuous (μ := haar 3) (s := univ)
      (f := fun (s : ℝ) y => ⟪p + s • v.2.2 y, -(s • G y) +
          (1 / 2 : ℝ) • (s • Q (s, y) * (p + s • v.2.2 y) * unitI) +
          (1 : ℝ) • (unitI * (p + s • v.2.2 y) * unitI)⟫)
      (Continuous.inner (𝕜 := ℝ) (by fun_prop) (by fun_prop)) isCompact_univ
    simpa [hG, hQdef] using h
  have hd : HasDerivAt (fun s => rate isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1)
      ((flowPath t).move s v) * (0 + s * v.2.1))
      ((flowStable t ^ 2 - flowUnstable t ^ 2) * v.2.1) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hl := ((hc.tendsto 0).mul_const v.2.1).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    rw [show (flowPath t).move 0 v = flowPath t by simp [BlownUp.move], flowPath,
      rate_eigenSum] at hl
    refine hl.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    simp only [slope_def_field, zero_add, zero_mul, mul_zero, sub_zero, flowPath]
    field_simp [show s ≠ 0 from hs]
  exact hd.deriv

/-- The obstruction is not an artefact of the model: for `torusPerturbation 1` too the flow path
is not regular in the blow-up. -/
theorem not_isRegularWithin_flowPath_torus :
    ¬ IsRegularWithin isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 1) univ flowPath := by
  intro h
  set f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨v, -, hv, hflow⟩ := h (fun t => (0, f t, 0)) (mem_univ _)
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩, f.contDiff⟩,
      fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
    ⟨2, fun t ht => by
      have h0 : f t = 0 := f.zero_of_le_dist (by simpa using ht)
      simp [h0]⟩
  obtain ⟨⟨⟨-, hr⟩, hT⟩, ⟨c, w₀, -, ⟨f₀, -, rfl⟩, hbot⟩, ⟨c', w₁, -, ⟨f₁, -, rfl⟩, htop⟩⟩ := hv
  refine radial_obstruction (f := f) (fun _ => f.nonneg)
    (by rw [f.one_of_mem_closedBall (by simp [f])]; exact one_ne_zero) hr (fun t => ?_) hbot.2.1
      htop.2.1
  have e0 := congrArg (fun v : Tangent (FlatTorus 3) => v.2.1) (congrFun hflow t)
  simp only [linearisedFlow, tangentTimeDeriv, Prod.snd_add, Prod.fst_add] at e0
  rwa [hessian_flowPath_radius (hT t).1] at e0

end Regularity

section Dimension

/-- The reducible moduli space of the obstructed trajectory has dimension two. -/
theorem hasReducibleDimension_flowPath :
    HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath 2 :=
  ⟨flowSolution, fun i => ⟨(flowSolution_spec i).1, (flowSolution_spec i).2⟩,
    fun _ _ hw h => flowSolution_basis hw h⟩

/-- The kernel in the blow-up is no larger: nothing decaying leaves the boundary. -/
theorem hasDimension_flowPath :
    HasDimension isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath 2 :=
  ⟨flowSolution, fun i => ⟨mem_univ _, (flowSolution_spec i).2⟩,
    fun _ _ hw h => flowSolution_basis hw h⟩

/-- The dimension of the obstructed trajectory is not one, and its reducible dimension neither. -/
theorem not_hasDimension_flowPath_one :
    ¬ HasDimension isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath 1 ∧
      ¬ HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath 1 :=
  ⟨fun h => by simpa using HasDimension.unique _ _ _ h hasDimension_flowPath,
    fun h => by simpa using HasReducibleDimension.unique _ _ _ h hasReducibleDimension_flowPath⟩

/-- The constant trajectory at `1` has dimension zero, in the blow-up and inside the boundary. -/
theorem hasDimension_one :
    HasDimension isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (fun _ => constantPoint 1) 0 ∧
      HasReducibleDimension isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (fun _ => constantPoint 1) 0 := by
  refine ⟨⟨![], finZeroElim, fun w _ hw h => ?_⟩, ⟨![], finZeroElim, fun w _ hw h => ?_⟩⟩ <;>
  · obtain ⟨f, hf, hwf⟩ := rest_kernel hw h
    exact ⟨![], ⟨f, hf, fun t => by simp [hwf]⟩, fun x _ => Subsingleton.elim _ _⟩

/-- A constant phase is a decaying solution along the constant trajectory: only modulo gauge is
its dimension zero. -/
theorem phase_decaying :
    IsDecaying isLocalFrameOn_torus (torusFrame 0) (fun _ => constantPoint 1)
        (fun _ => (0, 0, fun _ => unitI)) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation
        (fun _ => constantPoint 1) (fun _ => (0, 0, fun _ => unitI)) = 0 := by
  rw [← restEigenPath_path]
  refine ⟨isDecaying_constFamily restEigenPath (c₀ := constantPoint 1) (by
      rw [restEigenPath_path]
      exact ⟨tendsSmoothly_const_family (d := fun _ => 0) (Eventually.of_forall fun t => rfl)
          tendsto_const_nhds, tendsto_const_nhds,
        tendsSmoothly_const_family (d := fun _ => 1) (Eventually.of_forall fun t => rfl)
          tendsto_const_nhds⟩) (η := fun _ => unitI) contDiff_const
      (fun t => by simp [restEigenPath, eigenSum, Quaternion.inner_def, unitI, imQ_re])
      (p₀ := 1) (a₀ := -1) (a₁ := -1) rfl (by simp) (by simp), funext fun t => ?_⟩
  rw [restEigenPath.linearisedFlow_eq (U := fun _ _ => 0) (I := fun _ => 1) (K := fun _ => 0)
    (X := fun _ => 0) (fun s => by funext y; simp [EigenPath.combine])
    contMDiff_const (by simp) (fun y => hasDerivAt_const t _) (hasDerivAt_const t 0)
    (fun y => hasDerivAt_const t _) (hasDerivAt_const t 1) (hasDerivAt_const t 0)
    (hasDerivAt_const t 0)]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_)) <;>
    simp [restEigenPath]

/-- The translation of the flow path in time is a decaying solution. -/
theorem translation_decaying :
    IsDecaying isLocalFrameOn_torus (torusFrame 0) flowPath (fun t => (0, 0, fun _ =>
        (flowUnstable t * flowStable t) • eigenTurn (flowUnstable t) (flowStable t))) ∧
      linearisedFlow isLocalFrameOn_torus (torusFrame 0) modelPerturbation flowPath
        (fun t => (0, 0, fun _ =>
          (flowUnstable t * flowStable t) • eigenTurn (flowUnstable t) (flowStable t))) = 0 :=
  (flowSolution_spec 0).2

end Dimension

section Reducible

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)

include hu hu0 hq hγ

/-- Out of a boundary stable or into a boundary unstable class all trajectories are reducible. -/
theorem IsTrajectory.radius_eq_zero (h : a ∈ stableClasses he u q ∨ b ∈ unstableClasses he u q)
    (t : ℝ) : (γ t).radius = 0 :=
  radius_eq_zero_of_isTrajectory hu hu0 hq h hγ t

/-- **The reducible part of a moduli space is its boundary**, of one dimension less, from a boundary
unstable to a boundary stable class.  In all other cases it has the same dimension. -/
theorem hasReducibleDimension_iff (hn : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (h0 : ∀ t, (γ t).radius = 0) (n : ℕ) :
    (a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q →
      (HasReducibleDimension he u q γ n ↔ HasDimension he u q γ (n + 1))) ∧
    (¬ (a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q) →
      (HasReducibleDimension he u q γ n ↔ HasDimension he u q γ n)) := by
  refine ⟨fun h => (hasDimension_add_one_iff hu hu0 hq hγ h0 h.1 h.2).symm, fun h =>
    (hasDimension_iff_hasReducibleDimension hu hu0 hq hγ h0 ?_).symm⟩
  have hk {d : CriticalClass he u q} {l : Filter ℝ} [l.NeBot]
      (h : ∃ c, d.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) :
      d ∈ stableClasses he u q ∨ d ∈ unstableClasses he u q := by
    obtain ⟨c, hc, -, hl, -⟩ := h
    have h1 := (union_classes_eq_univ hu hu0 hq hn).symm ▸ mem_univ d
    simp only [h0] at hl
    rw [union_assoc, mem_union, mem_irreducibleClasses_iff hu0 hc,
      tendsto_nhds_unique hl tendsto_const_nhds] at h1
    exact h1.resolve_left (lt_irrefl 0)
  have ha := hk hγ.2.2.2.1
  have hb := hk hγ.2.2.2.2
  tauto

end Reducible

section Edge

/-- The edge of the cube from `(-1, 1, 1)` to `(1, 1, 1)`. -/
private theorem crossPath_eq : crossPath 1 0 1 =
    fun t => ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 1, 1], 0, fun _ => 1⟩ := by
  funext t
  refine BlownUp.ext (funext fun _ => funext fun k => ?_) rfl rfl
  fin_cases k <;> rfl

/-- The constant spinor `1` is an eigenvector. -/
private theorem unitI_conj : unitI * 1 * unitI = (-1 : ℝ) • (1 : ℍ[ℝ]) := by
  simp [unitI_mul_unitI]

variable (β : ℝ)

/-- The ends of the edge are critical. -/
private theorem isCriticalPoint_end {x : ℝ} (hx : x ^ 2 = 1) :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 2) β)
      (cubePoint (Function.update 1 0 x) 0 1) := by
  have h (k : Fin 3) : Function.update (1 : Fin 3 → ℝ) 0 x k ^ 2 = 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self, hx]
    · simp [Function.update_of_ne hk]
  refine ⟨isConfiguration_cubePoint le_rfl norm_one, ?_⟩
  rw [blownGradient_cubePoint _ 0 norm_one, unitI_conj]
  simp only [h, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_one]
  simp
  exact ⟨rfl, rfl⟩

/-- The path of the one-forms `(tanh 2t, 1, 1)` with the constant spinor `1` is a trajectory.  For
`-1 < β < 3` it leads from a boundary unstable to a boundary stable class, and between the same
classes there is an irreducible trajectory, of dimension two. -/
theorem isTrajectory_edgePath : ∃ a b, IsTrajectory isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation (Pi.single 0 2) β) a b
        (fun t => ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 1, 1], 0, fun _ => 1⟩) ∧
    (-1 < β ∧ β < 3 → a ∈ unstableClasses _ _ _ ∧ b ∈ stableClasses _ _ _ ∧
      ∃ γ : ℝ → BlownUp (FlatTorus 3), IsTrajectory _ _ _ a b γ ∧ (∀ t, 0 < (γ t).radius) ∧
        HasDimension isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 2) β)
          γ 2) := by
  rw [← crossPath_eq]
  refine ⟨Quot.mk _ ⟨_, isCriticalPoint_end β (x := -1) (by norm_num)⟩,
    Quot.mk _ ⟨_, isCriticalPoint_end β (x := 1) (by norm_num)⟩,
    isTrajectory_crossPath (by simp) norm_one unitI_conj ⟨_, rfl⟩ ⟨_, rfl⟩,
    fun h => ⟨⟨_, ⟨_, rfl⟩, rfl, ?_⟩, ⟨_, ⟨_, rfl⟩, rfl, ?_⟩,
      exists_irreducible_edge (by simp) norm_one unitI_conj ⟨_, rfl⟩ ⟨_, rfl⟩ ?_ ?_⟩⟩
  · rw [rate_cubePoint norm_one unitI_conj]
    simp
    linarith
  · rw [rate_cubePoint norm_one unitI_conj]
    simp
    linarith
  · simp
    linarith
  · simp
    linarith

/-- The reducible part of its moduli space has dimension one, whatever `β` is. -/
theorem hasReducibleDimension_edgePath : HasReducibleDimension isLocalFrameOn_torus (torusFrame 0)
    (cubePerturbation (Pi.single 0 2) β)
      (fun t => ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 1, 1], 0, fun _ => 1⟩) 1 := by
  rw [← crossPath_eq]
  exact hasReducibleDimension_crossPath (by simp) norm_one unitI_conj

/-- The moduli space itself has dimension two for `-1 < β < 3`, where the trajectory leads from a
boundary unstable to a boundary stable class, and otherwise dimension one. -/
theorem hasDimension_edgePath :
    (-1 < β ∧ β < 3 → HasDimension isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation (Pi.single 0 2) β)
        (fun t => ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 1, 1], 0, fun _ => 1⟩) 2) ∧
    (β < -1 ∨ 3 < β → HasDimension isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation (Pi.single 0 2) β)
        (fun t => ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 1, 1], 0, fun _ => 1⟩) 1) := by
  rw [← crossPath_eq]
  refine ⟨fun h => hasDimension_crossPath_two (by simp) norm_one unitI_conj ?_ ?_,
    fun h => hasDimension_crossPath_one (by simp) norm_one unitI_conj ?_⟩
  · simp
    linarith
  · simp
    linarith
  · simp
    exact h.symm.imp (fun h => by linarith) fun h => by linarith

/-- **The moduli space ends at the reducible path**: the path over the edge with the radius
`s / (2 cosh 2t)` is a trajectory exactly if `s` is not negative. -/
theorem isTrajectory_radius_iff (s : ℝ) : (∃ a b, IsTrajectory isLocalFrameOn_torus (torusFrame 0)
    (cubePerturbation (Pi.single 0 2) 1) a b fun t =>
      ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 1, 1],
        s * (flowUnstable t * flowStable t), fun _ => 1⟩) ↔ 0 ≤ s := by
  have h0 (t : ℝ) := mul_pos (flowUnstable_pos t) (flowStable_pos t)
  refine ⟨fun ⟨_, _, h⟩ => (mul_nonneg_iff_of_pos_right (h0 0)).1 (h.2.1 0).2.1, fun hs => ?_⟩
  have hF := isCubePath_crossForm (ν := Pi.single 0 2) (β := 1) (m := 1) (k := 0) (by simp) norm_one
    unitI_conj
  have h1 : IsCubePath (Pi.single 0 2) 1 (fun t => Function.update 1 0 (crossForm t))
      (fun t => s * (flowUnstable t * flowStable t)) fun _ => 1 :=
    { hF with
      contDiff := ⟨hF.contDiff.1, contDiff_const.mul
        (contDiff_flowUnstable.mul contDiff_flowStable), contDiff_const⟩
      nonneg := fun t => mul_nonneg hs (h0 t).le
      hasDerivAt_radius := fun t => (((hasDerivAt_flowUnstable t).fun_mul
        (hasDerivAt_flowStable t)).const_mul s).congr_deriv (by
          simp [unitI_mul_unitI, crossForm]
          ring) }
  have h2 := isCriticalPoint_end 1 (x := -1) (by norm_num)
  have h3 := isCriticalPoint_end 1 (x := 1) (by norm_num)
  have h4 := h1.isTrajectory (a := Quot.mk _ ⟨_, h2⟩) (b := Quot.mk _ ⟨_, h3⟩)
    ⟨_, _, ⟨h2, rfl⟩, tendsto_update 1 0 tendsto_crossForm.1,
      by simpa using (tendsto_flow_atBot.1.mul tendsto_flow_atBot.2).const_mul s,
      tendsto_const_nhds⟩
    ⟨_, _, ⟨h3, rfl⟩, tendsto_update 1 0 tendsto_crossForm.2,
      by simpa using (tendsto_flow_atTop.1.mul tendsto_flow_atTop.2).const_mul s,
      tendsto_const_nhds⟩
  refine ⟨_, _, Eq.mp (congrArg _ (funext fun t => ?_)) h4⟩
  refine BlownUp.ext (funext fun _ => funext fun k => ?_) rfl rfl
  fin_cases k <;> rfl

end Edge

section Admissible

/-- A perturbation without critical points is regular. -/
theorem isAdmissiblePerturbation_drift :
    IsAdmissiblePerturbation isLocalFrameOn_torus (torusFrame 0) driftPerturbation :=
  ⟨fun c h => absurd h (not_isCriticalPoint_drift c),
    fun _ _ _ h => absurd h.2.2.2.1.choose_spec.1.choose (not_isCriticalPoint_drift _),
    fun _ c h => absurd h (not_isCriticalPoint_drift c)⟩

/-- A vector field of length one on the round three-sphere. -/
private abbrev sphereField (p : RoundThree) : TangentSpace (𝓡 3) p :=
  quatFrame p (EuclideanSpace.single 0 1)

/-- **The round three-sphere** has a regular tame perturbation whose critical classes are numbered
by the integers: from `0` on they are boundary stable, the others are boundary unstable.
Trajectories are reducible and lead to smaller numbers, and the moduli space from `j + m` to `j` has
the dimension `2 m`. -/
theorem exists_isAdmissiblePerturbation_sphere :
    ∃ (q : Field RoundThree → Field RoundThree)
      (N : ℤ ≃ CriticalClass isLocalFrameOn_quatFrame sphereField q),
      IsTame isLocalFrameOn_quatFrame sphereField q ∧
      IsAdmissiblePerturbation isLocalFrameOn_quatFrame sphereField q ∧
      (∀ n, (N n ∈ stableClasses isLocalFrameOn_quatFrame sphereField q ↔ 0 ≤ n) ∧
        (N n ∈ unstableClasses isLocalFrameOn_quatFrame sphereField q ↔ n < 0)) ∧
      (∀ i j γ, IsTrajectory isLocalFrameOn_quatFrame sphereField q (N i) (N j) γ →
        (∀ t, (γ t).radius = 0) ∧ j ≤ i ∧
          ∀ k, HasDimension isLocalFrameOn_quatFrame sphereField q γ k → (k : ℤ) = 2 * (i - j)) ∧
      ∀ j (m : ℕ), ∃ γ, IsTrajectory isLocalFrameOn_quatFrame sphereField q (N (j + m)) (N j) γ ∧
        HasDimension isLocalFrameOn_quatFrame sphereField q γ (2 * m) ∧
        HasReducibleDimension isLocalFrameOn_quatFrame sphereField q γ (2 * m) := by
  have : ConnectedSpace RoundThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨q, a, h⟩ := exists_hasOneZero_sphere
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  refine ⟨q, N, h.isTame, h.isAdmissiblePerturbation,
    fun n => ⟨h.mem_stableClasses_iff hN n, h.mem_unstableClasses_iff hN n⟩, fun i j γ hγ => ?_,
    fun j m => ?_⟩
  · obtain ⟨h1, -, -, z, hz, -, rfl, rfl⟩ := h.exists_gauge_eq_path hN hγ
    exact ⟨h1, z.support.min'_le_max' hz, fun k => (h.eq_of_hasDimension hN hγ).1⟩
  let z : ℤ →₀ ℂ := Finsupp.single j 1 + Finsupp.single (j + m) 1
  have hz (n : ℤ) : n ∈ z.support ↔ n = j ∨ n = j + m := by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp_all
    omega
  have hz0 : z.support.Nonempty := ⟨j, (hz j).2 (.inl rfl)⟩
  have h1 : z.support.max' hz0 = j + m := le_antisymm
    (Finset.max'_le _ _ _ fun n hn => by rcases (hz n).1 hn with rfl | rfl <;> simp)
    (Finset.le_max' _ _ ((hz _).2 (.inr rfl)))
  have h2 : z.support.min' hz0 = j := le_antisymm (Finset.min'_le _ _ ((hz _).2 (.inl rfl)))
    (Finset.le_min' _ _ _ fun n hn => by rcases (hz n).1 hn with rfl | rfl <;> simp)
  have h3 : ((2 * m : ℕ) : ℤ) = 2 * (z.support.max' hz0 - z.support.min' hz0) := by
    rw [h1, h2]
    simp
  exact ⟨F.path z, (h.isTrajectory_iff F fun t => ⟨rfl, rfl⟩).2
    ⟨z, hz0, rfl, h1.symm ▸ hN _, h2.symm ▸ hN _⟩,
    (h.hasDimensionWithin_path_iff F hz0 (subset_univ _)).2 h3,
    (h.hasDimensionWithin_path_iff F hz0 subset_rfl).2 h3⟩

/-- A perturbation with a degenerate critical point is not regular. -/
theorem not_isAdmissiblePerturbation_torus :
    ¬ IsAdmissiblePerturbation isLocalFrameOn_torus (torusFrame 0) (torusPerturbation 0) :=
  fun h => not_isNondegenerate_one (h.1 _ (isCriticalPoint_one 0))

section Mean

variable {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x} (hu : ∀ y, u y ≠ 0)
  (hs : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
include hu hs

/-- The point with the zero form and the constant spinor `1` is critical. -/
theorem isCriticalPoint_mean_one :
    IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u id) (constantPoint 1) := by
  refine (isCriticalPoint_mean_iff hu hs).2
    ⟨isConfiguration_constantPoint norm_one, ⟨0, rfl, rfl⟩, rfl, ?_⟩
  have h := offLine_eq_zero hu hs 1 0
  rwa [one_smul, zero_smul, add_zero] at h

/-- All moduli spaces of the flow with one critical class are regular. -/
theorem isRegular_mean (a b : CriticalClass isLocalFrameOn_torus u (meanPerturbation u id)) :
    IsRegular isLocalFrameOn_torus u (meanPerturbation u id) a b := by
  intro γ ⟨⟨⟨hb, hφ⟩, hr⟩, hc, hd, ⟨c, hca, l1, l2, l3⟩, _⟩
  have key := isCriticalPoint_and_eq_of_flow hu hs hb hr hφ hc hd hca.choose (l1 []) l2 (l3 [])
  obtain ⟨c₀, rfl⟩ : ∃ c₀, γ = fun _ => c₀ := ⟨γ 0, funext fun t => (key t).2⟩
  have h0 : IsCriticalPoint isLocalFrameOn_torus u (meanPerturbation u id) c₀ := (key 0).1
  have hconst (l : Filter ℝ) : TendsToPoint (torusFrame (d := 3)) l (fun _ => c₀) c₀ := by
    refine ⟨fun w ε hε => ?_, tendsto_const_nhds, fun w ε hε => ?_⟩ <;>
      exact Eventually.of_forall fun _ _ => by simpa using hε
  have hsol (T : Set (ℝ → Tangent (FlatTorus 3)))
      (hT : ∀ v w : ℝ → Tangent (FlatTorus 3), w ∈ T →
        ((∀ t, (w t).2.1 = 0) → ∀ t, (v t).2.1 = 0) → v ∈ T) :
      IsRegularWithin isLocalFrameOn_torus u (meanPerturbation u id) T fun _ => c₀ := by
    intro w hwT ⟨⟨⟨hwb, hwφ⟩, hwr⟩, hwt⟩ ⟨R, hR⟩
    obtain ⟨v, G, d, vb, vr, vφ, vt, hv, hv0, hbot, hG, htop⟩ :=
      exists_solution_mean hu hs h0 hwb hwr hwφ hwt hR
    have hlim {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ℝ} [l.NeBot]
        {a : ℝ → ℝ} (ha : Tendsto a l (𝓝 0)) {x : ℝ → FlatTorus 3 → V} {G Z : FlatTorus 3 → V}
        (hx : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (x t)) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G)
        (h : ∀ᶠ t in l, x t = a t • G + Z) : TendsSmoothly (torusFrame (d := 3)) l x Z := by
      intro m ε hε
      obtain ⟨t, ht⟩ := h.exists
      have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ Z := by
        rw [← sub_eq_of_eq_add' ht]
        exact (hx t).sub ((a t • ContinuousLinearMap.id ℝ V).contMDiff.comp hG)
      obtain ⟨C, hC⟩ := exists_foldr_frameDeriv_le hG hZ m
      have h1 := ha.abs.mul_const C
      rw [abs_zero, zero_mul] at h1
      filter_upwards [h, h1.eventually_lt_const hε] with t ht h2 y
      rw [ht]
      exact (hC (a t) y).trans_lt h2
    refine ⟨v, hT v w hwT hv0, ⟨⟨⟨⟨vb, vφ⟩, vr⟩, vt⟩,
      ⟨c₀, _, hconst _, ⟨0, contMDiff_const, rfl⟩, ?_⟩,
      ⟨c₀, _, hconst _, ⟨fun _ => d, contMDiff_const, rfl⟩, ?_⟩⟩, funext hv⟩
    · have hz : gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus u c₀ 0 = 0 := by
        refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
        · simp [gaugeDirection, Pi.zero_def, frameDeriv_fun_const]
        · simp [gaugeDirection]
      rw [hz]
      exact ⟨hlim (a := fun _ => 0) (G := 0) tendsto_const_nhds (fun t => (vt t).1.1)
          contMDiff_const (hbot.mono fun t ht => by rw [ht]; simp),
        tendsto_const_nhds.congr' (hbot.mono fun t ht => (congrArg (fun v => v.2.1) ht).symm),
        hlim (a := fun _ => 0) (G := 0) tendsto_const_nhds (fun t => (vt t).1.2)
          contMDiff_const (hbot.mono fun t ht => by rw [ht]; simp)⟩
    · have hexp := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      refine ⟨hlim hexp (fun t => (vt t).1.1) hG.1 (htop.mono fun t ht => congrArg Prod.fst ht), ?_,
        hlim hexp (fun t => (vt t).1.2) hG.2 (htop.mono fun t ht => congrArg (fun v => v.2.2) ht)⟩
      have h1 := hexp.mul_const G.2.1
      rw [zero_mul] at h1
      exact h1.congr' (htop.mono fun t ht =>
        ((congrArg (fun v => v.2.1) ht).trans (add_zero _)).symm)
  exact ⟨fun _ => hsol _ fun v w hw h => h hw, fun _ => hsol _ fun _ _ _ _ => mem_univ _⟩

/-- **The flow with one critical class** is regular exactly if the first Chern class is torsion: its
critical points are reducible. -/
theorem isAdmissiblePerturbation_mean_iff :
    IsAdmissiblePerturbation isLocalFrameOn_torus u (meanPerturbation u id) ↔
      HasFlatConnection isLocalFrameOn_torus u := by
  refine ⟨fun h => not_not.1 fun h0 => h.2.2 h0 _ (isCriticalPoint_mean_one hu hs) rfl, fun h =>
    ⟨fun c hc => isNondegenerate_mean hu hs hc (hasFDerivAt_id _) fun _ h => h,
      isRegular_mean hu hs, fun h0 => absurd h h0⟩⟩

/-- **The form and the radius converge too**: at the constant spinor `1` the path with the constant
forms `a e^(-t)` and the radius `s e^(-t)` solves the flow equation, and it is a trajectory exactly
if `a` and `s` are zero. -/
theorem isTrajectory_exp_iff (a s : ℝ) : (∃ x y, IsTrajectory isLocalFrameOn_torus u
    (meanPerturbation u id) x y fun t => ⟨fun _ _ => a * Real.exp (-t), s * Real.exp (-t), 1⟩) ↔
      a = 0 ∧ s = 0 := by
  constructor
  · rintro ⟨_, _, -, -, -, ⟨c, -, h1, h2, -⟩, -⟩
    have key {a x : ℝ} (h : Tendsto (fun t : ℝ => a * Real.exp (-t)) atBot (𝓝 x)) : a = 0 := by
      by_contra h0
      refine not_tendsto_atTop_of_tendsto_nhds ((h.const_mul a⁻¹).congr fun t => ?_)
        (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
      exact inv_mul_cancel_left₀ h0 _
    exact ⟨key (tendsto_pi_nhds.1 (h1.tendsto 0) 0), key h2⟩
  · rintro ⟨rfl, rfl⟩
    simp only [zero_mul]
    exact ⟨_, _, isTrajectory_const isLocalFrameOn_torus u _ (isCriticalPoint_mean_one hu hs)⟩

/-- The flow with the rate zero at the constant spinor `1`. -/
private theorem blownGradient_free {c : BlownUp (FlatTorus 3)}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c.spinor) :
    blownGradient isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2)) c =
      (c.form, spinorPairing (offLine u c.spinor) (offLine u c.spinor) * c.radius,
        lineField u c.spinor - c.spinor -
          spinorPairing (offLine u c.spinor) (offLine u c.spinor) • c.spinor) := by
  have hg : spinorGradient isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2)) c =
      lineField u c.spinor - c.spinor := by
    funext y
    have h (r : ℝ) : (meanPerturbation u id (c.form, r • c.spinor) - (0, r • c.spinor)).2 y =
        r • (lineField u c.spinor y - c.spinor y -
          diracOperator isLocalFrameOn_torus u c.form c.spinor y) := by
      simp only [meanPerturbation, gradient, Prod.snd_sub, Pi.sub_apply, Pi.zero_apply,
        Prod.snd_zero, add_zero, lineField_smul, diracOperator_smul_of_contMDiff c.form hφ,
        Pi.smul_apply, smul_sub]
      abel
    have hb : blownPerturbation (fun x => meanPerturbation u id x - (0, x.2)) c y =
        lineField u c.spinor y - c.spinor y -
          diracOperator isLocalFrameOn_torus u c.form c.spinor y := by
      unfold blownPerturbation
      split_ifs with h0
      · rw [BlownUp.blowDown]
        exact (congrArg _ (h _)).trans (inv_smul_smul₀ h0 _)
      · simp only [h]
        exact ((hasDerivAt_id (0 : ℝ)).smul_const _).deriv.trans (one_smul _ _)
    rw [spinorGradient, hb, add_sub_cancel]
    rfl
  have hr : rate isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2)) c =
      spinorPairing (offLine u c.spinor) (offLine u c.spinor) := by
    have hc := hφ.continuous
    have h1 := (spinorPairing_lineField hu hs hc).2.2
    have h2 := spinorPairing_add hc (continuous_lineField hu hs hc) (hc.const_smul (-1 : ℝ))
    rw [spinorPairing_smul] at h2
    rw [rate, hg, frameVolume_torusFrame_eq_haar]
    show spinorPairing c.spinor (lineField u c.spinor - c.spinor) = _
    rw [show lineField u c.spinor - c.spinor = lineField u c.spinor + (-1 : ℝ) • c.spinor by module]
    linarith
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp [blownGradient, gradient, meanPerturbation, BlownUp.blowDown]
  · simp only [blownGradient, hr]
  · simp only [blownGradient, hr, hg, Pi.sub_apply, Pi.smul_apply]

/-- **Off the boundary a trajectory has to be regular in the blow-up**: for the flow with the rate
zero at the constant spinor `1` all constant paths at `1` are trajectories, whatever their radius
is, and a push of the radius cannot be absorbed. -/
theorem exists_not_isRegularAt_free : ∃ a ∈ irreducibleClasses isLocalFrameOn_torus u
      (fun x => meanPerturbation u id x - (0, x.2)),
    IsTrajectory isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2)) a a
        (fun _ => ⟨0, 1, 1⟩) ∧
      ¬ IsRegularAt isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2)) a a
        fun _ => ⟨0, 1, 1⟩ := by
  have ho : offLine u 1 = 0 := by
    have h := offLine_eq_zero hu hs 1 0
    rwa [one_smul, zero_smul, add_zero] at h
  have hc : IsCriticalPoint isLocalFrameOn_torus u
      (fun x => meanPerturbation u id x - (0, x.2)) ⟨0, 1, 1⟩ := by
    refine ⟨⟨⟨contMDiff_const, contMDiff_const⟩, zero_le_one, by
      simp [frameVolume_torusFrame_eq_haar]⟩, (blownGradient_free hu hs contMDiff_const).trans ?_⟩
    simp [lineField, ho, spinorPairing]
  have ha : (Quot.mk _ ⟨_, hc⟩ : CriticalClass isLocalFrameOn_torus u
      (fun x => meanPerturbation u id x - (0, x.2))) ∈ irreducibleClasses _ _ _ :=
    ⟨_, ⟨hc, rfl⟩, one_pos⟩
  refine ⟨_, ha, isTrajectory_const _ _ _ hc, fun h => ?_⟩
  set f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨v, -, ⟨⟨⟨-, hr⟩, hT⟩, ⟨c, w₀, -, ⟨f₀, -, rfl⟩, hbot⟩, ⟨c', w₁, -, ⟨f₁, -, rfl⟩, htop⟩⟩,
    hv⟩ := h.2 (fun ⟨⟨c, hca, h0, _⟩, _⟩ => h0.not_gt ((mem_irreducibleClasses_iff hu hca).1 ha))
    (fun t => (0, f t, 0)) (mem_univ _)
    ⟨⟨⟨contMDiff_const, contMDiff_const⟩, f.contDiff⟩,
      fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
    ⟨2, fun t ht => by
      have h0 : f t = 0 := f.zero_of_le_dist (by simpa using ht)
      simp [h0]⟩
  have hd (t : ℝ) : deriv (fun t => (v t).2.1) t = f t := by
    have h1 : (hessian isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2))
        ⟨0, 1, 1⟩ (v t)).2.1 = 0 := by
      have h2 (s : ℝ) := blownGradient_free hu hs (c := BlownUp.move ⟨0, 1, 1⟩ s (v t))
        (contMDiff_const.add ((s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hT t).1.2))
      have h3 (s : ℝ) : offLine u (1 + s • (v t).2.2) = s • offLine u (v t).2.2 := by
        rw [offLine_add hu hs continuous_one ((hT t).1.2.continuous.const_smul s), ho, zero_add,
          offLine_smul]
      have hid := hasDerivAt_id (0 : ℝ)
      simp only [hessian, h2]
      simp only [BlownUp.move, h3, spinorPairing_smul_smul]
      exact (((hid.fun_mul hid).mul_const _).fun_mul
        ((hid.mul_const (v t).2.1).const_add 1)).deriv.trans (by simp)
    have h4 := congrArg (fun v : Tangent (FlatTorus 3) => v.2.1) (congrFun hv t)
    simpa [linearisedFlow, tangentTimeDeriv, h1] using h4
  have hm : Monotone fun t => (v t).2.1 :=
    monotone_of_deriv_nonneg (hr.differentiable (by simp)) fun t => by rw [hd]; exact f.nonneg
  have hz : (fun t => (v t).2.1) = fun _ => 0 := funext fun t =>
    le_antisymm (hm.ge_of_tendsto htop.2.1 t) (hm.le_of_tendsto hbot.2.1 t)
  have h0 := hd 0
  rw [hz, deriv_const, f.one_of_mem_closedBall (by simp [f])] at h0
  exact one_ne_zero h0.symm

/-- So the moduli space of an irreducible class need not be regular. -/
theorem exists_not_isRegular_free : ∃ a ∈ irreducibleClasses isLocalFrameOn_torus u
      (fun x => meanPerturbation u id x - (0, x.2)),
    ¬ IsRegular isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2)) a a :=
  (exists_not_isRegularAt_free hu hs).imp fun _ h => ⟨h.1, fun hr => h.2.2 (hr _ h.2.1)⟩

omit hu hs in
/-- The radius of a trajectory does not jump from one critical point of this flow to another. -/
theorem not_isTrajectory_radius_jump (a b : CriticalClass isLocalFrameOn_torus u
      (fun x => meanPerturbation u id x - (0, x.2))) :
    ¬ IsTrajectory isLocalFrameOn_torus u (fun x => meanPerturbation u id x - (0, x.2)) a b
      fun t => ⟨0, if t < 0 then 0 else 1, 1⟩ := by
  intro h
  have h0 : Continuous fun t : ℝ => if t < 0 then (0 : ℝ) else 1 := h.1.2.continuous
  have h1 : Tendsto (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) (𝓝[<] 0) (𝓝 1) := by
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (if_pos ht).symm)
  exact zero_ne_one (tendsto_nhds_unique h2 h1)

/-- For `saddleField` the path of the forms `(tanh 2t, 0, 0)` is a trajectory between saddles. -/
theorem isTrajectory_saddle : ∃ a b, IsTrajectory isLocalFrameOn_torus u
    (meanPerturbation u saddleField) a b
      fun t => ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 0, 0], 0, fun _ => 1⟩ := by
  have ho : offLine u (fun _ => 1) = 0 := by
    have h := offLine_eq_zero hu hs 1 0
    rwa [one_smul, zero_smul, add_zero] at h
  have hc (s : ℝ) : IsConfiguration (torusFrame (d := 3)) ⟨fun _ => ![s, 0, 0], 0, fun _ => 1⟩ :=
    ⟨⟨contMDiff_const, contMDiff_const⟩, le_rfl, by simp [frameVolume_torusFrame_eq_haar]⟩
  have hcrit (s : ℝ) (hs1 : s ^ 2 = 1) : IsCriticalPoint isLocalFrameOn_torus u
      (meanPerturbation u saddleField) ⟨fun _ => ![s, 0, 0], 0, fun _ => 1⟩ :=
    (isCriticalPoint_mean_iff hu hs).2
      ⟨hc s, ⟨![s, 0, 0], by simp [saddleField, hs1], rfl⟩, rfl, ho⟩
  have hsm (s : ℝ → ℝ) (h : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ fun t => (![s t, 0, 0] : Fin 3 → ℝ) :=
    contDiff_pi.2 fun k => by fin_cases k; exacts [h, contDiff_const, contDiff_const]
  have hlim {l : Filter ℝ} {s₀ : ℝ}
      (h : Tendsto (fun t => flowUnstable t ^ 2 - flowStable t ^ 2) l (𝓝 s₀)) :
      TendsToPoint (torusFrame (d := 3)) l
        (fun t => ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 0, 0], 0, fun _ => 1⟩)
          ⟨fun _ => ![s₀, 0, 0], 0, fun _ => 1⟩ :=
    ⟨tendsSmoothly_const_family (.of_forall fun _ => rfl) (tendsto_pi_nhds.2 fun k => by
      fin_cases k; exacts [h, tendsto_const_nhds, tendsto_const_nhds]), tendsto_const_nhds,
      tendsSmoothly_self _ _⟩
  refine ⟨Quot.mk _ ⟨_, hcrit (-1) (by norm_num)⟩, Quot.mk _ ⟨_, hcrit 1 (by norm_num)⟩,
    ⟨⟨(hsm _ ((contDiff_flowUnstable.pow 2).sub (contDiff_flowStable.pow 2))).contMDiff.comp
      contMDiff_fst, contMDiff_const⟩, contDiff_const⟩, fun t => hc _, fun t => ?_,
    ⟨_, ⟨_, rfl⟩, hlim ?_⟩, ⟨_, ⟨_, rfl⟩, hlim ?_⟩⟩
  · rw [blownGradient_mean (R := 1) hu hs contMDiff_const (by
      rw [spinorPairing_self_of_isConfiguration (hc _), ho]
      simp [spinorPairing])]
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · have h1 := ((hasDerivAt_flowUnstable t).fun_pow 2).fun_sub
        ((hasDerivAt_flowStable t).fun_pow 2)
      have h2 := flowUnstable_sq_add t
      fin_cases k
      · refine h1.deriv.trans ?_
        simp [saddleField]
        linear_combination (2 * (flowUnstable t ^ 2 + flowStable t ^ 2) + 2) * h2
      · simp [tangentTimeDeriv, coordinates, saddleField]
      · simp [tangentTimeDeriv, coordinates, saddleField]
    · simp [tangentTimeDeriv, coordinates]
    · simp [tangentTimeDeriv, coordinates, lineField, ho]
  · have h := (tendsto_flow_atBot.1.pow 2).sub (tendsto_flow_atBot.2.pow 2)
    norm_num at h
    exact h
  · have h := (tendsto_flow_atTop.1.pow 2).sub (tendsto_flow_atTop.2.pow 2)
    norm_num at h
    exact h

/-- **Transversality is a condition of its own**: all critical points over `saddleField` are
non-degenerate, but its trajectory between saddles is not regular. -/
theorem not_isAdmissiblePerturbation_saddle : ¬ IsAdmissiblePerturbation isLocalFrameOn_torus u
    (meanPerturbation u saddleField) := by
  intro ⟨_, h, _⟩
  obtain ⟨a, b, hγ⟩ := isTrajectory_saddle hu hs
  have h1 := h a b _ hγ
  set γ : ℝ → BlownUp (FlatTorus 3) := fun t =>
    ⟨fun _ => ![flowUnstable t ^ 2 - flowStable t ^ 2, 0, 0], 0, fun _ => 1⟩
  set f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨v, hv, he⟩ : ∃ v, IsDecaying isLocalFrameOn_torus u γ v ∧
      linearisedFlow isLocalFrameOn_torus u (meanPerturbation u saddleField) γ v =
        fun t => (fun _ => ![0, f t, 0], 0, 0) := by
    have hw : IsTangentAlong (torusFrame (d := 3)) γ fun t => (fun _ => ![0, f t, 0], 0, 0) :=
      ⟨⟨⟨(contDiff_pi.2 fun k => by
          fin_cases k; exacts [contDiff_const, f.contDiff, contDiff_const] :
            ContDiff ℝ ∞ fun t => (![0, f t, 0] : Fin 3 → ℝ)).contMDiff.comp contMDiff_fst,
          contMDiff_const⟩, contDiff_const⟩,
        fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
    have hR : ∃ R : ℝ, ∀ t, R ≤ |t| →
        ((fun _ => ![0, f t, 0], 0, 0) : Tangent (FlatTorus 3)) = 0 := ⟨2, fun t ht => by
      have h0 : f t = 0 := f.zero_of_le_dist (by simpa using ht)
      refine Prod.ext (funext fun y => funext fun k => ?_) rfl
      fin_cases k <;> simp [h0]⟩
    by_cases hab : a ∈ stableClasses isLocalFrameOn_torus u (meanPerturbation u saddleField) ∧
      b ∈ unstableClasses isLocalFrameOn_torus u (meanPerturbation u saddleField)
    · obtain ⟨v, -, hv⟩ := h1.1 hab _ (fun _ => rfl) hw hR
      exact ⟨v, hv⟩
    · obtain ⟨v, -, hv⟩ := h1.2 hab _ (mem_univ _) hw hR
      exact ⟨v, hv⟩
  obtain ⟨⟨⟨⟨hb, hφ⟩, hr⟩, hT⟩, ⟨c, w₀, -, ⟨g₀, hg₀, rfl⟩, hbot, -⟩,
    ⟨c', w₁, -, ⟨g₁, hg₁, rfl⟩, htop, -⟩⟩ := hv
  have ho : offLine u (fun _ => 1) = 0 := by
    have h := offLine_eq_zero hu hs 1 0
    rwa [one_smul, zero_smul, add_zero] at h
  have hb1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × FlatTorus 3 => (v p.1).1 p.2 1 :=
    (contDiff_apply ℝ ℝ (1 : Fin 3)).contMDiff.comp hb
  have hi (b : FlatTorus 3 → Fin 3 → ℝ) (hb : Continuous b) (k : Fin 3) :
      (∫ y, b y ∂haar 3) k = ∫ y, b y k ∂haar 3 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).integral_comp_comm
      (integrable_of_continuous_torus hb)).symm
  have hlim {l : Filter ℝ} {c : BlownUp (FlatTorus 3)} {g : FlatTorus 3 → ℝ}
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
      (h : TendsSmoothly (torusFrame (d := 3)) l (fun t => (v t).1)
        (gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus u c g).1) :
      Tendsto (fun t => ∫ y, (v t).1 y 1 ∂haar 3) l (𝓝 0) := by
    have hd : Continuous (gaugeDirection (e := torusFrame (d := 3)) isLocalFrameOn_torus u c g).1 :=
      continuous_pi fun k => continuous_const.mul (contMDiff_frameDeriv_torusFrame hg k).continuous
    have h1 := tendsto_pi_nhds.1 (h.tendsto_integral (fun t => (hT t).1.1.continuous) hd) 1
    simp only [hi _ (hT _).1.1.continuous, hi _ hd] at h1
    simpa only [gaugeDirection, integral_const_mul, integral_frameDeriv_eq_zero hg, mul_zero]
      using h1
  refine radial_obstruction (f := f) (r := fun t => ∫ y, (v t).1 y 1 ∂haar 3) (fun _ => f.nonneg)
    (by rw [f.one_of_mem_closedBall (by simp [f])]; exact one_ne_zero)
    (contDiff_integral_family hb1) (fun t => ?_) (hlim hg₀ hbot) (hlim hg₁ htop)
  rw [(hasDerivAt_integral_family hb1 t).deriv]
  have e1 (y : FlatTorus 3) : deriv (fun s => (v s).1 y 1) t = f t + (1 + (flowUnstable t ^ 2 -
      flowStable t ^ 2)) * (∫ y, (v t).1 y 1 ∂haar 3) - (v t).1 y 1 := by
    have e := congrFun (congrFun (congrArg Prod.fst (congrFun he t)) y) 1
    simp only [linearisedFlow] at e
    rw [hessian_mean (v := v t) hu hs (hγ.2.1 t) ho (hT t) (hasFDerivAt_saddleField _)] at e
    have e2 : deriv (fun s => (v s).1 y 1) t + ((v t).1 y 1 - (∫ y, (v t).1 y ∂haar 3) 1 +
      saddleDeriv (∫ _, ![flowUnstable t ^ 2 - flowStable t ^ 2, 0, 0] ∂haar 3)
        (∫ y, (v t).1 y ∂haar 3) 1) = f t := e
    rw [integral_const, probReal_univ, one_smul, hi _ (hT t).1.1.continuous] at e2
    simp [saddleDeriv, hi _ (hT t).1.1.continuous] at e2
    linear_combination e2
  have h2 : Integrable (fun y => (v t).1 y 1) (haar 3) :=
    integrable_of_continuous_torus (contMDiff_family_slice hb1 t).continuous
  simp only [e1]
  rw [integral_sub (integrable_const _) h2, integral_const, probReal_univ, one_smul]
  ring

end Mean

/-- On the pillowcase structure, whose first Chern class is not torsion, the reducible critical
points of `meanPerturbation pillowField id` are not allowed. -/
theorem not_isAdmissiblePerturbation_pillow : ¬ IsAdmissiblePerturbation isLocalFrameOn_torus
    pillowField (meanPerturbation pillowField id) := fun h => not_hasFlatConnection_pillow
  ((isAdmissiblePerturbation_mean_iff pillowField_ne_zero contMDiff_pillowField).1 h)

/-- There the zero perturbation is regular, and it is tame. -/
theorem isAdmissiblePerturbation_pillow :
    IsTame isLocalFrameOn_torus pillowField 0 ∧
      IsAdmissiblePerturbation isLocalFrameOn_torus pillowField 0 :=
  ⟨isTame_zero _ _, fun _ h => absurd h not_isCriticalPoint_pillow,
    fun _ _ _ h => absurd h.2.2.2.1.choose_spec.1.choose not_isCriticalPoint_pillow,
    fun _ _ h => absurd h not_isCriticalPoint_pillow⟩

end Admissible

end

end MonopoleFloer

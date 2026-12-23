/-
The gauge fixing of paths of variations is smooth and bounded.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GaugeVariation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeDefect

/-!
# The gauge fixing along a trajectory

The gauge fixing of a smooth path of pairs along a path in the blow-up is a smooth function on the
cylinder.  It is bounded if the variations of the path decay modulo gauge.

## Main results

* `MonopoleFloer.isSmoothFamily_gaugeFixing`: the gauge fixing is smooth.
* `MonopoleFloer.IsDecaying.exists_bound`: the gauge fixing is bounded.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter Set Manifold MeasureTheory
open FarTopology.InstantonClosed (contMDiff_slice)
open FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Families which converge smoothly at both ends are bounded in every order. -/
theorem exists_norm_iteratedFrameDeriv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → Y → V} {g g' : Y → V} (h : TendsSmoothly e atBot f g) (h' : TendsSmoothly e atTop f g')
    (w : List (Fin 3)) (hf : Continuous fun x : ℝ × Y => iteratedFrameDeriv e w (f x.1) x.2) :
    ∃ C : ℝ, ∀ t y, ‖iteratedFrameDeriv e w (f t) y‖ ≤ C := by
  have key {l : Filter ℝ} [l.NeBot] {g : Y → V} (h : TendsSmoothly e l f g) : ∃ s, ∀ᶠ t in l, ∀ y,
      ‖iteratedFrameDeriv e w (f t) y - iteratedFrameDeriv e w (f s) y‖ < 1 := by
    have h1 := h w (1 / 2) (by norm_num)
    obtain ⟨s, hs⟩ := h1.exists
    refine ⟨s, h1.mono fun t ht y => ?_⟩
    have h2 := norm_sub_le_norm_sub_add_norm_sub (iteratedFrameDeriv e w (f t) y)
      (iteratedFrameDeriv e w g y) (iteratedFrameDeriv e w (f s) y)
    have h3 := hs y
    rw [norm_sub_rev] at h3
    linarith [ht y]
  obtain ⟨s, hs⟩ := key h
  obtain ⟨s', hs'⟩ := key h'
  exact exists_norm_le_of_eventually hf (hf.comp (Continuous.prodMk_right s))
    (hf.comp (Continuous.prodMk_right s')) hs hs'

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {γ : ℝ → BlownUp Y} {w : ℝ → Field Y}

/-- The gauge fixing of smooth paths is smooth. -/
theorem isSmoothFamily_gaugeFixing (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hγ : IsSmoothTangentPath (coordinates γ)) (hw : IsSmoothFamily w) :
    FarTopology.InstantonClosed.IsSmoothFamily fun t => gaugeFixing he u (γ t) (w t) := by
  have h1 (i : Fin 3) : FarTopology.InstantonClosed.IsSmoothFamily fun s y => (w s).1 y i :=
    contMDiff_pi_space.1 hw.1 i
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have h2 : FarTopology.InstantonClosed.IsSmoothFamily fun t y =>
      spinorSMul (direction e.isFrame u y) Complex.I ((γ t).spinor y) := by
    simpa only [orbitDirection, one_smul] using! (isSmoothFamily_orbitDirection hn
      (z := fun t => ((γ t).form, (γ t).spinor)) hγ.1 (F := fun _ _ => 1) contMDiff_const).2
  have h3 : FarTopology.InstantonClosed.IsSmoothFamily fun t y =>
      ⟪spinorSMul (direction e.isFrame u y) Complex.I ((γ t).spinor y), (w t).2 y⟫ :=
    (contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp (h2.prodMk_space hw.2)
  have h4 : ContDiff ℝ ∞ fun t => ∫ y, ⟪spinorSMul (direction e.isFrame u y) Complex.I
      ((γ t).spinor y), (w t).2 y⟫ ∂frameVolume e.toFun := by
    have h := contDiff_fieldInner e.isFrame (z := fun t => ((0, fun y => spinorSMul
      (direction e.isFrame u y) Complex.I ((γ t).spinor y)) : Field Y)) (w := fun t => (0, (w t).2))
        ⟨contMDiff_const, h2⟩ ⟨contMDiff_const, hw.2⟩
    simpa [fieldInner] using h
  exact ((contMDiff_const.mul (contMDiff_finsetSum fun i _ =>
    (FarTopology.InstantonClosed.contMDiff_deriv_family e (h1 i) i).add
      (((contMDiff_frameDivergence e.isFrame i).comp contMDiff_snd).mul (h1 i)))).add
        (((hγ.2.pow 2).contMDiff.comp contMDiff_fst).mul h3)).add
          ((contMDiff_density hγ).mul (h4.contMDiff.comp contMDiff_fst))

/-- The gauge fixing of bounded paths is bounded. -/
theorem exists_abs_gaugeFixing_le (hu0 : ∀ x, u x ≠ 0) (h1 : ∃ C, ∀ t y, ‖(w t).1 y‖ ≤ C)
    (h2 : ∀ i, ∃ C, ∀ t y, |frameDeriv e i (fun z => (w t).1 z i) y| ≤ C)
    (h3 : ∃ C, ∀ t y, ‖(w t).2 y‖ ≤ C) (h4 : ∃ C, ∀ t, |(γ t).radius| ≤ C)
    (h5 : ∃ C, ∀ t y, ‖(γ t).spinor y‖ ≤ C) : ∃ C, ∀ t y, |gaugeFixing he u (γ t) (w t) y| ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C₁, h1⟩ := h1
  choose C₂ h2 using h2
  obtain ⟨C₃, h3⟩ := h3
  obtain ⟨C₄, h4⟩ := h4
  obtain ⟨C₅, h5⟩ := h5
  choose D hD using fun i => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDivergence he i).continuous.continuousOn
  set h : ℝ → Y → ℝ := fun t y => ⟪spinorSMul (direction he u y) Complex.I ((γ t).spinor y),
    (w t).2 y⟫
  have h6 (t : ℝ) (y : Y) : |h t y| ≤ C₅ * C₃ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
      Complex.norm_I]
    exact mul_le_mul (h5 t y) (h3 t y) (norm_nonneg _) ((norm_nonneg _).trans (h5 t y))
  refine ⟨1 / 2 * ∑ i, (C₂ i + D i * C₁) + C₄ ^ 2 * (C₅ * C₃) +
    C₅ ^ 2 * (C₅ * C₃ * (frameVolume e).real univ), fun t y => ?_⟩
  have h7 : |∫ z, h t z ∂frameVolume e| ≤ C₅ * C₃ * (frameVolume e).real univ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le_const (ae_of_all _ (h6 t)))
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      fun i _ => (abs_add_le _ _).trans (add_le_add (h2 i t y) ?_))) (by norm_num)
    rw [abs_mul]
    exact mul_le_mul (hD i y (mem_univ y)) ((norm_le_pi_norm ((w t).1 y) i).trans (h1 t y))
      (abs_nonneg _) ((norm_nonneg _).trans (hD i y (mem_univ y)))
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs (γ t).radius]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h4 t) 2) (h6 t y) (abs_nonneg _)
      (sq_nonneg _)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (h5 t y) 2) h7 (abs_nonneg _) (sq_nonneg _)

/-- **The pairs of a decaying path of variations** and their gauge fixing are bounded. -/
theorem IsDecaying.exists_bound {v : ℝ → Tangent Y} (hv : IsDecaying he u γ v)
    (hu0 : ∀ x, u x ≠ 0) (hγ : IsSmoothTangentPath (coordinates γ)) {c c' : BlownUp Y}
    (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') : ∃ C, ∀ t y,
      ‖(v t).1 y‖ ≤ C ∧ ‖(v t).2.2 y + (v t).2.1 • (γ t).spinor y‖ ≤ C ∧ (γ t).radius ^ 2 ≤ C ∧
        density γ (t, y) ≤ C ∧ |gaugeFixing he u (γ t)
          ((v t).1, fun y => (v t).2.2 y + (v t).2.1 • (γ t).spinor y) y| ≤ C := by
  obtain ⟨hv, ⟨-, w₀, -, -, hw₀⟩, -, w₁, -, -, hw₁⟩ := hv
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hb {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : Tendsto f atBot (𝓝 a))
      (hb : Tendsto f atTop (𝓝 b)) : ∃ C, ∀ t, |f t| ≤ C := by
    obtain ⟨L, hL, hfL⟩ := exists_isCompact_of_tendsto hf ha hb
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn continuousOn_id
    exact ⟨C, fun t => hC _ (hfL t)⟩
  obtain ⟨A₁, h1⟩ := exists_norm_iteratedFrameDeriv_le hw₀.1 hw₁.1 [] hv.1.1.1.continuous
  obtain ⟨A₂, h2⟩ := exists_norm_iteratedFrameDeriv_le hw₀.2.2 hw₁.2.2 [] hv.1.1.2.continuous
  obtain ⟨A₃, h3⟩ := hb hv.1.2.continuous hw₀.2.1 hw₁.2.1
  obtain ⟨A₄, h4⟩ := exists_norm_iteratedFrameDeriv_le h₀.2.2 h₁.2.2 [] hγ.1.2.continuous
  obtain ⟨A₅, h5⟩ := hb hγ.2.continuous h₀.2.1 h₁.2.1
  have hs : FarTopology.InstantonClosed.IsSmoothFamily fun t => (v t).1 := hv.1.1.1
  choose A₆ h6 using fun i => exists_norm_iteratedFrameDeriv_le hw₀.1 hw₁.1 [i]
    (FarTopology.InstantonClosed.contMDiff_deriv_family e hs i).continuous
  have h7 (t : ℝ) (y : Y) : ‖(v t).2.2 y + (v t).2.1 • (γ t).spinor y‖ ≤ A₂ + A₃ * A₄ := by
    refine (norm_add_le _ _).trans (add_le_add (h2 t y) ?_)
    rw [norm_smul]
    exact mul_le_mul (h3 t) (h4 t y) (norm_nonneg _) ((abs_nonneg _).trans (h3 t))
  have h8 (i : Fin 3) (t : ℝ) (y : Y) : |frameDeriv e.toFun i (fun z => (v t).1 z i) y| ≤ A₆ i := by
    refine le_trans (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ i).trans (h6 i t y))
    exact frameDeriv_clm_apply e.toFun i (ContinuousLinearMap.proj i) ((contMDiff_slice hs
      t).mdifferentiable (by simp) y)
  obtain ⟨A₇, h9⟩ := exists_abs_gaugeFixing_le (he := e.isFrame) (γ := γ) (w := fun t =>
    ((v t).1, fun y => (v t).2.2 y + (v t).2.1 • (γ t).spinor y)) hu0 ⟨A₁, h1⟩ (fun i => ⟨_, h8 i⟩)
      ⟨_, h7⟩ ⟨A₅, h5⟩ ⟨A₄, h4⟩
  refine ⟨max (max A₁ (A₂ + A₃ * A₄)) (max (A₅ ^ 2) (max (A₄ ^ 2) A₇)), fun t y => ?_⟩
  simp only [le_max_iff]
  exact ⟨.inl (.inl (h1 t y)), .inl (.inr (h7 t y)),
    .inr (.inl (sq_le_sq' (abs_le.1 (h5 t)).1 (abs_le.1 (h5 t)).2)),
    .inr (.inr (.inl (pow_le_pow_left₀ (norm_nonneg _) (h4 t y) 2))), .inr (.inr (.inr (h9 t y)))⟩

end MonopoleFloer

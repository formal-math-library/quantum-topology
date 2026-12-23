/-
The closed flat four-torus as a bifold with a complex structure and ends without points.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.TopologicalTheories.Excision.EmptyLink
import Canon.Lemmas.TopologicalTheories.Excision.FlatChart
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The flat four-torus

The flat torus of dimension four as a bifold with the complex structure `e₀ ↦ e₁`, `e₂ ↦ e₃`, the
trivial bundle with the connections `a sin (2π x₀) J dxₖ`, and two ends without points.  Nothing
here mentions cobordisms.

## Main results

* `FarTopology.Excision.FourTorus.torusField`: the complex structure.
* `FarTopology.Excision.FourTorus.waveConnection`: the connections.
-/

noncomputable section

namespace FarTopology.Excision.FourTorus

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.EmptyModel
open FarTopology.Excision.EmptyLink (emptyLink)
open _root_.Manifold.FlatTorus (proj)

/-- The four-torus. -/
abbrev Torus : Type := Manifold.FlatTorus 4

/-! ### The bifold -/

/-- Lifts of one point less than half a period apart are equal. -/
theorem eq_of_proj_eq {x y : Coord 4} (h : proj x = proj y) (hd : dist x y < 1 / 2) : x = y := by
  refine coord_ext fun k => ?_
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h k
  have hk : |y k - x k| < 1 := by
    have := PiLp.norm_apply_le (x - y) k
    rw [Real.norm_eq_abs, ← dist_eq_norm] at this
    rw [abs_sub_comm]
    exact lt_of_le_of_lt (by simpa using this) (hd.trans (by norm_num))
  rw [hn] at hk
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by rw [← Int.cast_lt (R := ℝ)]; push_cast; exact hk)
  rw [Int.cast_zero, sub_eq_zero] at hn
  exact hn.symm

/-- The covering by space, as the charts on balls of radius a quarter. -/
def torusAtlas : BifoldAtlas 4 (𝓡 4) Torus (∅ : Set Torus) where
  Index := Coord 4
  axes _ := ∅
  card_axes _ := by simp
  domain c := Metric.ball c (1 / 4)
  isOpen_domain _ := Metric.isOpen_ball
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart _ := proj
  continuousOn_chart _ := Manifold.FlatTorus.continuous_proj.continuousOn
  isOpen_image _ U hU _ := Manifold.FlatTorus.isOpenMap_proj U hU
  chart_eq_iff c x hx y hy := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [eq_of_proj_eq h]
      · simp
      · calc dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
          _ < 1 / 2 := by linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart m := ⟨Manifold.FlatTorus.lift m, Manifold.FlatTorus.lift m,
    Metric.mem_ball_self (by norm_num), Manifold.FlatTorus.proj_lift m⟩
  contMDiffAt_chart _ x _ _ := Manifold.FlatTorus.contMDiff_proj ∞ x
  bijective_mfderiv _ x _ _ := by
    rw [Manifold.FlatTorus.mfderiv_proj]
    exact Function.bijective_id
  exists_lift c c' x hx y hy h :=
    ⟨Metric.ball c (1 / 4) ∩ (fun z => z + (y - x)) ⁻¹' Metric.ball c' (1 / 4),
      fun z => z + (y - x),
      Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)),
      ⟨hx, by simpa using hy⟩, inter_subset_left, by simp, fun z hz => hz.2, by fun_prop,
      fun r _ => Manifold.FlatTorus.exists_translation h r⟩

/-- A change of charts has the differential one. -/
theorem jacobian_lift {i j : torusAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) : jacobian ψ r = 1 := by
  have hc : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr)
  have hn : ∀ᶠ q in 𝓝 r, dist (ψ q) (q + (ψ r - r)) < 1 / 2 := by
    have : ContinuousAt (fun q => dist (ψ q) (q + (ψ r - r))) r :=
      hc.dist (continuousAt_id.add continuousAt_const)
    exact this.eventually_lt continuousAt_const (by simp)
  have e : ψ =ᶠ[𝓝 r] fun q => q + (ψ r - r) := by
    filter_upwards [hl.1.mem_nhds hr, hn] with q hq hq'
    refine eq_of_proj_eq ?_ hq'
    rw [Manifold.FlatTorus.exists_translation (hl.2.2.2.2 r hr).symm q]
    exact hl.2.2.2.2 q hq
  ext a b
  rw [jacobian, Matrix.of_apply, e.fderiv_eq]
  simp [Matrix.one_apply]

/-- The flat metric. -/
def torusMetric : BifoldMetric torusAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr]

/-- The complex structure of the torus. -/
def torusField : ComplexField torusMetric where
  toFun _ _ := FlatChart.flatJ
  contDiffOn_toFun _ _ _ := contDiffOn_const
  square _ _ _ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [FlatChart.flatJ, Matrix.mul_apply, Fin.sum_univ_four]
  orthogonal _ _ _ := by
    show FlatChart.flatJᵀ * 1 * FlatChart.flatJ = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [FlatChart.flatJ, Matrix.mul_apply, Fin.sum_univ_four]
  positive _ _ _ v u := by
    have key : (Matrix.of ![v, FlatChart.flatJ *ᵥ v, u, FlatChart.flatJ *ᵥ u]).det =
        (v 0 * u 2 - v 1 * u 3 - v 2 * u 0 + v 3 * u 1) ^ 2 +
          (v 0 * u 3 + v 1 * u 2 - v 2 * u 1 - v 3 * u 0) ^ 2 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, FlatChart.flatJ, dotProduct, Fin.succAbove]
      ring
    rw [key]
    positivity
  comm_lift i j U ψ hl r hr := by simp [jacobian_lift hl hr]

/-! ### The ends and the data -/

/-- The manifold with no points with no perturbation, for any group of classes. -/
abbrev emptyData (φ : AddSubgroup (signClasses NoPoints)) : TwistedFloerData emptyLink φ where
  bifold := ⟨baseAtlas, fun i => i.elim, nofun⟩
  isConvex := nofun
  metric := baseMetric
  invariantPerturbation := ⟨[], fun _ _ _ _ => by simp [Perturbation.eval]⟩
  isGood := baseData.isGood
  actsFreely _ _ _ _ i := i.elim
  field := ⟨nofun, nofun, nofun, nofun⟩

/-- The map of the line times the manifold with no points into a space. -/
def noEnd {W : Type} (q : ℝ × NoPoints) : W := (no_point q.2).elim

/-- Nothing is in the image of an end. -/
theorem noEnd_image {W : Type} (T : Set (ℝ × NoPoints)) : (noEnd : _ → W) '' T = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => no_point q.2

/-- An end without points. -/
def emptyEnd (T : Set ℝ) (hT : ∃ r, T = Iio r ∨ T = Ioi r) :
    CylindricalEnd torusMetric baseMetric noEnd T where
  index := nofun
  index_injective i := i.elim
  isHalfLine := hT
  injOn q := (no_point q.2).elim
  axes_index := nofun
  domain_index := nofun
  chart_index := nofun
  gram_index := nofun

/-- A perturbation of an end without points. -/
def emptyTerm : EndTerm baseAtlas (∅ : Set NoPoints) where
  cutoff s := Real.smoothTransition (2 * s - 1)
  bump _ := 0
  auxiliary := []
  contDiff := ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const), contDiff_const⟩
  cutoff_near := ⟨1 / 2, by norm_num, fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  bump_near _ _ := rfl
  far _ hs := ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

/-! ### Connections -/

/-- A lift of a point differs from it by whole periods in each coordinate. -/
theorem exists_periods {i j : torusAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) (k : Fin 4) :
    ∃ n : ℤ, ψ r k = r k + n := by
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 (hl.2.2.2.2 r hr).symm k
  exact ⟨n, by linarith⟩

/-- The trivial bundle. -/
def torusBundle : BifoldBundle torusAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- Its trivial lift. -/
def torusLift : SpinLift torusBundle (univ \ (∅ ∪ ∅)) where
  pieces := range fun c : Coord 4 => ((c : torusAtlas.Index), Metric.ball c (1 / 4))
  isOpen_piece := by
    rintro p ⟨c, rfl⟩
    exact ⟨Metric.isOpen_ball, fun x hx => ⟨⟨hx, isFree_empty x⟩, by simp⟩⟩
  exists_piece m _ := by
    obtain ⟨c, x, hx, rfl⟩ := torusAtlas.exists_chart m
    exact ⟨_, ⟨c, rfl⟩, x, hx, rfl⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

open Classical in
/-- The 1-form `a sin (2π x₀) J dxₖ`. -/
def waveForm (k : Fin 4) (a : ℝ) : FrameOneForm torusAtlas :=
  fun i x μ => if x ∈ torusAtlas.domain i ∧ μ = k then
    (a * Real.sin (2 * Real.pi * x 0)) • generator else 0

/-- It is a connection of the trivial bundle. -/
theorem isConnection_waveForm (k : Fin 4) (a : ℝ) :
    torusBundle.IsConnection (waveForm k a) := by
  refine ⟨fun i μ => ?_, fun i x hx => funext fun μ => if_neg fun h => hx h.1, fun i x μ => ?_,
    fun i j U ψ hl r hr _ μ => ?_⟩
  · have hf : ContDiff ℝ ∞ fun x : Coord 4 =>
        if μ = k then (a * Real.sin (2 * Real.pi * x 0)) • generator else 0 := by
      by_cases hμ : μ = k <;> simp only [hμ, if_true, if_false]
      · exact (contDiff_const.mul (Real.contDiff_sin.comp (by fun_prop))).smul contDiff_const
      · exact contDiff_const
    exact hf.contDiffOn.congr fun x hx => by by_cases hμ : μ = k <;> simp [waveForm, hx, hμ]
  · unfold waveForm
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · obtain ⟨n, hn⟩ := exists_periods hl hr 0
    have hs : Real.sin (2 * Real.pi * ψ r 0) = Real.sin (2 * Real.pi * r 0) := by
      rw [hn, show 2 * Real.pi * (r 0 + n) = 2 * Real.pi * r 0 + n * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi]
    have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simp [torusBundle, waveForm, jacobian_lift hl hr, Matrix.one_apply, h1, h2, hs, pderiv,
      zero_smul_end, eq_comm]

/-- The marked connection with the components `waveForm`. -/
def waveConnection (k : Fin 4) (a : ℝ) : MarkedConnection torusAtlas univ ∅ where
  bundle := torusBundle
  form := waveForm k a
  isConnection := isConnection_waveForm k a
  spin := torusLift
  isMarking := ⟨rfl, fun m hm => absurd hm.1.1 (notMem_empty m)⟩

/-- With the factor zero it is the product connection. -/
theorem waveForm_zero (k : Fin 4) : waveForm k 0 = 0 := by
  funext i x μ
  simp [waveForm, zero_smul_end]

/-- The derivative of the components. -/
theorem pderiv_waveForm (k : Fin 4) (a : ℝ) {i : torusAtlas.Index} {x : Coord 4}
    (hx : x ∈ torusAtlas.domain i) (μ ν : Fin 4) :
    pderiv μ (fun y => waveForm k a i y ν) x =
      if μ = 0 ∧ ν = k then (a * (2 * Real.pi) * Real.cos (2 * Real.pi * x 0)) • generator
      else 0 := by
  have he : (fun y => waveForm k a i y ν) =ᶠ[𝓝 x]
      fun y => if ν = k then (a * Real.sin (2 * Real.pi * y 0)) • generator else 0 := by
    filter_upwards [(torusAtlas.isOpen_domain i).mem_nhds hx] with y hy
    by_cases hν : ν = k <;> simp [waveForm, hy, hν]
  rw [pderiv, he.fderiv_eq]
  by_cases hν : ν = k
  · have h0 : HasFDerivAt (fun y : Coord 4 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
    have h := ((((h0.const_mul (2 * Real.pi)).sin).const_mul a).smul_const generator)
    simp only [hν, if_true]
    erw [h.fderiv]
    by_cases hμ : μ = 0
    · subst hμ
      simp [mul_assoc, mul_comm (Real.cos _)]
    · simp [hμ, eq_comm]
  · simp [hν]

/-- The generator of the rotations is not zero. -/
theorem generator_ne_zero : generator ≠ 0 := fun h => by
  have := congrArg (fun g : End3 => g (EuclideanSpace.single 1 1) 2) h
  simp [generator, ofMatrix] at this

end FarTopology.Excision.FourTorus

end

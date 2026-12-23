/-
A connection that runs between two flat connections on flat space times the line.
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.TopologicalTheories.Excision.CylindricalEnd
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.TopologicalTheories.Excision.FlatChart
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.InstantonFloer.Webs.FlatCylinder
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# A connection from one flat connection to another

On flat space times the line, with a chart for the whole and charts for the two ends, the form
`s(x₀) J dx₁`, with `s` a step from `0` before the time `0` to `1` after the time `1`, is a marked
connection.  It tends to the product connection at the first end and to `J dx` at the second, and
the component `01` of the self-dual part of its curvature is half the derivative of `s`.

## Main results

* `FarTopology.Excision.LineModel.isAsymptotic_step`, `not_isAsymptotic_step`: its limits.
* `FarTopology.Excision.LineModel.selfDual_curvature_step`: its self-dual curvature.
-/

noncomputable section

namespace FarTopology.Excision.LineModel

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel InstantonWeb.FlatCylinder

/-- Flat 4-space with a chart for the whole and charts for the two ends. -/
def lineAtlas : BifoldAtlas 4 (𝓡 4) (Coord 4) ∅ where
  Index := Fin 3
  axes _ := ∅
  card_axes _ := by simp
  domain := ![univ, {z | z 0 < -1}, {z | 1 < z 0}]
  isOpen_domain i := by
    have h : Continuous fun z : Coord 4 => z 0 := by fun_prop
    fin_cases i
    · exact isOpen_univ
    · exact isOpen_lt h continuous_const
    · exact isOpen_lt continuous_const h
  stable_domain _ s hs x hx := by
    rw [mem_signGroup_empty.1 hs]
    simpa using hx
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨0, p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift i j x hx y hy h := by
    let D : Fin 3 → Set (Coord 4) := ![univ, {z | z 0 < -1}, {z | 1 < z 0}]
    have ho : ∀ k, IsOpen (D k) := fun k => by
      have hc : Continuous fun z : Coord 4 => z 0 := by fun_prop
      fin_cases k
      · exact isOpen_univ
      · exact isOpen_lt hc continuous_const
      · exact isOpen_lt continuous_const hc
    exact ⟨D i ∩ D j, id, (ho i).inter (ho j),
      ⟨hx, (show x = y from h) ▸ hy⟩, inter_subset_left, h, fun _ hr => hr.2, contDiffOn_id,
      fun _ _ => rfl⟩

/-- A change of charts of flat space is the identity. -/
theorem lift_eq {i j : lineAtlas.Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : lineAtlas.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r = 1 ∧ ψ r = r := by
  have e : ψ =ᶠ[𝓝 r] id := by
    filter_upwards [h.1.mem_nhds hr] with q hq
    exact h.2.2.2.2 q hq
  refine ⟨?_, h.2.2.2.2 r hr⟩
  ext a b
  simp [jacobian, e.fderiv_eq, fderiv_id, Matrix.one_apply]

/-- The flat metric. -/
def lineMetric : BifoldMetric lineAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1]

theorem productGram_one : productGram (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [productGram, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem timeCons_spacePart (z : Coord 4) : timeCons (z 0) (spacePart z) = z :=
  coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons, spacePart]

/-- The line times space, as flat 4-space. -/
def lineCollar (q : ℝ × Coord 3) : Coord 4 := timeCons q.1 q.2

theorem injOn_lineCollar (T : Set ℝ) : InjOn lineCollar (T ×ˢ univ) := by
  intro p _ q _ h
  refine Prod.ext ?_ (coord_ext fun k => ?_)
  · simpa [lineCollar, timeCons] using congrArg (fun z : Coord 4 => z 0) h
  · simpa [lineCollar, timeCons] using congrArg (fun z : Coord 4 => z k.succ) h

/-- The end before the time `-1`. -/
def earlyEnd : CylindricalEnd lineMetric flatMetric lineCollar (Iio (-1)) where
  index _ := (1 : Fin 3)
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inl rfl⟩
  injOn := injOn_lineCollar _
  axes_index _ := rfl
  domain_index _ := Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  chart_index _ _ _ _ _ := rfl
  gram_index _ _ _ _ _ := productGram_one.symm

/-- The end after the time `1`. -/
def lateEnd : CylindricalEnd lineMetric flatMetric lineCollar (Ioi 1) where
  index _ := (2 : Fin 3)
  index_injective _ _ _ := rfl
  isHalfLine := ⟨_, .inr rfl⟩
  injOn := injOn_lineCollar _
  axes_index _ := rfl
  domain_index _ := Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  chart_index _ _ _ _ _ := rfl
  gram_index _ _ _ _ _ := productGram_one.symm

/-- The trivial bundle on flat 4-space. -/
def lineBundle : BifoldBundle lineAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The lift of the trivial bundle, with one piece for each chart. -/
def lineLift : SpinLift lineBundle ((univ : Set (Coord 4)) \ (∅ ∪ ∅)) where
  pieces := range fun i : lineAtlas.Index => (i, lineAtlas.domain i)
  isOpen_piece p hp := by
    obtain ⟨i, rfl⟩ := hp
    exact ⟨lineAtlas.isOpen_domain i, fun x hx => ⟨⟨hx, isFree_empty x⟩, by simp⟩⟩
  exists_piece m _ := ⟨_, ⟨(0 : Fin 3), rfl⟩, m, mem_univ _, rfl⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The standard almost complex structure of flat space. -/
def lineField : ComplexField lineMetric where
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
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, FlatChart.flatJ, dotProduct,
        Fin.succAbove]
      ring
    rw [key]
    positivity
  comm_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1]

/-- The first coordinate field of space. -/
def spaceField : OrbifoldField flatMetric where
  toFun _ _ := EuclideanSpace.single 0 1
  contDiffOn_toFun _ := contDiffOn_const
  unit _ _ _ := by simp [flatMetric, Matrix.one_apply]
  fderiv_lift i j U ψ hl r hr := by
    simp [(smoothAtlas_lift hl hr).1.fderiv_eq, fderiv_id]

/-- The generator is not zero. -/
theorem generator_ne_zero : generator ≠ 0 := fun e => by
  have h' := congrArg (fun f : End3 => f (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2) e
  simp [generator, ofMatrix_apply] at h'

/-- The step has a time with nonzero derivative. -/
theorem exists_deriv_step : ∃ t : ℝ, deriv Real.smoothTransition t ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have := is_const_of_deriv_eq_zero
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)) h 0 1
  simp at this

open Classical in
/-- The form `s(x₀) J dx₁`. -/
def stepForm : FrameOneForm lineAtlas :=
  fun i z μ => if z ∈ lineAtlas.domain i ∧ μ = 1 then Real.smoothTransition (z 0) • generator else 0

/-- It is a connection of the trivial bundle. -/
theorem isConnection_stepForm : lineBundle.IsConnection stepForm := by
  refine ⟨fun i μ => ?_, fun i z hz => funext fun μ => if_neg fun h => hz h.1,
    fun i z μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · by_cases hμ : μ = 1
    · refine ContDiffOn.congr (f := fun z : Coord 4 => Real.smoothTransition (z 0) • generator) ?_
        fun z hz => if_pos ⟨hz, hμ⟩
      exact ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul contDiff_const).contDiffOn
    · exact contDiffOn_const.congr fun z _ => if_neg fun h => hμ h.2
  · unfold stepForm
    split
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · obtain ⟨e', e⟩ := lift_eq hl hr
    have hi : r ∈ lineAtlas.domain i := hl.2.1 hr
    have hj : r ∈ lineAtlas.domain j := e ▸ hl.2.2.1 hr
    rcases eq_or_ne μ 1 with rfl | hμ
    · simp [e, e', stepForm, hi, hj, lineBundle, pderiv, Matrix.one_apply, zero_smul_end]
    · simp [e, e', stepForm, hi, hj, lineBundle, pderiv, Matrix.one_apply, zero_smul_end, hμ,
        hμ.symm]

/-- The marked connection of the step. -/
def stepConnection : MarkedConnection lineAtlas univ ∅ where
  bundle := lineBundle
  form := stepForm
  isConnection := isConnection_stepForm
  spin := lineLift
  isMarking := ⟨rfl, fun _ hm => hm.1.1.elim⟩

/-- It tends to the product connection at the first end and to `J dx` at the second. -/
theorem isAsymptotic_step :
    earlyEnd.IsAsymptotic stepConnection (spaceMarked 0) (Iic (-2)) ∧
      lateEnd.IsAsymptotic stepConnection (spaceMarked 1) (Ici 2) := by
  refine ⟨⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩,
    ⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩⟩
  · rintro p (rfl : p = _)
    exact ⟨(1 : Fin 3), Prod.ext rfl (Set.ext fun z => by simp [lineAtlas])⟩
  · refine isExpSmall_of_eventually (isOpen_Iio (a := (-1 : ℝ))) (fun t (ht : t ≤ -2) =>
      show t < -1 by linarith) fun t (ht : t < -1) i x => ⟨?_, fun μ => ?_⟩
    · show stepForm (1 : Fin 3) (timeCons t x) 0 - 0 = 0
      simp [stepForm]
    · show stepForm (1 : Fin 3) (timeCons t x) μ.succ - (spaceMarked 0).form i x μ = 0
      have h0 : Real.smoothTransition t = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      fin_cases μ <;> simp [stepForm, spaceMarked, lineAtlas, timeCons, ht, h0, zero_smul_end]
  · rintro p (rfl : p = _)
    exact ⟨(2 : Fin 3), Prod.ext rfl (Set.ext fun z => by simp [lineAtlas])⟩
  · refine isExpSmall_of_eventually (isOpen_Ioi (a := (1 : ℝ))) (fun t (ht : 2 ≤ t) =>
      show 1 < t by linarith) fun t (ht : 1 < t) i x => ⟨?_, fun μ => ?_⟩
    · show stepForm (2 : Fin 3) (timeCons t x) 0 - 0 = 0
      simp [stepForm]
    · show stepForm (2 : Fin 3) (timeCons t x) μ.succ - (spaceMarked 1).form i x μ = 0
      have h1 : Real.smoothTransition t = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      fin_cases μ <;> simp [stepForm, spaceMarked, lineAtlas, timeCons, ht, h1]

/-- At the second end it does not tend to the product connection. -/
theorem not_isAsymptotic_step : ¬ lateEnd.IsAsymptotic stepConnection (spaceMarked 0) (Ici 2) := by
  rintro ⟨-, -, -, δ, hδ, h⟩
  obtain ⟨c, hc⟩ := h () {0} isCompact_singleton (subset_univ _) 0
  have key : ∀ t ≥ (2 : ℝ), ‖generator‖ ≤ c * Real.exp (-δ * |t|) := fun t ht => by
    have h1 := (hc t ht 0 rfl).2 0
    rw [norm_iteratedFDeriv_zero] at h1
    have e : stepForm (2 : Fin 3) (timeCons t 0) 1 - (spaceMarked 0).form () 0 0 = generator := by
      simp [stepForm, spaceMarked, lineAtlas, timeCons, show 1 < t by linarith,
        Real.smoothTransition.one_of_one_le (show 1 ≤ t by linarith), zero_smul_end]
    exact (le_of_eq (congrArg norm e).symm).trans h1
  have hg : 0 < ‖generator‖ := norm_pos_iff.2 generator_ne_zero
  have hlim : Tendsto (fun t : ℝ => c * Real.exp (-δ * |t|)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul c)
  exact absurd (ge_of_tendsto hlim (eventually_atTop.2 ⟨2, key⟩)) hg.not_ge

/-- Its curvature is antisymmetric. -/
theorem curvature_antisymm (i : lineAtlas.Index) (z : Coord 4) (a b : Fin 4) :
    curvature stepForm i z b a = -curvature stepForm i z a b := by
  simp [curvature]
  abel

/-- The component `01` of its curvature is the derivative of the step, and the component `23`
vanishes. -/
theorem curvature_step (z : Coord 4) :
    curvature stepForm (0 : Fin 3) z 0 1 = deriv Real.smoothTransition (z 0) • generator ∧
      curvature stepForm (0 : Fin 3) z 2 3 = 0 := by
  have h0 : ∀ κ : Fin 4, κ ≠ 1 → (fun y => stepForm (0 : Fin 3) y κ) = fun _ => (0 : End3) :=
    fun κ hκ => funext fun y => if_neg fun h => hκ h.2
  have h1 : (fun y => stepForm (0 : Fin 3) y 1) =
      fun y : Coord 4 => Real.smoothTransition (y 0) • generator :=
    funext fun y => by simp [stepForm, lineAtlas]
  have hd := (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) (z 0)).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt).smul_const generator
  have hp : pderiv 0 (fun y => stepForm (0 : Fin 3) y 1) z =
      deriv Real.smoothTransition (z 0) • generator := by
    rw [h1, pderiv]
    erw [hd.fderiv]
    simp
  have hz : ∀ κ : Fin 4, κ ≠ 1 → ∀ μ : Fin 4,
      pderiv μ (fun y => stepForm (0 : Fin 3) y κ) z = 0 ∧ stepForm (0 : Fin 3) z κ = 0 :=
    fun κ hκ μ => ⟨by rw [h0 κ hκ]; simp [pderiv], congrFun (h0 κ hκ) z⟩
  simp only [curvature]
  rw [hp, (hz 0 (by decide) 1).1, (hz 3 (by decide) 2).1, (hz 2 (by decide) 3).1,
    (hz 0 (by decide) 0).2, (hz 2 (by decide) 0).2, (hz 3 (by decide) 0).2]
  simp

/-- The component `01` of the self-dual part of its curvature is half the derivative of the
step. -/
theorem selfDual_curvature_step (z : Coord 4) :
    selfDual lineMetric (curvature stepForm) (0 : Fin 3) z 0 1 =
      ((2 : ℝ)⁻¹ * deriv Real.smoothTransition (z 0)) • generator := by
  rw [(FlatChart.selfDual_flat (i := (0 : Fin 3)) (z := z) rfl _ (curvature_antisymm _ z)).1,
    (curvature_step z).1, (curvature_step z).2, add_zero, smul_smul]

end FarTopology.Excision.LineModel

end

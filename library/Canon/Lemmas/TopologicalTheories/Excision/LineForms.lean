/-
Forms on flat four-space that are functions of the time.
-/
import Canon.Lemmas.TopologicalTheories.Excision.LineModel

/-!
# Functions of the time on flat four-space

A smooth function `f` of the time gives the 1-form `f(t) J dt` and the section `f(t) J` of the
trivial bundle on flat space times the line, for a rotation `J`.

## Main definitions

* `FarTopology.Excision.LineModel.timeForm f`, `FarTopology.Excision.LineModel.timeValue f`: the
  1-form `f(t) J dt` and the section `f(t) J`.
* `FarTopology.Excision.LineModel.timePart`: the component of a 1-form along `dt`.

## Main results

* `FarTopology.Excision.LineModel.isOneForm_timeForm`,
  `FarTopology.Excision.LineModel.isZeroForm_timeValue`: they are smooth.
-/

noncomputable section

namespace FarTopology.Excision.LineModel

open scoped ContDiff
open Set InstantonWeb
open InstantonWeb.FlatModel InstantonWeb.CylinderModel

open Classical in
/-- The 1-form `f(t) J dt` on flat 4-space. -/
def timeForm (f : ℝ → ℝ) : FrameOneForm lineAtlas :=
  fun i z μ => if z ∈ lineAtlas.domain i then if μ = 0 then f (z 0) • generator else 0 else 0

open Classical in
/-- The section `f(t) J`, with the 2-form zero. -/
def timeValue (f : ℝ → ℝ) : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas :=
  (fun i z => if z ∈ lineAtlas.domain i then f (z 0) • generator else 0, 0)

/-- The component along `dt` of a 1-form. -/
def timePart (u : FrameOneForm lineAtlas) : FrameZeroForm lineAtlas × FrameTwoForm lineAtlas :=
  (fun i z => u i z 0, 0)

variable {f : ℝ → ℝ}

/-- The constant 1-form `J dt`. -/
def timeFactor (μ : Fin 4) : End3 := if μ = 0 then generator else 0

/-- The form is a function of the time. -/
theorem timeForm_eq (i : lineAtlas.Index) {z : Coord 4} (hz : z ∈ lineAtlas.domain i) :
    timeForm f i z = f (z 0) • timeFactor := by
  funext μ
  simp only [timeForm, if_pos hz, Pi.smul_apply, timeFactor]
  split_ifs
  · rfl
  · exact (smul_zero_end _).symm

theorem timeFactor_ne_zero : timeFactor ≠ 0 := fun h =>
  generator_ne_zero ((if_pos rfl).symm.trans (congrFun h 0))

/-- The form `f(t) J dt` is smooth only if `f` is. -/
theorem contDiff_of_isOneForm (h : lineBundle.IsOneForm (timeForm f)) : ContDiff ℝ ∞ f := by
  have h1 : ContDiff ℝ ∞ fun z : Coord 4 => timeForm f (0 : Fin 3) z 0 :=
    contDiffOn_univ.1 (h.1 (0 : Fin 3) 0)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => timeForm f (0 : Fin 3) (t • EuclideanSpace.single 0 1) 0 :=
    h1.comp (contDiff_id.smul contDiff_const)
  have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
    (h2.clm_apply (contDiff_const (c := EuclideanSpace.single (1 : Fin 3) (1 : ℝ))))
  convert h3 using 1
  funext t
  have h4 : t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ lineAtlas.domain (0 : Fin 3) := trivial
  simp [timeForm, if_pos h4, generator, ofMatrix_apply, Fin.sum_univ_three]

variable (hf : ContDiff ℝ ∞ f)
include hf

/-- The function `f` of the time is smooth on flat 4-space. -/
theorem contDiff_time : ContDiff ℝ ∞ fun z : Coord 4 => f (z 0) :=
  hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff

/-- The form `f(t) J dt` is smooth. -/
theorem isOneForm_timeForm : lineBundle.IsOneForm (timeForm f) := by
  refine ⟨fun i μ => ?_, fun i z hz => funext fun μ => if_neg hz, fun i z μ => ?_,
    fun i j U ψ hl r hr _ μ => ?_⟩
  · refine ContDiffOn.congr (f := fun z : Coord 4 => if μ = 0 then f (z 0) • generator else 0) ?_
      fun z hz => if_pos hz
    split
    · exact ((contDiff_time hf).smul contDiff_const).contDiffOn
    · exact contDiffOn_const
  · simp only [timeForm]
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    all_goals rw [star_zero_end, neg_zero]
  · obtain ⟨e', e⟩ := lift_eq hl hr
    have hi : r ∈ lineAtlas.domain i := hl.2.1 hr
    have hj : r ∈ lineAtlas.domain j := e ▸ hl.2.2.1 hr
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [e, e', timeForm, hi, hj, lineBundle, Matrix.one_apply, zero_smul_end]
    · simp [e, e', timeForm, hi, hj, lineBundle, Matrix.one_apply, zero_smul_end, hμ, hμ.symm]

/-- The section `f(t) J` is smooth. -/
theorem isZeroForm_timeValue : lineBundle.IsZeroForm (timeValue f).1 := by
  refine ⟨fun i => ?_, fun i z hz => if_neg hz, fun i z => ?_, fun i j U ψ hl r hr _ => ?_⟩
  · exact ((contDiff_time hf).smul contDiff_const).contDiffOn.congr fun z hz => if_pos hz
  · simp only [timeValue]
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · obtain ⟨e', e⟩ := lift_eq hl hr
    have hi : r ∈ lineAtlas.domain i := hl.2.1 hr
    have hj : r ∈ lineAtlas.domain j := e ▸ hl.2.2.1 hr
    simp [e, timeValue, hi, hj, lineBundle]

omit hf in
set_option maxSynthPendingDepth 3 in
/-- The section with the 2-form zero is a smooth self-dual pair. -/
theorem isTwoForm_timeValue : lineBundle.IsTwoForm (timeValue f).2 ∧
    ∀ i, ∀ z ∈ lineAtlas.domain i, ∀ μ ν,
      selfDual lineMetric (timeValue f).2 i z μ ν = (timeValue f).2 i z μ ν :=
  ⟨⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp [timeValue],
    fun _ _ _ _ => by simp [timeValue], fun _ _ _ _ _ _ _ _ _ _ => by simp [timeValue]⟩,
    fun _ _ _ _ _ => by simp [selfDual, timeValue]⟩

end FarTopology.Excision.LineModel

end

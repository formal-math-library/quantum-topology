/-
The parts of a strip between two radii.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Strip
import Mathlib.Analysis.Convex.Contractible

/-!
# Thin strips

The part of a half-annulus between two radii is simply connected, and the middle arc of a strip is
the image of the half-circle of radius `3`.

## Main results

* `StatementNotions.OpenModuli.isSimplyConnected_between`
* `StatementNotions.OpenModuli.Strip.range_arc`
-/

open Set Topology Manifold HalfPlanePolar
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The part of the half-annulus between the radii `a` and `b`. -/
def between (a b : ℝ) : Set halfAnnulus := {x | ‖x.1.1‖ ∈ Ioo a b}

theorem isOpen_between (a b : ℝ) : IsOpen (between a b) :=
  isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_subtype_val).norm

theorem point_nonneg {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (0 : ℝ) 1) (h2 : 0 ≤ p.2) : 0 ≤ point p 0 :=
  mul_nonneg h2 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h1.1)
    (mul_le_of_le_one_right Real.pi_pos.le h1.2))

theorem norm_point {p : ℝ × ℝ} (h1 : p.1 ∈ Icc (0 : ℝ) 1) (h2 : 0 < p.2) : ‖point p‖ = p.2 :=
  (Prod.ext_iff.1 (polar_point h1 h2)).2

theorem continuous_polar_halfAnnulus : Continuous fun x : halfAnnulus => polar x.1.1 :=
  continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := polar)
    (contDiffAt_polar x.1.2 (norm_pos_iff.1 (one_pos.trans x.2.1))).continuousAt
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt

theorem isSimplyConnected_between {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 8) :
    IsSimplyConnected (between a b) := by
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo a b
  have hpos : ∀ p : D, 0 < p.1.2 := fun p => by linarith [p.2.2.1]
  have hnorm : ∀ p : D, ‖point p.1‖ = p.1.2 := fun p => norm_point p.2.1 (hpos p)
  let f : D → halfAnnulus := fun p => ⟨⟨point p.1, point_nonneg p.2.1 (hpos p).le⟩, by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [hnorm]
    exact ⟨ha.trans_lt p.2.2.1, p.2.2.2.trans_le hb⟩⟩
  have hf : IsEmbedding f := by
    refine .of_comp (g := fun x => polar x.1.1) ?_ continuous_polar_halfAnnulus ?_
    · exact ((contDiff_point.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    · convert! IsEmbedding.subtypeVal using 1
      exact funext fun p => polar_point p.2.1 (hpos p)
  have hD : IsSimplyConnected (univ : Set D) := by
    have : ContractibleSpace D := ((convex_Icc 0 1).prod (convex_Ioo a b)).contractibleSpace
      ⟨(0, (a + b) / 2), ⟨le_rfl, zero_le_one⟩, by constructor <;> linarith⟩
    exact (Homeomorph.Set.univ D).toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
  convert! hf.isSimplyConnected_image.2 hD using 1
  ext x
  simp only [image_univ, mem_range]
  constructor
  · exact fun hx => ⟨⟨polar x.1.1, polar_fst_mem x.1.2, hx⟩, Subtype.ext (Subtype.ext
      (point_polar _))⟩
  · rintro ⟨p, rfl⟩
    show ‖point p.1‖ ∈ Ioo a b
    rw [hnorm]
    exact p.2.2

theorem range_middlePoint : range middlePoint = {x | ‖x.1.1‖ = 3} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_middlePoint _
  · intro hx
    have h : ((polar x.1.1).1, 3) = polar x.1.1 := Prod.ext rfl (Eq.symm hx)
    exact ⟨⟨(polar x.1.1).1, polar_fst_mem x.1.2⟩, Subtype.ext (Subtype.ext
      ((congrArg point h).trans (point_polar _)))⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A strip is an open embedding. -/
theorem Strip.isOpenEmbedding (κ : Strip S) : IsOpenEmbedding κ.toFun :=
  κ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective κ.injective

/-- The middle arc of a strip is the image of the half-circle of radius `3`. -/
theorem Strip.range_arc (κ : Strip S) : range κ.arc.1 = κ.toFun '' {x | ‖x.1.1‖ = 3} := by
  rw [← range_middlePoint, ← range_comp]
  rfl

end StatementNotions.OpenModuli

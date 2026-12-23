import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section

open Set unitInterval
open scoped Manifold

namespace MarkedBigonCylinder

/-- The interval `[-1, 1]` is nondegenerate. -/
local instance fact_neg_one_lt_one : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

/-- The unit interval is nondegenerate. -/
local instance fact_zero_lt_one : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

/-- The point `½` of the unit interval. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The end `0` of `I` for the index `0` and the end `1` for the index `1`. -/
def side (i : Fin 2) : I := ![0, 1] i

/-- The two marked points of the bigon: `(0, ½)` for `i = 0` and `(1, ½)` for `i = 1`. -/
def foot (i : Fin 2) : I × I := (side i, half)

/-- The height `2t - 1 ∈ (-1, 1)` of the parameter `t ∈ (0, 1)`. -/
def height (t : Ioo (0 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The vertical interval over the marked point `foot i`: `t ↦ (foot i, 2t - 1)`. -/
def verticalArc (i : Fin 2) (t : Ioo (0 : ℝ) 1) : (I × I) × Icc (-1 : ℝ) 1 :=
  (foot i, height t)

/-- The height map is continuous. -/
theorem continuous_height : Continuous height := by
  unfold height; fun_prop

/-- The height map `t ↦ 2t - 1` is an embedding of `(0, 1)` into `[-1, 1]`. -/
theorem isEmbedding_height : Topology.IsEmbedding height := by
  refine Topology.IsEmbedding.of_comp continuous_height
    (g := fun y : Icc (-1 : ℝ) 1 => ((y : ℝ) + 1) / 2) (by fun_prop) ?_
  have h : ((fun y : Icc (-1 : ℝ) 1 => ((y : ℝ) + 1) / 2) ∘ height) = Subtype.val := by
    funext t; simp only [Function.comp_apply, height]; ring
  rw [h]; exact Topology.IsEmbedding.subtypeVal

/-- Each vertical interval is continuous. -/
theorem continuous_verticalArc (i : Fin 2) : Continuous (verticalArc i) :=
  continuous_const.prodMk continuous_height

/-- The two vertical intervals are jointly an embedding of `(0,1) ⊔ (0,1)`. -/
theorem isEmbedding_verticalArc :
    Topology.IsEmbedding fun p : Σ _ : Fin 2, Ioo (0 : ℝ) 1 => verticalArc p.1 p.2 := by
  refine ⟨inducing_sigma.2 ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · exact (Topology.IsEmbedding.of_comp (continuous_verticalArc i) continuous_snd
      isEmbedding_height).isInducing
  · refine ⟨{x | |((x.1.1 : I) : ℝ) - (side i : ℝ)| < 1 / 2}, ?_, ?_⟩
    · exact isOpen_lt (by fun_prop) continuous_const
    · rintro ⟨j, t⟩
      fin_cases i <;> fin_cases j <;> norm_num [verticalArc, foot, side]
  · rintro ⟨i, s⟩ ⟨j, t⟩ h
    simp only [verticalArc, foot, Prod.mk.injEq] at h
    have hij : i = j := by
      have := congrArg Subtype.val h.1.1
      fin_cases i <;> fin_cases j <;> simp_all [side]
    subst hij
    have hst : s = t := isEmbedding_height.injective h.2
    subst hst; rfl

/-- Each vertical interval lies on the boundary of the thickened square. -/
theorem verticalArc_mem_boundary (i : Fin 2) (t : Ioo (0 : ℝ) 1) :
    verticalArc i t ∈
      (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)).boundary ((I × I) × Icc (-1 : ℝ) 1) := by
  rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod, boundary_Icc]
  refine Or.inr ⟨Or.inr ⟨?_, trivial⟩, trivial⟩
  show side i ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)
  rw [boundary_Icc]
  fin_cases i
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inr (Subtype.ext rfl)

/-- The height of a point of a vertical interval is `2t - 1`, strictly increasing in `t`: each
interval is oriented by the natural orientation of `(-1, 1)`. -/
theorem strictMono_height_verticalArc (i : Fin 2) :
    StrictMono fun t => ((verticalArc i t).2 : ℝ) := by
  intro s t h
  simp only [verticalArc, height]
  have : (s : ℝ) < t := h
  linarith

/-- The two vertical intervals are disjoint. -/
theorem disjoint_range_verticalArc :
    Disjoint (range (verticalArc 0)) (range (verticalArc 1)) := by
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨s, rfl⟩, ⟨t, h⟩⟩
  have := congrArg (fun x : (I × I) × Icc (-1 : ℝ) 1 => (x.1.1 : ℝ)) h
  norm_num [verticalArc, foot, side] at this

/-- The two vertical intervals fill `P × (-1, 1)`, for `P = {(0, ½), (1, ½)}`. -/
theorem iUnion_range_verticalArc :
    ⋃ i, range (verticalArc i) =
      {x : (I × I) × Icc (-1 : ℝ) 1 | x.1 ∈ range foot ∧ (x.2 : ℝ) ∈ Ioo (-1) 1} := by
  ext ⟨p, z⟩
  simp only [mem_iUnion, mem_range, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨i, t, h⟩
    simp only [verticalArc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨i, rfl⟩, by simp only [height]; linarith [t.2.1],
      by simp only [height]; linarith [t.2.2]⟩
  · rintro ⟨⟨i, rfl⟩, h1, h2⟩
    refine ⟨i, ⟨((z : ℝ) + 1) / 2, by linarith, by linarith⟩, ?_⟩
    simp only [verticalArc, height]
    congr 1
    exact Subtype.ext (by simp only; ring)

end MarkedBigonCylinder

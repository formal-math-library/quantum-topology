import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.PiecewiseLinear.InfiniteComplexes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.Real

/-!
# The triangulation of the real line with vertices at the integers

* `Geometry.SimplicialComplex.IntLineTriangulation.triangulation φ`: the integer line, followed
  by a homeomorphism `φ` of the line.
* `Geometry.SimplicialComplex.IntLineTriangulation.cube`: the cube as a homeomorphism of the line.
* `Geometry.SimplicialComplex.IntLineTriangulation.bend`: a homeomorphism of the line that is once
  but not twice continuously differentiable.
-/

noncomputable section

namespace Geometry.SimplicialComplex.IntLineTriangulation

open Set Filter Topology

/-- The integer line is locally finite. -/
theorem isStarFinite : intLine.IsStarFinite := by
  intro v _
  have hfin : {s : Finset ℝ | s ⊆ {(⌊v⌋ : ℝ) - 1, (⌊v⌋ : ℝ), (⌊v⌋ : ℝ) + 1}}.Finite :=
    (Finset.finite_toSet ({(⌊v⌋ : ℝ) - 1, (⌊v⌋ : ℝ), (⌊v⌋ : ℝ) + 1} : Finset ℝ).powerset).subset
      fun _ hs => Finset.mem_coe.2 (Finset.mem_powerset.2 hs)
  refine hfin.subset fun s hs => ?_
  obtain ⟨⟨-, k, hk⟩, hv⟩ := hs
  have hvk := hk hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvk
  rcases hvk with rfl | rfl
  · refine hk.trans fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    simp only [Int.floor_intCast]
    tauto
  · refine hk.trans fun y hy => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    simp only [Int.floor_add_one, Int.floor_intCast, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    tauto

/-- A point of the line as a point of the polyhedron of the integer line. -/
def pt (z : ℝ) : intLine.Polyhedron :=
  (⟨z, space_intLine.ge (mem_univ z)⟩ : intLine.space)

/-- An edge lies continuously in the polyhedron of the integer line. -/
theorem continuous_pt_edge (k : ℤ) : Continuous fun z :
    convexHull ℝ (({(k : ℝ), (k : ℝ) + 1} : Finset ℝ) : Set ℝ) => pt z.1 :=
  continuous_iSup_rng (i := (⟨_, pair_mem_faces_intLine k⟩ : intLine.faces))
    continuous_coinduced_rng

/-- The identity from the line to the integer line is continuous. -/
theorem continuous_pt : Continuous pt := by
  refine LocallyFinite.continuous (f := fun k : ℤ => Icc (k : ℝ) (k + 1)) ?_ ?_
    (fun _ => isClosed_Icc) fun k => ?_
  · intro z
    refine ⟨Ioo (z - 1) (z + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊z⌋ - 2) (⌊z⌋ + 2)).subset ?_⟩
    rintro k ⟨w, hwk, hw⟩
    have h1 : (k : ℝ) < ((⌊z⌋ + 2 : ℤ) : ℝ) := by
      push_cast; linarith [hwk.1, hw.2, Int.lt_floor_add_one z]
    have h2 : ((⌊z⌋ - 2 : ℤ) : ℝ) < k := by
      push_cast; linarith [hwk.2, hw.1, Int.floor_le z]
    exact ⟨by exact_mod_cast h2.le, by exact_mod_cast h1.le⟩
  · exact eq_univ_of_forall fun z => mem_iUnion.2
      ⟨⌊z⌋, Int.floor_le z, (Int.lt_floor_add_one z).le⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_pt_edge k).comp
      (continuous_inclusion (convexHull_pair_intLine k).ge)

/-- The triangulation of the line by the integer line, followed by the homeomorphism `φ`. -/
def triangulation (φ : ℝ ≃ₜ ℝ) : SpaceTriangulation ℝ ℝ :=
  ⟨intLine,
    ({  toFun := fun x => x.1
        invFun := pt
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_iSup_dom.2 fun _ =>
          continuous_coinduced_dom.2 continuous_subtype_val
        continuous_invFun := continuous_pt } : intLine.Polyhedron ≃ₜ ℝ).trans φ⟩

/-- The cube as a homeomorphism of the line. -/
def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow ⟨1, by norm_num⟩)
    ((continuous_pow 3).surjective (tendsto_pow_atTop (by norm_num))
      (by
        have h := tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop (α := ℝ) (n := 3) (by norm_num)).comp tendsto_neg_atBot_atTop)
        refine h.congr fun x => ?_
        simp only [Function.comp_apply]
        ring))).toHomeomorph

/-- The cube, evaluated. -/
theorem cube_apply (x : ℝ) : cube x = x ^ 3 :=
  rfl

/-- The map `x ↦ x + (x - 1/2) |x - 1/2|` has derivative `1 + 2 |x - 1/2|`. -/
theorem hasDerivAt_add_sub_mul_abs (x : ℝ) :
    HasDerivAt (fun x : ℝ => x + (x - 1 / 2) * |x - 1 / 2|) (1 + 2 * |x - 1 / 2|) x :=
  (hasDerivAt_id' x).add ((Real.hasDerivAt_mul_abs (x - 1 / 2)).comp_sub_const x (1 / 2))

/-- The bend `x ↦ x + (x - 1/2) |x - 1/2|` as a homeomorphism of the line: its derivative is
continuous and positive, but not differentiable at `1/2`. -/
def bend : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x + (x - 1 / 2) * |x - 1 / 2|)
    (strictMono_of_deriv_pos fun x => by
      rw [(hasDerivAt_add_sub_mul_abs x).deriv]
      positivity)
    (Continuous.surjective (by fun_prop)
      (tendsto_atTop_mono' _ ((eventually_ge_atTop (1 / 2)).mono fun x hx =>
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hx) (abs_nonneg _))) tendsto_id)
      (tendsto_atBot_mono' _ ((eventually_le_atBot (1 / 2)).mono fun x hx =>
        add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (abs_nonneg _)))
        tendsto_id))).toHomeomorph

/-- The derivative of the bend. -/
theorem hasDerivAt_bend (x : ℝ) : HasDerivAt bend (1 + 2 * |x - 1 / 2|) x :=
  hasDerivAt_add_sub_mul_abs x

end Geometry.SimplicialComplex.IntLineTriangulation

end

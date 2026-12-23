/-
Loops of frames that turn one coordinate plane of a frame once around.
-/
import Canon.Manifold.FrameBundle
import Canon.Lemmas.LinearAlgebra.PlaneRotation

/-!
# Rotation loops in the oriented frame bundle

For a positively oriented frame `p = (v_0, …, v_{n-1})` of an oriented manifold and two distinct
indices `i`, `j`, turning the plane spanned by `v_i` and `v_j` by the points of the unit circle
gives a closed curve of positively oriented frames at the same point.  These loops generate the
fundamental group of the fibre of the oriented frame bundle; for `n ≥ 3` each of them represents
its nonzero element.

## Main definitions

* `Manifold.OrientedFrameBundle.rotatedVec p i j z`: the vectors of the turned frame.
* `Manifold.OrientedFrameBundle.rotationLoop p i j h`: the closed curve of frames obtained from
  `p` by turning the plane of its `i`-th and `j`-th vectors once around.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

namespace OrientedFrameBundle

variable {o : Orientation I M}

/-- The vectors obtained from the frame `p` by turning the plane of its `i`-th and `j`-th
vectors by the point `z` of the unit circle, from the `i`-th towards the `j`-th vector: the
`i`-th vector becomes `(Re z) v_i + (Im z) v_j`, the `j`-th becomes `-(Im z) v_i + (Re z) v_j`,
and the others stay. -/
def rotatedVec (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (z : Circle)
    (k : Fin (finrank ℝ E)) : TangentSpace I p.1.1 :=
  if k = i then (z : ℂ).re • vec p i + (z : ℂ).im • vec p j
  else if k = j then -(z : ℂ).im • vec p i + (z : ℂ).re • vec p j
  else vec p k

/-- The rotated vectors again form a positively oriented frame at the same point. -/
theorem rotatedVec_mem (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (z : Circle) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1.1),
      b.orientation = o.toFun p.1.1 ∧
        ∀ k, (⟨p.1.1, rotatedVec p i j z k⟩ : TangentBundle I M) = ⟨p.1.1, b k⟩ := by
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ k, vec p k = b k := fun k => by
    have h1 := hv k
    change (p.1.2 k).2 = b k
    rw [h1]
  refine ⟨b.map (PlaneRotation.toLinearEquiv b i j h z), ?_, fun k => ?_⟩
  · rw [PlaneRotation.orientation_map_toLinearEquiv]
    exact hb
  · congr 1
    rw [Basis.map_apply]
    unfold rotatedVec
    split_ifs with h1 h2
    · subst h1
      rw [hvec, hvec]
      exact (PlaneRotation.toLinearEquiv_apply_left b k j h z).symm
    · subst h2
      rw [hvec, hvec]
      exact (PlaneRotation.toLinearEquiv_apply_right b i k h z).symm
    · rw [hvec]
      exact (PlaneRotation.toLinearEquiv_apply_of_ne b i j h z h1 h2).symm

/-- The **rotation loop** of the frame `p` in the plane of its `i`-th and `j`-th vectors
(`i ≠ j`): the closed curve `z ↦ p_z` in the fibre of the oriented frame bundle through `p`,
where `p_z` is the frame at the same point with `i`-th vector `(Re z) v_i + (Im z) v_j`, `j`-th
vector `-(Im z) v_i + (Re z) v_j` and the other vectors those of `p`.  It starts at `p` for
`z = 1` and turns the plane once around. -/
def rotationLoop (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    C(Circle, OrientedFrameBundle o) where
  toFun z := ⟨(p.1.1, fun k => ⟨p.1.1, rotatedVec p i j z k⟩), rotatedVec_mem p i j h z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_const.prodMk (continuous_pi fun k => ?_)
    refine (FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) p.1.1).comp ?_
    have h1 : Continuous fun z : Circle => (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have h2 : Continuous fun z : Circle => (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    unfold rotatedVec
    split_ifs
    · exact (h1.smul continuous_const).add (h2.smul continuous_const)
    · exact (h2.neg.smul continuous_const).add (h1.smul continuous_const)
    · exact continuous_const

/-- A rotation loop starts at the frame it is made from. -/
theorem rotationLoop_one (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    rotationLoop p i j h 1 = p := by
  obtain ⟨b, hb, hv⟩ := p.2
  apply Subtype.ext
  refine Prod.ext (rfl : p.1.1 = p.1.1) ?_
  funext k
  change (⟨p.1.1, rotatedVec p i j 1 k⟩ : TangentBundle I M) = p.1.2 k
  rw [hv k]
  congr 1
  unfold rotatedVec
  have hvec : ∀ l, vec p l = b l := fun l => by
    change (p.1.2 l).2 = b l
    rw [hv l]
  simp only [Circle.coe_one, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero,
    neg_zero, zero_add]
  split_ifs with h1 h2
  · rw [h1, hvec]
  · rw [h2, hvec]
  · rw [hvec]

/-- A rotation loop stays in the fibre over the base point of its frame. -/
theorem proj_rotationLoop (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (z : Circle) : proj (rotationLoop p i j h z) = proj p := rfl

end OrientedFrameBundle

end Manifold

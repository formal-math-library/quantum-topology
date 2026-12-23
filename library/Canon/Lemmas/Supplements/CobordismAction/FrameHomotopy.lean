/-
Paths of frames over the points of a tube.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

/-!
# Framings adapted to a tube

Over a point of a tube the framing of a picture is a path of `3 × 3` matrices that begins at the
derivative of the tube, whose height may rest, and has positive determinant afterwards.  Adding to
the third row a multiple of the direction of the strand makes it a path of frames from the beginning
on; the first two rows, which trivialise the normal bundle of the strands, and the end are kept.  So
the framing of a manifold can be moved, near the strands of a picture, to one that is the given
trivialisation in the normal directions, and the picture moves along.  Where the height does not
rest nothing need be added, and then the new framing is the derivative of the tube.

## Main definitions

* `Supplements.IsTubePath`: the conditions on the paths over the points of a tube.
* `Supplements.upright`: the path without degenerate frames.
* `Supplements.reframe c t₀ h`: the path `h` as read in the framing that has followed it from the
  end down to the time `t₀`.
-/

open Matrix unitInterval Topology

noncomputable section

namespace Supplements

section Inverse

/-- The inverses of a continuous family of regular matrices are continuous. -/
theorem continuous_inv_matrix {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : Continuous f) (h : ∀ x, (f x).det ≠ 0) : Continuous fun x => (f x)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hf.matrix_det.inv₀ h).smul hf.matrix_adjugate

/-- The paths of regular matrices. -/
def regularPaths : Set C(I, Matrix (Fin 3) (Fin 3) ℝ) :=
  {g | ∀ t, (g t).det ≠ 0}

/-- The paths of regular matrices form an open set. -/
theorem isOpen_regularPaths : IsOpen regularPaths := by
  have h : IsOpen {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} :=
    isOpen_ne.preimage continuous_id.matrix_det
  simpa [regularPaths, Set.MapsTo] using
    ContinuousMap.isOpen_setOfPred_mapsTo (X := I) isCompact_univ h

/-- The inverse of a path of regular matrices. -/
def inversePath (g : regularPaths) : C(I, Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨fun t => (g.1 t)⁻¹, continuous_inv_matrix g.1.continuous g.2⟩

/-- The inverse of a path of regular matrices is taken at every time. -/
theorem inverse_eq_inversePath (g : regularPaths) : Ring.inverse g.1 = inversePath g :=
  Ring.inverse_unit (⟨g.1, inversePath g,
    ContinuousMap.ext fun t => mul_nonsing_inv _ (g.2 t).isUnit,
    ContinuousMap.ext fun t => nonsing_inv_mul _ (g.2 t).isUnit⟩ :
      C(I, Matrix (Fin 3) (Fin 3) ℝ)ˣ)

/-- The inverse depends continuously on the path. -/
theorem continuousAt_inverse {g : C(I, Matrix (Fin 3) (Fin 3) ℝ)} (hg : g ∈ regularPaths) :
    ContinuousAt Ring.inverse g := by
  have : ContinuousOn Ring.inverse regularPaths := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (ContinuousMap.continuous_of_continuous_uncurry inversePath ?_).congr fun g =>
      (inverse_eq_inversePath g).symm
    exact continuous_inv_matrix (f := fun p : regularPaths × I => p.1.1 p.2) (by fun_prop)
      fun p => p.1.2 p.2
  exact this.continuousAt (isOpen_regularPaths.mem_nhds hg)

end Inverse

section Strand

/-- The direction of the strand that the first two rows of a matrix trivialise. -/
def strandVector (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  A 0 ⨯₃ A 1

theorem continuous_strandVector : Continuous strandVector := continuous_pi fun i => by
  fin_cases i <;> simp only [strandVector, crossProduct] <;> simp <;> fun_prop

/-- A strand has a direction when its normal coordinates are submersive. -/
theorem strandVector_ne_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ w : Fin 3 → ℝ, ∃ v, (A *ᵥ v) 0 = w 0 ∧ (A *ᵥ v) 1 = w 1) : strandVector A ≠ 0 := by
  rw [strandVector, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  intro s t hst
  obtain ⟨v, h₀, h₁⟩ := h ![s, t, 0]
  have key : s * (A *ᵥ v) 0 + t * (A *ᵥ v) 1 = 0 := by
    have := congrArg (· ⬝ᵥ v) hst
    simpa [add_dotProduct, smul_dotProduct, mulVec] using this
  rw [h₀, h₁] at key
  exact mul_self_add_mul_self_eq_zero.1 key

/-- The direction of the strand completes the first two rows to a positive frame. -/
theorem det_updateRow_strandVector (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (A.updateRow 2 (strandVector A)).det = strandVector A ⬝ᵥ strandVector A := by
  simp [det_fin_three, strandVector, crossProduct, dotProduct, Fin.sum_univ_three, updateRow_apply]
  ring

/-- The matrix `A` with a multiple of the vector `v` added to its third row: the part of `v` that is
positive for `A`, times `c`. -/
def raise (c : ℝ) (v : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A.updateRow 2 (A 2 + (c * max (A.updateRow 2 v).det 0) • v)

/-- The determinant grows by a multiple of a square. -/
theorem det_raise (c : ℝ) (v : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (raise c v A).det = A.det + c * max (A.updateRow 2 v).det 0 ^ 2 := by
  rw [raise, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, sq, mul_assoc]
  rcases le_total (A.updateRow 2 v).det 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h]

/-- Nothing is added if the factor vanishes. -/
theorem raise_zero (v : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : raise 0 v A = A := by
  simp [raise]

theorem continuous_raise {X : Type*} [TopologicalSpace X] {c : X → ℝ} {v : X → Fin 3 → ℝ}
    {A : X → Matrix (Fin 3) (Fin 3) ℝ} (hc : Continuous c) (hv : Continuous v)
    (hA : Continuous A) : Continuous fun x => raise (c x) (v x) (A x) := by
  have h₁ := (continuous_apply 2).comp hA
  have h₂ := (hA.matrix_updateRow 2 hv).matrix_det
  exact hA.matrix_updateRow 2 (h₁.add ((hc.mul (h₂.max continuous_const)).smul hv))

end Strand

variable {c : I} {h : C(I, Matrix (Fin 3) (Fin 3) ℝ)}

/-- The conditions on a path of matrices over a point of a tube: the normal coordinates are
submersive at the beginning, and the determinant is positive afterwards, at the beginning too if
the number `c` vanishes. -/
structure IsTubePath (c : I) (h : C(I, Matrix (Fin 3) (Fin 3) ℝ)) : Prop where
  strandVector_ne_zero : strandVector (h 0) ≠ 0
  det_pos : ∀ t, 0 < t → 0 < (h t).det
  det_pos_of_eq : c = 0 → 0 < (h 0).det

/-- The path `h` with the direction of the strand at its beginning added to the third row, as far as
this direction is positive, with a factor that decreases from `c` to zero. -/
def upright (c : I) (h : C(I, Matrix (Fin 3) (Fin 3) ℝ)) : C(I, Matrix (Fin 3) (Fin 3) ℝ) where
  toFun t := raise (c * (1 - t)) (strandVector (h 0)) (h t)
  continuous_toFun := continuous_raise (by fun_prop) continuous_const h.continuous

/-- The path depends continuously on the given one. -/
theorem continuous_upright :
    Continuous fun p : I × C(I, Matrix (Fin 3) (Fin 3) ℝ) => upright p.1 p.2 :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| continuous_raise (by fun_prop)
    (continuous_strandVector.comp (by fun_prop)) (by fun_prop)

/-- The first two rows are kept. -/
theorem upright_apply_of_ne {i : Fin 3} (hi : i ≠ 2) (t : I) : upright c h t i = h t i :=
  updateRow_ne hi

/-- The end is kept. -/
theorem upright_one : upright c h 1 = h 1 := by
  simp [upright, raise_zero]

/-- Nothing is added with the factor zero. -/
theorem zero_upright : upright 0 h = h := by
  ext1 t
  simp [upright, raise_zero]

/-- The path `h` as read in the framing that has followed it, without degenerate frames, from its
end down to the time `t₀`. -/
def reframe (c t₀ : I) (h : C(I, Matrix (Fin 3) (Fin 3) ℝ)) : C(I, Matrix (Fin 3) (Fin 3) ℝ) :=
  h * Ring.inverse ((upright c h).comp ⟨fun t => max t t₀, by fun_prop⟩)

/-- A determinant that is positive afterwards is not negative at the beginning. -/
theorem det_nonneg_of_pos (hh : ∀ t, 0 < t → 0 < (h t).det) (t : I) : 0 ≤ (h t).det := by
  have hc : Continuous fun t => (h t).det := h.continuous.matrix_det
  have ht : t ∈ closure (Set.Ioi (0 : I)) := by
    rw [closure_Ioi' ⟨1, zero_lt_one⟩]
    exact unitInterval.nonneg'
  exact closure_minimal (fun s hs => (hh s hs).le) (isClosed_le continuous_const hc) ht

namespace IsTubePath

/-- **The frames are nowhere degenerate.** -/
theorem det_upright_pos (hh : IsTubePath c h) (t : I) : 0 < (upright c h t).det := by
  refine (det_raise _ _ _).symm ▸ ?_
  rcases eq_or_lt_of_le (show (0 : I) ≤ t from t.2.1) with rfl | ht
  · rw [det_updateRow_strandVector]
    have hp : 0 < strandVector (h 0) ⬝ᵥ strandVector (h 0) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.1 hh.strandVector_ne_zero))
    rw [max_eq_left hp.le]
    rcases eq_or_lt_of_le (show (0 : I) ≤ c from c.2.1) with rfl | hc
    · simpa using hh.det_pos_of_eq rfl
    · simpa using add_pos_of_nonneg_of_pos (det_nonneg_of_pos hh.det_pos 0)
        (mul_pos hc (pow_pos hp 2))
  · exact add_pos_of_pos_of_nonneg (hh.det_pos t ht)
      (mul_nonneg (mul_nonneg c.2.1 (sub_nonneg.2 t.2.2)) (sq_nonneg _))

/-- The frames are invertible. -/
theorem isUnit_det_upright (hh : IsTubePath c h) (t : I) : IsUnit (upright c h t).det :=
  (hh.det_upright_pos t).ne'.isUnit

/-- The part of the path of frames after the time `t₀` consists of regular matrices. -/
theorem mem_regularPaths (hh : IsTubePath c h) (t₀ : I) :
    (upright c h).comp ⟨fun t => max t t₀, by fun_prop⟩ ∈ regularPaths :=
  fun _ => (hh.det_upright_pos _).ne'

theorem reframe_apply (hh : IsTubePath c h) (t₀ t : I) :
    reframe c t₀ h t = h t * (upright c h (max t t₀))⁻¹ := by
  have := inverse_eq_inversePath ⟨_, hh.mem_regularPaths t₀⟩
  exact congrArg (h t * ·) (DFunLike.congr_fun this t)

/-- After the new framing the path is the given one. -/
theorem reframe_mul (hh : IsTubePath c h) (t₀ t : I) :
    reframe c t₀ h t * upright c h (max t t₀) = h t := by
  rw [hh.reframe_apply]
  exact nonsing_inv_mul_cancel_right _ _ (hh.isUnit_det_upright _)

/-- The path begins with the derivative of the tube as read in the new framing. -/
theorem reframe_zero_mul (hh : IsTubePath c h) (t₀ : I) :
    reframe c t₀ h 0 * upright c h t₀ = h 0 := by
  simpa [max_eq_right (unitInterval.nonneg' (t := t₀))] using hh.reframe_mul t₀ 0

/-- The determinants keep their signs. -/
theorem det_reframe_pos (hh : IsTubePath c h) (t₀ : I) {t : I} (ht : 0 < (h t).det) :
    0 < (reframe c t₀ h t).det := by
  have := congrArg det (hh.reframe_mul t₀ t)
  rw [det_mul] at this
  exact pos_of_mul_pos_left (this ▸ ht) (hh.det_upright_pos _).le

/-- The path ends at the identity. -/
theorem reframe_apply_one (hh : IsTubePath c h) (t₀ : I) : reframe c t₀ h 1 = 1 := by
  have := mul_nonsing_inv _ (hh.isUnit_det_upright 1)
  rw [upright_one] at this
  simpa [hh.reframe_apply, upright_one, max_eq_left (unitInterval.le_one' (t := t₀))] using this

/-- At the end of time nothing has changed if the given path ends at the identity. -/
theorem reframe_one (hh : IsTubePath c h) (h₁ : h 1 = 1) : reframe c 1 h = h := by
  ext1 t
  simp [hh.reframe_apply, max_eq_right (unitInterval.le_one' (t := t)), upright_one, h₁]

/-- The path in the new framing depends continuously on the given one and the time. -/
theorem continuousAt_reframe (hh : IsTubePath c h) (t₀ : I) :
    ContinuousAt (fun p : (I × I) × C(I, Matrix (Fin 3) (Fin 3) ℝ) => reframe p.1.1 p.1.2 p.2)
      ((c, t₀), h) := by
  have hc : Continuous fun p : (I × I) × C(I, Matrix (Fin 3) (Fin 3) ℝ) =>
      (upright p.1.1 p.2).comp ⟨fun t => max t p.1.2, by fun_prop⟩ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : ((I × I) × C(I, Matrix (Fin 3) (Fin 3) ℝ)) × I =>
      upright q.1.1.1 q.1.2 (max q.2 q.1.1.2)
    exact ContinuousEval.continuous_eval.comp <| (continuous_upright.comp (f := fun q :
      ((I × I) × C(I, Matrix (Fin 3) (Fin 3) ℝ)) × I => (q.1.1.1, q.1.2)) (by fun_prop)).prodMk
        (by fun_prop)
  exact continuousAt_snd.mul <| ContinuousAt.comp (g := Ring.inverse)
    (continuousAt_inverse (hh.mem_regularPaths t₀)) hc.continuousAt

/-- In the framing at time zero the normal coordinates are the first two coordinates, at every
time of the path. -/
theorem reframe_zero_apply_of_ne (hh : IsTubePath c h) {i : Fin 3} (hi : i ≠ 2) (t : I) :
    reframe c 0 h t i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i := by
  rw [← mul_nonsing_inv _ (hh.isUnit_det_upright t), mul_apply_eq_vecMul, upright_apply_of_ne hi,
    ← mul_apply_eq_vecMul]
  simp [hh.reframe_apply]

/-- If nothing is added the framing at time zero is the derivative of the tube. -/
theorem zero_reframe_zero (hh : IsTubePath 0 h) : reframe 0 0 h = 1 := by
  ext1 t
  have := mul_nonsing_inv _ (hh.isUnit_det_upright t)
  rw [zero_upright] at this
  simpa [hh.reframe_apply, max_eq_left (unitInterval.nonneg' (t := t)), zero_upright] using this

end IsTubePath

end Supplements

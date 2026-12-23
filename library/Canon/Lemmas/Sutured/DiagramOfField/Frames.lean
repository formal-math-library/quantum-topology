/-
Positive frames of an oriented 3-manifold with boundary read by determinants.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Sutured.Basic

/-!
# Positive frames by determinants

Three tangent vectors are a positive frame when their determinant in the preferred chart has the
sign of the orientation there.  So positivity is an open condition on continuous frames, and a
frame is changed by a matrix of positive determinant to a positive one.

## Main results

* `Sutured.isPositiveFrame_iff_det`
* `Sutured.eventually_isPositiveFrame`
* `Sutured.isPositiveFrame_combine_iff`
* `Sutured.isPositiveFrame_or_neg`
-/

open scoped Manifold ContDiff Topology
open Module Set Filter

noncomputable section

namespace Sutured

/-- The determinant of three vectors of the space in its standard basis. -/
def spaceDet (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v

/-- The standard basis indexed by the dimension. -/
def spaceBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The determinant is continuous. -/
theorem continuous_spaceDet : Continuous spaceDet := by
  unfold spaceDet
  simp only [Basis.det_apply]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  exact (PiLp.continuous_apply 2 _ i).comp (continuous_apply j)

/-- A linear map multiplies the determinant by its own. -/
theorem spaceDet_comp (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    spaceDet (fun i => A (v i)) = A.det * spaceDet v :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) v

/-- The determinant of a frame with the last two vectors combined. -/
theorem spaceDet_combine (u x y : EuclideanSpace ℝ (Fin 3)) (a b c d : ℝ) :
    spaceDet ![u, a • x + b • y, c • x + d • y] = (a * d - b * c) * spaceDet ![u, x, y] := by
  simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The determinant of three tangent vectors read in the preferred chart. -/
def frameDet {p : M} (v : Fin 3 → TangentSpace (𝓡∂ 3) p) : ℝ :=
  spaceDet v

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The determinant of a frame with the last two vectors combined. -/
theorem frameDet_combine {p : M} (u x y : TangentSpace (𝓡∂ 3) p) (a b c d : ℝ) :
    frameDet ![u, a • x + b • y, c • x + d • y] = (a * d - b * c) * frameDet ![u, x, y] :=
  spaceDet_combine u x y a b c d

/-- A frame is positive when its determinant has the sign of the orientation. -/
theorem isPositiveFrame_iff_det (p : M) (v : Fin 3 → TangentSpace (𝓡∂ 3) p) :
    IsPositiveFrame o p v ↔
      0 < o.sign spaceBasis.orientation p * frameDet v := by
  change IsPositiveFrame o p v ↔ 0 < o.sign spaceBasis.orientation p * spaceDet v
  let op : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := o.toFun p
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := v
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hdet : ∀ b : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3),
      (∀ i, b i = w (Fin.cast finrank_euclideanSpace_fin i)) → spaceBasis.det b = spaceDet w := by
    intro b hb
    rw [spaceBasis, Basis.det_reindex, spaceDet]
    congr 1
    funext i
    simp [hb]
  constructor
  · rintro ⟨b, hb, ho⟩
    have ho' : (show Basis _ ℝ (EuclideanSpace ℝ (Fin 3)) from b).orientation = op := ho
    have h : spaceBasis.det (show Basis _ ℝ (EuclideanSpace ℝ (Fin 3)) from b) = spaceDet w :=
      hdet _ hb
    rcases _root_.Orientation.eq_or_eq_neg op spaceBasis.orientation hcard with h1 | h1
    · rw [Manifold.Orientation.sign_of_eq h1, one_mul]
      exact h ▸ (spaceBasis.orientation_eq_iff_det_pos _).1 (h1.symm.trans ho'.symm)
    · have hne : op ≠ spaceBasis.orientation := h1 ▸ (Module.Ray.ne_neg_self _).symm
      rw [Manifold.Orientation.sign_of_ne hne, neg_one_mul, neg_pos]
      have hne' : spaceBasis.orientation ≠
          (show Basis _ ℝ (EuclideanSpace ℝ (Fin 3)) from b).orientation :=
        fun e => hne (ho'.symm.trans e.symm)
      refine lt_of_le_of_ne (not_lt.1 fun hp => hne'
        ((spaceBasis.orientation_eq_iff_det_pos _).2 (lt_of_lt_of_eq hp h.symm))) ?_
      exact fun e => (spaceBasis.isUnit_det _).ne_zero (h.trans e)
  · intro hpos
    have hne : spaceBasis.det (fun i => w (Fin.cast finrank_euclideanSpace_fin i)) ≠ 0 := by
      rw [hdet _ fun i => rfl]
      exact right_ne_zero_of_mul hpos.ne'
    obtain ⟨hli, hsp⟩ := spaceBasis.is_basis_iff_det.2 hne.isUnit
    set B := Basis.mk hli hsp.ge
    have hB : ∀ i, B i = w (Fin.cast finrank_euclideanSpace_fin i) := Basis.mk_apply _ _
    have h : spaceBasis.det B = spaceDet w := hdet _ hB
    refine ⟨B, hB, ?_⟩
    show B.orientation = op
    rcases _root_.Orientation.eq_or_eq_neg op spaceBasis.orientation hcard with h1 | h1
    · rw [Manifold.Orientation.sign_of_eq h1, one_mul] at hpos
      rw [h1]
      exact ((spaceBasis.orientation_eq_iff_det_pos _).2 (h.symm ▸ hpos)).symm
    · have hne' : op ≠ spaceBasis.orientation := h1 ▸ (Module.Ray.ne_neg_self _).symm
      rw [Manifold.Orientation.sign_of_ne hne'] at hpos
      rcases _root_.Orientation.eq_or_eq_neg B.orientation spaceBasis.orientation hcard with
        h2 | h2
      · have := (spaceBasis.orientation_eq_iff_det_pos _).1 h2.symm
        rw [h] at this
        linarith
      · exact h2.trans h1.symm

/-- Three vectors with a determinant different from zero are a positive frame or become one when
the last is reversed. -/
theorem isPositiveFrame_or_neg {p : M} {u x y : TangentSpace (𝓡∂ 3) p}
    (h : frameDet ![u, x, y] ≠ 0) :
    IsPositiveFrame o p ![u, x, y] ∨ IsPositiveFrame o p ![u, x, -y] := by
  simp only [isPositiveFrame_iff_det]
  have hs : o.sign spaceBasis.orientation p ≠ 0 := by
    unfold Manifold.Orientation.sign
    split_ifs <;> norm_num
  rcases lt_or_gt_of_ne (mul_ne_zero hs h) with h1 | h1
  · refine Or.inr ?_
    have h2 := frameDet_combine u x y 1 0 0 (-1)
    rw [one_smul, zero_smul, zero_smul, add_zero, zero_add, neg_one_smul] at h2
    refine lt_of_lt_of_eq ?_ (congrArg _ h2).symm
    linarith
  · exact Or.inl h1

/-- The last two vectors of a frame combined by a matrix keep positivity exactly when the matrix
has positive determinant, if they were positive. -/
theorem isPositiveFrame_combine_iff {p : M} {u x y : TangentSpace (𝓡∂ 3) p}
    (h : IsPositiveFrame o p ![u, x, y]) {a b c d : ℝ} :
    IsPositiveFrame o p ![u, a • x + b • y, c • x + d • y] ↔ 0 < a * d - b * c := by
  rw [isPositiveFrame_iff_det] at h ⊢
  rw [frameDet_combine, mul_left_comm]
  exact ⟨fun h' => (pos_iff_pos_of_mul_pos h').2 h, fun h' => mul_pos h' h⟩

/-- A frame of continuous vector fields which is positive at a point is positive near it. -/
theorem eventually_isPositiveFrame {S : Type*} [TopologicalSpace S] {π : S → M}
    {v : ∀ s, Fin 3 → TangentSpace (𝓡∂ 3) (π s)} {s₀ : S}
    (hv : ∀ i, ContinuousAt (fun s => (⟨π s, v s i⟩ : TangentBundle (𝓡∂ 3) M)) s₀)
    (h₀ : IsPositiveFrame o (π s₀) (v s₀)) : ∀ᶠ s in 𝓝 s₀, IsPositiveFrame o (π s) (v s) := by
  set q := π s₀
  have hπ : ContinuousAt π s₀ := ((FiberBundle.continuousAt_totalSpace _ _).1 (hv 0)).1
  set r : S → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun s i =>
    tangentCoordChange (𝓡∂ 3) (π s) q (π s) (v s i)
  have hr : ContinuousAt r s₀ :=
    continuousAt_pi.2 fun i => ((FiberBundle.continuousAt_totalSpace _ _).1 (hv i)).2
  have hr₀ : r s₀ = fun i => v s₀ i := funext fun i =>
    tangentCoordChange_self (mem_extChartAt_source q)
  have h0 := (isPositiveFrame_iff_det q (v s₀)).1 h₀
  have hsgn : ∀ x : M, o.sign spaceBasis.orientation x * o.sign spaceBasis.orientation x = 1 := by
    intro x
    unfold Manifold.Orientation.sign
    split_ifs <;> norm_num
  have h1 : ∀ᶠ s in 𝓝 s₀, 0 < o.sign spaceBasis.orientation q * spaceDet (r s) :=
    ((continuousAt_const.mul (continuous_spaceDet.continuousAt.comp hr)).eventually
      (lt_mem_nhds (show 0 < o.sign spaceBasis.orientation q * spaceDet (r s₀) by
        rw [hr₀]; exact h0)))
  have h2 : ∀ᶠ s in 𝓝 s₀, 0 < o.sign spaceBasis.orientation (π s) *
      o.sign spaceBasis.orientation q * (tangentCoordChange (𝓡∂ 3) (π s) q (π s)).det :=
    hπ.eventually (o.eventually_sign_mul_det_pos spaceBasis.orientation q)
  filter_upwards [h1, h2] with s hs1 hs2
  rw [isPositiveFrame_iff_det]
  rw [show spaceDet (r s) = _ from spaceDet_comp _ _] at hs1
  have h3 := hsgn q
  have h4 := mul_pos hs1 hs2
  have h5 : 0 < (tangentCoordChange (𝓡∂ 3) (π s) q (π s)).det ^ 2 *
      (o.sign spaceBasis.orientation (π s) *
        spaceDet (fun i => v s i)) := by
    refine lt_of_lt_of_eq h4 ?_
    linear_combination ((tangentCoordChange (𝓡∂ 3) (π s) q (π s)).det ^ 2 *
      o.sign spaceBasis.orientation (π s) *
        spaceDet (fun i => v s i)) * h3
  exact pos_of_mul_pos_right h5 (sq_nonneg _)

end Sutured

import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Spheres and balls as topological manifolds

The sphere is a closed topological manifold and the closed ball is a manifold with boundary, with
boundary the sphere.
-/

noncomputable section

namespace Canon

open Set Topology Metric WithLp Function

variable {n : ℕ}

/-- An interior point of a subset of `ℝⁿ` is an interior point of it as a manifold. -/
theorem mem_manifoldInterior_subtype {s : Set (EuclideanSpace ℝ (Fin n))} {x : s}
    (hx : x.val ∈ interior s) : x ∈ manifoldInterior n s := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨interior s, isOpen_interior⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let j : U → s := fun z ↦ ⟨z, interior_subset z.2⟩
  have hemb : IsEmbedding j :=
    IsEmbedding.subtypeVal.codRestrict s fun z ↦ interior_subset z.2
  have hj : IsOpenEmbedding j := ⟨hemb, by
    convert (U.isOpen.preimage continuous_subtype_val) using 1
    ext y
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩⟩
  refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans (U.openPartialHomeomorphSubtypeCoe this),
    ?_⟩
  simpa [j] using ⟨x.val, hx, rfl⟩

theorem isClosedTopologicalManifold_sphere :
    IsClosedTopologicalManifold n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  ⟨inferInstance, inferInstance, inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩

variable [NeZero n]

/-- The squared length of the coordinates after the first. -/
def tailNormSq (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ 2 - x 0 ^ 2

theorem tailNormSq_add_single (x : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    tailNormSq (x + EuclideanSpace.single 0 a) = tailNormSq x := by
  simp [tailNormSq, norm_add_sq_real, EuclideanSpace.inner_single_right]
  ring

/-- An involution of `ℝⁿ` exchanging the upper unit hemisphere and the hyperplane. -/
def flattenCap : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun x := x + EuclideanSpace.single 0 (√(1 - tailNormSq x) - 2 * x 0)
  invFun x := x + EuclideanSpace.single 0 (√(1 - tailNormSq x) - 2 * x 0)
  left_inv x := by
    simp only [tailNormSq_add_single]
    rw [add_assoc, ← PiLp.single_add]
    simp
    ring_nf
  right_inv x := by
    simp only [tailNormSq_add_single]
    rw [add_assoc, ← PiLp.single_add]
    simp
    ring_nf
  continuous_toFun := by
    simp only [tailNormSq]
    exact continuous_id.add ((PiLp.continuous_toLp 2 _).comp
      (continuous_single (A := fun _ : Fin n ↦ ℝ) 0 |>.comp (by fun_prop)))
  continuous_invFun := by
    simp only [tailNormSq]
    exact continuous_id.add ((PiLp.continuous_toLp 2 _).comp
      (continuous_single (A := fun _ : Fin n ↦ ℝ) 0 |>.comp (by fun_prop)))

theorem flattenCap_apply_zero (x : EuclideanSpace ℝ (Fin n)) :
    flattenCap x 0 = √(1 - tailNormSq x) - x 0 := by
  change (x + EuclideanSpace.single (0 : Fin n) (√(1 - tailNormSq x) - 2 * x 0) :
    EuclideanSpace ℝ (Fin n)) 0 = _
  simp
  ring

theorem tailNormSq_flattenCap (x : EuclideanSpace ℝ (Fin n)) :
    tailNormSq (flattenCap x) = tailNormSq x :=
  tailNormSq_add_single x _

theorem flattenCap_flattenCap (x : EuclideanSpace ℝ (Fin n)) : flattenCap (flattenCap x) = x :=
  flattenCap.left_inv x

/-- A chart of the closed unit ball near the point `e₀`. -/
theorem exists_cap_chart {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} (hx : 0 < x.val 0) :
    ∃ e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (EuclideanHalfSpace n),
      x ∈ e.source ∧ (‖x.val‖ = 1 → (e x).val 0 = 0) := by
  let U : TopologicalSpace.Opens (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨{y | 0 < y.val 0}, isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have hle (z : U) : z.1.1 0 ≤ √(1 - tailNormSq z.1.1) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖z.1.1‖ ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.1.2) 2
    rw [tailNormSq]; linarith
  let g : U → EuclideanHalfSpace n := fun z ↦
    ⟨flattenCap z.1.1, by rw [flattenCap_apply_zero]; linarith [hle z]⟩
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ((flattenCap (n := n)).isEmbedding.comp
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) :), ?_⟩
    have hopen : IsOpen {y : EuclideanHalfSpace n | y.val 0 < √(1 - tailNormSq y.val)} := by
      simp only [tailNormSq]
      exact isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_subtype_val)
        (((continuous_const.sub ((continuous_norm.pow 2).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).pow 2))).sqrt).comp
          continuous_subtype_val)
    convert hopen using 1
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have hz : 0 < z.1.1 0 := z.2
      change flattenCap z.1.1 0 < √(1 - tailNormSq (flattenCap z.1.1))
      rw [tailNormSq_flattenCap, flattenCap_apply_zero]
      linarith
    · intro hy
      have hy : y.val 0 < √(1 - tailNormSq y.val) := hy
      have h0 : flattenCap y.val 0 = √(1 - tailNormSq y.val) - y.val 0 := flattenCap_apply_zero _
      have hy0 : 0 ≤ y.val 0 := y.2
      have hball : flattenCap y.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
        have h1 : tailNormSq (flattenCap y.val) = tailNormSq y.val := tailNormSq_flattenCap _
        have hs : (√(1 - tailNormSq y.val)) ^ 2 = 1 - tailNormSq y.val :=
          Real.sq_sqrt (Real.sqrt_pos.1 (hy0.trans_lt hy)).le
        have h2 : flattenCap y.val 0 ^ 2 ≤ 1 - tailNormSq y.val :=
          hs ▸ pow_le_pow_left₀ (by linarith) (by linarith) 2
        simp only [tailNormSq] at h1 h2 ⊢
        linarith
      exact ⟨⟨⟨_, hball⟩, show 0 < flattenCap y.val 0 by linarith⟩,
        Subtype.ext (flattenCap_flattenCap _)⟩
  refine ⟨(U.openPartialHomeomorphSubtypeCoe this).symm.trans (hg.toOpenPartialHomeomorph g),
    ?_, fun h ↦ ?_⟩
  · simpa [U] using (hx : 0 < x.val 0)
  · have hinv : (U.openPartialHomeomorphSubtypeCoe this).symm x = ⟨x, hx⟩ :=
      U.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _ (x := (⟨x, hx⟩ : U))
    simp only [OpenPartialHomeomorph.trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
      hinv, g, flattenCap_apply_zero]
    simp [tailNormSq, h, hx.le]

/-- Every point of the closed unit ball has a half-space chart, taking the sphere to the
hyperplane. -/
theorem exists_closedBall_chart {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hx : ‖x.val‖ = 1) :
    ∃ e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (EuclideanHalfSpace n), x ∈ e.source ∧ (e x).val 0 = 0 := by
  let p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let L := Submodule.reflection (ℝ ∙ (x.val - p))ᗮ
  have hL : L x.val = p := Submodule.reflection_sub (by simp [p, hx])
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    L.toHomeomorph.subtype fun z ↦ by simp
  have h0 : 0 < (φ x).val 0 := by
    change 0 < L x.val 0
    simp [hL, p]
  obtain ⟨e, he, he0⟩ := exists_cap_chart h0
  refine ⟨φ.toOpenPartialHomeomorph.trans e, by simpa using he, ?_⟩
  simpa using he0 (show ‖L x.val‖ = 1 by simp [hx])

theorem isTopologicalManifoldWithBoundary_closedBall :
    IsTopologicalManifoldWithBoundary n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨inferInstance, inferInstance, fun x ↦ by
    rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h | h
    · exact exists_halfSpace_chart_of_mem_manifoldInterior (mem_manifoldInterior_subtype
        ((isOpen_ball.subset_interior_iff.2 ball_subset_closedBall)
          (mem_ball_zero_iff (a := x.val) |>.2 h)))
    · exact (exists_closedBall_chart h).imp fun _ he ↦ he.1⟩

/-- The boundary of the closed unit ball is the unit sphere. -/
theorem mem_manifoldBoundary_closedBall_iff
    {x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} :
    x ∈ manifoldBoundary n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ↔ ‖x.val‖ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with h' | h'
    · exact absurd (mem_manifoldInterior_subtype
        ((isOpen_ball.subset_interior_iff.2 ball_subset_closedBall)
          (mem_ball_zero_iff (a := x.val) |>.2 h'))) h
    · exact h'
  · exact isTopologicalManifoldWithBoundary_closedBall.mem_manifoldBoundary_iff.2
      (exists_closedBall_chart h)

end Canon

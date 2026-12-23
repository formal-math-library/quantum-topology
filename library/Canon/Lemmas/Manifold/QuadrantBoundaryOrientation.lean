import Canon.Geometry.Manifold.QuadrantBoundaryOrientation
import Canon.Lemmas.Checks.OpenClosed.CollarOrientation

/-!
# Boundary orientations and diffeomorphisms

Diffeomorphisms of manifolds with corners carry boundary orientations along.

## Main results

* `TangentOrientation.mfderiv_nonneg_of_forall`: a diffeomorphism carries inward vectors to inward
  vectors.
* `TangentOrientation.IsQuadrantBoundaryOrientation.diffeomorph_comp`: it carries boundary
  orientations along.
-/

open Set Filter Manifold Checks Module
open scoped ContDiff Topology

noncomputable section

namespace TangentOrientation

section Walls

variable {m : ℕ}

/-- From a point of the quadrant one can move a little along every vector that does not decrease
the vanishing coordinates. -/
theorem exists_add_smul_mem_range {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ range (𝓠 m))
    {v : EuclideanSpace ℝ (Fin m)} (hv : ∀ i, y i = 0 → 0 ≤ v i) :
    ∃ ε : ℝ, 0 < ε ∧ y + ε • v ∈ range (𝓠 m) := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ y i + ε * v i := by
    refine eventually_all.2 fun i => ?_
    rcases (mem_range_quadrant.1 hy i).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← h, zero_add]
      exact mul_nonneg (le_of_lt hε) (hv i h.symm)
    · have hc : ContinuousAt (fun ε : ℝ => y i + ε * v i) 0 := by fun_prop
      refine nhdsWithin_le_nhds ((hc.eventually (lt_mem_nhds ?_)).mono fun _ => le_of_lt)
      simpa using h
  obtain ⟨ε, hε, h0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, h0, mem_range_quadrant.2 fun i => by simpa using hε i⟩

variable {V V' : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanQuadrant m) V]
  [TopologicalSpace V'] [ChartedSpace (EuclideanQuadrant m) V']

/-- A diffeomorphism carries the tangent vectors that do not decrease the vanishing coordinates to
such vectors. -/
theorem mfderiv_nonneg_of_forall (φ : V ≃ₘ^∞⟮𝓠 m, 𝓠 m⟯ V') (p : V) {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i, (chartAt (EuclideanQuadrant m) p p).1 i = 0 → 0 ≤ v i) (i : Fin m)
    (hi : (chartAt (EuclideanQuadrant m) (φ p) (φ p)).1 i = 0) :
    0 ≤ EuclideanSpace.proj i (mfderiv (𝓠 m) (𝓠 m) φ p v) := by
  obtain ⟨ε, hε, h⟩ := exists_add_smul_mem_range (y := extChartAt (𝓠 m) p p) (mem_range_self _) hv
  have h1 := mfderiv_apply_nonneg (φ.mdifferentiable (by simp) p) hi h
  have h2 : mfderiv (𝓠 m) (𝓠 m) φ p (ε • v) = ε • mfderiv (𝓠 m) (𝓠 m) φ p v := map_smul _ _ _
  rw [h2] at h1
  exact nonneg_of_mul_nonneg_right (h1.trans_eq (map_smul (EuclideanSpace.proj (𝕜 := ℝ) i) ε _)) hε

/-- The converse of `mfderiv_nonneg_of_forall`. -/
theorem nonneg_of_mfderiv_nonneg (φ : V ≃ₘ^∞⟮𝓠 m, 𝓠 m⟯ V') (p : V) {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i, (chartAt (EuclideanQuadrant m) (φ p) (φ p)).1 i = 0 →
      0 ≤ EuclideanSpace.proj i (mfderiv (𝓠 m) (𝓠 m) φ p v)) (i : Fin m)
    (hi : (chartAt (EuclideanQuadrant m) p p).1 i = 0) : 0 ≤ v i := by
  have h1 := mfderiv_nonneg_of_forall φ.symm (φ p) hv i (by rwa [φ.symm_apply_apply])
  have h2 := mfderiv_comp (I := 𝓠 m) (I' := 𝓠 m) (I'' := 𝓠 m) p
    (φ.symm.mdifferentiable (by simp) (φ p)) (φ.mdifferentiable (by simp) p)
  rw [show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply, mfderiv_id] at h2
  exact h1.trans_eq (congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) (congrArg (fun L => L v) h2).symm)

end Walls

variable {m : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V V' X : Type*} [TopologicalSpace V]
  [ChartedSpace (EuclideanQuadrant (m + 1)) V] [IsManifold (𝓠 (m + 1)) 1 V] [TopologicalSpace V']
  [ChartedSpace (EuclideanQuadrant (m + 1)) V'] [IsManifold (𝓠 (m + 1)) 1 V'] [TopologicalSpace X]
  [ChartedSpace H X]

/-- **The boundary orientation is carried along by diffeomorphisms.** -/
theorem IsQuadrantBoundaryOrientation.diffeomorph_comp
    {o : TangentOrientation (𝓠 (m + 1)) V (m + 1)}
    {o' : TangentOrientation (𝓠 (m + 1)) V' (m + 1)} {ι : X → V}
    {τ : ∀ x : X, _root_.Orientation ℝ (TangentSpace I x) (Fin m)}
    (h : o.IsQuadrantBoundaryOrientation I ι τ) (hι : MDifferentiable I (𝓠 (m + 1)) ι)
    (φ : V ≃ₘ^∞⟮𝓠 (m + 1), 𝓠 (m + 1)⟯ V') (hφ : o.IsPreservedBy o' φ) :
    o'.IsQuadrantBoundaryOrientation I (φ ∘ ι) τ := by
  intro x c' e hc' hle' hlt'
  let A : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (φ.mfderivToContinuousLinearEquiv (by simp) (ι x)).toLinearEquiv
  have hA : ∀ v, A v = mfderiv (𝓠 (m + 1)) (𝓠 (m + 1)) φ (ι x) v := fun _ => rfl
  let c : Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))) := Basis.map c' A.symm
  have hc : ∀ i, c' i = A (c i) := fun i => (A.apply_symm_apply (c' i)).symm
  have hle : ∀ i, (chartAt (EuclideanQuadrant (m + 1)) (ι x) (ι x)).1 i = 0 →
      c (Fin.last m) i ≤ 0 := fun i hi => by
    have := nonneg_of_mfderiv_nonneg φ (ι x) (v := -c (Fin.last m)) (fun j hj => ?_) i hi
    · simpa using this
    · have h1 : A (-c (Fin.last m)) = -c' (Fin.last m) :=
        (map_neg A _).trans (congrArg Neg.neg (hc _).symm)
      rw [← hA, h1]
      exact neg_nonneg.2 (hle' j hj)
  refine Iff.trans (hφ (ι x) c c' hc).symm (h x c e (fun i => ?_) hle ?_)
  · refine A.injective ((hc _).symm.trans ((hc' i).trans ?_))
    have h2 := mfderiv_comp (I := I) (I' := 𝓠 (m + 1)) (I'' := 𝓠 (m + 1)) x
      (φ.mdifferentiable (by simp) (ι x)) (hι x)
    rw [h2]
    rfl
  · by_contra hcon
    push Not at hcon
    obtain ⟨j, hj, hlt⟩ := hlt'
    have h3 := mfderiv_nonneg_of_forall φ (ι x) (v := c (Fin.last m)) hcon j hj
    rw [← hA, ← hc] at h3
    exact absurd h3 (not_le.2 hlt)

end TangentOrientation

/-
The first Chern class of the plane field transverse to a vector field on a three-manifold.
-/
import Canon.Lemmas.FurtherNotions.DirectionClass.Basic
import Canon.Lemmas.SeibergWitten.PlaneField.ChernClass

/-!
# The first Chern class of the plane field transverse to a vector field

Let `u` be a field of nonzero vectors on a closed oriented three-manifold with a positive frame, in
which `u` points in the direction `n`. The oriented planes transverse to `u`, as a complex line
bundle, have the first Chern class `n^* μ - (-n)^* μ`.

## Main results

* `SeibergWitten.PlaneField.isChernClass_one_tangent`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Manifold Module Set
open scoped ContDiff
open Bundle hiding projection

noncomputable section

namespace SeibergWitten.PlaneField

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {e : Fin 3 → (x : M) → TangentSpace I x}
  {u : (x : M) → TangentSpace I x}
  {n : C(M, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  {J : ∀ x, V x →ₗ[ℝ] TangentSpace I x}

/-- A field without zeros is a positive multiple of its direction in a frame. -/
theorem exists_eq_smul_direction (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {x : M} (hx : u x ≠ 0) : ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, direction he u x i • e i x := by
  have h := Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (sum_sq_coeff_ne_zero he hx).symm)
  refine ⟨_, h, ?_⟩
  conv_lhs => rw [he.coeff_sum_eq u (mem_univ x)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, direction, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ h.ne']

/-- **The first Chern class of the plane field transverse to a vector field.**  Let the fibres of a
complex line bundle be planes of the tangent spaces of a closed oriented three-manifold, such that
`u`, `v` and `i v` are a positive basis for every vector `v ≠ 0`, and let `n` be the direction of
the field `u` in a positive frame. Then the first Chern class of the line bundle is
`n^* μ - (-n)^* μ`. -/
theorem isChernClass_one_tangent [CompactSpace M] [Nonempty M] [FiniteDimensional ℂ F]
    [VectorBundle ℂ F V] (hF : finrank ℂ F = 1)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (heo : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hn : ∀ x, ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, (n x).1 i • e i x)
    (hJ : Continuous fun v : TotalSpace F V => (⟨v.1, J v.1 v.2⟩ : TangentBundle I M))
    (hV : ∀ x (v : V x), v ≠ 0 → ∃ b : Basis (Fin 3) ℝ (TangentSpace I x),
      ⇑b = ![u x, J x v, J x (Complex.I • v)] ∧
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {c : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hc : ∀ m z, Submodule.Quotient.mk m = c → IsFundamentalCycle (sphereOrientation 2) z →
      Finsupp.linearCombination ℤ m.1 z = 1) :
    IsChernClass F V 1
      (singularCohomologyB.map ℤ ℤ 2 n c - singularCohomologyB.map ℤ ℤ 2 (antipode.comp n) c) := by
  have hj : Continuous fun v : TotalSpace F V => fun i => he.coeff i v.1 (J v.1 v.2) :=
    Continuous.comp (g := fun p : TangentBundle I M => fun i => he.coeff i p.1 p.2)
      (f := fun v : TotalSpace F V => (⟨v.1, J v.1 v.2⟩ : TangentBundle I M))
      (contMDiff_frame_coeff_totalSpace he).continuous hJ
  let j : C(TotalSpace F V, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun v => WithLp.toLp 2 fun i => he.coeff i v.1 (J v.1 v.2), (PiLp.continuous_toLp 2 _).comp hj⟩
  refine isChernClass_one (j := j) HasCountableCover.of_compactSpace hF (fun x => ⟨?_, ?_⟩) ?_ hc
  · intro v w
    ext i
    simp [j]
  · intro r v
    ext i
    simp [j]
  · intro x v hv
    obtain ⟨b, hb, hbo⟩ := hV x v hv
    obtain ⟨r, hr, hu⟩ := hn x
    have h1 : 0 < (he.toBasisAt (mem_univ x)).det b :=
      ((he.toBasisAt (mem_univ x)).orientation_eq_iff_det_pos b).1
        ((Orientation.reindex ℝ _ (finCongr finrank_euclideanSpace_fin.symm)).injective (by
          rw [← Basis.orientation_reindex, ← Basis.orientation_reindex, heo, hbo]))
    have h2 (w : TangentSpace I x) (i : Fin 3) :
        (he.toBasisAt (mem_univ x)).repr w i = he.coeff i x w :=
      (he.coeff_apply_of_mem (mem_univ x) (fun _ => w) i).symm
    have h3 (i : Fin 3) : he.coeff i x (u x) = r * (n x).1 i := by
      have := congrFun ((he.toBasisAt (mem_univ x)).repr_sum_self (n x).1) i
      simp only [IsLocalFrameOn.toBasisAt_coe] at this
      rw [← h2, hu, map_smul, Finsupp.smul_apply, this, smul_eq_mul]
    rw [hb, Basis.det_apply, Matrix.det_fin_three] at h1
    rw [det_eq, ← mul_pos_iff_of_pos_left hr]
    refine h1.trans_eq ?_
    simp [Basis.toMatrix_apply, h2, h3, j]
    ring

end SeibergWitten.PlaneField

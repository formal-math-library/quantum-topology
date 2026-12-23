/-
Every field of nonzero vectors on a three-manifold has a transverse complex line bundle.
-/
import Canon.Lemmas.SeibergWitten.PlaneField.Orthogonal
import Canon.Lemmas.SeibergWitten.PlaneField.Tangent

/-!
# The plane field transverse to a vector field

The oriented planes transverse to a field of nonzero vectors on an oriented three-manifold with a
frame form a complex line bundle.

## Main results

* `SeibergWitten.PlaneField.exists_transverse`.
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

/-- A combination of the vectors of a frame with continuous coefficients is continuous. -/
theorem continuous_frame_sum {X : Type} [TopologicalSpace X]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {p : X → M} (hp : Continuous p)
    {a : X → Fin 3 → ℝ} (ha : Continuous a) :
    Continuous fun x => (⟨p x, ∑ i, a x i • e i (p x)⟩ : TangentBundle I M) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hp.continuousAt, ?_⟩
  set t := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace I) (p x)
  have ht : p x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' (p x)
  have hx : p ⁻¹' t.baseSet ∈ nhds x :=
    hp.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds ht)
  have he' (i : Fin 3) : ContinuousAt (fun y => (t ⟨p y, e i (p y)⟩).2) x :=
    ContinuousAt.comp (g := fun y => (t ⟨y, e i y⟩).2) (f := p)
      ((Bundle.contMDiffAt_section (p x)).1
        (he.contMDiffAt isOpen_univ (mem_univ (p x)) i)).continuousAt hp.continuousAt
  have h : ContinuousAt (fun y => ∑ i, a y i • (t ⟨p y, e i (p y)⟩).2) x :=
    tendsto_finsetSum _ fun i _ => ((continuous_apply i).comp ha).continuousAt.smul (he' i)
  refine h.congr (Filter.eventually_of_mem hx fun y hy => ?_)
  change _ = (t.continuousLinearEquivAt ℝ (p y) hy) (∑ i, a y i • e i (p y))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

/-- **The planes transverse to a field of nonzero vectors form a complex line bundle.** -/
theorem exists_transverse (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (heo : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hn : ∀ x, ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, (n x).1 i • e i x) :
    ∃ J : ∀ x, (orthogonalCore n).Fiber x →ₗ[ℝ] TangentSpace I x,
      (Continuous fun v : TotalSpace ℂ (orthogonalCore n).Fiber =>
        (⟨v.1, J v.1 v.2⟩ : TangentBundle I M)) ∧
      ∀ x (v : (orthogonalCore n).Fiber x), v ≠ 0 → ∃ b : Basis (Fin 3) ℝ (TangentSpace I x),
        ⇑b = ![u x, J x v, J x (Complex.I • v)] ∧
          (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  let J (x : M) : (orthogonalCore n).Fiber x →ₗ[ℝ] TangentSpace I x :=
    ((he.toBasisAt (mem_univ x)).equivFun.symm.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap) ∘ₗ (isLinearMap_orthogonalMap n x).mk'
  have hJ (x : M) (v : (orthogonalCore n).Fiber x) :
      J x v = ∑ i, (orthogonalMap n ⟨x, v⟩) i • e i x := by
    refine ((he.toBasisAt (mem_univ x)).equivFun_symm_apply _).trans ?_
    simp only [IsLocalFrameOn.toBasisAt_coe]
    rfl
  refine ⟨J, ?_, fun x v hv => ?_⟩
  · refine (continuous_frame_sum he (FiberBundle.continuous_proj ℂ (orthogonalCore n).Fiber)
      ((PiLp.continuous_ofLp 2 _).comp (orthogonalMap n).continuous)).congr fun v => ?_
    rw [hJ]
    rfl
  · obtain ⟨r, hr, hu⟩ := hn x
    have hB (a : Fin 3 → ℝ) (i : Fin 3) :
        (he.toBasisAt (mem_univ x)).repr (∑ i, a i • e i x) i = a i := by
      have := congrFun ((he.toBasisAt (mem_univ x)).repr_sum_self a) i
      simpa only [IsLocalFrameOn.toBasisAt_coe] using this
    have hB₁ (i : Fin 3) : (he.toBasisAt (mem_univ x)).repr (u x) i = r * (n x).1 i := by
      rw [hu, map_smul, Finsupp.smul_apply, hB, smul_eq_mul]
    have hB₂ (v : (orthogonalCore n).Fiber x) (i : Fin 3) :
        (he.toBasisAt (mem_univ x)).repr (J x v) i = orthogonalMap n ⟨x, v⟩ i := by
      rw [hJ, hB]
    have h1 : 0 < (he.toBasisAt (mem_univ x)).det ![u x, J x v, J x (Complex.I • v)] := by
      refine (mul_pos hr (det_orthogonalMap_pos n x v hv)).trans_eq ?_
      rw [Basis.det_apply, Matrix.det_fin_three, det_eq]
      simp [Basis.toMatrix_apply, hB₁, hB₂]
      ring
    obtain ⟨h2, h3⟩ := (he.toBasisAt (mem_univ x)).is_basis_iff_det.2 (isUnit_iff_ne_zero.2 h1.ne')
    refine ⟨Basis.mk h2 h3.ge, Basis.coe_mk _ _, ?_⟩
    rw [← heo, Basis.orientation_reindex, Basis.orientation_reindex, eq_comm]
    refine congrArg _ (((he.toBasisAt (mem_univ x)).orientation_eq_iff_det_pos _).2 ?_)
    rwa [Basis.coe_mk]

end SeibergWitten.PlaneField

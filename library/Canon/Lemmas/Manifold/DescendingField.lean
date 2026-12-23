/-
A vector field along which a smooth function decreases and which points into the manifold.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Transition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Descending vector fields that point inward

Let `r ≥ 0` be a smooth function on a manifold with boundary which at each point outside its zero
set decreases along some tangent vector, an inward one at boundary points.  Then it decreases along
one smooth field, which points inward at the boundary and vanishes on the zero set of `r`.  In a
chart the field is a combination of the coordinate fields whose coefficients are made of the
derivatives of `r` along them, so nothing has to be chosen near the zero set.

## Main results

* `Manifold.exists_descendingField`.
-/

open Set Bundle Manifold.BoundaryChartChange
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (D : V →ₗ[ℝ] ℝ) (F : Fin n → V) (y : ℝ)

/-- The combination of the vectors `F i` with coefficients made of their images under the linear
form `D` and of the distance `y` from the boundary. -/
def descent : V :=
  (∑ i, (if i = 0 then y else 1) ^ 2 * D (F i) ^ 2 + expNegInvGlue (-D (F 0))) • F 0 -
    (1 + D (F 0) ^ 2) • ∑ i, ((if i = 0 then y else 1) ^ 2 * D (F i)) • F i

variable {D F y}

/-- The linear form is negative on the vector, unless it vanishes on the vectors `F i` or is
positive on the first one alone and `y` is zero. -/
theorem apply_descent_neg
    (h : 0 < ∑ i, (if i = 0 then y else 1) ^ 2 * D (F i) ^ 2 ∨ D (F 0) < 0) :
    D (descent D F y) < 0 := by
  have hs : D (∑ i, ((if i = 0 then y else 1) ^ 2 * D (F i)) • F i) =
      ∑ i, (if i = 0 then y else 1) ^ 2 * D (F i) ^ 2 := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hB : 0 ≤ ∑ i, (if i = 0 then y else 1) ^ 2 * D (F i) ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  rw [descent, map_sub, map_smul, map_smul, hs, smul_eq_mul, smul_eq_mul]
  set B := ∑ i, (if i = 0 then y else 1) ^ 2 * D (F i) ^ 2
  set a := D (F 0)
  have ha : a - 1 - a ^ 2 < 0 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have hψ : expNegInvGlue (-a) * a ≤ 0 := by
    rcases le_total a 0 with h0 | h0
    · exact mul_nonpos_of_nonneg_of_nonpos (expNegInvGlue.nonneg _) h0
    · rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h0), zero_mul]
  have e : (B + expNegInvGlue (-a)) * a - (1 + a ^ 2) * B =
      B * (a - 1 - a ^ 2) + expNegInvGlue (-a) * a := by ring
  rw [e]
  rcases h with h | h
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h ha) hψ
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hB ha.le)
      (mul_neg_of_pos_of_neg (expNegInvGlue.pos_of_pos (neg_pos.2 h)) h)

/-- At the boundary the vector points to the same side as `F 0`. -/
theorem apply_descent_pos {ℓ : V →ₗ[ℝ] ℝ} (h0 : 0 < ℓ (F 0)) (hi : ∀ i, i ≠ 0 → ℓ (F i) = 0)
    (h : 0 < ∑ i, (if i = 0 then (0 : ℝ) else 1) ^ 2 * D (F i) ^ 2 ∨ D (F 0) < 0) :
    0 < ℓ (descent D F 0) := by
  have hs : ℓ (∑ i, ((if i = 0 then (0 : ℝ) else 1) ^ 2 * D (F i)) • F i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases h : i = 0
    · simp [h]
    · rw [hi i h, mul_zero]
  have hB : 0 ≤ ∑ i, (if i = 0 then (0 : ℝ) else 1) ^ 2 * D (F i) ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  rw [descent, map_sub, map_smul, map_smul, hs, smul_zero, sub_zero, smul_eq_mul]
  refine mul_pos ?_ h0
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg h (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos hB (expNegInvGlue.pos_of_pos (neg_pos.2 h))

end Algebra

variable {x₀ x : M}

variable [IsManifold (𝓡∂ n) ∞ M]

/-- The coordinate fields of the chart at `x₀`. -/
def localChartFrame (x₀ : M) (i : Fin n) (x : M) : TangentSpace (𝓡∂ n) x :=
  (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) x₀).localFrame
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i x

theorem localChartFrame_eq (hx : x ∈ (chartAt (EuclideanHalfSpace n) x₀).source) (i : Fin n) :
    localChartFrame x₀ i x = tangentCoordChange (𝓡∂ n) x₀ x x (EuclideanSpace.single i 1) := by
  have h₁ := congrArg (fun f => f (EuclideanSpace.single i (1 : ℝ)))
    (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡∂ n) hx)
  rw [localChartFrame, Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  refine Eq.trans ?_ h₁
  simp only [Trivialization.basisAt, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  exact (Trivialization.symmL_apply (R := ℝ) _ hx _).symm

/-- Near every point there is a field of the kind wanted. -/
theorem exists_local_descendingField {r : M → ℝ} (hr : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r)
    (h : ∀ x, r x ≠ 0 → ∃ v : TangentSpace (𝓡∂ n) x, mvfderiv (𝓡∂ n) r x v < 0 ∧
      (x ∈ (𝓡∂ n).boundary M → 0 < @id (EuclideanSpace ℝ (Fin n)) v 0)) (x₀ : M) :
    ∃ w : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ n) M))
        (chartAt (EuclideanHalfSpace n) x₀).source ∧
      ∀ x ∈ (chartAt (EuclideanHalfSpace n) x₀).source, r x ≠ 0 →
        mvfderiv (𝓡∂ n) r x (w x) < 0 ∧
          (x ∈ (𝓡∂ n).boundary M → 0 < @id (EuclideanSpace ℝ (Fin n)) (w x) 0) := by
  refine ⟨fun x => descent (mvfderiv (𝓡∂ n) r x).toLinearMap (fun i => localChartFrame x₀ i x)
    (extChartAt (𝓡∂ n) x₀ x 0), ?_, fun x hx hrx => ?_⟩
  · have hF (i : Fin n) : ContMDiffOn (𝓡∂ n) (𝓡∂ n).tangent ∞
        (fun x => (⟨x, localChartFrame x₀ i x⟩ : TangentBundle (𝓡∂ n) M))
        (chartAt (EuclideanHalfSpace n) x₀).source :=
      (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n))
        x₀).contMDiffOn_localFrame_baseSet (n := ∞) _ i
    have hD (i : Fin n) : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞
        (fun x => mvfderiv (𝓡∂ n) r x (localChartFrame x₀ i x))
        (chartAt (EuclideanHalfSpace n) x₀).source :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn
        ((hr.contMDiff_tangentMap le_rfl).comp_contMDiffOn (hF i))
    have hy : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (fun x => extChartAt (𝓡∂ n) x₀ x 0)
        (chartAt (EuclideanHalfSpace n) x₀).source :=
      (EuclideanSpace.proj (0 : Fin n) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
    have hc (i : Fin n) : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, ℝ) ∞
        (fun x => (if i = 0 then extChartAt (𝓡∂ n) x₀ x 0 else 1) ^ 2)
        (chartAt (EuclideanHalfSpace n) x₀).source := by
      split_ifs
      · exact hy.pow 2
      · exact contMDiffOn_const
    refine ContMDiffOn.sub_section (ContMDiffOn.smul_section ?_ (hF 0))
      (ContMDiffOn.smul_section (contMDiffOn_const.add ((hD 0).pow 2))
        (ContMDiffOn.sum_section fun i _ => ((hc i).mul (hD i)).smul_section (hF i)))
    exact (contMDiffOn_finsetSum fun i _ => (hc i).mul ((hD i).pow 2)).add
      (expNegInvGlue.contDiff.contMDiff.comp_contMDiffOn (hD 0).neg)
  · have hy : x ∈ (𝓡∂ n).boundary M ↔ extChartAt (𝓡∂ n) x₀ x 0 = 0 :=
      mem_boundary_iff_chart_eq_zero hx
    have hsrc := mem_chart_source (EuclideanHalfSpace n) x
    have hpos : 0 < ∑ i, (if i = 0 then extChartAt (𝓡∂ n) x₀ x 0 else 1) ^ 2 *
          mvfderiv (𝓡∂ n) r x (localChartFrame x₀ i x) ^ 2 ∨
        mvfderiv (𝓡∂ n) r x (localChartFrame x₀ 0 x) < 0 := by
      obtain ⟨v, hv, hv0⟩ := h x hrx
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      obtain ⟨h1, h2⟩ := hcon
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1
        (h1.antisymm (Finset.sum_nonneg fun i _ => by positivity))
      -- the vector in the coordinates of the chart
      set c := tangentCoordChange (𝓡∂ n) x x₀ x v with hc
      have hvc : v = ∑ i, c i • localChartFrame x₀ i x := by
        have h4 : tangentCoordChange (𝓡∂ n) x₀ x x c = v :=
          (tangentCoordChange_comp (by simp [hx])).trans (tangentCoordChange_self (by simp))
        have h5 : c = ∑ i, c i • EuclideanSpace.single i (1 : ℝ) := by
          simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr c).symm
        refine h4.symm.trans ((congrArg _ h5).trans ?_)
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul, localChartFrame_eq hx]
          rfl
      have hDv : mvfderiv (𝓡∂ n) r x v = c 0 * mvfderiv (𝓡∂ n) r x (localChartFrame x₀ 0 x) := by
        rw [hvc, map_sum, Finset.sum_eq_single 0]
        · rw [map_smul, smul_eq_mul]
        · intro i _ hi
          have := h3 i (Finset.mem_univ i)
          rw [if_neg hi, one_pow, one_mul, sq_eq_zero_iff] at this
          rw [map_smul, this, smul_zero]
        · exact fun h => absurd (Finset.mem_univ 0) h
      have h4 := h3 0 (Finset.mem_univ 0)
      rw [if_pos rfl, mul_eq_zero, sq_eq_zero_iff, sq_eq_zero_iff] at h4
      rcases h4 with h4 | h4
      · have h5 : 0 ≤ c 0 := tangentCoordChange_apply_zero_nonneg hsrc hx (hy.2 h4)
          (hv0 (hy.2 h4)).le
        exact absurd hv (not_lt.2 (hDv ▸ mul_nonneg h5 h2))
      · rw [h4, mul_zero] at hDv
        exact hv.ne hDv
    refine ⟨apply_descent_neg hpos, fun hb => ?_⟩
    let ℓ : TangentSpace (𝓡∂ n) x →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap
    have h0 : 0 < ℓ (localChartFrame x₀ 0 x) := by
      rw [localChartFrame_eq hx]
      exact tangentCoordChange_single_zero_pos hx hsrc hb
    have hi (i : Fin n) (hi : i ≠ 0) : ℓ (localChartFrame x₀ i x) = 0 := by
      rw [localChartFrame_eq hx]
      exact tangentCoordChange_apply_zero_eq_zero hx hsrc hb (by simp [hi.symm])
    rw [hy.1 hb] at hpos
    show 0 < ℓ (descent (mvfderiv (𝓡∂ n) r x).toLinearMap (fun i => localChartFrame x₀ i x)
      (extChartAt (𝓡∂ n) x₀ x 0))
    rw [hy.1 hb]
    exact apply_descent_pos h0 hi hpos

/-- **Descending fields.**  Let `r ≥ 0` be smooth and let it decrease, at each point outside its
zero set, along some tangent vector, an inward one at boundary points.  Then it does so along one
smooth field, which vanishes where `r` does. -/
theorem exists_descendingField [T2Space M] [SigmaCompactSpace M] {r : M → ℝ}
    (hr : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r) (hr0 : ∀ x, 0 ≤ r x)
    (h : ∀ x, r x ≠ 0 → ∃ v : TangentSpace (𝓡∂ n) x, mvfderiv (𝓡∂ n) r x v < 0 ∧
      (x ∈ (𝓡∂ n).boundary M → 0 < @id (EuclideanSpace ℝ (Fin n)) v 0)) :
    ∃ u : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ n) M)) ∧
      (∀ x, r x = 0 → u x = 0) ∧
      ∀ x, r x ≠ 0 → mvfderiv (𝓡∂ n) r x (u x) < 0 ∧
        (x ∈ (𝓡∂ n).boundary M → 0 < @id (EuclideanSpace ℝ (Fin n)) (u x) 0) := by
  have hconv (x : M) : Convex ℝ {v : TangentSpace (𝓡∂ n) x | r x ≠ 0 →
      mvfderiv (𝓡∂ n) r x v < 0 ∧
        (x ∈ (𝓡∂ n).boundary M → 0 < @id (EuclideanSpace ℝ (Fin n)) v 0)} := by
    intro v hv w hw a b ha hb hab hx
    refine ⟨convex_halfSpace_lt (mvfderiv (𝓡∂ n) r x).toLinearMap.isLinear 0 (hv hx).1 (hw hx).1
      ha hb hab, fun hx' => ?_⟩
    exact convex_halfSpace_gt (E := EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap.isLinear 0
      ((hv hx).2 hx') ((hw hx).2 hx') ha hb hab
  obtain ⟨w, hw⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ n) (n := ⊤)
    (F_fiber := EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n) (M := M)) _ hconv fun x₀ => by
      obtain ⟨w, hw, hx⟩ := exists_local_descendingField hr h x₀
      exact ⟨_, chart_source_mem_nhds _ x₀, w, hw, hx⟩
  refine ⟨fun x => r x • w x, hr.smul_section w.contMDiff, fun x hx => by simp [hx],
    fun x hx => ?_⟩
  have hpos := (hr0 x).lt_of_ne' hx
  refine ⟨?_, fun hb => ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hpos (hw x hx).1
  · exact mul_pos hpos ((hw x hx).2 hb)

end Manifold

end

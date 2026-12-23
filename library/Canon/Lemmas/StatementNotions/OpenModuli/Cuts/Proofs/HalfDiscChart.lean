/-
Half-disc charts of a surface at points of its boundary.
-/
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.SphereBall

/-!
# Half-disc charts

The half-plane with coordinates, its affine maps, and charts of a surface at points of the boundary
on the half-disc of radius `2`.

## Main results

* `StatementNotions.OpenModuli.isLocalDiffeomorphAt_flat`
* `StatementNotions.OpenModuli.isLocalDiffeomorph_affine`
* `StatementNotions.OpenModuli.exists_halfDisc_chart`
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The point of the half-plane with given coordinates. -/
def flat (x : ℝ × ℝ) : EuclideanHalfSpace 2 := (𝓡∂ 2).symm !₂[x.1, x.2]

theorem val_flat {x : ℝ × ℝ} (hx : 0 ≤ x.1) : (flat x).1 = !₂[x.1, x.2] := HalfSpace.val_symm hx

theorem flat_coordinates (y : EuclideanHalfSpace 2) : flat (y.1 0, y.1 1) = y := by
  refine Subtype.ext ((val_flat (x := (_, _)) y.2).trans ?_)
  ext i
  fin_cases i <;> rfl

theorem contDiff_vec : ContDiff ℝ ∞ fun x : ℝ × ℝ => (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) :=
  (contDiff_piLp 2).2 <| Fin.forall_fin_two.2 ⟨contDiff_fst, contDiff_snd⟩

theorem contMDiff_coordinates : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞
    fun y : EuclideanHalfSpace 2 => (y.1 0, y.1 1) := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => (y 0, y 1) :=
    (contDiff_piLp_apply 2).prodMk (contDiff_piLp_apply 2)
  exact h.contMDiff.comp (𝓡∂ 2).contMDiff

/-- Coordinates are a chart of the half-plane away from the boundary. -/
theorem isLocalDiffeomorphAt_flat {x : ℝ × ℝ} (hx : 0 < x.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ flat x :=
  ⟨{  toFun := flat
      invFun := fun y => (y.1 0, y.1 1)
      source := {x | 0 < x.1}
      target := {y | 0 < y.1 0}
      map_source' := fun x hx => by
        show 0 < (flat x).1 0
        rwa [val_flat (le_of_lt hx)]
      map_target' := fun _ hy => hy
      left_inv' := fun x hx => by rw [val_flat (le_of_lt hx)]; rfl
      right_inv' := fun y _ => flat_coordinates y
      open_source := isOpen_lt continuous_const continuous_fst
      open_target := isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
      contMDiffOn_toFun := HalfSpace.contMDiffOn_symm_comp contDiff_vec.contMDiff.contMDiffOn
        fun x hx => le_of_lt hx
      contMDiffOn_invFun := contMDiff_coordinates.contMDiffOn }, hx, fun _ _ => rfl⟩

/-- The affine map of the half-plane that multiplies the coordinates and moves the second. -/
def affine (a b c : ℝ) (y : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  flat (a * y.1 0, b * y.1 1 + c)

theorem val_affine {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) (y : EuclideanHalfSpace 2) :
    (affine a b c y).1 = !₂[a * y.1 0, b * y.1 1 + c] := val_flat (mul_nonneg ha y.2)

theorem contMDiff_affine {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (affine a b c) := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ => (a * x.1, b * x.2 + c) := by fun_prop
  exact HalfSpace.contMDiff_symm_comp
    ((contDiff_vec.comp h).contMDiff.comp contMDiff_coordinates) fun y => mul_nonneg ha y.2

theorem affine_affine {a a' b b' c c' : ℝ} (ha : 0 ≤ a) (h1 : a' * a = 1) (h2 : b' * b = 1)
    (h3 : b' * c + c' = 0) (y : EuclideanHalfSpace 2) : affine a' b' c' (affine a b c y) = y := by
  refine .trans (congrArg flat ?_) (flat_coordinates y)
  rw [val_affine ha]
  refine Prod.ext ?_ ?_
  · show a' * (a * y.1 0) = y.1 0
    linear_combination y.1 0 * h1
  · show b' * (b * y.1 1 + c) + c' = y.1 1
    linear_combination y.1 1 * h2 + h3

theorem isLocalDiffeomorph_affine {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (c : ℝ) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (affine a b c) := by
  let d : EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 :=
    { toFun := affine a b c
      invFun := affine a⁻¹ b⁻¹ (-(b⁻¹ * c))
      left_inv := affine_affine ha.le (inv_mul_cancel₀ ha.ne') (inv_mul_cancel₀ hb)
        (add_neg_cancel _)
      right_inv := affine_affine (inv_pos.2 ha).le (mul_inv_cancel₀ ha.ne') (mul_inv_cancel₀ hb)
        (by field_simp; ring)
      contMDiff_toFun := contMDiff_affine ha.le b c
      contMDiff_invFun := contMDiff_affine (inv_pos.2 ha).le _ _ }
  exact d.isLocalDiffeomorph

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **Half-disc charts** at a point of the boundary, in a given neighbourhood. -/
theorem exists_halfDisc_chart {q : S} (hq : q ∈ (𝓡∂ 2).boundary S) {W : Set S} (hW : W ∈ 𝓝 q) :
    ∃ T : EuclideanHalfSpace 2 → S, T 0 = q ∧
      (∀ y, ‖y.1‖ < 2 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ T y) ∧
      InjOn T {y | ‖y.1‖ < 2} ∧ MapsTo T {y | ‖y.1‖ < 2} W := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have hqe : q ∈ e.source := mem_chart_source _ q
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S := IsManifold.chart_mem_maximalAtlas q
  have h0 : (e q).1 0 = 0 := HalfSpace.mem_boundary_iff.1 <|
    ((isLocalDiffeomorphAt_chart_symm he (e.map_source hqe)).isBoundaryPoint_iff (by simp)).2
      ((e.left_inv hqe).symm ▸ hq)
  obtain ⟨ε, hε, h⟩ : ∃ ε > 0, ∀ z : EuclideanHalfSpace 2, ‖z.1 - (e q).1‖ < ε →
      z ∈ e.target ∧ e.symm z ∈ W := by
    have h1 : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e q) := inter_mem
      (e.open_target.mem_nhds (e.map_source hqe)) ((e.tendsto_symm hqe) hW)
    obtain ⟨u, hu, h2⟩ := (mem_nhds_induced _ _ _).1 h1
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 hu
    exact ⟨ε, hε, fun z hz => h2 (h3 (mem_ball_iff_norm.2 hz))⟩
  have hv : ∀ y : EuclideanHalfSpace 2,
      (affine (ε / 2) (ε / 2) ((e q).1 1) y).1 - (e q).1 = (ε / 2) • y.1 := fun y => by
    rw [val_affine (half_pos hε).le]
    ext i
    fin_cases i
    · simp [h0]
    · simp
  have hm : ∀ y : EuclideanHalfSpace 2, ‖y.1‖ < 2 →
      affine (ε / 2) (ε / 2) ((e q).1 1) y ∈ e.target ∧
        e.symm (affine (ε / 2) (ε / 2) ((e q).1 1) y) ∈ W := fun y hy => h _ <| by
    rw [hv, norm_smul, Real.norm_of_nonneg (half_pos hε).le]
    nlinarith
  have hi : Function.Injective (affine (ε / 2) (ε / 2) ((e q).1 1)) := fun y z h => by
    have h1 := (hv y).symm.trans ((congrArg (fun a => a.1 - (e q).1) h).trans (hv z))
    exact Subtype.ext (smul_right_injective _ (half_pos hε).ne' h1)
  refine ⟨e.symm ∘ affine (ε / 2) (ε / 2) ((e q).1 1), ?_, fun y hy => ?_, fun y hy z hz h => ?_,
    fun y hy => (hm y hy).2⟩
  · have h1 : affine (ε / 2) (ε / 2) ((e q).1 1) 0 = e q := Subtype.ext <| by
      rw [← sub_eq_zero, hv]
      exact smul_zero _
    rw [Function.comp_apply, h1, e.left_inv hqe]
  · exact IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_affine (half_pos hε) (half_pos hε).ne' _ y)
      (hg := isLocalDiffeomorphAt_chart_symm he (hm y hy).1)
  · exact hi (e.symm.injOn (hm y hy).1 (hm z hz).1 h)

end StatementNotions.OpenModuli

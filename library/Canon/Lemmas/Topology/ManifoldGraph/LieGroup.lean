/-
The orientation of a Lie group by a left-invariant frame.
-/
import Canon.Topology.ManifoldGraph.Basic
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The orientation of a Lie group by a left-invariant frame

A real Lie group `G` is parallelisable: the left translates of a basis of the tangent space at
`1` form a frame of the tangent bundle.  The orientations of these bases form an orientation of
`G` in the sense of charts.

## Main definitions

* `ManifoldOrientation.leftFrame I g`: the left-invariant frame at `g`.
* `ManifoldOrientation.ofLieGroup I G`: the orientation of `G` by its left-invariant frame.
-/

noncomputable section

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace ManifoldOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]

variable (I) in
/-- The left-invariant frame of a Lie group `G` at `g`: the images of the vectors of a fixed
basis of the tangent space `T_1 G = E` under the derivative of the left translation
`h ↦ g * h`. -/
def leftFrame (g : G) : Fin (Module.finrank ℝ E) → E :=
  fun i => mfderiv I I (fun b => g * b) (1 : G) (Module.finBasis ℝ E i)

omit [FiniteDimensional ℝ E] in
/-- The derivative at `1` of the left translation by `g` has a left inverse, the derivative at
`g` of the left translation by `g⁻¹`. -/
theorem mfderiv_inv_mul_comp_mfderiv_mul (g : G) :
    (mfderiv I I (fun b => g⁻¹ * b) (g * 1)).comp (mfderiv I I (fun b => g * b) (1 : G)) =
      ContinuousLinearMap.id ℝ E := by
  have M : minSmoothness ℝ 3 ≠ 0 := lt_of_lt_of_le (by simp) le_minSmoothness |>.ne'
  have h := mfderiv_comp (I' := I) (1 : G)
    ((contMDiff_mul_left (I := I) (a := g⁻¹)).contMDiffAt.mdifferentiableAt M)
    ((contMDiff_mul_left (I := I) (a := g)).contMDiffAt.mdifferentiableAt M)
  have e : (fun b => g⁻¹ * b) ∘ (fun b => g * b) = id := by ext; simp
  rw [e, mfderiv_id] at h
  exact h.symm

/-- The determinant of the left-invariant frame in the fixed basis is not zero. -/
theorem det_leftFrame_ne_zero (g : G) : (Module.finBasis ℝ E).det (leftFrame I g) ≠ 0 := by
  let T : E →L[ℝ] E := mfderiv I I (fun b => g * b) (1 : G)
  let S : E →L[ℝ] E := mfderiv I I (fun b => g⁻¹ * b) (g * 1)
  have hST : S.comp T = ContinuousLinearMap.id ℝ E := mfderiv_inv_mul_comp_mfderiv_mul g
  have hT : leftFrame I g = (T : E →ₗ[ℝ] E) ∘ Module.finBasis ℝ E := rfl
  have hdet : LinearMap.det (S : E →ₗ[ℝ] E) * LinearMap.det (T : E →ₗ[ℝ] E) = 1 := by
    rw [← LinearMap.det_comp]
    have e : (S : E →ₗ[ℝ] E) ∘ₗ (T : E →ₗ[ℝ] E) = ((S.comp T : E →L[ℝ] E) : E →ₗ[ℝ] E) := rfl
    rw [e, hST, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rw [hT, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  exact right_ne_zero_of_mul_eq_one hdet

variable (I) in
/-- The left-invariant frame at `g`, as a basis of the tangent space `T_g G = E`. -/
def leftFrameBasis (g : G) : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank' (leftFrame I g)
    (((Module.finBasis ℝ E).is_basis_iff_det).2
      (Ne.isUnit (det_leftFrame_ne_zero (I := I) g))).1 (Fintype.card_fin _)

/-- The vectors of the basis `leftFrameBasis I g` are those of the frame. -/
theorem coe_leftFrameBasis (g : G) : ⇑(leftFrameBasis I g) = leftFrame I g :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- In the trivialisation of the tangent bundle at `x`, the left-invariant frame at `y` depends
continuously on `y` at `y = x`. -/
theorem continuousAt_leftFrame_trivializationAt (x : G) (i : Fin (Module.finrank ℝ E)) :
    ContinuousAt (fun y => (trivializationAt E (TangentSpace I) x
      (⟨y, (leftFrame I y i : E)⟩ : TangentBundle I G)).2) x := by
  have hV : Continuous fun y : G => (⟨y, (leftFrame I y i : E)⟩ : TangentBundle I G) :=
    (contMDiff_mulInvariantVectorField (I := I) (G := G) (Module.finBasis ℝ E i)).continuous
  have hmem : (⟨x, (leftFrame I x i : E)⟩ : TangentBundle I G) ∈
      (trivializationAt E (TangentSpace I) x).source := by
    rw [Trivialization.mem_source]
    exact mem_chart_source _ _
  have hT := ((trivializationAt E (TangentSpace I) x).continuousOn.continuousAt
    ((trivializationAt E (TangentSpace I) x).open_source.mem_nhds hmem)).comp
    (f := fun y : G => (⟨y, (leftFrame I y i : E)⟩ : TangentBundle I G)) (x := x)
    hV.continuousAt
  exact continuous_snd.continuousAt.comp hT

omit [FiniteDimensional ℝ E] in
/-- In the trivialisation of the tangent bundle at `x`, a tangent vector `v` at a point `y` of
the chart at `x` is its image under the derivative at `y` of the extended chart at `x`. -/
theorem trivializationAt_snd_eq_mfderiv (x y : G) (hy : y ∈ (chartAt H x).source) (v : E) :
    (trivializationAt E (TangentSpace I) x (⟨y, v⟩ : TangentBundle I G)).2 =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt E (TangentSpace I) x) hy v).symm

variable (I G) in
/-- The orientation of a Lie group by its left-invariant frame: at `g` it is the orientation of
the basis `leftFrameBasis I g` of the tangent space `T_g G`. -/
def ofLieGroup : ManifoldOrientation I G where
  toFun g := (leftFrameBasis I g).orientation
  eventually_det_pos x := by
    set Ψ : G → ℝ := fun y => (leftFrameBasis I x).det fun i =>
      (trivializationAt E (TangentSpace I) x (⟨y, (leftFrame I y i : E)⟩ : TangentBundle I G)).2
    have hΨ : ContinuousAt Ψ x := by
      have hd : Continuous fun v : Fin (Module.finrank ℝ E) → E =>
          (leftFrameBasis I x).det v := by
        have e : (fun v : Fin (Module.finrank ℝ E) → E => (leftFrameBasis I x).det v) =
            fun v => ((leftFrameBasis I x).toMatrix v).det :=
          funext fun v => (leftFrameBasis I x).det_apply v
        rw [e]
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        exact (LinearMap.continuous_of_finiteDimensional ((leftFrameBasis I x).coord i)).comp
          (continuous_apply j)
      exact hd.continuousAt.comp
        (continuousAt_pi.2 fun i => continuousAt_leftFrame_trivializationAt x i)
    have hx : Ψ x = 1 := by
      simp only [Ψ]
      rw [show (fun i => (trivializationAt E (TangentSpace I) x
          (⟨x, (leftFrame I x i : E)⟩ : TangentBundle I G)).2) = leftFrameBasis I x from ?_]
      · exact Module.Basis.det_self _
      · funext i
        rw [trivializationAt_snd_eq_mfderiv x x (mem_chart_source H x), mfderiv_extChartAt_self,
          coe_leftFrameBasis]
        rfl
    have hpos : ∀ᶠ y in 𝓝 x, 0 < Ψ y :=
      hΨ.eventually (lt_mem_nhds (by rw [hx]; exact one_pos))
    filter_upwards [hpos, (chartAt H x).open_source.mem_nhds (mem_chart_source H x)]
      with y hy hys b b' hb hb'
    set D : E →ₗ[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y : E →L[ℝ] E).toLinearMap
    have hΨy : Ψ y = LinearMap.det D * (leftFrameBasis I x).det (leftFrameBasis I y) := by
      simp only [Ψ]
      rw [show (fun i => (trivializationAt E (TangentSpace I) x
          (⟨y, (leftFrame I y i : E)⟩ : TangentBundle I G)).2) = D ∘ leftFrameBasis I y from ?_]
      · exact Module.Basis.det_comp _ _ _
      · funext i
        rw [trivializationAt_snd_eq_mfderiv x y hys, coe_leftFrameBasis]
        rfl
    have h1 : 0 < b.det (leftFrameBasis I x) := by
      rw [← Module.Basis.orientation_eq_iff_det_pos, hb]
    have h2 : 0 < (leftFrameBasis I y).det b' := by
      rw [← Module.Basis.orientation_eq_iff_det_pos, hb']
    have key : b.det (fun i => D (b' i)) =
        b.det (leftFrameBasis I x) * (Ψ y * (leftFrameBasis I y).det b') := by
      rw [show (fun i => D (b' i)) = D ∘ b' from rfl, Module.Basis.det_comp, hΨy,
        ← Module.Basis.det_mul_det b (leftFrameBasis I x) b',
        ← Module.Basis.det_mul_det (leftFrameBasis I x) (leftFrameBasis I y) b']
      ring
    exact key ▸ mul_pos h1 (mul_pos hy h2)

end ManifoldOrientation

/-
Flat space in linear charts.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Flat space in linear charts

Euclidean space without singular points is a bifold in any family of linear charts, and the flat
metric has the Gram matrix `Pᵀ P` in the chart of the matrix `P`.  The Jacobian of a change from
the chart of `P` to that of `Q` is `Q⁻¹ P`.

## Main results

* `InstantonWeb.FlatModel.jacobian_linearAtlas`: the Jacobians of the changes of charts.
-/

noncomputable section

namespace InstantonWeb.FlatModel

open scoped Manifold ContDiff Matrix Topology
open Set Filter

variable {n : ℕ} {ι : Type} [Nonempty ι]

/-- The linear chart with the matrix `P`. -/
def linearChart (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Coord n ≃L[ℝ] Coord n :=
  ContinuousLinearEquiv.unitsEquiv ℝ (Coord n)
    (Units.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) : _ →* _) P)

theorem linearChart_apply (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (x : Coord n) :
    linearChart P x = WithLp.toLp 2 (P.1 *ᵥ x.ofLp) := rfl

/-- Euclidean space in the linear charts with the matrices `P`. -/
def linearAtlas (P : ι → (Matrix (Fin n) (Fin n) ℝ)ˣ) : BifoldAtlas n (𝓡 n) (Coord n) ∅ where
  Index := ι
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart i := linearChart (P i)
  continuousOn_chart i := (linearChart (P i)).continuous.continuousOn
  isOpen_image i U hU _ := (linearChart (P i)).toHomeomorph.isOpenMap U hU
  chart_eq_iff i x _ y _ := by
    rw [(linearChart (P i)).injective.eq_iff]
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨Classical.arbitrary ι, _, mem_univ _, (linearChart _).apply_symm_apply p⟩
  contMDiffAt_chart i _ _ _ := (linearChart (P i)).contDiff.contMDiff.contMDiffAt
  bijective_mfderiv i x _ _ := by
    rw [mfderiv_eq_fderiv, (linearChart (P i)).fderiv]
    exact (linearChart (P i)).bijective
  exists_lift i j x _ y _ h := ⟨univ, (linearChart (P j)).symm ∘ linearChart (P i), isOpen_univ,
    mem_univ _, subset_rfl, (linearChart (P j)).injective (by simpa using h),
    fun _ _ => mem_univ _,
    ((linearChart (P j)).symm.contDiff.comp (linearChart (P i)).contDiff).contDiffOn,
    fun r _ => (linearChart (P j)).apply_symm_apply _⟩

/-- **The Jacobians of the changes of charts.** -/
theorem jacobian_linearAtlas {P : ι → (Matrix (Fin n) (Fin n) ℝ)ˣ} {i j : ι} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (h : (linearAtlas P).IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) :
    jacobian ψ r = ((P j)⁻¹ * P i : (Matrix (Fin n) (Fin n) ℝ)ˣ) := by
  have e : ψ =ᶠ[𝓝 r] linearChart ((P j)⁻¹ * P i) := by
    filter_upwards [h.1.mem_nhds hr] with q hq
    refine (linearChart (P j)).injective ((h.2.2.2.2 q hq).trans ?_)
    simp [linearAtlas, linearChart_apply]
  ext a b
  simp [jacobian, e.fderiv_eq, (linearChart _).fderiv, linearChart_apply]

/-- The flat metric in these charts. -/
def linearMetric (P : ι → (Matrix (Fin n) (Fin n) ℝ)ˣ) : BifoldMetric (linearAtlas P) where
  gram i _ := (P i).1ᵀ * (P i).1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram i _ _ := by
    simpa using Matrix.PosDef.conjTranspose_mul_self _
      (Matrix.mulVec_injective_of_isUnit (P i).isUnit)
  gram_lift i j U ψ hl r hr := by
    have h : (P j).1 * ((P j)⁻¹ * P i : (Matrix (Fin n) (Fin n) ℝ)ˣ) = (P i).1 := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [jacobian_linearAtlas hl hr, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h,
      Matrix.mul_assoc, h]

/-- The quarter turn `e₀ ↦ e₂`, `e₂ ↦ -e₀` of four-space. -/
def quarterTurn : (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  val := !![0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1]
  inv := !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1]
  val_inv := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  inv_val := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

end InstantonWeb.FlatModel

end

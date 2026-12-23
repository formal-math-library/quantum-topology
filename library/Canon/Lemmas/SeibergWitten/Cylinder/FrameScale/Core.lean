/-
The Seiberg-Witten equations in a frame multiplied by a positive constant.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume

/-!
# Multiples of frames

* `SeibergWitten.Cylinder.scaledFrame`: the frame whose fields are those of `e` multiplied by `c`.
* `SeibergWitten.Cylinder.isLocalFrameOn_scaledFrame`: the multiples of the fields of a frame form a
  frame.
* `SeibergWitten.Cylinder.frameDeriv_scaledFrame`: derivatives along the new frame.
* `SeibergWitten.Cylinder.coeff_scaledFrame`: the coefficients in the new frame.
* `SeibergWitten.Cylinder.structureFunction_scaledFrame`: the structure functions are multiplied by
  the constant.
-/

open scoped Manifold ContDiff  ENNReal Matrix
open Set  Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The frame whose fields are those of `e` multiplied by `c`. -/
def scaledFrame (c : ℝ) (e : Fin 3 → (x : M) → TangentSpace I x) (i : Fin 3) (x : M) :
    TangentSpace I x :=
  c • e i x

variable {c : ℝ} {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The multiples of the fields of a frame form a frame. -/
theorem isLocalFrameOn_scaledFrame (he : IsLocalFrameOn I E ∞ e univ) (hc : c ≠ 0) :
    IsLocalFrameOn I E ∞ (scaledFrame c e) univ where
  linearIndependent {x} hx := (he.linearIndependent hx).units_smul fun _ => Units.mk0 c hc
  generating {x} hx := by
    refine le_trans (he.generating hx) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have h : c⁻¹ • scaledFrame c e i x = e i x := by
      rw [scaledFrame, smul_smul, inv_mul_cancel₀ hc, one_smul]
    show e i x ∈ _
    rw [← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  contMDiffOn i := (contMDiffOn_const (c := c)).smul_section (he.contMDiffOn i)

omit [IsManifold I ∞ M] in
/-- Derivatives along the new frame. -/
theorem frameDeriv_scaledFrame (i : Fin 3) (f : M → V) (x : M) :
    frameDeriv (scaledFrame c e) i f x = c • frameDeriv e i f x := by
  simp only [frameDeriv, scaledFrame, map_smul]
  rfl

variable {he : IsLocalFrameOn I E ∞ e univ}
  {he' : IsLocalFrameOn I E ∞ (scaledFrame c e) univ} {u : (x : M) → TangentSpace I x}

/-- The coefficients in the new frame. -/
theorem coeff_scaledFrame (hc : c ≠ 0) (k : Fin 3) (x : M) (v : TangentSpace I x) :
    he'.coeff k x v = c⁻¹ * he.coeff k x v := by
  have hv : v = ∑ l, (c⁻¹ * he.coeff l x v) • scaledFrame c e l x := by
    conv_lhs => rw [← (he.toBasisAt (mem_univ x)).sum_repr v]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [scaledFrame, smul_smul, mul_right_comm, inv_mul_cancel₀ hc, one_mul,
      he.toBasisAt_coe (mem_univ x)]
    simp [IsLocalFrameOn.coeff]
  conv_lhs => rw [hv]
  rw [he'.coeff_sum_smul (mem_univ x)]

/-- The structure functions are multiplied by the constant. -/
theorem structureFunction_scaledFrame [FiniteDimensional ℝ E] (hc : c ≠ 0) (i j k : Fin 3) (x : M) :
    structureFunction he' i j k x = c * structureFunction he i j k x := by
  have hd : ∀ l, MDiffAt (T% (e l)) x := fun l =>
    ((he.contMDiffOn l).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hd' : MDiffAt (T% (c • e j)) x :=
    ((he'.contMDiffOn j).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  unfold structureFunction
  rw [coeff_scaledFrame (he := he) hc, show scaledFrame c e i = c • e i from rfl,
    show scaledFrame c e j = c • e j from rfl,
    VectorField.mlieBracket_const_smul_left (hd i),
    VectorField.mlieBracket_const_smul_right (hd j), map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  field_simp

end SeibergWitten.Cylinder

end

/-
The sizes of the fields near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeVector
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationSizes

/-!
# The sizes of the fields near a holomorphic curve

The fields of a normal section `σ` at the points of a family, in terms of the distance `‖σ‖` from
the curve.

## Main results

* `SeibergWitten.VortexSurface.isBigO_normalVector`: the normal vectors.
* `SeibergWitten.VortexSurface.IsNormalSection.isBigO_pathDirac`: the Dirac operator of the section.
* `SeibergWitten.VortexSurface.IsNormalSection.isBigO_lineForm`: the connection of the line bundle.
-/

open Asymptotics Manifold SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} (l : Filter ι) (t : ι → ℝ) (y : ι → Y)

/-- Functions with bounded derivatives are bounded. -/
theorem HasBoundedDerivs.isBigO {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → Y → W} (hf : HasBoundedDerivs e f) :
    (fun i => f (t i) (y i)) =O[l] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le []
  exact isBigO_of_le' l (c := C) fun i => (hC _ _).trans_eq (by rw [norm_one, mul_one])

variable {l t y}

/-- The normal vectors are not larger than the first derivatives. -/
theorem isBigO_normalVector {φ : ι → ℝ → Y → ℍ[ℝ]} {f : ι → ℍ[ℝ]} {a b : ι → ℝ}
    (hφ : ∀ k, (fun i => pathDeriv e (φ i) (t i) (y i) (unit k)) =O[l] b) (hf : f =O[l] a) :
    (fun i => normalVector e (φ i) (t i) (y i) (f i)) =O[l] fun i => b i * a i := by
  have h1 : (∑ k : Fin 4, fun i => ⟪pathDeriv e (φ i) (t i) (y i) (unit k), f i⟫ • unit k) =O[l]
      fun i => b i * a i :=
    IsBigO.sum fun k _ => ((isBigO_inner (hφ k) hf).smul (isBigO_of_le l fun i => (by
      rw [norm_unit, norm_one] : ‖unit k‖ ≤ ‖(1 : ℝ)‖))).congr_right fun i => mul_one _
  refine h1.congr_left fun i => ?_
  rw [Finset.sum_apply, normalVector]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The fields of a normal section have bounded derivatives. -/
theorem IsNormalSection.hasBoundedDerivs (hσ : IsNormalSection he u v Ω σ P B) :
    HasBoundedDerivs e σ ∧ HasBoundedDerivs e P ∧ HasBoundedDerivs e B :=
  ⟨⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun _ h t y => (h t y).1⟩,
    ⟨hσ.contMDiff_form, fun l => (hσ.exists_norm_le l).imp fun _ h t y => (h t y).2.1⟩,
    ⟨hσ.contMDiff_spinor, fun l => (hσ.exists_norm_le l).imp fun _ h t y => (h t y).2.2⟩⟩

variable (l t y) in
/-- The connection of the line bundle is bounded. -/
theorem IsNormalSection.isBigO_lineForm [CompactSpace Y] (hσ : IsNormalSection he u v Ω σ P B)
    (hv : HasBoundedDerivs e v) :
    (fun i => lineForm he v (t i) (y i) - (1 / 2 : ℝ) • P (t i) (y i)) =O[l] fun _ => (1 : ℝ) :=
  ((hasBoundedDerivs_lineForm hv).isBigO l t y).sub
    ((hσ.hasBoundedDerivs.2.1.isBigO l t y).const_smul_left (1 / 2 : ℝ))

variable (l t y) in
/-- The normal vectors of the section itself. -/
theorem IsNormalSection.isBigO_normalVector (hσ : IsNormalSection he u v Ω σ P B) :
    (fun i => star (normalVector e σ (t i) (y i) (σ (t i) (y i)))) =O[l]
      fun i => ‖σ (t i) (y i)‖ := by
  have h1 := hσ.hasBoundedDerivs.1
  exact (isBigO_star (VortexSurface.isBigO_normalVector (φ := fun _ => σ)
    (fun k => (h1.pathDeriv he k).isBigO l t y) (isBigO_of_le l fun i =>
      (norm_norm (σ (t i) (y i))).ge))).congr_right fun i => one_mul _

variable (hσ : IsNormalSection he u v Ω σ P B) (hΩ : ∀ i, (t i, y i) ∈ Ω)

include hσ hΩ

variable (l)

/-- The Dirac operator of the section, up to terms of second order. -/
theorem IsNormalSection.isBigO_pathDirac_sub : (fun i => pathDirac he u P σ (t i) (y i) -
    star (normalVector e σ (t i) (y i) (σ (t i) (y i))) * B (t i) (y i)) =O[l]
      fun i => ‖σ (t i) (y i)‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
  refine isBigO_of_le' l (c := C) fun i => ?_
  have h1 := hC _ _ (hΩ i)
  rw [pathGradient_norm_sq (hσ.contMDiff.mdifferentiableAt (by simp)), Quaternion.star_smul,
    smul_mul_assoc, smul_smul] at h1
  norm_num at h1 ⊢
  exact h1

/-- The Dirac operator of the section. -/
theorem IsNormalSection.isBigO_pathDirac :
    (fun i => pathDirac he u P σ (t i) (y i)) =O[l] fun i => ‖σ (t i) (y i)‖ := by
  have h0 := (hσ.hasBoundedDerivs.1.isBigO l t y).norm_left
  have h1 : (fun i => ‖σ (t i) (y i)‖ ^ 2) =O[l] fun i => ‖σ (t i) (y i)‖ :=
    (((isBigO_refl (fun i => ‖σ (t i) (y i)‖) l).mul h0).congr_left fun i =>
      (sq _).symm).congr_right fun i => mul_one _
  refine (((hσ.isBigO_pathDirac_sub l hΩ).trans h1).add (((hσ.isBigO_normalVector l t y).mul
    (hσ.hasBoundedDerivs.2.2.isBigO l t y)).congr_right fun i => mul_one _)).congr_left fun i => ?_
  rw [sub_add_cancel]

/-- The normal vectors have the length of the section, up to terms of higher order. -/
theorem IsNormalSection.isBigO_norm_sq_sub :
    (fun i => ‖star (normalVector e σ (t i) (y i) (σ (t i) (y i)))‖ ^ 2 - ‖σ (t i) (y i)‖ ^ 2) =O[l]
      fun i => ‖σ (t i) (y i)‖ ^ 3 := by
  obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
  have h1 : (fun i => ‖star (normalVector e σ (t i) (y i) (σ (t i) (y i)))‖ ^ 2 -
      ‖σ (t i) (y i)‖ ^ 2) =O[l] fun i => ‖σ (t i) (y i)‖ ^ 3 * ‖σ (t i) (y i)‖ := by
    refine isBigO_of_le' l (c := C) fun i => ?_
    rw [norm_star, norm_mul, norm_pow, norm_norm]
    exact (hC _ _ (hΩ i) _ (hσ.imQ_mul _ _)).trans_eq (by ring)
  exact h1.trans (((isBigO_refl _ l).mul
    (hσ.hasBoundedDerivs.1.isBigO l t y).norm_left).congr_right fun i => mul_one _)

end SeibergWitten.VortexSurface

/-
The sizes of a normal field and its coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FarField
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionSizes

/-!
# Normal fields at points off the curve

The sizes of the coordinates of normal fields and of their gradients, in terms of the distance from
the curve and the size of the normal field with its first derivatives. They hold for all normal
fields and all points together.

## Main definition

* `SeibergWitten.VortexSurface.ModePoint`: normal fields at points off the curve.

## Main results

* `SeibergWitten.VortexSurface.ModePoint.isBigO_fstCoord`,
  `SeibergWitten.VortexSurface.ModePoint.isBigO_sndCoord`: the coordinates.
* `SeibergWitten.VortexSurface.ModePoint.isBigO_fst_sub`,
  `SeibergWitten.VortexSurface.ModePoint.isBigO_snd_sub`: their gradients.
-/

open Asymptotics Manifold SeibergWitten.LargeField
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A normal field at a point of `Ω` off the zeros of `σ`, and the inverse width of a vortex. -/
structure ModePoint (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y))
    (σ : ℝ → Y → ℍ[ℝ]) where
  /-- The inverse of the width of the vortex. -/
  rho : ℝ
  one_le : 1 ≤ rho
  /-- The normal field. -/
  field : ℝ → Y → ℍ[ℝ]
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => field p.1 p.2
  imQ_mul (t : ℝ) (y : Y) : imQ (v t y) * field t y = field t y * imQ (direction he u y)
  /-- The time of the point. -/
  t : ℝ
  /-- The place of the point. -/
  y : Y
  mem : (t, y) ∈ Ω
  ne : σ t y ≠ 0

namespace ModePoint

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}

section Definitions

variable (i : ModePoint he u v Ω σ)

/-- The distance from the curve. -/
def size : ℝ := ‖σ i.t i.y‖

/-- The size of the normal field with its first derivatives. -/
def jet : ℝ := ‖i.field i.t i.y‖ + ∑ k, ‖pathDeriv e i.field i.t i.y (unit k)‖

/-- The gradient of the distance from the curve, times the distance. -/
def grad : ℍ[ℝ] := star (normalVector e σ i.t i.y (σ i.t i.y))

/-- The connection of the vacuum, times the square of the distance. -/
def turn (P : ℝ → Y → ℍ[ℝ]) : ℍ[ℝ] := i.grad * imQ (v i.t i.y) -
  pathDirac he u P σ i.t i.y * imQ (direction he u i.y) * star (σ i.t i.y)

/-- The first coordinate of the normal field. -/
def fstCoord : ℝ := ⟪i.field i.t i.y, σ i.t i.y⟫ / ‖σ i.t i.y‖ ^ 2

/-- The second coordinate of the normal field. -/
def sndCoord : ℝ := ⟪i.field i.t i.y, σ i.t i.y * imQ (direction he u i.y)⟫ / ‖σ i.t i.y‖ ^ 2

theorem size_pos : 0 < i.size := norm_pos_iff.2 i.ne

theorem inner_eq_fstCoord : ⟪i.field i.t i.y, σ i.t i.y⟫ = i.fstCoord * ‖σ i.t i.y‖ ^ 2 :=
  (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 i.ne))).symm

theorem inner_eq_sndCoord : ⟪i.field i.t i.y, σ i.t i.y * imQ (direction he u i.y)⟫ =
    i.sndCoord * ‖σ i.t i.y‖ ^ 2 :=
  (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 i.ne))).symm

end Definitions

variable (l : Filter (ModePoint he u v Ω σ))

theorem isBigO_field : (fun i : ModePoint he u v Ω σ => i.field i.t i.y) =O[l] jet :=
  isBigO_of_le l fun i => by
    rw [jet, Real.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (by positivity)

theorem isBigO_deriv (k : Fin 4) :
    (fun i : ModePoint he u v Ω σ => pathDeriv e i.field i.t i.y (unit k)) =O[l] jet :=
  isBigO_of_le l fun i => by
    rw [jet, Real.norm_of_nonneg (by positivity)]
    exact (Finset.single_le_sum (f := fun k => ‖pathDeriv e i.field i.t i.y (unit k)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem isBigO_section : (fun i : ModePoint he u v Ω σ => σ i.t i.y) =O[l] size :=
  isBigO_of_le l fun i => by rw [size, norm_norm]

theorem isBigO_fstCoord : fstCoord =O[l] fun i : ModePoint he u v Ω σ => i.jet / i.size := by
  refine (((isBigO_inner (isBigO_field l) (isBigO_section l)).mul (isBigO_refl
    (fun i : ModePoint he u v Ω σ => (i.size ^ 2)⁻¹) l)).congr_left fun i => ?_).congr_right
      fun i => ?_
  · rw [fstCoord, size, div_eq_mul_inv]
  · have h1 := i.size_pos.ne'
    field_simp

variable (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn1

theorem isBigO_direction :
    (fun i : ModePoint he u v Ω σ => imQ (direction he u i.y)) =O[l] fun _ => (1 : ℝ) :=
  isBigO_of_le l fun i => by rw [norm_imQ (hn1 _), norm_one]

theorem isBigO_sndCoord : sndCoord =O[l] fun i : ModePoint he u v Ω σ => i.jet / i.size := by
  refine (((isBigO_inner (isBigO_field l) ((isBigO_section l).mul (isBigO_direction l hn1))).mul
    (isBigO_refl (fun i : ModePoint he u v Ω σ => (i.size ^ 2)⁻¹) l)).congr_left
      fun i => ?_).congr_right fun i => ?_
  · rw [sndCoord, size, div_eq_mul_inv]
  · have h1 := i.size_pos.ne'
    field_simp

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

include hσ

include hv1 in
theorem isBigO_turn : (fun i : ModePoint he u v Ω σ => i.turn P) =O[l] size := by
  have h1 := ((hσ.isBigO_normalVector l t y).mul (isBigO_of_le l fun i => (by
    rw [norm_imQ (hv1 _ _), norm_one] : ‖imQ (v i.t i.y)‖ ≤ ‖(1 : ℝ)‖))).congr_right
      (g₂ := size) fun i => mul_one _
  exact h1.sub ((((hσ.isBigO_pathDirac l mem).mul (isBigO_direction l hn1)).mul (isBigO_star
    (hσ.hasBoundedDerivs.1.isBigO l t y))).congr_right fun i => by rw [mul_one, mul_one, size])

variable [CompactSpace Y]

include hn

omit hn1 in
theorem isBigO_pathDirac_field :
    (fun i : ModePoint he u v Ω σ => pathDirac he u P i.field i.t i.y) =O[l] jet := by
  obtain ⟨C, hC, h1⟩ := exists_norm_pathDirac_le hn
  have h3 : (fun i : ModePoint he u v Ω σ => pathDirac he u 0 i.field i.t i.y) =O[l] jet := by
    refine isBigO_of_le' l (c := C + 1) fun i => (h1 _ _ _).trans ?_
    have h4 : 0 ≤ ∑ k, ‖pathDeriv e i.field i.t i.y (unit k)‖ := by positivity
    have h5 := norm_nonneg (i.field i.t i.y)
    rw [jet, Real.norm_of_nonneg (add_nonneg h5 h4)]
    nlinarith
  have h4 : HasBoundedDerivs e fun _ y => imQ (direction he u y) :=
    hasBoundedDerivs_const he (imQCLM.contMDiff.comp hn)
  refine (h3.sub ((((isBigO_star (hσ.hasBoundedDerivs.2.1.isBigO l t y)).mul (isBigO_field l)).mul
    (h4.isBigO l t y)).const_smul_left (1 / 2 : ℝ) |>.congr_right fun i => by simp)).congr_left
      fun i => ?_
  rw [pathDirac_eq_sub 0 P]
  simp

variable (hv : HasBoundedDerivs e v)

include hv1 hv

theorem isBigO_fst_sub : (fun i : ModePoint he u v Ω σ => star (pathGradient e
    (fun s z => ⟪i.field s z, σ s z⟫) i.t i.y) -
      (i.fstCoord • i.grad + i.sndCoord • i.turn P)) =O[l] fun i => i.size * i.jet := by
  have h1 := (isBigO_star (isBigO_normalVector (isBigO_deriv l) (isBigO_section l))).congr_right
    (g₂ := fun i => i.size * i.jet) fun i => mul_comm _ _
  have h2 := ((isBigO_inner (isBigO_field l) ((isBigO_section l).mul (isBigO_direction l hn1))).smul
    (isBigO_star (hσ.isBigO_lineForm l t y hv))).congr_right (g₂ := fun i => i.size * i.jet)
      fun i => by rw [mul_one, smul_eq_mul, mul_one, mul_comm]
  refine (h1.sub h2).congr_left fun i => ?_
  rw [inner_eq_sndCoord]
  exact (star_pathGradient_inner_sub hn hn1 hv1 hσ.contMDiff hσ.imQ_mul i.contMDiff i.imQ_mul i.ne
    i.inner_eq_fstCoord i.inner_eq_sndCoord rfl rfl hv.contMDiff).1.symm

theorem isBigO_snd_sub : (fun i : ModePoint he u v Ω σ => star (pathGradient e
    (fun s z => ⟪i.field s z, σ s z * imQ (direction he u z)⟫) i.t i.y) +
      (i.fstCoord • i.turn P - i.sndCoord • i.grad)) =O[l] fun i => i.size * i.jet := by
  have h0 : HasBoundedDerivs e fun _ y => imQ (direction he u y) :=
    hasBoundedDerivs_const he (imQCLM.contMDiff.comp hn)
  have h1 := (isBigO_star (isBigO_normalVector (isBigO_deriv l) ((isBigO_section l).mul
    (isBigO_direction l hn1)))).congr_right (g₂ := fun i => i.size * i.jet) fun i => by ring
  have h2 := ((isBigO_inner (isBigO_field l) (isBigO_section l)).smul
    (isBigO_star (hσ.isBigO_lineForm l t y hv))).congr_right (g₂ := fun i => i.size * i.jet)
      fun i => by rw [smul_eq_mul, mul_one, mul_comm]
  have h3 : (∑ k : Fin 4, fun i : ModePoint he u v Ω σ => ⟪i.field i.t i.y, σ i.t i.y *
      pathDeriv e (fun _ z => imQ (direction he u z)) i.t i.y (unit k)⟫ • unit k) =O[l]
        fun i => i.size * i.jet :=
    IsBigO.sum fun k _ => ((isBigO_inner (isBigO_field l) ((isBigO_section l).mul
      ((h0.pathDeriv he k).isBigO l t y))).smul (isBigO_of_le l fun i => (by
        rw [norm_unit, norm_one] : ‖unit k‖ ≤ ‖(1 : ℝ)‖))).congr_right fun i => by
          rw [mul_one, smul_eq_mul, mul_one, mul_comm]
  refine ((h1.add h2).add (isBigO_star h3)).congr_left fun i => ?_
  rw [inner_eq_fstCoord, Finset.sum_apply]
  exact (star_pathGradient_inner_sub hn hn1 hv1 hσ.contMDiff hσ.imQ_mul i.contMDiff i.imQ_mul i.ne
    i.inner_eq_fstCoord i.inner_eq_sndCoord rfl rfl hv.contMDiff).2.symm

end ModePoint

end SeibergWitten.VortexSurface

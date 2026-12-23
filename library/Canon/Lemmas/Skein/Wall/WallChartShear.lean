/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallChartRescale
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Reidemeister.Smooth.StaticSmall

/-!
# A wall chart followed by a map of the plane

A wall chart (`Skein.KRel.IsWallChart`) stays a wall chart, with the same domain, when its base
chart is followed by a map of the plane which keeps the line `x = 0` and lifts to an orientation
preserving diffeomorphism of `ℝ³` over it, keeping the heights.  Two cases are proved: diagonal
affine maps and small perturbations of the identity in the second coordinate.

## Main statements

* `Skein.KRel.diagScale`: the diagonal map `x ↦ (α x₀, β x₁, x₂)` of `ℝ³`, of determinant `α β`
  (`Skein.KRel.det_diagScale`).
* `Skein.KRel.IsWallChart.exists_comp_diag`: a wall chart followed by
  `(x₀, x₁) ↦ (lam x₀, a x₁ + b)`, `lam a > 0`.
* `Skein.KRel.det_fderiv_id_add_pos`, `Skein.KRel.det_fderiv_pos_of_leftInverse_id_add`: a
  perturbation of the identity by a smooth map with Lipschitz constant `< 1`, and its inverse,
  have derivatives of positive determinant.
* `Skein.KRel.IsWallChart.exists_comp_shear`: a wall chart followed by `v ↦ v + g v`, with `g`
  smooth of Lipschitz constant `< 1` and vanishing first coordinate.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function

noncomputable section

namespace Skein.KRel

open Skein.Fibred Skein.BallStandard

open Reidemeister (shadowL)

open Reidemeister.Smooth (horizLift)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-! ### Diagonal maps -/

/-- The diagonal map `x ↦ (α x₀, β x₁, x₂)` of `ℝ³`, for `α, β ≠ 0`, as a continuous linear
equivalence. -/
def diagScale (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[α * x 0, β * x 1, x 2]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_left_comm]
      invFun := fun x => !₂[α⁻¹ * x 0, β⁻¹ * x 1, x 2]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [hα, hβ]
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp [hα, hβ] }

/-- The coordinates of a diagonal map. -/
theorem diagScale_apply (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    diagScale α β hα hβ x = !₂[α * x 0, β * x 1, x 2] :=
  rfl

/-- The determinant of a diagonal map. -/
theorem det_diagScale (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    ((diagScale α β hα hβ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).det
      = α * β := by
  change LinearMap.det ((diagScale α β hα hβ :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = α * β
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, diagScale_apply]

/-- **A wall chart followed by a diagonal affine map of the plane.**  A wall chart followed by
the map `(x₀, x₁) ↦ (lam x₀, a x₁ + b)` of the plane, with `lam a > 0`, is a wall chart with
the same domain. -/
theorem IsWallChart.exists_comp_diag {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) {lam a : ℝ}
    (hla : 0 < lam * a) (b : ℝ) :
    ∃ e' ψ', IsWallChart o W e' ψ' ∧ e'.source = e.source ∧
      ∀ x ∈ e.source, e' x = !₂[lam * e x 0, a * e x 1 + b] := by
  have hlam : lam ≠ 0 := left_ne_zero_of_mul hla.ne'
  have ha : a ≠ 0 := right_ne_zero_of_mul hla.ne'
  set B : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    diagScale lam⁻¹ a⁻¹ (inv_ne_zero hlam) (inv_ne_zero ha) with hBdef
  set q₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, -(a⁻¹ * b), 0] with hq₀
  have hB : Reidemeister.shadowL (B (EuclideanSpace.single 2 1)) = 0 := by
    rw [hBdef, diagScale_apply]
    ext i
    fin_cases i <;> simp
  have hdet : 0 < (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
    rw [hBdef, det_diagScale, ← mul_inv]
    exact inv_pos.2 hla
  obtain ⟨e', he'⟩ := hψ.isFibreChart.exists_comp_affine B hB hdet q₀ one_pos
  have hcoord : ∀ q : EuclideanSpace ℝ (Fin 3),
      q₀ + (1 : ℝ) • B q = !₂[lam⁻¹ * q 0, a⁻¹ * (q 1 - b), q 2] := by
    intro q
    rw [one_smul, hBdef, diagScale_apply, hq₀]
    ext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
  have hsymm : ∀ v, e'.symm v = e.symm !₂[lam⁻¹ * v 0, a⁻¹ * (v 1 - b)] := by
    intro v
    have h1 := he'.proj !₂[v 0, v 1, 0]
    have h2 := hψ.isFibreChart.proj !₂[lam⁻¹ * v 0, a⁻¹ * (v 1 - b), 0]
    have h3 : (!₂[(!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) = v := by
      ext i
      fin_cases i <;> simp
    have h4 : (!₂[(!₂[lam⁻¹ * v 0, a⁻¹ * (v 1 - b), 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[lam⁻¹ * v 0, a⁻¹ * (v 1 - b), 0] : EuclideanSpace ℝ (Fin 3)) 1] :
          EuclideanSpace ℝ (Fin 2)) = !₂[lam⁻¹ * v 0, a⁻¹ * (v 1 - b)] := by
      ext i
      fin_cases i <;> simp
    rw [h3] at h1
    rw [h4] at h2
    rw [← h1, ← h2, hcoord]
    simp
  have hT : ∀ w : EuclideanSpace ℝ (Fin 2),
      e'.symm !₂[lam * w 0, a * w 1 + b] = e.symm w := by
    intro w
    rw [hsymm]
    congr 1
    ext i
    fin_cases i
    · simp [hlam]
    · simp [ha]
  have hsrc : e'.source = e.source := by
    ext x
    constructor
    · intro hx
      rw [← e'.left_inv hx, hsymm]
      exact e.map_target (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)
    · intro hx
      rw [← e.left_inv hx, ← hT]
      exact e'.map_target (by rw [he'.target_eq]; exact mem_univ _)
  have hval : ∀ x ∈ e.source, e' x = !₂[lam * e x 0, a * e x 1 + b] := by
    intro x hx
    have h1 : e' (e'.symm !₂[lam * e x 0, a * e x 1 + b]) = !₂[lam * e x 0, a * e x 1 + b] :=
      e'.right_inv (by rw [he'.target_eq]; exact mem_univ _)
    rw [hT, e.left_inv hx] at h1
    exact h1
  refine ⟨e', _, ⟨he', fun q => ?_, fun x hx => ?_⟩, hsrc, hval⟩
  · change (ψ (q₀ + (1 : ℝ) • B q)).2 = q 2
    rw [hψ.height, hcoord]
    simp
  · rw [hsrc] at hx
    rw [hψ.mem_wall_iff x hx, hval x hx]
    simp [hlam]

/-! ### Shears -/

/-- The horizontal lift of the plane to `ℝ³` preserves the norm. -/
theorem norm_horizLift (v : EuclideanSpace ℝ (Fin 2)) : ‖horizLift v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, horizLift]

/-- The vertical projection of `ℝ³` onto the plane does not increase the norm. -/
theorem norm_shadowL_le (q : EuclideanSpace ℝ (Fin 3)) : ‖shadowL q‖ ≤ ‖q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Reidemeister.shadowL_apply_zero,
    Reidemeister.shadowL_apply_one]
  have h := sq_nonneg ‖q 2‖
  linarith

/-- The lift to `ℝ³` of a Lipschitz map of the plane, constant in the vertical direction and
with horizontal values, has the same Lipschitz constant. -/
theorem lipschitzWith_horizLift_comp_shadowL
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {K : ℝ≥0}
    (hlip : LipschitzWith K g) :
    LipschitzWith K fun q : EuclideanSpace ℝ (Fin 3) => horizLift (g (shadowL q)) := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_horizLift]
  calc ‖g (shadowL q) - g (shadowL q')‖ ≤ K * ‖shadowL q - shadowL q'‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul (shadowL q) (shadowL q')
    _ ≤ K * ‖q - q'‖ := by
        rw [← map_sub]
        exact mul_le_mul_of_nonneg_left (norm_shadowL_le _) K.coe_nonneg

section Perturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The derivative of a perturbation `x ↦ x + G x` of the identity by a smooth map with
Lipschitz constant `< 1` has positive determinant. -/
theorem det_fderiv_id_add_pos {G : V → V} (hG : ContDiff ℝ ∞ G) {K : ℝ≥0} (hK : K < 1)
    (hlip : LipschitzWith K G) (x : V) : 0 < (fderiv ℝ (fun y => y + G y) x).det := by
  have hF : ContDiff ℝ 1 fun p : ℝ × V => p.2 + p.1 • G p.2 :=
    (contDiff_snd.add (contDiff_fst.smul (hG.comp contDiff_snd))).of_le (by simp)
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
      Injective (fderiv ℝ (fun y => (fun p : ℝ × V => p.2 + p.1 • G p.2) (u, y)) z) := by
    intro u hu z
    have hGd : DifferentiableAt ℝ G z := (hG.differentiable (by simp)).differentiableAt
    have hder : fderiv ℝ (fun y => y + u • G y) z =
        ContinuousLinearMap.id ℝ V + u • fderiv ℝ G z := by
      have h1 : HasFDerivAt (fun y => y + u • G y)
          (ContinuousLinearMap.id ℝ V + u • fderiv ℝ G z) z :=
        (hasFDerivAt_id z).add (hGd.hasFDerivAt.const_smul u)
      exact h1.fderiv
    change Injective (fderiv ℝ (fun y => y + u • G y) z)
    rw [hder]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : v = -(u • fderiv ℝ G z v) := by
      have h2 : v + u • fderiv ℝ G z v = 0 := by simpa using hv
      exact eq_neg_of_add_eq_zero_left h2
    have hn : ‖fderiv ℝ G z v‖ ≤ K * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hlip) (norm_nonneg v))
    have h3 : ‖v‖ ≤ K * ‖v‖ := by
      calc ‖v‖ = ‖u • fderiv ℝ G z v‖ := by rw [← norm_neg (u • fderiv ℝ G z v), ← hv']
        _ = |u| * ‖fderiv ℝ G z v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖fderiv ℝ G z v‖ :=
            mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hu.1]; exact hu.2) (norm_nonneg _)
        _ ≤ K * ‖v‖ := by rw [one_mul]; exact hn
    have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
    have h4 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    exact norm_eq_zero.1 h4
  have h := det_fderiv_pos_of_family hF (fun y => by simp) hd (right_mem_Icc.2 zero_le_one) x
  simpa using h

/-- The derivative of an inverse of a perturbation `x ↦ x + G x` of the identity by a smooth
map with Lipschitz constant `< 1` has positive determinant. -/
theorem det_fderiv_pos_of_leftInverse_id_add {G J : V → V} (hG : ContDiff ℝ ∞ G) {K : ℝ≥0}
    (hK : K < 1) (hlip : LipschitzWith K G) (hJ : ContDiff ℝ ∞ J)
    (hJl : LeftInverse J fun x => x + G x) (hJr : RightInverse J fun x => x + G x) (y : V) :
    0 < (fderiv ℝ J y).det := by
  have hΦ : ContDiff ℝ ∞ fun x => x + G x := contDiff_id.add hG
  have hΦd : DifferentiableAt ℝ (fun x => x + G x) (J y) :=
    (hΦ.differentiable (by simp)).differentiableAt
  have hJd : DifferentiableAt ℝ J ((fun x => x + G x) (J y)) :=
    (hJ.differentiable (by simp)).differentiableAt
  have hcomp := fderiv_comp (J y) hJd hΦd
  have hid : J ∘ (fun x => x + G x) = id := funext hJl
  have hy : J y + G (J y) = y := hJr y
  rw [hid, fderiv_id, hy] at hcomp
  have hdet : (fderiv ℝ J y).det * (fderiv ℝ (fun x => x + G x) (J y)).det = 1 := by
    have h1 := congrArg ContinuousLinearMap.det hcomp
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h1
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← h1]
    exact LinearMap.det_id
  have hpos := det_fderiv_id_add_pos hG hK hlip (J y)
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith

end Perturbation

/-- **A wall chart followed by a shear of the plane.**  A wall chart followed by a perturbation
`v ↦ v + g v` of the identity of the plane which does not change the first coordinate, `g`
smooth with Lipschitz constant `< 1`, is a wall chart with the same domain. -/
theorem IsWallChart.exists_comp_shear {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g)
    {K : ℝ≥0} (hK : K < 1) (hlip : LipschitzWith K g) (hg0 : ∀ v, g v 0 = 0) :
    ∃ e' ψ', IsWallChart o W e' ψ' ∧ e'.source = e.source ∧
      ∀ x ∈ e.source, e' x = e x + g (e x) := by
  have h := hψ.isFibreChart
  -- the perturbation of the plane is a homeomorphism
  obtain ⟨J₂, hJ₂, hJ₂l, hJ₂r⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hg hK
    fun v => by exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hlip
  let T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => v + g v
      invFun := J₂
      left_inv := hJ₂l
      right_inv := hJ₂r
      continuous_toFun := continuous_id.add hg.continuous
      continuous_invFun := hJ₂.continuous }
  have hTa : ∀ v, T v = v + g v := fun v => rfl
  -- its lift to space has a smooth inverse
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => horizLift (g (shadowL q)) with hGdef
  have hG : ContDiff ℝ ∞ G := horizLift.contDiff.comp (hg.comp shadowL.contDiff)
  have hGlip : LipschitzWith K G := lipschitzWith_horizLift_comp_shadowL hlip
  obtain ⟨J, hJ, hJl, hJr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hG hK
    fun q => by exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hGlip
  have hJeq : ∀ q, J q + G (J q) = q := hJr
  -- the inverse keeps the heights and covers the inverse of the perturbation of the plane
  have hJ2 : ∀ q, J q 2 = q 2 := by
    intro q
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (hJeq q)
    simpa [hGdef, horizLift] using h1
  have hsh : ∀ v : EuclideanSpace ℝ (Fin 2), shadowL (horizLift v) = v := by
    intro v
    ext i
    fin_cases i <;> simp [horizLift]
  have hJsh : ∀ q, shadowL (J q) = T.symm (shadowL q) := by
    intro q
    rw [Homeomorph.eq_symm_apply, hTa]
    have h1 := congrArg shadowL (hJeq q)
    rw [map_add, hGdef, hsh] at h1
    exact h1
  have hpair : ∀ q : EuclideanSpace ℝ (Fin 3),
      (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) = shadowL q := by
    intro q
    ext i
    fin_cases i <;> simp
  refine ⟨e.transHomeomorph T, fun q => ψ (J q), ⟨⟨?_, h.contMDiff.comp hJ.contMDiff,
    fun x => ?_, h.injective.comp hJr.injective, fun q => h.isInteriorPoint _, fun q => ?_,
    fun x hx hxs => ?_⟩, fun q => ?_, fun x hx => ?_⟩, rfl, fun x _ => rfl⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_target, h.target_eq, preimage_univ]
  · have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
      (det_fderiv_pos_of_leftInverse_id_add hG hK hGlip hJ hJl hJr x)
    exact Manifold.Orientation.PreservesAt.comp (f := J) (g := ψ) (x := x)
      (h.preserves (J x)) h1 (h.contMDiff.mdifferentiableAt (by simp))
      (hJ.contMDiff.mdifferentiableAt (by simp))
  · show (ψ (J q)).1 = (e.transHomeomorph T).symm !₂[q 0, q 1]
    rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply, h.proj, hpair,
      hpair, hJsh]
  · rw [OpenPartialHomeomorph.transHomeomorph_source] at hxs
    obtain ⟨q, rfl⟩ := h.mem_range x hx hxs
    exact ⟨q + G q, congrArg ψ (hJl q)⟩
  · show (ψ (J q)).2 = q 2
    rw [hψ.height, hJ2]
  · rw [OpenPartialHomeomorph.transHomeomorph_source] at hx
    rw [hψ.mem_wall_iff x hx]
    show e x 0 = 0 ↔ (e x + g (e x)) 0 = 0
    simp [hg0]

end Skein.KRel

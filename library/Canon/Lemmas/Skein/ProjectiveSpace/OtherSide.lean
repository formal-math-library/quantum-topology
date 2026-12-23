import Canon.Lemmas.Skein.ProjectiveSpace.Model
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Skein.TorusThreaded

/-!
# The relations of the second solid torus of projective space

The torus chart of real projective space (`Skein.RP3.torusChart`) induces a map from the skein
algebra of the torus to the skein module of projective space.  The solid torus around the circle
`w = 0` gives two relations: the images of `x * ((0, 1)_T + A² + A⁻²)` and of
`x * ((1, 1)_T + A⁻³ (1, 0)_T)` vanish.  This file derives the two relations of the solid torus
around `z = 0`, namely that the images of `((2, 1)_T + A² + A⁻²) * x` and of
`((3, 2)_T + A⁻³ (1, 1)_T) * x` vanish, from those two facts and from the swap `(z, w) ↦ (w, z)`
of projective space, all three taken as hypotheses.

The swap reads `((l, m), t) ↦ ((l m⁻², m⁻¹), -t)` in the torus chart (`Skein.RP3.chartSwap`).  It
turns the heights upside down, so the induced map of the skein algebra reverses products
(`Skein.RP3.map_chartSwap_mul`), and it sends the curve of slope `(p, q)` to the curve of slope
`(p - 2 q, -q)` (`Skein.RP3.map_chartSwap_torusThreaded`).  The second relation then follows from
the product-to-sum formula `(2, 1)_T (1, 1)_T = A (3, 2)_T + A⁻¹ (1, 0)_T`.

## Main results

* `Skein.RP3.map_torusChart_meridian_mul`: the meridian relation of the second solid torus.
* `Skein.RP3.map_torusChart_diagonal_mul`: the diagonal relation of the second solid torus.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-- The swap `(z, w) ↦ (w, z)` of projective space read in the torus chart:
`((l, m), t) ↦ ((l m⁻², m⁻¹), -t)`. -/
def chartSwap (x : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ :=
  ((x.1.1 * x.1.2⁻¹ ^ 2, x.1.2⁻¹), -x.2)

/-- The swap read in the torus chart is an involution. -/
theorem chartSwap_chartSwap (x : (Circle × Circle) × ℝ) : chartSwap (chartSwap x) = x := by
  obtain ⟨⟨l, m⟩, t⟩ := x
  simp [chartSwap, mul_assoc]

/-- The swap read in the torus chart is injective. -/
theorem injective_chartSwap : Injective chartSwap :=
  (LeftInverse.injective chartSwap_chartSwap)

/-- The swap read in the torus chart is smooth. -/
theorem contMDiff_chartSwap :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      chartSwap := by
  have h1 : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      fun x : (Circle × Circle) × ℝ => x.1.1 := contMDiff_fst.comp contMDiff_fst
  have h2 : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      fun x : (Circle × Circle) × ℝ => x.1.2 := contMDiff_snd.comp contMDiff_fst
  have h3 : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun x : (Circle × Circle) × ℝ => x.2 := contMDiff_snd
  exact ((h1.mul (h2.inv.pow 2)).prodMk h2.inv).prodMk h3.neg

/-- The swap read in the torus chart preserves the orientation of the thickened torus, when the
torus chart is an orientation-preserving smooth map intertwining it with an orientation-preserving
diffeomorphism of projective space. -/
theorem preserves_chartSwap
    (hc : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusChart)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves modelOrientation torusChart)
    {σ : Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space} (hσ : modelOrientation.Preserves modelOrientation σ)
    (hσc : ∀ (l m : Circle) (t : ℝ),
      σ (torusChart ((l, m), t)) = torusChart ((l * m⁻¹ ^ 2, m⁻¹), -t)) :
    (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) chartSwap := by
  have hfun : torusChart ∘ chartSwap = σ ∘ torusChart := by
    funext x
    obtain ⟨⟨l, m⟩, t⟩ := x
    exact (hσc l m t).symm
  intro x
  refine Manifold.Orientation.PreservesAt.of_comp_left (ho (chartSwap x)) ?_
    (hc.mdifferentiableAt (by simp)) (contMDiff_chartSwap.mdifferentiableAt (by simp))
  rw [hfun]
  exact Manifold.Orientation.PreservesAt.comp (hσ (torusChart x)) (ho x)
    (σ.mdifferentiable (by simp) _) (hc.mdifferentiableAt (by simp))

/-- The swap read in the torus chart turns a stack upside down. -/
theorem map_chartSwap_stack
    (hs : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) chartSwap)
    (L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
    ((L₁.stack L₂).map chartSwap :
        FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) =
      (L₂.map chartSwap).stack (L₁.map chartSwap) := by
  refine FramedLink.ext ?_
  rw [FramedLink.coe_map contMDiff_chartSwap injective_chartSwap hs, FramedLink.coe_stack,
    FramedLink.coe_stack, FramedLink.coe_map contMDiff_chartSwap injective_chartSwap hs,
    FramedLink.coe_map contMDiff_chartSwap injective_chartSwap hs, image_union, image_image,
    image_image, image_image, image_image, union_comm]
  congr 1
  · refine image_congr fun x _ => ?_
    simp [chartSwap, Height.up, Height.down]
  · refine image_congr fun x _ => ?_
    simp [chartSwap, Height.up, Height.down]

section Algebra

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The homomorphism induced by the swap read in the torus chart reverses products. -/
theorem map_chartSwap_mul
    (hs : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) chartSwap)
    (x y : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap (x * y) =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A chartSwap y *
        SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A chartSwap x := by
  have : IsScalarTower R (SkeinModule (thickenedOrientation Surface.torusOrientation) R A)
      (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) := inferInstance
  have : SMulCommClass R (SkeinModule (thickenedOrientation Surface.torusOrientation) R A)
      (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) := inferInstance
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [SkeinAlgebra.mk_mul_mk, SkeinModule.map_mk contMDiff_chartSwap injective_chartSwap hs,
        SkeinModule.map_mk contMDiff_chartSwap injective_chartSwap hs,
        SkeinModule.map_mk contMDiff_chartSwap injective_chartSwap hs, SkeinAlgebra.mk_mul_mk,
        map_chartSwap_stack hs]
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, add_mul]
    | hsmul r y h => rw [mul_smul_comm, map_smul, h, map_smul, smul_mul_assoc]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add]
  | hsmul r x h => rw [smul_mul_assoc, map_smul, h, map_smul, mul_smul_comm]

/-- The homomorphism induced by the swap read in the torus chart is an involution. -/
theorem map_chartSwap_map_chartSwap
    (hs : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) chartSwap)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap
      (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap x) = x :=
  LinearMap.congr_fun (SkeinModule.map_comp_map_of_leftInverse contMDiff_chartSwap
    injective_chartSwap hs contMDiff_chartSwap injective_chartSwap hs chartSwap_chartSwap) x

/-- The homomorphism induced by the swap read in the torus chart fixes the scalars. -/
theorem map_chartSwap_algebraMap
    (hs : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) chartSwap) (r : R) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap
      (algebraMap R (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) r) =
      algebraMap R (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) r := by
  rw [SkeinAlgebra.algebraMap_apply, map_smul,
    SkeinModule.map_mk contMDiff_chartSwap injective_chartSwap hs, FramedLink.map_empty]

/-- The swap read in the torus chart carries the band over the curve of slope `(p, q)` into the
band over the curve of slope `(p - 2 q, -q)`. -/
theorem image_chartSwap_torusCurve_prod_subset (p q : ℤ) :
    chartSwap '' (torusCurve p q ×ˢ Icc (-1 : ℝ) 1) ⊆
      torusCurve (p - 2 * q) (-q) ×ˢ Icc (-1 : ℝ) 1 := by
  rintro _ ⟨⟨⟨l, m⟩, t⟩, ⟨⟨z, hz⟩, ht⟩, rfl⟩
  simp only [Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  refine ⟨⟨z, ?_⟩, ?_⟩
  · simp only [chartSwap, Prod.mk.injEq]
    refine ⟨?_, (zpow_neg z q)⟩
    rw [zpow_sub, zpow_mul, inv_pow, ← zpow_natCast (z ^ q) 2, ← zpow_mul, ← zpow_mul,
      mul_comm q]
    rfl
  · simp only [chartSwap, mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]

/-- The swap read in the torus chart carries the band over the curve of slope `(p, q)` onto the
band over the curve of slope `(p - 2 q, -q)`. -/
theorem image_chartSwap_torusCurve_prod (p q : ℤ) :
    chartSwap '' (torusCurve p q ×ˢ Icc (-1 : ℝ) 1) =
      torusCurve (p - 2 * q) (-q) ×ˢ Icc (-1 : ℝ) 1 := by
  refine (image_chartSwap_torusCurve_prod_subset p q).antisymm fun x hx => ?_
  have h := image_chartSwap_torusCurve_prod_subset (p - 2 * q) (-q) ⟨x, hx, rfl⟩
  have e : p - 2 * q - 2 * -q = p := by ring
  rw [e, neg_neg] at h
  exact ⟨chartSwap x, h, chartSwap_chartSwap x⟩

/-- The homomorphism induced by the swap read in the torus chart sends the curve of a coprime
slope `(p, q)` to the curve of slope `(p - 2 q, -q)`. -/
theorem map_chartSwap_torusThreaded
    (hs : (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation) chartSwap) {p q : ℤ} (h : IsCoprime p q) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap (torusThreaded R A (p, q)) =
      torusThreaded R A (p - 2 * q, -q) := by
  have h' : IsCoprime (p - 2 * q) (-q) := by
    have := (h.add_mul_left_left (-2)).neg_right
    rwa [show p + q * -2 = p - 2 * q by ring] at this
  rw [torusThreaded_of_isCoprime R A h, torusThreaded_of_isCoprime R A h',
    curveClass_of_boundaryless, curveClass_of_boundaryless]
  refine SkeinModule.map_mk_of_coe_eq contMDiff_chartSwap injective_chartSwap hs ?_
  rw [coe_ofSet_torusCurve_prod_Icc h' (by norm_num), coe_ofSet_torusCurve_prod_Icc h (by norm_num),
    image_chartSwap_torusCurve_prod]

/-- The homomorphisms induced by the torus chart and by the swap read in it: the square with the
homomorphism induced by the swap of projective space commutes. -/
theorem map_torusChart_comp_map_chartSwap
    (hc : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusChart)
    (hinj : Injective torusChart)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves modelOrientation torusChart)
    {σ : Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space} (hσ : modelOrientation.Preserves modelOrientation σ)
    (hσc : ∀ (l m : Circle) (t : ℝ),
      σ (torusChart ((l, m), t)) = torusChart ((l * m⁻¹ ^ 2, m⁻¹), -t)) :
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart).comp
      (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap) =
    (SkeinModule.map modelOrientation modelOrientation R A σ).comp
      (SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart) := by
  have hs := preserves_chartSwap hc ho hσ hσc
  rw [← SkeinModule.map_comp hc hinj ho contMDiff_chartSwap injective_chartSwap hs,
    ← SkeinModule.map_comp σ.contMDiff σ.injective hσ hc hinj ho]
  congr 1
  funext x
  obtain ⟨⟨l, m⟩, t⟩ := x
  exact (hσc l m t).symm

/-- If the torus chart kills the right multiples `x * g` of an element `g` of the skein algebra
of the torus, then it kills the left multiples of the image of `g` under the swap. -/
theorem map_torusChart_map_chartSwap_mul
    (hc : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusChart)
    (hinj : Injective torusChart)
    (ho : (thickenedOrientation Surface.torusOrientation).Preserves modelOrientation torusChart)
    {σ : Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space} (hσ : modelOrientation.Preserves modelOrientation σ)
    (hσc : ∀ (l m : Circle) (t : ℝ),
      σ (torusChart ((l, m), t)) = torusChart ((l * m⁻¹ ^ 2, m⁻¹), -t))
    (g : SkeinModule (thickenedOrientation Surface.torusOrientation) R A)
    (hg : ∀ x, SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation
      R A torusChart (x * g) = 0)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A torusChart
      (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap g * x) = 0 := by
  have hs := preserves_chartSwap hc ho hσ hσc
  have h1 : SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation Surface.torusOrientation) R A chartSwap g * x =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A chartSwap
        (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation Surface.torusOrientation) R A chartSwap x * g) := by
    rw [map_chartSwap_mul R A hs, map_chartSwap_map_chartSwap R A hs]
  have h2 := LinearMap.congr_fun (map_torusChart_comp_map_chartSwap R A hc hinj ho hσ hσc)
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation Surface.torusOrientation) R A chartSwap x * g)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
  rw [h1, h2, hg, map_zero]

/-- **T2c, the meridian.**  The meridian of the solid torus around `z = 0` has the slope
`(2, 1)`: above any link of the thickened torus it is a trivial knot.  This follows from the same
fact for the solid torus around `w = 0` (`hmer`) by the swap of projective space (`hswap`). -/
theorem map_torusChart_meridian_mul
    (hswap : ∃ σ : Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space,
      modelOrientation.Preserves modelOrientation σ ∧
      ∀ (l m : Circle) (t : ℝ),
        σ (torusChart ((l, m), t)) = torusChart ((l * m⁻¹ ^ 2, m⁻¹), -t))
    (hmer : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart
        (x * (torusThreaded R A (0, 1) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) =
        0)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A torusChart
      ((torusThreaded R A (2, 1) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) * x) =
      0 := by
  by_cases hnice : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusChart ∧
      Injective torusChart ∧
      (thickenedOrientation Surface.torusOrientation).Preserves modelOrientation torusChart
  · obtain ⟨hc, hinj, ho⟩ := hnice
    obtain ⟨σ, hσ, hσc⟩ := hswap
    have hs := preserves_chartSwap hc ho hσ hσc
    have key := map_torusChart_map_chartSwap_mul R A hc hinj ho hσ hσc _ hmer x
    rw [map_add, map_chartSwap_algebraMap R A hs,
      map_chartSwap_torusThreaded R A hs (isCoprime_zero_left.mpr isUnit_one)] at key
    have e : torusThreaded R A (0 - 2 * 1, -1) = torusThreaded R A (2, 1) :=
      torusThreaded_neg R A (2, 1)
    rwa [e] at key
  · rw [SkeinModule.map_eq_zero_of_not hnice]
    rfl

/-- The product-to-sum formula for the curves of slopes `(2, 1)` and `(1, 1)`. -/
theorem torusThreaded_two_one_mul_one_one :
    torusThreaded R A (2, 1) * torusThreaded R A (1, 1) =
      (A : R) • torusThreaded R A (3, 2) + ((A⁻¹ : Rˣ) : R) • torusThreaded R A (1, 0) := by
  have h := torusThreaded_mul_torusThreaded_of_basis R A
    (fun _ _ _ _ h => curveClass_torusCurve_mul_of_det_eq_one R A h)
    (fun _ _ _ _ h => curveClass_torusCurve_add_mul_sub_of_det_eq_one R A h) 2 1 1 1
  norm_num at h
  exact h

/-- The element `(3, 2)_T + A⁻³ (1, 1)_T` of the skein algebra of the torus lies in the right
ideal generated by `(2, 1)_T + A² + A⁻²` and `(1, 1)_T + A⁻³ (1, 0)_T`. -/
theorem torusThreaded_three_two_add_eq :
    torusThreaded R A (3, 2) + (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 1) =
      ((A⁻¹ : Rˣ) : R) •
          ((torusThreaded R A (2, 1) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) *
            torusThreaded R A (1, 1)) -
        (((A⁻¹ : Rˣ) : R) * (A : R) ^ 2) •
          (torusThreaded R A (1, 1) + (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 0)) := by
  have hA : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := by simp
  rw [add_mul, torusThreaded_two_one_mul_one_one, ← Algebra.smul_def]
  match_scalars
  · linear_combination -hA
  · ring
  · linear_combination (((A⁻¹ : Rˣ) : R) ^ 2 * (((A⁻¹ : Rˣ) : R) * (A : R) + 1)) * hA

/-- **T2c, the diagonal.**  The second relation of the solid torus around `z = 0`: the curve of
slope `(3, 2)`, above any link of the thickened torus, is the curve of slope `(1, 1)` with one
twist of the framing.  This follows from the two relations of the solid torus around `w = 0`
(`hmer`, `hdiag`) by the swap of projective space (`hswap`) and the product-to-sum formula. -/
theorem map_torusChart_diagonal_mul
    (hswap : ∃ σ : Space ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Space,
      modelOrientation.Preserves modelOrientation σ ∧
      ∀ (l m : Circle) (t : ℝ),
        σ (torusChart ((l, m), t)) = torusChart ((l * m⁻¹ ^ 2, m⁻¹), -t))
    (hmer : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart
        (x * (torusThreaded R A (0, 1) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) =
        0)
    (hdiag : ∀ x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
        torusChart
        (x * (torusThreaded R A (1, 1) + (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 0))) =
        0)
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A torusChart
      ((torusThreaded R A (3, 2) + (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 1)) * x) =
      0 := by
  by_cases hnice : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusChart ∧
      Injective torusChart ∧
      (thickenedOrientation Surface.torusOrientation).Preserves modelOrientation torusChart
  · have hmer' := map_torusChart_meridian_mul R A hswap hmer
    obtain ⟨hc, hinj, ho⟩ := hnice
    obtain ⟨σ, hσ, hσc⟩ := hswap
    have hs := preserves_chartSwap hc ho hσ hσc
    have hdiag' : ∀ y : SkeinModule (thickenedOrientation Surface.torusOrientation) R A,
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A
          torusChart
          ((torusThreaded R A (1, 1) + (((A⁻¹ : Rˣ) : R) ^ 3) • torusThreaded R A (1, 0)) * y) =
          0 := by
      intro y
      have key := map_torusChart_map_chartSwap_mul R A hc hinj ho hσ hσc _ hdiag y
      rw [map_add, map_smul, map_chartSwap_torusThreaded R A hs isCoprime_one_left,
        map_chartSwap_torusThreaded R A hs isCoprime_one_left] at key
      have e₁ : torusThreaded R A (1 - 2 * 1, -1) = torusThreaded R A (1, 1) :=
        torusThreaded_neg R A (1, 1)
      have e₂ : torusThreaded R A (1 - 2 * 0, -0) = torusThreaded R A (1, 0) := rfl
      rwa [e₁, e₂] at key
    rw [torusThreaded_three_two_add_eq, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc,
      map_sub, map_smul, map_smul, hmer', hdiag', smul_zero, smul_zero, sub_zero]
  · rw [SkeinModule.map_eq_zero_of_not hnice]
    rfl

end Algebra

end Skein.RP3

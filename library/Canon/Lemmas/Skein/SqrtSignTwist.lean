/-
The automorphism of a skein algebra which multiplies the class of a framed link by its sign.
-/
import Canon.Lemmas.Skein.SqrtSignCurves
import Canon.Lemmas.Skein.AlgebraHomOfLinear
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Manifold.PuncturedTangentProduct

/-!
# Twisting the skein algebra by the sign of a function without zeros

For a continuous complex function `u` without zeros on a Hausdorff oriented 3-manifold, the sign
of framed links for `u` (`Skein.FramedLink.sqrtSign`) is the same on the three links of a skein
triple and does not change when a trivial component is added.  So multiplying the class of every
framed link by its sign is a linear endomorphism of the Kauffman bracket skein module, for every
parameter.  On a thickened surface, for a function which does not depend on the height, the sign
is multiplicative on stacks and the endomorphism is a homomorphism of algebras: the action on the
skein algebra of the class of `u` in the first cohomology group with coefficients mod 2.

## Main definitions and results

* `Skein.SkeinModule.sqrtSignTwist`, `Skein.SkeinModule.sqrtSignTwist_mk`: the endomorphism of
  the skein module.
* `Skein.SkeinAlgebra.sqrtSignTwist`, `Skein.SkeinAlgebra.sqrtSignTwist_mk`: the endomorphism of
  the skein algebra of a surface.
* `Skein.SkeinAlgebra.sqrtSignTwist_curveClass`: the class of a simple closed curve is multiplied
  by the sign of the curve.
* `Skein.pieceSign_unitsDirection`: for the direction `x / ‖x‖` on the punctured plane, the sign
  of a simple closed curve is the parity of its winding number around the puncture.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The sign twist of the skein module.**  For a continuous complex function `u` without zeros
on the Hausdorff oriented manifold `M`, the linear endomorphism of the Kauffman bracket skein
module which multiplies the class of every framed link by its sign for `u`. -/
def sqrtSignTwist (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0) :
    SkeinModule o R A →ₗ[R] SkeinModule o R A :=
  lift o R A (fun L => ((L.sqrtSign u : ℤ) : R) • mk o R A L)
    (fun L L' h => by rw [h.sqrtSign_eq hu hne, mk_eq_of_isotopic o R A h])
    (fun Lp L0 Li h => by
      obtain ⟨h0, hi⟩ := h.sqrtSign_eq hu hne
      rw [h0, hi, mk_skeinTriple o R A h, smul_add, smul_comm (A : R),
        smul_comm ((A⁻¹ : Rˣ) : R)])
    (fun L L' h => by
      rw [h.sqrtSign_eq hu hne, mk_trivialUnion o R A h, smul_neg, smul_comm])

/-- The sign twist multiplies the class of a framed link by its sign. -/
theorem sqrtSignTwist_mk (u : M → ℂ) (hu : Continuous u) (hne : ∀ x, u x ≠ 0)
    (L : FramedLink I M) :
    sqrtSignTwist o R A u hu hne (mk o R A L) = ((L.sqrtSign u : ℤ) : R) • mk o R A L :=
  lift_mk o R A _ _ _ _ L

end SkeinModule

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The sign twist of the skein algebra of a surface.**  For a continuous complex function
`u₀` without zeros on the Hausdorff surface `F`, the homomorphism of algebras from the skein
algebra of `F` to itself which multiplies the class of a framed link by `(-1) ^ k`, where `k` is
the number of components of the link along which `u₀` has no continuous square root. -/
def sqrtSignTwist (u₀ : F → ℂ) (hu₀ : Continuous u₀) (hne : ∀ x, u₀ x ≠ 0) :
    SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o R A :=
  algHomOfLinear
    (SkeinModule.sqrtSignTwist (thickenedOrientation o) R A (fun p => u₀ p.1)
      (hu₀.comp continuous_fst) (fun p => hne p.1))
    (by rw [SkeinModule.sqrtSignTwist_mk, FramedLink.sqrtSign_empty, Int.cast_one, one_smul,
      one_def])
    (fun L₁ L₂ => by
      rw [SkeinModule.sqrtSignTwist_mk, SkeinModule.sqrtSignTwist_mk,
        SkeinModule.sqrtSignTwist_mk, FramedLink.sqrtSign_stack, smul_mul_smul_comm, mk_mul_mk,
        Int.cast_mul])

/-- The sign twist multiplies the class of a framed link by its sign. -/
theorem sqrtSignTwist_mk (u₀ : F → ℂ) (hu₀ : Continuous u₀) (hne : ∀ x, u₀ x ≠ 0)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    sqrtSignTwist o R A u₀ hu₀ hne (SkeinModule.mk (thickenedOrientation o) R A L) =
      ((L.sqrtSign (fun p => u₀ p.1) : ℤ) : R) •
        SkeinModule.mk (thickenedOrientation o) R A L :=
  SkeinModule.sqrtSignTwist_mk (thickenedOrientation o) R A (fun p => u₀ p.1)
    (hu₀.comp continuous_fst) (fun p => hne p.1) L

/-- **The sign twist on a simple closed curve.**  The sign twist multiplies the class of a simple
closed curve of the surface, framed vertically, by the sign of the curve: `1` if the function has
a continuous square root along the curve and `-1` otherwise. -/
theorem sqrtSignTwist_curveClass (u₀ : F → ℂ) (hu₀ : Continuous u₀) (hne : ∀ x, u₀ x ≠ 0)
    (γ : C(Circle, F)) (hγ : Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    sqrtSignTwist o R A u₀ hu₀ hne (curveClass o R A (range γ)) =
      ((pieceSign u₀ (range γ) : ℤ) : R) • curveClass o R A (range γ) := by
  have hK' := coe_ofSet_range_prod_Icc γ hγ hsm hreg hint (by norm_num : (-1 : ℝ) < 1)
  rw [curveClass_eq_mk_of_coe_eq o R A hK', sqrtSignTwist_mk,
    FramedLink.sqrtSign_eq_prod_range u₀ (γ := fun _ : Fin 1 => γ)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) _ (by rw [hK', iUnion_const]),
    Fin.prod_univ_one]

end SkeinAlgebra

open Manifold.PuncturedTangentBundle in
/-- The sign of a simple closed curve of the punctured plane for the direction `x / ‖x‖`: it is
`(-1) ^ n` for the winding number `n` of the curve around the puncture. -/
theorem pieceSign_unitsDirection (γ : C(Circle, ℂˣ)) (hγ : Injective γ) :
    pieceSign (fun x : ℂˣ => ((unitsDirection x : Circle) : ℂ)) (range γ) =
      (((-1 : ℤˣ) ^ Circle.degree (unitsDirection.comp γ) : ℤˣ) : ℤ) := by
  have h := SqrtSection.hasSqrtOn_range_iff_even_degree unitsDirection γ hγ
  by_cases he : Even (Circle.degree (unitsDirection.comp γ))
  · rw [pieceSign_of_hasSqrtOn (h.2 he), he.neg_one_zpow, Units.val_one]
  · rw [pieceSign_of_not_hasSqrtOn (fun hs => he (h.1 hs)),
      (Int.not_even_iff_odd.1 he).neg_one_zpow, Units.val_neg, Units.val_one]

end Skein

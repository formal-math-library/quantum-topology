/-
Characters of the skein algebra of a surface.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.ModuleLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Characters of the skein algebra of a surface

A character of the skein algebra of a surface is a homomorphism of algebras to the ring of
coefficients.  For special values of the parameter `A` there are such characters, whatever the
surface:

* if `A ^ 4 = -1`, the coefficient of the empty link `Skein.SkeinAlgebra.emptyCoeff`, which is
  `1` on the class of the empty link and `0` on the class of every other framed link;
* if `A ^ 3 = -1` and the surface is Hausdorff, the augmentation by the number of components
  `Skein.SkeinAlgebra.componentAugmentation`, which is `(A + A⁻¹) ^ k` on the class of a framed
  link with `k` components; at `A = -1` this is the classical value `(-2) ^ k`.

They are multiplicative because the product of the classes of two framed links is the class of
their stack; a stack is empty exactly when both links are, and its components are those of the
two links.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- A linear functional on the skein algebra which is multiplicative on the classes of framed
links is multiplicative. -/
theorem map_mul_of_forall_mk [T2Space F] (φ : SkeinAlgebra o R A →ₗ[R] R)
    (h : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      φ (SkeinModule.mk (thickenedOrientation o) R A L₁ *
          SkeinModule.mk (thickenedOrientation o) R A L₂) =
        φ (SkeinModule.mk (thickenedOrientation o) R A L₁) *
          φ (SkeinModule.mk (thickenedOrientation o) R A L₂))
    (x y : SkeinAlgebra o R A) : φ (x * y) = φ x * φ y := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ => exact h L₁ L₂
    | hadd y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul,
        mul_left_comm]
  | hadd x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul,
      mul_assoc]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A stack of two framed links is empty exactly when both links are empty. -/
theorem _root_.Skein.FramedLink.coe_stack_eq_empty_iff
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (L₁.stack L₂ : Set (F × ℝ)) = ∅ ↔ (L₁ : Set (F × ℝ)) = ∅ ∧ (L₂ : Set (F × ℝ)) = ∅ := by
  rw [FramedLink.coe_stack, Set.union_empty_iff, Set.image_eq_empty, Set.image_eq_empty]

/-- **The coefficient of the empty link as a character**, for `A ^ 4 = -1`: the homomorphism of
algebras from the skein algebra of a surface to the ring of coefficients which is `1` on the
class of the empty link and `0` on the class of every non-empty framed link. -/
def emptyCoeff [T2Space F] (hA : (A : R) ^ 4 = -1) : SkeinAlgebra o R A →ₐ[R] R :=
  AlgHom.ofLinearMap (SkeinModule.emptyIndicator (thickenedOrientation o) R A hA)
    (by rw [one_def, SkeinModule.emptyIndicator_mk_empty])
    (map_mul_of_forall_mk o R A _ fun L₁ L₂ => by
      classical
      rw [mk_mul_mk, SkeinModule.emptyIndicator_mk, SkeinModule.emptyIndicator_mk,
        SkeinModule.emptyIndicator_mk, ite_zero_mul_ite_zero, mul_one]
      exact if_congr (FramedLink.coe_stack_eq_empty_iff L₁ L₂) rfl rfl)

/-- The coefficient of the empty link is `0` on the class of a non-empty framed link. -/
theorem emptyCoeff_mk_of_nonempty [T2Space F] (hA : (A : R) ^ 4 = -1)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)).Nonempty) :
    emptyCoeff o R A hA (SkeinModule.mk (thickenedOrientation o) R A L) = 0 :=
  SkeinModule.emptyIndicator_mk_of_nonempty (thickenedOrientation o) R A hA hL

/-! ### The augmentation by the number of components -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Over a Hausdorff surface the number of components of a stack of two framed links is the sum
of their numbers of components. -/
theorem _root_.Skein.FramedLink.numComponents_stack [T2Space F]
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (L₁.stack L₂).numComponentsB = L₁.numComponentsB + L₂.numComponentsB := by
  obtain ⟨n, b, hb, hL⟩ := L₁.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L₂.exists_bands
  have h1 : (L₁ : Set (F × ℝ)) = bandSet b := hL
  have h2 : (L₂ : Set (F × ℝ)) = bandSet b' := hL'
  rw [FramedLink.numComponents_eq hb h1, FramedLink.numComponents_eq hb' h2]
  refine FramedLink.numComponents_eq (hb.stack hb') ?_
  rw [bandSet_stack, FramedLink.coe_stack, h1, h2]

/-- **The augmentation of the skein algebra by the number of components**, for `A ^ 3 = -1` and
a Hausdorff surface: the homomorphism of algebras from the skein algebra to the ring of
coefficients which sends the class of a framed link with `k` components to `(A + A⁻¹) ^ k`.  It
is multiplicative because the components of a stack are those of its two factors. -/
def componentAugmentation [T2Space F] (hA : (A : R) ^ 3 = -1) : SkeinAlgebra o R A →ₐ[R] R :=
  AlgHom.ofLinearMap (SkeinModule.augmentation (thickenedOrientation o) R A hA)
    (by rw [one_def, SkeinModule.augmentation_mk_empty])
    (map_mul_of_forall_mk o R A _ fun L₁ L₂ => by
      rw [mk_mul_mk, SkeinModule.augmentation_mk, SkeinModule.augmentation_mk,
        SkeinModule.augmentation_mk, FramedLink.numComponents_stack, pow_add])

/-- The augmentation by the number of components sends the class of a framed link with `k`
components to `(A + A⁻¹) ^ k`. -/
theorem componentAugmentation_mk [T2Space F] (hA : (A : R) ^ 3 = -1)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    componentAugmentation o R A hA (SkeinModule.mk (thickenedOrientation o) R A L) =
      ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ L.numComponentsB :=
  SkeinModule.augmentation_mk (thickenedOrientation o) R A hA L

/-! ### The hypothesis `A ^ 4 = -1` holds in an actual ring -/

/-- The complex unit `A = exp (i π / 4)`, a primitive eighth root of unity, satisfies
`A ^ 4 = -1`. -/
theorem exists_unit_complex_pow_four_eq_neg_one :
    ∃ A : ℂˣ, (A : ℂ) = Complex.exp (Real.pi / 4 * Complex.I) ∧ (A : ℂ) ^ 4 = -1 := by
  refine ⟨Units.mk0 _ (Complex.exp_ne_zero (Real.pi / 4 * Complex.I)), rfl, ?_⟩
  rw [Units.val_mk0, ← Complex.exp_nat_mul]
  have h : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

end SkeinAlgebra

end Skein

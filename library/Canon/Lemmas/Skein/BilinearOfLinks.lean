/-
Bilinear maps on the skein algebra of a surface with prescribed values on the classes of framed
links.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.ModuleLift

/-!
# Bilinear maps on a skein algebra given by their values on links

The classes of the framed links span the skein module, so a bilinear map on the skein algebra of
a surface is determined by its values on the pairs of classes of framed links.  The values
*the class of the first link on top of the second* are those of exactly one bilinear map, the
product of the skein algebra; so are their opposites, and their sums over the two orders.

## Main statements

* `Skein.SkeinAlgebra.bilinear_ext`: two bilinear maps that agree on the classes of framed links
  are equal.
* `Skein.FramedLink.ofSet_exp_union_neg_exp`: the framed link whose underlying set is a copy of
  `γ` at positive heights with a copy of `δ` at negative heights is the stack of `γ` above `δ`.
* `Skein.SkeinAlgebra.existsUnique_bilinear_ofSet_stack`: exactly one bilinear map sends the
  classes of `γ` and `δ` to the class of that framed link.
* `Skein.SkeinAlgebra.existsUnique_bilinear_neg_ofSet_stack`,
  `Skein.SkeinAlgebra.existsUnique_bilinear_ofSet_stack_add`: the same for the opposite of that
  class, and for the sum of the classes for the two orders of `γ` and `δ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The framed link whose underlying set is the union of the image of `γ` under
`(x, h) ↦ (x, exp h)` and of the image of `δ` under `(x, h) ↦ (x, -exp (-h))` is the stack of
`γ` above `δ`. -/
theorem FramedLink.ofSet_exp_union_neg_exp [T2Space F] [IsManifold I ∞ F]
    (γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
        ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
          (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ))) =
      γ.stack δ :=
  FramedLink.ofSet_coe (γ.stack δ)

end Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace SkeinAlgebra

variable (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Two bilinear maps on the skein algebra of a surface which agree on the classes of framed
links are equal. -/
theorem bilinear_ext
    {μ μ' : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A}
    (h : ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      μ (SkeinModule.mk (thickenedOrientation o) R A γ)
          (SkeinModule.mk (thickenedOrientation o) R A δ) =
        μ' (SkeinModule.mk (thickenedOrientation o) R A γ)
          (SkeinModule.mk (thickenedOrientation o) R A δ)) :
    μ = μ' :=
  SkeinModule.hom_ext _ _ _ fun γ => SkeinModule.hom_ext _ _ _ fun δ => h γ δ

/-- There is exactly one bilinear map on the skein algebra of a surface whose value at the
classes of two framed links `γ` and `δ` is the class of the framed link made of a copy of `γ` at
the positive heights and a copy of `δ` at the negative heights: the product of the skein
algebra. -/
theorem existsUnique_bilinear_ofSet_stack [T2Space F] :
    ∃! μ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A,
      ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        μ (SkeinModule.mk (thickenedOrientation o) R A γ)
            (SkeinModule.mk (thickenedOrientation o) R A δ) =
          SkeinModule.mk (thickenedOrientation o) R A
            (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
              ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
                (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)))) := by
  have h₀ : ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      mul o R A (SkeinModule.mk (thickenedOrientation o) R A γ)
          (SkeinModule.mk (thickenedOrientation o) R A δ) =
        SkeinModule.mk (thickenedOrientation o) R A
          (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
            ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
              (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)))) := fun γ δ =>
    (mk_mul_mk o R A γ δ).trans (congrArg _ (FramedLink.ofSet_exp_union_neg_exp γ δ).symm)
  exact ⟨mul o R A, h₀, fun ν hν => bilinear_ext o R A fun γ δ => (hν γ δ).trans (h₀ γ δ).symm⟩

/-- With a sign: there is exactly one bilinear map on the skein algebra of a surface whose value
at the classes of two framed links `γ` and `δ` is the opposite of the class of the framed link
made of a copy of `γ` at the positive heights and a copy of `δ` at the negative heights: the
opposite of the product of the skein algebra. -/
theorem existsUnique_bilinear_neg_ofSet_stack [T2Space F] :
    ∃! μ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A,
      ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        μ (SkeinModule.mk (thickenedOrientation o) R A γ)
            (SkeinModule.mk (thickenedOrientation o) R A δ) =
          -SkeinModule.mk (thickenedOrientation o) R A
            (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
              ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
                (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)))) := by
  have h₀ : ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (-mul o R A) (SkeinModule.mk (thickenedOrientation o) R A γ)
          (SkeinModule.mk (thickenedOrientation o) R A δ) =
        -SkeinModule.mk (thickenedOrientation o) R A
          (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
            ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
              (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)))) := fun γ δ =>
    congrArg Neg.neg
      ((mk_mul_mk o R A γ δ).trans (congrArg _ (FramedLink.ofSet_exp_union_neg_exp γ δ).symm))
  exact ⟨-mul o R A, h₀, fun ν hν => bilinear_ext o R A fun γ δ => (hν γ δ).trans (h₀ γ δ).symm⟩

/-- With both orders: there is exactly one bilinear map on the skein algebra of a surface whose
value at the classes of two framed links `γ` and `δ` is the sum of the classes of the two framed
links made of a copy of one of them at the positive heights and a copy of the other at the
negative heights: the sum of the product of the skein algebra and of its opposite. -/
theorem existsUnique_bilinear_ofSet_stack_add [T2Space F] :
    ∃! μ : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A,
      ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        μ (SkeinModule.mk (thickenedOrientation o) R A γ)
            (SkeinModule.mk (thickenedOrientation o) R A δ) =
          SkeinModule.mk (thickenedOrientation o) R A
              (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
                ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
                  (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)))) +
            SkeinModule.mk (thickenedOrientation o) R A
              (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
                ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (δ : Set (F × ℝ)) ∪
                  (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (γ : Set (F × ℝ)))) := by
  have h₀ : ∀ γ δ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (mul o R A + (mul o R A).flip) (SkeinModule.mk (thickenedOrientation o) R A γ)
          (SkeinModule.mk (thickenedOrientation o) R A δ) =
        SkeinModule.mk (thickenedOrientation o) R A
            (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
              ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (γ : Set (F × ℝ)) ∪
                (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (δ : Set (F × ℝ)))) +
          SkeinModule.mk (thickenedOrientation o) R A
            (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ))
              ((fun p : F × ℝ => (p.1, Real.exp p.2)) '' (δ : Set (F × ℝ)) ∪
                (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' (γ : Set (F × ℝ)))) := fun γ δ =>
    congrArg₂ (· + ·)
      ((mk_mul_mk o R A γ δ).trans (congrArg _ (FramedLink.ofSet_exp_union_neg_exp γ δ).symm))
      ((mk_mul_mk o R A δ γ).trans (congrArg _ (FramedLink.ofSet_exp_union_neg_exp δ γ).symm))
  exact ⟨mul o R A + (mul o R A).flip, h₀,
    fun ν hν => bilinear_ext o R A fun γ δ => (hν γ δ).trans (h₀ γ δ).symm⟩

end SkeinAlgebra

end Skein

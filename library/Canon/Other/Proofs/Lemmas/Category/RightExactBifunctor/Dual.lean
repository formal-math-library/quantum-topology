import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Duals of cokernels in an exact tensor category

In an abelian monoidal category whose tensor product is exact in each variable, a cokernel of a
morphism between objects with right duals has a right dual, the kernel of the dual morphism, and
likewise on the other side.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.17.
-/

open CategoryTheory Limits MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {P : Type u} [Category.{v} P] [Abelian P] [MonoidalCategory P] [MonoidalPreadditive P]
  {Q₁ Q₀ Z : P} (f : Q₁ ⟶ Q₀) (π : Q₀ ⟶ Z) (w : f ≫ π = 0)
  (hc : IsColimit (CokernelCofork.ofπ π w))

include hc

/-- A cokernel of a morphism between objects with right duals has a right dual, if tensoring on
the left is exact. -/
theorem nonempty_hasRightDual_of_cokernel [∀ Y : P, PreservesFiniteLimits (tensorLeft Y)]
    [∀ Y : P, PreservesFiniteColimits (tensorLeft Y)] [HasRightDual Q₁] [HasRightDual Q₀] :
    Nonempty (HasRightDual Z) := by
  let ι := kernel.ι (fᘁ)
  have hπ : Epi π := ⟨fun g h e ↦ Cofork.IsColimit.hom_ext hc e⟩
  have he : (kernel (fᘁ) ◁ f) ≫ ι ▷ Q₀ ≫ ε_ Q₀ Q₀ᘁ = 0 := by
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← rightAdjointMate_comp_evaluation,
      ← Category.assoc, ← comp_whiskerRight, kernel.condition,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  let hK := CokernelCofork.mapIsColimit _ hc (tensorLeft (kernel (fᘁ)))
  obtain ⟨ε₀, hε'⟩ := CokernelCofork.IsColimit.desc' hK _ he
  let ε : kernel (fᘁ) ⊗ Z ⟶ 𝟙_ P := ε₀
  have hε : kernel (fᘁ) ◁ π ≫ ε = ι ▷ Q₀ ≫ ε_ Q₀ Q₀ᘁ := hε'
  have hη₀ : (η_ Q₀ Q₀ᘁ ≫ π ▷ Q₀ᘁ) ≫ Z ◁ (fᘁ) = 0 := by
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc,
      coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight, w,
      MonoidalPreadditive.zero_whiskerRight, comp_zero]
  let hL := KernelFork.mapIsLimit _ (kernelIsKernel (fᘁ)) (tensorLeft Z)
  obtain ⟨η₀, hη'⟩ := KernelFork.IsLimit.lift' hL _ hη₀
  let η : 𝟙_ P ⟶ Z ⊗ kernel (fᘁ) := η₀
  have hη : η ≫ Z ◁ ι = η_ Q₀ Q₀ᘁ ≫ π ▷ Q₀ᘁ := hη'
  have : Epi (𝟙_ P ◁ π) := inferInstanceAs (Epi ((tensorLeft (𝟙_ P)).map π))
  have : Mono (𝟙_ P ◁ ι) := inferInstanceAs (Mono ((tensorLeft (𝟙_ P)).map ι))
  refine ⟨@HasRightDual.mk _ _ _ _ (kernel (fᘁ))
    { coevaluation' := η, evaluation' := ε, coevaluation_evaluation' := ?_,
      evaluation_coevaluation' := ?_ }⟩
  · have h₁ : (kernel (fᘁ) ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ kernel (fᘁ)) ≫ 𝟙_ P ◁ ι =
        kernel (fᘁ) ◁ (η_ Q₀ Q₀ᘁ) ≫ (α_ _ _ _).inv ≫ (ι ▷ Q₀) ▷ Q₀ᘁ ≫ ε_ Q₀ Q₀ᘁ ▷ Q₀ᘁ := by
      rw [← comp_whiskerRight (ι ▷ Q₀), ← hε, comp_whiskerRight,
          ← associator_inv_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← hη, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc, Category.assoc]
    rw [← cancel_mono (𝟙_ P ◁ ι), h₁, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ExactPairing.coevaluation_evaluation, rightUnitor_naturality_assoc,
      leftUnitor_inv_naturality, Category.assoc]
  · have h₁ : 𝟙_ P ◁ π ≫ η ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ ε =
        η_ Q₀ Q₀ᘁ ▷ Q₀ ≫ (π ▷ Q₀ᘁ) ▷ Q₀ ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ Q₀ Q₀ᘁ := by
      rw [← comp_whiskerRight_assoc, ← hη, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, ← hε,
        MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
        whisker_exchange_assoc]
    rw [← cancel_epi (𝟙_ P ◁ π), h₁, associator_naturality_left_assoc, ← whisker_exchange,
      reassoc_of% ExactPairing.evaluation_coevaluation Q₀ Q₀ᘁ, leftUnitor_naturality_assoc,
      ← rightUnitor_inv_naturality]

/-- A cokernel of a morphism between objects with left duals has a left dual, if tensoring on
the right is exact. -/
theorem nonempty_hasLeftDual_of_cokernel [∀ Y : P, PreservesFiniteLimits (tensorRight Y)]
    [∀ Y : P, PreservesFiniteColimits (tensorRight Y)] [HasLeftDual Q₁] [HasLeftDual Q₀] :
    Nonempty (HasLeftDual Z) := by
  let ι := kernel.ι (ᘁf)
  have hπ : Epi π := ⟨fun g h e ↦ Cofork.IsColimit.hom_ext hc e⟩
  have he : (f ▷ kernel (ᘁf)) ≫ Q₀ ◁ ι ≫ ε_ (ᘁQ₀) Q₀ = 0 := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, ← leftAdjointMate_comp_evaluation,
      ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, kernel.condition,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  let hK := CokernelCofork.mapIsColimit _ hc (tensorRight (kernel (ᘁf)))
  obtain ⟨ε₀, hε'⟩ := CokernelCofork.IsColimit.desc' hK _ he
  let ε : Z ⊗ kernel (ᘁf) ⟶ 𝟙_ P := ε₀
  have hε : π ▷ kernel (ᘁf) ≫ ε = Q₀ ◁ ι ≫ ε_ (ᘁQ₀) Q₀ := hε'
  have hη₀ : (η_ (ᘁQ₀) Q₀ ≫ (ᘁQ₀) ◁ π) ≫ (ᘁf) ▷ Z = 0 := by
    rw [Category.assoc, whisker_exchange, ← Category.assoc,
      coevaluation_comp_leftAdjointMate, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, w,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  let hL := KernelFork.mapIsLimit _ (kernelIsKernel (ᘁf)) (tensorRight Z)
  obtain ⟨η₀, hη'⟩ := KernelFork.IsLimit.lift' hL _ hη₀
  let η : 𝟙_ P ⟶ kernel (ᘁf) ⊗ Z := η₀
  have hη : η ≫ ι ▷ Z = η_ (ᘁQ₀) Q₀ ≫ (ᘁQ₀) ◁ π := hη'
  have : Epi (π ▷ 𝟙_ P) := inferInstanceAs (Epi ((tensorRight (𝟙_ P)).map π))
  have : Mono (ι ▷ 𝟙_ P) := inferInstanceAs (Mono ((tensorRight (𝟙_ P)).map ι))
  refine ⟨@HasLeftDual.mk _ _ _ _ (kernel (ᘁf))
    { coevaluation' := η, evaluation' := ε, coevaluation_evaluation' := ?_,
      evaluation_coevaluation' := ?_ }⟩
  · have h₁ : π ▷ 𝟙_ P ≫ Z ◁ η ≫ (α_ _ _ _).inv ≫ ε ▷ Z =
        Q₀ ◁ η_ (ᘁQ₀) Q₀ ≫ Q₀ ◁ ((ᘁQ₀) ◁ π) ≫ (α_ _ _ _).inv ≫ ε_ (ᘁQ₀) Q₀ ▷ Z := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hη, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← hε, comp_whiskerRight,
        ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
    rw [← cancel_epi (π ▷ 𝟙_ P), h₁, associator_inv_naturality_right_assoc, whisker_exchange,
      reassoc_of% ExactPairing.coevaluation_evaluation (ᘁQ₀) Q₀, rightUnitor_naturality_assoc,
      ← leftUnitor_inv_naturality]
  · have h₁ : (η ▷ kernel (ᘁf) ≫ (α_ _ _ _).hom ≫ kernel (ᘁf) ◁ ε) ≫ ι ▷ 𝟙_ P =
        η_ (ᘁQ₀) Q₀ ▷ kernel (ᘁf) ≫ (α_ _ _ _).hom ≫ (ᘁQ₀) ◁ (Q₀ ◁ ι) ≫
          (ᘁQ₀) ◁ ε_ (ᘁQ₀) Q₀ := by
      rw [← MonoidalCategory.whiskerLeft_comp (ᘁQ₀) (Q₀ ◁ ι), ← hε,
          MonoidalCategory.whiskerLeft_comp,
        ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← hη,
        comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange,
        Category.assoc, Category.assoc]
    rw [← cancel_mono (ι ▷ 𝟙_ P), h₁, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, ExactPairing.evaluation_coevaluation,
      leftUnitor_naturality_assoc, rightUnitor_inv_naturality, Category.assoc]

end Canon

import Canon.Lemmas.TensorCat.WittGroup.AnisotropicReduction
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Canon.TensorCat.CompletelyAnisotropic

/-!
# Every Witt class has a completely anisotropic representative

* `TensorCat.isWittEquivalent_of_isBraidedEquivalent_small`: Witt equivalence passes to braided
  equivalent categories, in any universes (so from and to small models).
* `TensorCat.exists_isWittEquivalent_isCompletelyAnisotropic`: every non-degenerate braided fusion
  category is Witt equivalent to a completely anisotropic one.
-/

open CategoryTheory MonoidalCategory

universe w v u u₁ u₂

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  matCompletionLinear

open DeligneProduct

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- A category `C` is Witt equivalent to what a braided equivalent category `C₀`, in any
universe (for instance a small model), is Witt equivalent to: the product of that category with
a centre is braided equivalent to the constructed product of `C` with the same centre. -/
theorem isWittEquivalent_of_isBraidedEquivalent_small {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    {C₀ : Type u₁} {D : Type u₂} [Category.{v} C₀] [Preadditive C₀] [Linear k C₀]
    [MonoidalCategory C₀]
    [BraidedCategory C₀] [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] (h : IsBraidedEquivalent k C C₀) (hW : IsWittEquivalent k C₀ D) :
    IsWittEquivalent k C D := by
  obtain ⟨hC₀, hD, P₁, _, _, _, _, _, _, _, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇,
    ⟨A, a, p, l, m, mp, ml, hA, pA, lA, hI, T, hTm, hT, hb⟩, h₂, h₁₂⟩ := hW
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have hC : IsFusion k C := h.isTensorEquivalent.isFusion_iff.2 hC₀
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨F, hFb, hF, hFe⟩ := h
  have := hF.additive
  have := hF.linear
  have hT₁ := isDeligneProduct_box k C (DrinfeldCenter A)
  have hb₁ := isProdBraided_box k C (DrinfeldCenter A)
  have hML : MonoidalLinear k (DeligneProduct k C (DrinfeldCenter A)) := hT₁.monoidalLinear
  refine ⟨hC, hD, DeligneProduct k C (DrinfeldCenter A), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hML, inferInstance,
    P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, ?_, h₂, ?_⟩
  · exact ⟨A, a, p, l, m, mp, ml, hA, inferInstance, inferInstance, hI,
      box k C (DrinfeldCenter A), inferInstance, hT₁, hb₁⟩
  · exact (hT₁.isBraidedEquivalent hb₁ (hT.prod_comp k F (𝟭 (DrinfeldCenter A)))
      (prod_braided_comp_braiding F (𝟭 (DrinfeldCenter A)) T hb)).trans h₁₂

variable [CharZero k]

/-- **Every Witt class has a completely anisotropic representative**
(Davydov–Müger–Nikshych–Ostrik 2013, Theorem 5.13): condense
connected étale algebras as long as there is one other than the unit. -/
theorem exists_isWittEquivalent_isCompletelyAnisotropic {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (hF : IsFusion k C) (hM : HasTrivialMugerCenter C) :
    ∃ D : NondegenerateBraidedFusionCat.{w, v} k,
      IsWittEquivalent k C D.Obj ∧ IsCompletelyAnisotropic k D.Obj := by
  obtain ⟨C₀, hC⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k C hM
  have := NondegenerateBraidedFusionCat.small C₀
  open NondegenerateBraidedFusionCat in
  obtain ⟨D, hD, hA⟩ := exists_forall_isCondensable_iso_unit
    (fun C D => NondegenerateBraidedFusionCat.wittClass C =
      NondegenerateBraidedFusionCat.wittClass D) (fun _ => rfl) (fun h h' => h.trans h')
    (fun C K P hP hZ => ⟨K.reverse,
      by rw [wittClass_reverse, ← mul_eq_one_iff_eq_inv, ← wittClass_eq_mul hP,
        wittClass_eq_one_iff]; exact hZ,
      fun {_ _} => rfl⟩) C₀
  exact ⟨D, isWittEquivalent_of_isBraidedEquivalent_small hC
    (NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.1 hD), hA⟩

end TensorCat

/-
The parameters of a labelled category after a parity twist.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.BoxParity
import Canon.Lemmas.KazhdanWenzl.BCD.TensorSquare
import Canon.Lemmas.StatementNotions.TubaWenzl.HasParameters
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The parameters after a parity twist

* `StatementNotions.isSelfDualityScalar_of_loop`: the loop of one pairing of an object of one box
  with itself is its self-duality scalar.
* `StatementNotions.exists_parityTwist`: the parity twist by `ξ` of a category labelled by all
  diagrams has the same classes at all labels and the root of unity `γ` multiplied by `ξ`.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace StatementNotions

open TubaWenzl

universe w v u

/-- The loop of one pairing of `X` with itself is its self-duality scalar, if the tensor square
of `X` has three summands. -/
theorem isSelfDualityScalar_of_loop {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsTensor ℂ C] [IsSemisimple C] {X Y Z : C}
    (h : HasThreeSummandSquare X Y Z) {a b c d : ℂ} (he : HasEigenvalues X Y Z a b c)
    (p : ExactPairing X X) (hp : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) :
    IsSelfDualityScalar ℂ X d := by
  let := p
  obtain ⟨d', P, Q, -, hd, -⟩ := h.exists_eigenDecomposition ℂ he.1.2 he.2.1.2 he.2.2.2
  have : Simple (𝟙_ C) := TensorCat.simple_unit ℂ
  rwa [← smul_left_injective ℂ (id_nonzero (𝟙_ C)) ((hd.2 p).symm.trans hp)]

variable {A : Type w} [Ring A] {B : Set A}

/-- **The parity twist.** For `ξ ^ 4 = 1` a category labelled by all diagrams with the parameters
`P`, `γ` gives one with the parameters `P`, `ξ γ` and the same classes at all labels. -/
theorem exists_parityTwist (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    {X : YoungDiagram → 𝒞.C} (h : IsBoxRuleLabelling Set.univ X) {P : Param ℂ} {γ : ℂ}
    (hX : HasParameters X P γ) {ξ : ℂˣ} (hξ : ξ ^ 4 = 1) :
    ∃ (𝒟 : BraidedCategorification.{0, w, v, u} ℂ B) (Y : YoungDiagram → 𝒟.C),
      IsBoxRuleLabelling Set.univ Y ∧
      (∀ μ, 𝒟.iso.1.symm (GrothendieckRing.mk (Y μ)) =
        𝒞.iso.1.symm (GrothendieckRing.mk (X μ))) ∧ HasParameters Y P (ξ * γ) := by
  obtain ⟨g, hg⟩ := 𝒞.exists_grading h (.of_le fun _ _ _ _ => Set.mem_univ _)
  have key : ∀ (Y : 𝒞.C) {a b : ℂ}, Nontrivial (Y ⟶ X oneBox ⊗ X oneBox) ∧
      rSymbol ℂ (X oneBox) (X oneBox) Y = a • LinearMap.id → (ξ : ℂ) * a = b → _ :=
    fun Y a b hY hab => And.intro hY.1
      (((𝒞.rSymbol_parityTwist_iff g ξ hξ (X oneBox) Y hg a).2 hY.2).trans (by rw [hab]))
  let 𝒟 := 𝒞.parityTwist g ξ hξ
  let Y : YoungDiagram → 𝒟.C := X
  have hY : IsBoxRuleLabelling Set.univ Y := h
  have heig : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) (ξ * γ * P.q)
      (-(ξ * γ) * (P.q : ℂ)⁻¹) (ξ * γ * (P.r : ℂ)⁻¹) :=
    ⟨key _ hX.1.1 (by ring), key _ hX.1.2.1 (by ring), key _ hX.1.2.2 (by ring)⟩
  refine ⟨𝒟, Y, hY, fun μ => rfl, heig, ?_⟩
  obtain ⟨⟨p⟩, hp⟩ := hX.2
  let p' : ExactPairing (Y oneBox) (Y oneBox) := Grading.Twist.exactPairing g _
    (groupCohomology.isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1 (X oneBox) (X oneBox)
  refine isSelfDualityScalar_of_loop
    (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hY (Set.mem_univ _) (Set.mem_univ _)) heig p' ?_
  have hu : Grading.Twist.coevScalar (groupCohomology.cyclicAssoc (n := 2) ξ)
      (Multiplicative.ofAdd 1) = ξ ^ 2 := by
    change (ξ ^ 2)⁻¹ * ((ξ ^ 0)⁻¹ * (ξ ^ 0)⁻¹) = ξ ^ 2
    rw [pow_zero, inv_one, mul_one, mul_one, inv_eq_iff_mul_eq_one, ← pow_add, hξ]
  change (p.coevaluation' ≫ g.scale _ (X oneBox) ▷ X oneBox) ≫ p.evaluation' =
    ((ξ * γ) ^ 2 * P.d) • 𝟙 (𝟙_ 𝒞.C)
  rw [Grading.scale_of_mem g _ hg, hu]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, hp, smul_smul]
  congr 1
  push_cast
  ring

end StatementNotions

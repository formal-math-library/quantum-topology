/-
The classification of the categories labelled by all Young diagrams.
-/
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericTriples
import Canon.Lemmas.StatementNotions.TubaWenzl.MonoidalGeneric

/-!
# The classification for the formal group `O(∞)`

From power categories for all generic parameters:

* `StatementNotions.generic_parameters`, `StatementNotions.generic_existence`,
  `StatementNotions.generic_uniqueness`: the three clauses of the classification for a ring with one
  categorification labelled by all diagrams.
* `StatementNotions.generic_monoidal`: tensor equivalence and the eigenvalues.
* `StatementNotions.generic_realised`: each triple has a categorification of some ring.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace StatementNotions

open TubaWenzl

universe w v u

/-- The triples of the formal group `O(∞)`. -/
def IsFormalTriple (q r γ : ℂ) : Prop :=
  q ≠ 0 ∧ r ≠ 0 ∧ (γ = 1 ∨ γ = Complex.I) ∧ (q = 1 ∨ q = -1 ∨ ¬IsOfFinOrder q) ∧
    (IsOfFinOrder q ∧ (r = 1 ∨ r = -1) ∨
      ¬IsOfFinOrder q ∧ ∀ n : ℤ, r ≠ q ^ n ∧ r ≠ -q ^ n)

/-- The triples of `O(∞)` are those of generic parameters. -/
theorem isFormalTriple_iff {q r γ : ℂ} : IsFormalTriple q r γ ↔ (γ = 1 ∨ γ = Complex.I) ∧
    ∃ P : Param ℂ, IsGeneric P ∧ (P.q : ℂ) = q ∧ (P.r : ℂ) = r := by
  have hone : q = 1 ∨ q = -1 → IsOfFinOrder q := by
    rintro (rfl | rfl)
    exacts [.one, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩]
  rw [exists_isGeneric_iff, IsFormalTriple]
  tauto

variable {A : Type w} [Ring A] {B : Set A} {x : A × A × A}

/-- The classes of three objects are the marked elements of the ring. -/
def HasMarks (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (x : A × A × A) (X Y Z : 𝒞.C) : Prop :=
  𝒞.iso.1 x.1 = GrothendieckRing.mk X ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y ∧
    𝒞.iso.1 x.2.2 = GrothendieckRing.mk Z

variable {𝒞₀ : BraidedCategorification.{0, w, v, u} ℂ B} {X₀ : YoungDiagram → 𝒞₀.C}

/-- If one categorification of a ring is labelled by all diagrams, with the marked elements at the
diagrams of one and two boxes, so is every other, by given objects of the marked elements. -/
theorem exists_labelling_eq (h₀ : IsBoxRuleLabelling Set.univ X₀)
    (hx₀ : HasMarks 𝒞₀ x (X₀ oneBox) (X₀ twoRow) (X₀ twoCol))
    {𝒞 : BraidedCategorification.{0, w, v, u} ℂ B} {X Y Z : 𝒞.C} (h : HasMarks 𝒞 x X Y Z) :
    ∃ W : YoungDiagram → 𝒞.C, IsBoxRuleLabelling Set.univ W ∧ W oneBox = X ∧ W twoRow = Y ∧
      W twoCol = Z := by
  classical
  obtain ⟨W, hW, hX, hY, hZ⟩ :=
    𝒞₀.exists_labelling_marks 𝒞 h₀ (Set.mem_univ _) (Set.mem_univ _) hx₀ h
  have := IsLocallyFinite.hasFiniteBiproducts ℂ 𝒞.C
  have h12 : oneBox ≠ twoRow := YoungDiagram.ne_of_cells_ne (by decide)
  have h13 : oneBox ≠ twoCol := YoungDiagram.ne_of_cells_ne (by decide)
  have h23 : twoRow ≠ twoCol := YoungDiagram.ne_of_cells_ne (by decide)
  let V := Function.update (Function.update (Function.update W oneBox X) twoRow Y) twoCol Z
  refine ⟨V, hW.congr_iso fun μ => ?_, ?_, ?_, Function.update_self ..⟩
  · simp only [V, Function.update_apply]
    split_ifs with h1 h2 h3
    · exact h1 ▸ hZ
    · exact h2 ▸ hY
    · exact h3 ▸ hX
    · exact ⟨Iso.refl _⟩
  · simp only [V, Function.update_of_ne h13, Function.update_of_ne h12, Function.update_self]
  · simp only [V, Function.update_of_ne h23, Function.update_self]

/-- **Parameters.** Every categorification has the eigenvalues of a triple of `O(∞)`. -/
theorem generic_parameters (h₀ : IsBoxRuleLabelling Set.univ X₀)
    (hx₀ : HasMarks 𝒞₀ x (X₀ oneBox) (X₀ twoRow) (X₀ twoCol))
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X Y Z : 𝒞.C) (h : HasMarks 𝒞 x X Y Z) :
    ∃ q r γ : ℂ, IsFormalTriple q r γ ∧ HasEigenvalues X Y Z (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  obtain ⟨W, hW, rfl, rfl, rfl⟩ := exists_labelling_eq h₀ hx₀ h
  obtain ⟨P, γ, hP, hγ, he, -⟩ := exists_isGeneric 𝒞 hW
  exact ⟨P.q, P.r, γ, isFormalTriple_iff.2 ⟨hγ, P, hP, rfl, rfl⟩, he⟩

/-- **Existence.** Every triple of `O(∞)` occurs for every ring with a categorification labelled by
all diagrams. -/
theorem generic_existence (hC : ∀ P : Param ℂ, IsGeneric P → HasPowerCategory.{v, u} P)
    (h₀ : IsBoxRuleLabelling Set.univ X₀)
    (hx₀ : HasMarks 𝒞₀ x (X₀ oneBox) (X₀ twoRow) (X₀ twoCol)) (q r γ : ℂ)
    (h : IsFormalTriple q r γ) :
    ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X Y Z : 𝒞.C), HasMarks 𝒞 x X Y Z ∧
      HasEigenvalues X Y Z (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  obtain ⟨hγ, P, hP, rfl, rfl⟩ := isFormalTriple_iff.1 h
  obtain ⟨𝒞, X, -, hval, he, -⟩ := exists_marked_generic hC 𝒞₀ h₀ hP (γ := γ)
    (by rcases hγ with rfl | rfl <;> simp)
  have key : ∀ {y μ}, 𝒞₀.iso.1 y = GrothendieckRing.mk (X₀ μ) →
      𝒞.iso.1 y = GrothendieckRing.mk (X μ) := fun {y μ} e => by
    rw [← RingEquiv.eq_symm_apply] at e ⊢
    rw [e, hval]
  exact ⟨𝒞, _, _, _, ⟨key hx₀.1, key hx₀.2.1, key hx₀.2.2⟩, he⟩

/-- The categories of generic parameters are reference categories. -/
theorem hasReference_univ (hC : ∀ P : Param ℂ, IsGeneric P → HasPowerCategory.{v, u} P)
    (P : Param ℂ) (hP : IsGeneric P) : HasReference.{0, v, u} Set.univ P :=
  (hasModel_of_isRegular hP.isRegular_univ (Set.mem_univ _) (Set.mem_univ _) (hC P hP)).hasReference

/-- **Uniqueness.** The eigenvalues determine the category, with the self-duality scalar if two of
them are equal. -/
theorem generic_uniqueness (hC : ∀ P : Param ℂ, IsGeneric P → HasPowerCategory.{v, u} P)
    (h₀ : IsBoxRuleLabelling Set.univ X₀)
    (hx₀ : HasMarks 𝒞₀ x (X₀ oneBox) (X₀ twoRow) (X₀ twoCol))
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X Y Z : 𝒞.C)
    (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' Y' Z' : 𝒞'.C) (a b c : ℂ)
    (h : HasMarks 𝒞 x X Y Z) (h' : HasMarks 𝒞' x X' Y' Z') (he : HasEigenvalues X Y Z a b c)
    (he' : HasEigenvalues X' Y' Z' a b c) (hd : a = b ∨ a = c ∨ b = c →
      ∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
  obtain ⟨W, hW, rfl, rfl, rfl⟩ := exists_labelling_eq h₀ hx₀ h
  obtain ⟨W', hW', rfl, rfl, rfl⟩ := exists_labelling_eq h₀ hx₀ h'
  exact exists_equivalence_of_eigenvalues (hasReference_univ hC) 𝒞 𝒞' hW hW' he he' hd

/-- **Tensor equivalence.** For different eigenvalues two categorifications are tensor equivalent
exactly when the eigenvalues agree up to a common sign, a common inversion and an exchange of the
first two. -/
theorem generic_monoidal (hC : ∀ P : Param ℂ, IsGeneric P → HasPowerCategory.{v, u} P)
    (h₀ : IsBoxRuleLabelling Set.univ X₀)
    (hx₀ : HasMarks 𝒞₀ x (X₀ oneBox) (X₀ twoRow) (X₀ twoCol))
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X Y Z : 𝒞.C)
    (𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X' Y' Z' : 𝒞'.C) (a b c a' b' c' : ℂ)
    (h : HasMarks 𝒞 x X Y Z) (h' : HasMarks 𝒞' x X' Y' Z') (he : HasEigenvalues X Y Z a b c)
    (he' : HasEigenvalues X' Y' Z' a' b' c') (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔ SameOrbit a b c a' b' c' ∨ SameOrbit b a c a' b' c' := by
  obtain ⟨W, hW, rfl, rfl, rfl⟩ := exists_labelling_eq h₀ hx₀ h
  obtain ⟨W', hW', rfl, rfl, rfl⟩ := exists_labelling_eq h₀ hx₀ h'
  exact isTensorEquivalent_iff (hasReference_univ hC) 𝒞 𝒞' hW hW' he he' hab hac hbc

/-- **Realisation.** Every triple of `O(∞)` has a categorification of some ring labelled by all
diagrams. -/
theorem generic_realised (hC : ∀ P : Param ℂ, IsGeneric P → HasPowerCategory.{v, u} P) (q r γ : ℂ)
    (h : IsFormalTriple q r γ) :
    ∃ (A : Type w) (_ : Ring A) (B : Set A) (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
      (X : YoungDiagram → 𝒞.C), IsBoxRuleLabelling Set.univ X ∧
        HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  obtain ⟨hγ, P, hP, rfl, rfl⟩ := isFormalTriple_iff.1 h
  obtain ⟨A, _, B, 𝒞₀, X₀, h₀, -⟩ := (hasModel_of_isRegular hP.isRegular_univ (Set.mem_univ _)
    (Set.mem_univ _) (hC P hP)).exists_categorification
  obtain ⟨𝒞, X, hX, -, he, -⟩ := exists_marked_generic hC 𝒞₀ h₀ hP (γ := γ)
    (by rcases hγ with rfl | rfl <;> simp)
  exact ⟨A, _, B, 𝒞, X, hX, he⟩

end StatementNotions

/-
Tensor equivalence of the categories labelled by all Young diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Monoidal
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.OrbitEquivalence
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transposed
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericOrbit
import Canon.Lemmas.StatementNotions.TubaWenzl.OneBoxUnique
import Canon.Lemmas.StatementNotions.TubaWenzl.Unique

/-!
# Tensor equivalence for generic parameters

* `StatementNotions.isTensorEquivalent_of_sameOrbit`: categories labelled by all Young diagrams with
  different eigenvalues are tensor equivalent if the eigenvalues agree up to a common sign and a
  common inversion.
* `StatementNotions.isTensorEquivalent_iff`: they are tensor equivalent exactly when this holds after
  an exchange of the first two eigenvalues or without it.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace StatementNotions

open TubaWenzl

universe w' w v u

variable {A : Type w} [Ring A] {B : Set A}

/-- A tensor equivalence carries a labelling to a labelling. -/
theorem exists_labelling_map (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (F : 𝒞.C ⥤ 𝒞'.C)
    [F.Monoidal] [F.PreservesZeroMorphisms] [F.IsEquivalence] {S : Set YoungDiagram}
    {X : YoungDiagram → 𝒞.C} (hX : IsBoxRuleLabelling S X) :
    ∃ Y : YoungDiagram → 𝒞'.C, IsBoxRuleLabelling S Y ∧
      ∀ μ ∈ S, Nonempty (F.obj (X μ) ≅ Y μ) := by
  obtain ⟨φ, hφ, hφmk⟩ := exists_ringEquiv_map F
  have hB : (𝒞.iso.1.trans φ) '' B = GrothendieckRing.simpleClasses 𝒞'.C := by
    rw [RingEquiv.coe_trans, Set.image_comp, 𝒞.iso.2, hφ]
  let 𝒟 : BraidedCategorification.{0, w, v, u} ℂ B := { 𝒞' with iso := ⟨𝒞.iso.1.trans φ, hB⟩ }
  obtain ⟨Y, hY, hval⟩ := 𝒞.exists_labelling 𝒟 hX
  refine ⟨Y, hY, fun μ hμ => ?_⟩
  have h : φ (𝒞.iso.1 (𝒞.iso.1.symm (GrothendieckRing.mk (X μ)))) = GrothendieckRing.mk (Y μ) :=
    hval μ hμ
  rw [RingEquiv.apply_symm_apply, hφmk] at h
  exact GrothendieckRing.nonempty_iso_of_mk_eq ℂ h

/-- Categories labelled by all Young diagrams with different eigenvalues are tensor equivalent if
the eigenvalues agree up to a common sign and a common inversion. -/
theorem isTensorEquivalent_of_sameOrbit
    (href : ∀ P : Param ℂ, IsGeneric P → HasReference.{w', v, u} Set.univ P)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling Set.univ X)
    (hX' : IsBoxRuleLabelling Set.univ X') {a b c a' b' c' : ℂ}
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c)
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) a' b' c') (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h : SameOrbit a b c a' b' c') :
    IsTensorEquivalent ℂ 𝒞.C 𝒞'.C := by
  have hconn : IsConnectedBelow (Set.univ : Set YoungDiagram) := .of_le fun _ _ _ _ => trivial
  have hne : ¬(a' = b' ∨ a' = c' ∨ b' = c') := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [hab, hac, hbc]
  obtain ⟨𝒟, Y, hY, hE, hev⟩ : ∃ (𝒟 : BraidedCategorification.{0, w, v, u} ℂ B)
      (Y : YoungDiagram → 𝒟.C), IsBoxRuleLabelling Set.univ Y ∧ IsTensorEquivalent ℂ 𝒞.C 𝒟.C ∧
        HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a' b' c' := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨𝒞, X, hX, .refl _ _, he⟩
    · exact ⟨𝒞.reverse, X, hX, 𝒞.isTensorEquivalent_reverse, 𝒞.hasEigenvalues_reverse he⟩
    · obtain ⟨γ, hγ⟩ := 𝒞.exists_grading hX hconn
      exact ⟨𝒞.negate γ, X, hX, 𝒞.isTensorEquivalent_negate γ, 𝒞.hasEigenvalues_negate γ hγ he⟩
    · obtain ⟨γ, hγ⟩ := 𝒞.reverse.exists_grading (X := X) hX hconn
      exact ⟨𝒞.reverse.negate γ, X, hX,
        𝒞.isTensorEquivalent_reverse.trans (𝒞.reverse.isTensorEquivalent_negate γ),
        𝒞.reverse.hasEigenvalues_negate γ hγ (𝒞.hasEigenvalues_reverse he)⟩
  obtain ⟨F, _, hF, -⟩ :=
    exists_equivalence_of_eigenvalues href 𝒟 𝒞' hY hX' hev he' fun h => (hne h).elim
  exact hE.trans (isTensorEquivalent_of_isBraidedEquivalence F hF)

/-- The first two eigenvalues change places with the diagrams of two boxes. -/
theorem hasEigenvalues_swap {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] {X Y Z : C} {a b c : ℂ}
    (h : HasEigenvalues X Y Z a b c) : HasEigenvalues X Z Y b a c :=
  ⟨h.2.1, h.1, h.2.2⟩

/-- **Tensor equivalence for generic parameters.** Categories labelled by all Young diagrams with
different eigenvalues are tensor equivalent exactly when the eigenvalues agree up to a common sign
and a common inversion, after an exchange of the first two or without it. -/
theorem isTensorEquivalent_iff
    (href : ∀ P : Param ℂ, IsGeneric P → HasReference.{w', v, u} Set.univ P)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    {X' : YoungDiagram → 𝒞'.C} (hX : IsBoxRuleLabelling Set.univ X)
    (hX' : IsBoxRuleLabelling Set.univ X') {a b c a' b' c' : ℂ}
    (he : HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c)
    (he' : HasEigenvalues (X' oneBox) (X' twoRow) (X' twoCol) a' b' c') (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    IsTensorEquivalent ℂ 𝒞.C 𝒞'.C ↔ SameOrbit a b c a' b' c' ∨ SameOrbit b a c a' b' c' := by
  refine ⟨fun ⟨F, _, hF, _⟩ => ?_, fun h => h.elim
    (isTensorEquivalent_of_sameOrbit href 𝒞 𝒞' hX hX' he he' hab hac hbc) fun h => ?_⟩
  · have := hF.1
    have := hF.2.1
    have := hF.2.2.1
    have hm := fun μ : YoungDiagram => Set.mem_univ μ
    obtain ⟨Y, hY, hFY⟩ := exists_labelling_map 𝒞 𝒞' F hX
    obtain ⟨e₁⟩ := hFY _ (hm oneBox)
    obtain ⟨e₂⟩ := hFY _ (hm twoRow)
    obtain ⟨e₁₁⟩ := hFY _ (hm twoCol)
    obtain ⟨P, γ, hP, hγ, h, -⟩ := exists_isGeneric 𝒞 hX
    obtain ⟨P', γ', hP', hγ', h', -⟩ := exists_isGeneric 𝒞' hY
    obtain ⟨rfl, rfl, rfl⟩ := h.unique he
    have hη : P.eta ≠ 0 := fun hη => (eigenvalue_eq_of_eta_eq_zero hη γ).elim hac hbc
    have h4 : ∀ {γ : ℂ}, γ = 1 ∨ γ = Complex.I → γ ^ 4 = 1 := fun h => by
      rcases h with rfl | rfl <;> simp
    have hne : γ' * P'.q ≠ -γ' * (P'.q : ℂ)⁻¹ := fun e => hP'.sq_ne_neg_one (by
      have := P'.q.ne_zero
      rcases hγ' with rfl | rfl <;> field_simp at e <;> linear_combination e)
    have := 𝒞.isTensor.toIsMultitensor
    have := 𝒞'.isTensor.toIsMultitensor
    have : MonoidalPreadditive 𝒞.C := IsMultitensor.monoidalPreadditiveB ℂ
    have : MonoidalPreadditive 𝒞'.C := IsMultitensor.monoidalPreadditiveB ℂ
    have : MonoidalLinear ℂ 𝒞.C := IsMultitensor.monoidalLinear
    have : MonoidalLinear ℂ 𝒞'.C := IsMultitensor.monoidalLinear
    obtain ⟨d, G, H, hI, hI'⟩ := exists_shared_invariants F
      (IsBoxRuleLabelling.hasThreeSummandSquare ℂ hX (hm _) (hm _)) (h4 hγ) (h4 hγ') hab hne he
      (h'.of_iso e₁.symm e₂.symm e₁₁.symm)
    have key := sameOrbit_of_invariantEquations hI hI'
      (isUnexceptional_of_forall_ne ((isGeneric_iff_of_eta_ne_zero hη).1 hP).2)
    obtain ⟨⟨i⟩, ⟨⟨j⟩, ⟨l⟩⟩ | ⟨⟨j⟩, ⟨l⟩⟩⟩ := nonempty_iso_oneBox (k := ℂ) hX' hY
    · obtain ⟨ea, eb, ec⟩ := (h'.of_iso i j l).unique he'
      exact Or.inl (by rwa [ea, eb, ec] at key)
    · obtain ⟨ea, eb, ec⟩ := (h'.of_iso i j l).unique (hasEigenvalues_swap he')
      exact Or.inr (by rw [ea, eb, ec] at key; exact key.swap)
  · have hT := hX.transpose
    rw [Set.preimage_univ] at hT
    refine isTensorEquivalent_of_sameOrbit href 𝒞 𝒞' hT hX' ?_ he' hab.symm hbc hac h
    rw [oneBox_transpose, twoRow_transpose, twoCol_transpose]
    exact hasEigenvalues_swap he

end StatementNotions

/-
Faces of a string of arrows over another string.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Faithful

/-!
# Faces of a string of arrows over another string

Let the 2-morphisms from the arrows of a string to those of another string respect the comparisons
of composites. If the cells of a tricategory lie over both strings, then some of the comparisons
with the associator and the unitors lie over each other if others do so.

* `StatementNotions.SegalTricategory.ArrowString.assocPush_of_pentagon`: five comparisons with the
  associator.
* `StatementNotions.SegalTricategory.ArrowString.assocPush_of_leftUnit`: the associator at an
  identity, from the left unitor.
* `StatementNotions.SegalTricategory.ArrowString.right_triangleComm_of_middleUnit`: the right unitor,
  from the associator and the left unitor.
-/

universe w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory.ArrowString

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}
  {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  {n : ℕ} {v : Fin (n + 1) → Obj} (S S' : ArrowString associator leftUnitor rightUnitor v)
  {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)

section Pentagon

variable {p₀₁ : S.arr i j ij ⟶ S'.arr i j ij} {p₁₂ : S.arr j k jk ⟶ S'.arr j k jk}
  {p₂₃ : S.arr k l kl ⟶ S'.arr k l kl} {p₃₄ : S.arr l m lm ⟶ S'.arr l m lm}
  {p₀₂ : S.arr i k (ij.trans jk) ⟶ S'.arr i k (ij.trans jk)}
  {p₁₃ : S.arr j l (jk.trans kl) ⟶ S'.arr j l (jk.trans kl)}
  {p₂₄ : S.arr k m (kl.trans lm) ⟶ S'.arr k m (kl.trans lm)}
  {p₀₃ : S.arr i l (ij.trans (jk.trans kl)) ⟶ S'.arr i l (ij.trans (jk.trans kl))}
  {p₁₄ : S.arr j m (jk.trans (kl.trans lm)) ⟶ S'.arr j m (jk.trans (kl.trans lm))}
  {p₀₄ : S.arr i m (ij.trans (jk.trans (kl.trans lm))) ⟶
    S'.arr i m (ij.trans (jk.trans (kl.trans lm)))}
  {n₀₁₂ : S.χ ij jk ≫ p₀₂ ≅ S'.fold ij jk p₀₁ p₁₂}
  {n₀₁₃ : S.χ ij (jk.trans kl) ≫ p₀₃ ≅ S'.fold ij (jk.trans kl) p₀₁ p₁₃}
  {n₀₁₄ : S.χ ij (jk.trans (kl.trans lm)) ≫ p₀₄ ≅ S'.fold ij (jk.trans (kl.trans lm)) p₀₁ p₁₄}
  {n₀₂₃ : S.χ (ij.trans jk) kl ≫ p₀₃ ≅ S'.fold (ij.trans jk) kl p₀₂ p₂₃}
  {n₀₂₄ : S.χ (ij.trans jk) (kl.trans lm) ≫ p₀₄ ≅ S'.fold (ij.trans jk) (kl.trans lm) p₀₂ p₂₄}
  {n₀₃₄ : S.χ (ij.trans (jk.trans kl)) lm ≫ p₀₄ ≅ S'.fold (ij.trans (jk.trans kl)) lm p₀₃ p₃₄}
  {n₁₂₃ : S.χ jk kl ≫ p₁₃ ≅ S'.fold jk kl p₁₂ p₂₃}
  {n₁₂₄ : S.χ jk (kl.trans lm) ≫ p₁₄ ≅ S'.fold jk (kl.trans lm) p₁₂ p₂₄}
  {n₁₃₄ : S.χ (jk.trans kl) lm ≫ p₁₄ ≅ S'.fold (jk.trans kl) lm p₁₃ p₃₄}
  {n₂₃₄ : S.χ kl lm ≫ p₂₄ ≅ S'.fold kl lm p₂₃ p₃₄}
  {π : ∀ {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e),
    compHom comp (assocApp associator A B C) (𝟙 D) ≫ assocApp associator A (compObj comp B C) D ≫
        compHom comp (𝟙 A) (assocApp associator B C D) ≅
      assocApp associator (compObj comp A B) C D ≫ assocApp associator A B (compObj comp C D)}

/-- If four of the faces of a string of four arrows lie over those of another one, then so does the
face without the second vertex. -/
theorem assocPush_of_pentagon (hS : S.PentagonatorOver π) (hS' : S'.PentagonatorOver π)
    (h₀₁₂₃ : AssocPush (S.ω ij jk kl) (S'.ω ij jk kl) n₀₁₂ n₀₂₃ n₁₂₃ n₀₁₃)
    (h₀₁₂₄ : AssocPush (S.ω ij jk (kl.trans lm)) (S'.ω ij jk (kl.trans lm)) n₀₁₂ n₀₂₄ n₁₂₄ n₀₁₄)
    (h₀₁₃₄ : AssocPush (S.ω ij (jk.trans kl) lm) (S'.ω ij (jk.trans kl) lm) n₀₁₃ n₀₃₄ n₁₃₄ n₀₁₄)
    (h₁₂₃₄ : AssocPush (S.ω jk kl lm) (S'.ω jk kl lm) n₁₂₃ n₁₃₄ n₂₃₄ n₁₂₄) :
    AssocPush (S.ω (ij.trans jk) kl lm) (S'.ω (ij.trans jk) kl lm) n₀₂₃ n₀₃₄ n₂₃₄ n₀₂₄ := by
  have hl := (tensorTri_isPush n₀₃₄.symm (h₀₁₂₃ (λ_ p₀₁) (λ_ p₁₂) (λ_ p₂₃))
    (IsPush.refl (λ_ p₃₄))).comp ((h₀₁₃₄ (λ_ p₀₁) (foldIso n₁₂₃.symm (λ_ p₁₂) (λ_ p₂₃))
      (λ_ p₃₄)).comp (tensorTri_isPush n₀₁₄.symm (IsPush.refl (λ_ p₀₁))
        (h₁₂₃₄ (λ_ p₁₂) (λ_ p₂₃) (λ_ p₃₄))))
  exact AssocPush.of_isEquivalence (S.isEquivalence_fold ij jk (IsEquivalence.id _)
    (IsEquivalence.id _)) (IsEquivalence.id _) (IsEquivalence.id _)
    ((hl.of_triangleComm (hS ij jk kl lm _ _ _ _) (hS' ij jk kl lm _ _ _ _)).of_comp_left
      (h₀₁₂₄ (λ_ p₀₁) (λ_ p₁₂) (foldIso n₂₃₄.symm (λ_ p₂₃) (λ_ p₃₄))))

end Pentagon

section Units

variable {q : S.arr i i le_rfl ⟶ S'.arr i i le_rfl} {p₀₁ : S.arr i j ij ⟶ S'.arr i j ij}
  {p₁₂ : S.arr j k jk ⟶ S'.arr j k jk}
  {p₀₂ : S.arr i k (ij.trans jk) ⟶ S'.arr i k (ij.trans jk)} {y : S.ι i ≫ q ≅ S'.ι i}
  {n₀₀₁ : S.χ le_rfl ij ≫ p₀₁ ≅ S'.fold le_rfl ij q p₀₁}
  {n₀₀₂ : S.χ le_rfl (ij.trans jk) ≫ p₀₂ ≅ S'.fold le_rfl (ij.trans jk) q p₀₂}
  {n₀₁₂ : S.χ ij jk ≫ p₀₂ ≅ S'.fold ij jk p₀₁ p₁₂}
  {ℓ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator (idObj id a) A B ≫ lApp leftUnitor (compObj comp A B) ≅
      compHom comp (lApp leftUnitor A) (𝟙 B)}

/-- The comparisons with the associator at an identity in the first place lie over those of another
string if the comparisons with the left unitor do so. -/
theorem assocPush_of_leftUnit (hS : S.LeftUnitOver ℓ) (hS' : S'.LeftUnitOver ℓ)
    (h₀₁ : LeftPush (S.γ ij) (S'.γ ij) y n₀₀₁)
    (h₀₂ : LeftPush (S.γ (ij.trans jk)) (S'.γ (ij.trans jk)) y n₀₀₂) :
    AssocPush (S.ω le_rfl ij jk) (S'.ω le_rfl ij jk) n₀₀₁ n₀₁₂ n₀₁₂ n₀₀₂ :=
  AssocPush.of_isEquivalence (S.isEquivalence_ι i) (IsEquivalence.id _) (IsEquivalence.id _)
    (((tensorTri_isPush n₀₁₂.symm (h₀₁ (λ_ p₀₁)) (IsPush.refl (λ_ p₁₂))).of_triangleComm
      (t := (ℓ _ _).symm) (hS ij jk _ _).inv (hS' ij jk _ _).inv).of_comp_left
        (h₀₂ (foldIso n₀₁₂.symm (λ_ p₀₁) (λ_ p₁₂))))

end Units

section Middle

variable {q : S.arr j j le_rfl ⟶ S'.arr j j le_rfl} {p : S.arr i j ij ⟶ S'.arr i j ij}
  {y : S.ι j ≫ q ≅ S'.ι j} {n₀₁₁ : S.χ ij le_rfl ≫ p ≅ S'.fold ij le_rfl p q}
  {n₁₁₁ : S.χ (le_refl j) le_rfl ≫ q ≅ S'.fold le_rfl le_rfl q q}
  {μ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
    assocApp associator A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp leftUnitor B) ≅
      compHom comp (rApp rightUnitor A) (𝟙 B)}

/-- The comparisons with the right unitor lie over those of another string if the comparisons with
the associator and with the left unitor do so. -/
theorem right_triangleComm_of_middleUnit (hS : S.MiddleUnitOver μ) (hS' : S'.MiddleUnitOver μ)
    (h₀ : AssocPush (S.ω ij le_rfl le_rfl) (S'.ω ij le_rfl le_rfl) n₀₁₁ n₀₁₁ n₁₁₁ n₀₁₁)
    (h₁ : LeftPush (S.γ (le_refl j)) (S'.γ (le_refl j)) y n₁₁₁) :
    TriangleComm (compTri (tensorTri (S'.χ ij le_rfl) (λ_ p) y) n₀₁₁)
      (rightTri rightUnitor (S'.δ ij) p) (S.δ ij).hom :=
  right_triangleComm_of_isPush (isPush_of_tensorTri rightUnitor (S'.isEquivalence_χ ij le_rfl)
    n₀₁₁.symm (S'.isEquivalence_ι j) y
    (((h₀ (λ_ p) y y).comp (tensorTri_isPush n₀₁₁.symm (IsPush.refl (λ_ p)) (h₁ y))).of_triangleComm
      (hS ij le_rfl _ _) (hS' ij le_rfl _ _)))

end Middle

end StatementNotions.SegalTricategory.ArrowString

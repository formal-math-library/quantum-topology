/-
The associator of the tricategory of a Segal diagram.
-/
import Canon.Lemmas.Bicategory.DescendTransformation
import Canon.Lemmas.StatementNotions.SegalTricategory.Extension
import Canon.Lemmas.StatementNotions.SegalTricategory.Pairing

/-!
# The associator of the tricategory of a Segal diagram

The two composites of three arrows are equivalent to the long arrow of a string. As strings are
given by their arrows, this determines an equivalence of the two composites.

* `StatementNotions.SegalTricategory.exists_associator`
-/

universe w v u uO w₁ v₁ u₁

noncomputable section

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

open Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}
  (comp : ∀ a b c : O, Arrow D a b × Arrow D b c ⥤ᵖ Arrow D a c)

section Tensor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {a b c d : O}

/-- The composite of two transformations. -/
def tensorTrans {F F' : A ⥤ᵖ Arrow D a b} {G G' : A ⥤ᵖ Arrow D b c} (θ : F ⟶ F') (ψ : G ⟶ G') :
    tensorOf comp F G ⟶ tensorOf comp F' G' :=
  .preWhisker (diag A).toPseudofunctor (.postWhisker (.prod θ ψ) (comp a b c))

variable (F : A ⥤ᵖ Arrow D a b) (G : A ⥤ᵖ Arrow D b c) (H : A ⥤ᵖ Arrow D c d)

theorem comp_assocSource : (pairing (pairing F G) H).comp (assocSource comp a b c d) =
    tensorOf comp (tensorOf comp F G) H := by
  rw [assocSource, ← Pseudofunctor.comp_assoc, pairing_comp_prodMap, Pseudofunctor.comp_id,
    Pseudofunctor.comp_assoc, Pseudofunctor.comp_assoc]

theorem comp_assocTarget : (pairing (pairing F G) H).comp (assocTarget comp a b c d) =
    tensorOf comp F (tensorOf comp G H) := by
  rw [assocTarget, ← Pseudofunctor.comp_assoc, pairing_comp_prodAssoc, ← Pseudofunctor.comp_assoc,
    pairing_comp_prodMap, Pseudofunctor.comp_id, Pseudofunctor.comp_assoc, Pseudofunctor.comp_assoc]

variable {F G H} {F₀₂ : A ⥤ᵖ Arrow D a c} {F₁₃ : A ⥤ᵖ Arrow D b d} {F₀₃ : A ⥤ᵖ Arrow D a d}

/-- The composite of three arrows, bracketed from the left, maps to a fourth. -/
def leftTrans (χ₀₁₂ : tensorOf comp F G ⟶ F₀₂) (χ₀₂₃ : tensorOf comp F₀₂ H ⟶ F₀₃) :
    (pairing (pairing F G) H).comp (assocSource comp a b c d) ⟶ F₀₃ :=
  let L := tensorTrans comp χ₀₁₂ (𝟙 H) ≫ χ₀₂₃
  .ofEq (comp_assocSource comp F G H) L L.app L.naturality .rfl .rfl

/-- The composite of three arrows, bracketed from the right, maps to a fourth. -/
def rightTrans (χ₁₂₃ : tensorOf comp G H ⟶ F₁₃) (χ₀₁₃ : tensorOf comp F F₁₃ ⟶ F₀₃) :
    (pairing (pairing F G) H).comp (assocTarget comp a b c d) ⟶ F₀₃ :=
  let M := tensorTrans comp (𝟙 F) χ₁₂₃ ≫ χ₀₁₃
  .ofEq (comp_assocTarget comp F G H) M M.app M.naturality .rfl .rfl

/-- If strings are given by three arrows, the two composites of three arrows are equivalent, and the
equivalence is compatible with the equivalences `χ` of composites with arrows of the string. -/
theorem exists_associator_of_trans (h : (pairing (pairing F G) H).IsBiequivalence)
    {χ₀₁₂ : tensorOf comp F G ⟶ F₀₂} {χ₀₂₃ : tensorOf comp F₀₂ H ⟶ F₀₃}
    {χ₁₂₃ : tensorOf comp G H ⟶ F₁₃} {χ₀₁₃ : tensorOf comp F F₁₃ ⟶ F₀₃}
    (h₀₁₂ : ∀ τ, Bicategory.IsEquivalence (χ₀₁₂.app τ))
    (h₀₂₃ : ∀ τ, Bicategory.IsEquivalence (χ₀₂₃.app τ))
    (h₁₂₃ : ∀ τ, Bicategory.IsEquivalence (χ₁₂₃.app τ))
    (h₀₁₃ : ∀ τ, Bicategory.IsEquivalence (χ₀₁₃.app τ)) :
    ∃ (E : Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
      (ω : ∀ τ, E.hom.app ((F.obj τ, G.obj τ), H.obj τ) ≫
          compHom comp (𝟙 (F.obj τ)) (χ₁₂₃.app τ) ≫ χ₀₁₃.app τ ≅
        compHom comp (χ₀₁₂.app τ) (𝟙 (H.obj τ)) ≫ χ₀₂₃.app τ), ∀ {τ τ' : A} (g : τ ⟶ τ'),
      compHom comp (compHom comp (F.map g) (G.map g)) (H.map g) ◁ (ω τ').hom ≫
          (pasteNat (compNat comp (χ₀₁₂.naturality g) (idNat (H.map g)))
            (χ₀₂₃.naturality g)).hom =
        (pasteNat (E.hom.naturality ((F.map g ×ₘ G.map g) ×ₘ H.map g))
          (pasteNat (compNat comp (idNat (F.map g)) (χ₁₂₃.naturality g))
            (χ₀₁₃.naturality g))).hom ≫ (ω τ).hom ▷ F₀₃.map g := by
  have hL τ : Bicategory.IsEquivalence ((leftTrans comp χ₀₁₂ χ₀₂₃).app τ) :=
    (isEquivalence_compHom comp (h₀₁₂ τ) (.id _)).comp (h₀₂₃ τ)
  have hM τ : Bicategory.IsEquivalence ((rightTrans comp χ₁₂₃ χ₀₁₃).app τ) :=
    (isEquivalence_compHom comp (.id _) (h₁₂₃ τ)).comp (h₀₁₃ τ)
  obtain ⟨E, ω, hω⟩ := Pseudofunctor.exists_equivalence_of_comp _ h _ _ hL hM
  exact ⟨E, ω, hω⟩

end Tensor

variable {comp} (χ : Composites comp)

/-- The associator of a Segal diagram, with its cells `ω` on the strings of three arrows. -/
theorem exists_associator (hD : IsSegal D)
    (hχ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) τ,
      Bicategory.IsEquivalence ((χ s ij jk).app τ)) :
    ∃ (associator : ∀ a b c d : O,
        Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
      (ω₀ : ∀ a b c d τ, AssocCellOf associator χ (quadruple a b c d) (i := 0) (j := 1) (k := 2)
        (l := 3) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) τ),
      ∀ a b c d, AssocNatural associator χ (quadruple a b c d) _ _ _ (ω₀ a b c d) := by
  choose E ω hω using fun a b c d : O =>
    exists_associator_of_trans comp (isBiequivalence_legs₃ hD a b c d)
      (hχ (quadruple a b c d) (i := 0) (j := 1) (k := 2) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl))
      (hχ (quadruple a b c d) (i := 0) (j := 2) (k := 3) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl))
      (hχ (quadruple a b c d) (i := 1) (j := 2) (k := 3) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl))
      (hχ (quadruple a b c d) (i := 0) (j := 1) (k := 3) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl))
  exact ⟨E, ω, hω⟩

end StatementNotions.SegalTricategory

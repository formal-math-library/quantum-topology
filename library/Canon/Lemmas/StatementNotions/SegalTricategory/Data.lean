/-
The data of the tricategory of a Segal diagram.
-/
import Canon.Lemmas.StatementNotions.SegalTricategory.Associator
import Canon.Lemmas.StatementNotions.SegalTricategory.Cells
import Canon.Lemmas.StatementNotions.SegalTricategory.Composition
import Canon.Lemmas.StatementNotions.SegalTricategory.Unitors

/-!
# The data of the tricategory of a Segal diagram

The composition, the identities, the associator and the unitors of a Segal diagram of bicategories
are chosen on the small simplices, where the Segal condition gives them, with comparisons to the
arrows of the diagram. The comparisons extend to all simplices.

* `StatementNotions.SegalTricategory.exists_leftUnitor`, `exists_rightUnitor`: the unitors.
* `StatementNotions.SegalTricategory.nonempty_tricategoryData`: all of these data.
-/

universe w v u uO

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace StatementNotions.SegalTricategory

open Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}

section Unitors

variable {comp : ∀ a b c : O, Arrow D a b × Arrow D b c ⥤ᵖ Arrow D a c}
  {id : ∀ a : O, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Arrow D a a}
  (χ : Composites comp) (ι : Units id)
  (hχ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) τ,
    Bicategory.IsEquivalence ((χ s ij jk).app τ))
  (hι : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)) τ,
    Bicategory.IsEquivalence ((ι s i).app τ))

include hχ hι

/-- The left unitors, with their comparisons on the edges. -/
theorem exists_leftUnitor : ∃ (leftUnitor : ∀ a b : O,
      Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Arrow D a b)))
    (γ₀ : ∀ a b τ, LeftCellOf leftUnitor χ ι (pair a b) (i := 0) (j := 1)
      (of_decide_eq_true rfl) τ),
    ∀ a b, LeftNatural leftUnitor χ ι (pair a b) _ (γ₀ a b) := by
  choose l γ h using fun a b : O => exists_leftUnitor_pair (id a) (comp a a b) (arrow_pair D a b)
    (ι (pair a b) 0) (χ (pair a b) (i := 0) (j := 0) (k := 1) le_rfl (of_decide_eq_true rfl))
    (hι _ _) (hχ _ _ _)
  exact ⟨l, γ, h⟩

/-- The right unitors, with their comparisons on the edges. -/
theorem exists_rightUnitor : ∃ (rightUnitor : ∀ a b : O,
      Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Arrow D a b)))
    (δ₀ : ∀ a b τ, RightCellOf rightUnitor χ ι (pair a b) (i := 0) (j := 1)
      (of_decide_eq_true rfl) τ),
    ∀ a b, RightNatural rightUnitor χ ι (pair a b) _ (δ₀ a b) := by
  choose r δ h using fun a b : O => exists_rightUnitor_pair (id b) (comp a b b) (arrow_pair D a b)
    (ι (pair a b) 1) (χ (pair a b) (i := 0) (j := 1) (k := 1) (of_decide_eq_true rfl) le_rfl)
    (hι _ _) (hχ _ _ _)
  exact ⟨r, δ, h⟩

end Unitors

/-- A diagram with the Segal condition has the data of a tricategory. -/
theorem nonempty_tricategoryData (hD : IsSegal D) : Nonempty (TricategoryData D) := by
  obtain ⟨comp, χ₀, hχ₀⟩ := exists_composition hD
  obtain ⟨id, ι₀, hι₀⟩ := exists_identity hD
  obtain ⟨χ, hχ, χ_restrict⟩ := exists_composites χ₀ hχ₀
  obtain ⟨ι, hι, ι_restrict⟩ := exists_units ι₀ hι₀
  obtain ⟨associator, ω₀, hω₀⟩ := exists_associator χ hD hχ
  obtain ⟨leftUnitor, γ₀, hγ₀⟩ := exists_leftUnitor χ ι hχ hι
  obtain ⟨rightUnitor, δ₀, hδ₀⟩ := exists_rightUnitor χ ι hχ hι
  obtain ⟨ω, hω, ω_restrict⟩ := exists_assocCells associator χ_restrict ω₀ hω₀
  obtain ⟨γ, hγ, γ_restrict⟩ := exists_leftCells leftUnitor χ_restrict ι_restrict γ₀ hγ₀
  obtain ⟨δ, hδ, δ_restrict⟩ := exists_rightCells rightUnitor χ_restrict ι_restrict δ₀ hδ₀
  exact ⟨comp, id, associator, leftUnitor, rightUnitor, χ, hχ, χ_restrict, ι, hι, ι_restrict,
    ω, hω, ω_restrict, γ, hγ, γ_restrict, δ, hδ, δ_restrict⟩

end StatementNotions.SegalTricategory

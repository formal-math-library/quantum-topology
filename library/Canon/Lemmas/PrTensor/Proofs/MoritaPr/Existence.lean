/-
The Morita categories of algebras in the 2-category of locally presentable linear categories exist.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Morita
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Rows
import Canon.PrTensor.Presentation.MoritaPr

/-!
# The Morita categories of algebras in `Pr` exist

The algebras with `n ≥ 1` compatible multiplications in the 2-category `Pr` of locally presentable
linear categories form uple Segal spaces.  So these have a completion, the Morita category of
algebras in `Pr`, which is a symmetric monoidal complete fold Segal space.

## Main results

* `PrTensor.exists_isAlgRows_of_isMoritaRows`: the Morita category is a completion of the uple Segal
  spaces of algebras.
* `PrTensor.exists_isMoritaRows`, `PrTensor.exists_isMoritaPr`: it exists.
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge
open ComparisonTheorems.TCPresentation (isNUpleSegal_of_isAlgRows_rows exists_completion_of_hom)

namespace PrTensor

variable {k : Type u} [Field k] {n : ℕ}

/-- The algebras in `Pr` form uple Segal spaces. -/
theorem isNUpleSegal_of_isAlgRows (hn : 1 ≤ n)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1)} (hY : IsAlgRows (prRows k) n Y)
    (m : SegalGamma) : IsNUpleSegal (Y.obj m) :=
  isNUpleSegal_of_isAlgRows_rows hn (PrOp2.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => PrOp2.isCoCartesianEdge_rows_map _ e he)
      (PrOp2.isCompatibleRows_realizations k) hY m

/-- **The Morita category of algebras in `Pr` is a completion of the uple Segal spaces of
algebras**, and it is symmetric monoidal and complete. -/
theorem exists_isAlgRows_of_isMoritaRows (hn : 1 ≤ n)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1)} (hB : IsMoritaRows (prRows k) n B) :
    IsSymmetricMonoidalComplete B ∧
      ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1))
        (j : Y ⋙ underlyingSegal (n + 1 + 1) ⟶ B), IsAlgRows (prRows k) n Y ∧
          (∀ m M, SSet.KanComplex ((Y.obj m).obj M)) ∧ (∀ m, IsNUpleSegal (Y.obj m)) ∧
            ∀ m, IsCompletion (j.app m) := by
  refine ⟨isSymmetricMonoidalComplete_of_isMoritaRows hn (PrOp2.isSymmetricMonoidal_rowsProj k) hB,
    ?_⟩
  obtain ⟨-, Y, j, hY, hj⟩ := hB
  exact ⟨Y, j, hY, kanComplex_of_isAlgRows (PrOp2.isSymmetricMonoidal_rowsProj k) hY,
    isNUpleSegal_of_isAlgRows hn hY, hj⟩

variable (k) in
/-- **The Morita category of algebras in `Pr` exists.** -/
theorem exists_isMoritaRows (hn : 1 ≤ n) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1), IsMoritaRows (prRows k) n B := by
  obtain ⟨Y, hY⟩ := exists_isAlgRows (PrOp2.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => PrOp2.isCoCartesianEdge_rows_map _ e he) hn
      fun _ _ => PrOp2.hasGoodRelativeTensorProducts k
  have hY' (m) : IsNFoldSegal ((Y ⋙ underlyingSegal (n + 1 + 1)).obj m) :=
    isNFoldSegal_underlyingSegal _ _
      (fun _ => kanComplex_of_isAlgRows (PrOp2.isSymmetricMonoidal_rowsProj k) hY _ _)
      (isNUpleSegal_of_isAlgRows hn hY m)
  obtain ⟨B, -, j, -, -, hj, -⟩ := exists_completion_of_hom hY' hY' (𝟙 _)
  exact ⟨B, fun _ _ => PrOp2.hasGoodRelativeTensorProducts k, Y, j, hY, hj⟩

variable (k) in
/-- **There is a Morita category of algebras with `n ≥ 1` compatible multiplications in `Pr`**, and
it is a symmetric monoidal complete fold Segal space. -/
theorem exists_isMoritaPr (hn : 1 ≤ n) :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (n + 1 + 1),
      IsMoritaPr k n A ∧ IsSymmetricMonoidalComplete A := by
  obtain ⟨B, hB⟩ := exists_isMoritaRows k hn
  have hs := (exists_isAlgRows_of_isMoritaRows hn hB).1
  exact ⟨B, ⟨fun m K => (hs.2 m).2.1 K.unop, B, hB, _, 𝟙 _, 𝟙 _,
    fun _ _ => ⟨isWeakEquivalence_id _, isWeakEquivalence_id _⟩⟩, hs⟩

end PrTensor

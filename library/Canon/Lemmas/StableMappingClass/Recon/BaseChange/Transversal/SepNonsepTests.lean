/-
The base change of separating against non-separating gluing on Deligne–Mumford data.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointMixed
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Sheet
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.SepNonsep

/-!
# Separating against non-separating gluing on Deligne–Mumford data

Every piece of the fibre product of a separating and a non-separating gluing has a transversal
point with smooth factors, which no other piece meets and which lies over a curve with two nodes.
Its test germ gives the piece the coefficient one.

## Main results

* `hasUnitTest_loopSide`: the test germs.
* `sepNonsepPieces_of_isDeligneMumford`: `SepNonsepPieces`.
-/

open AlgebraicTopology Set ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}

/-- **Each piece with a loop on a side has a test germ.** -/
theorem hasUnitTest_loopSide (hM : M.IsDeligneMumford) (he : IsGluingHomeomorph M e)
    [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] (A : FamilyAtlases M e)
    (g g' n g₁ n₁ g₂ n₂ : ℕ) (h : g' + 1 = g) (hg : g₁ + g₂ = g)
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (i : LoopSide g₁ g₂) :
    HasUnitTest (A.isAtlas_pairChart (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂ + 1) rfl)
      (A.isAtlas g n) (A.isAtlas g' (n + 2))
      (fun j => A.isAtlas_pairChart (loopSideType_dim hg l h₁ h₂ j).2.2) (labelGlue M hg l)
      (M.glueNonsep (n := n) h).hom
      (fun j => (loopSideFst M h hg l j).prodMk (loopSideSnd M g₁ n₁ g₂ n₂ j))
      (threeNodeSet (e g n) (labelGlue M hg l)) i := by
  have := card_labels l
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  have := connectedSpace_space hM (show 2 < 2 * g + n by omega)
  have := connectedSpace_space hM (show 2 < 2 * g' + (n + 2) by omega)
  obtain ⟨s₁, s₂, hdZ⟩ := loopSideType_dim hg l h₁ h₂ i
  have := connectedSpace_space hM s₁
  have := connectedSpace_space hM s₂
  obtain ⟨z, -, hz₁, hz₂, ⟨T⟩⟩ := exists_transversalPoint_glueNonsep_labelGlue he A h hg l h₁ h₂
    rfl i hdZ isOpen_univ univ_nonempty
  refine T.hasUnitTest (Z' := fun j : LoopSide g₁ g₂ => LoopSideSpace M (n₁ := n₁) (n₂ := n₂) j)
    (A.isAtlas g' (n + 2)) (A.isAtlas g n) (A.isAtlas_pairChart rfl)
    (fun j => A.isAtlas_pairChart (loopSideType_dim hg l h₁ h₂ j).2.2) (by omega) (by omega)
    (glueNonsep_loopSideFst he h hg l i) (isClosed_threeNodeSet (e g n) _ (by omega))
    (fun hmem => ?_) fun j hj z' heq => hj ?_
  · have hn : 3 ≤ moduliNodes (e g n (labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i z))) := hmem
    rw [← glueNonsep_loopSideFst he h hg l i z, he.moduliNodes_glueNonsep] at hn
    have h1 := he.moduliNodes_eq_zero_iff.2 hz₁
    have h2 := he.moduliNodes_eq_zero_iff.2 hz₂
    rcases i with i | i <;> simp only [loopSideFst] at hn <;>
      erw [he.moduliNodes_labelGlue] at hn <;> simp only [loopSideType] at * <;> omega
  · exact congrArg Sigma.fst (loopSide_eq_of_notMem_boundary he h hg l i j z z' hz₁ hz₂
      (Prod.ext_iff.1 heq).2 (Prod.ext_iff.1 heq).1)

/-- **`SepNonsepPieces` holds on Deligne–Mumford data.** -/
theorem sepNonsepPieces_of_isDeligneMumford (hM : M.IsDeligneMumford) : SepNonsepPieces M := by
  obtain ⟨e₀, -⟩ := id hM
  have (g n : ℕ) : T2Space (M.space g n) :=
    have := t2Space g n
    (e₀ g n).symm.t2Space
  have := compactSpace_space hM
  obtain ⟨e, he, ⟨A⟩⟩ := exists_familyAtlases M hM
  exact sepNonsepPieces_of_tests hM he A (hasUnitTest_loopSide hM he A)

end StableMappingClass.Recon

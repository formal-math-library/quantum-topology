/-
The test germs of non-separating against separating gluing.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointMixed
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Sheet
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.NonsepSep

/-!
# Non-separating against separating gluing on Deligne–Mumford data

Each piece has a transversal point over the curves with two nodes, met by that piece alone, hence
a test germ.  So the base change of the two gluings holds with all coefficients one.

## Main results

* `nonsepSepTests_of_isDeligneMumford`: the test germs.
* `nonsepSepPieces_of_isDeligneMumford`: the base change.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- **Every piece of non-separating against separating gluing has a test germ.** -/
theorem nonsepSepTests_of_isDeligneMumford (hM : M.IsDeligneMumford) : NonsepSepTests M := by
  intro _ _ e he A g g' n h g₁ n₁ g₂ n₂ hg l h₁ h₂ i
  have hn := card_labels l
  have := connectedSpace_space hM (show 2 < 2 * g' + (n + 2) by omega)
  have := connectedSpace_space hM (show 2 < 2 * g + n by omega)
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  have hne : Nonempty (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) := by
    have := connectedSpace_space hM (loopSideType_dim hg l h₁ h₂ i).1
    have := connectedSpace_space hM (loopSideType_dim hg l h₁ h₂ i).2.1
    infer_instance
  obtain ⟨w, -, hw₁, hw₂, ⟨T⟩⟩ := exists_transversalPoint_labelGlue_glueNonsep he A h hg l h₁ h₂
    rfl i (loopSideType_dim hg l h₁ h₂ i).2.2 isOpen_univ Set.univ_nonempty
  refine T.hasUnitTest (q' := loopSideSnd M g₁ n₁ g₂ n₂) (η' := loopSideFst M h hg l)
    (A.isAtlas_pairChart rfl) (A.isAtlas g n) (A.isAtlas g' (n + 2))
    (fun i => A.isAtlas_pairChart (loopSideType_dim hg l h₁ h₂ i).2.2) (by omega) (by omega)
    (fun w' => (glueNonsep_loopSideFst he h hg l i w').symm)
    (isClosed_threeNodeSet (e g n) _ (by omega)) (fun hw => ?_) (fun j hj w' heq => hj ?_)
  · have h2 : moduliNodes (e g n (M.glueNonsep (n := n) h (loopSideFst M h hg l i w))) = 2 := by
      have e₁ := he.moduliNodes_eq_zero_iff.2 hw₁
      have e₂ := he.moduliNodes_eq_zero_iff.2 hw₂
      have hsum : moduliNodes (e g' (n + 2) (loopSideFst M h hg l i w)) =
          moduliNodes (e _ _ w.1) + moduliNodes (e _ _ w.2) + 1 := by
        rcases i with z | z <;> exact he.moduliNodes_labelGlue _ _ w
      rw [he.moduliNodes_glueNonsep]
      omega
    exact absurd (h2 ▸ hw : (3 : ℕ) ≤ 2) (by omega)
  · exact congrArg Sigma.fst (loopSide_eq_of_notMem_boundary he h hg l i j w w' hw₁ hw₂
      (congrArg Prod.fst heq) (congrArg Prod.snd heq))

/-- **Non-separating against separating gluing on Deligne–Mumford data.** -/
theorem nonsepSepPieces_of_isDeligneMumford (hM : M.IsDeligneMumford) : NonsepSepPieces M :=
  nonsepSepPieces_of_tests hM (nonsepSepTests_of_isDeligneMumford hM)

end StableMappingClass.Recon

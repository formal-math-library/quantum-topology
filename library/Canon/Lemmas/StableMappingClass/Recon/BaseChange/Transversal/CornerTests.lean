/-
Test germs on the families of curves with two non-separating nodes.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointPure.NonsepNonsep
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Sheet

/-!
# Tests in every open part of the corners

With three marks or more every nonempty open part of a family of corners has a transversal point
at which the exchange of the two ends moves the cut, so no other family comes there: it has a test
germ seen by that family alone.

## Main results

* `StableMappingClass.Recon.cornerTests_of_isDeligneMumford`: `CornerTests M`.
-/

open Set Function Topology Filter
open AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} [∀ g n, T2Space (M.space g n)]
  [∀ g n, CompactSpace (M.space g n)] {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) (A : FamilyAtlases M e) {g g' n m : ℕ}

include he in
/-- A general point of an open part of a family is transversal. -/
private theorem exists_transversalPoint_corner (h : g' + 1 = g) (hn : 3 ≤ n)
    (hm : m + 2 = 3 * g' + n) (i : CornerIndex g' n) {O : Set (CornerSpace M g' n i)}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ w ∈ O, moduliNodes (e g n (M.glueNonsep (n := n) h (cornerFst M g' n i w))) < 3 ∧
      exchangeLast M g' n (cornerFst M g' n i w) ≠ cornerFst M g' n i w ∧
      Nonempty (TransversalPoint (A.weight g' (n + 2)) (A.chart g' (n + 2)) (A.weight g n)
        (A.chart g n) (A.weight g' (n + 2)) (A.chart g' (n + 2)) (A.cornerWeight g' n i)
        (A.cornerChart hm i) (M.glueNonsep (n := n) h).hom (M.glueNonsep (n := n) h).hom
        (cornerFst M g' n i) (cornerSnd M g' n i) w) := by
  rcases i with z | ⟨t, b⟩
  · obtain ⟨w, hw, h2, hfix, hT⟩ :=
      exists_transversalPoint_loops he A (by omega) h z.2 hO hne
    obtain rfl : 3 * (z.1 : ℕ) + (n + 2 + 2) - 3 = m := by have := z.2; omega
    exact ⟨w, hw, h2.trans_lt (Nat.lt_succ_self 2), hfix, hT⟩
  · obtain ⟨w, hw, h2, hfix, hT⟩ := exists_transversalPoint_splitPair he A hn h t (m := m) (by
        have := cornerIndex_dim (n := n) (.inr (t, b))
        dsimp only at this
        omega) hO hne
    refine ⟨w, hw, h2.trans_lt (Nat.lt_succ_self 2), hfix, hT _ ?_⟩
    cases b
    exacts [Or.inl rfl, Or.inr rfl]

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- **Every open part of every family of corners has a test germ.** -/
theorem cornerTests_of_isDeligneMumford (hM : M.IsDeligneMumford) : CornerTests M := by
  intro _ _ e he A g g' n h hn hs m hm i O hO hne
  have hg : 2 < 2 * g + n := by omega
  have := connectedSpace_space hM hs
  have := connectedSpace_space hM hg
  obtain ⟨w, hw, hlt, hfix, ⟨T⟩⟩ := exists_transversalPoint_corner he A h hn hm i hO hne
  refine ⟨w, hw, fun S₁ hS₁ hwS => T.hasUnitTest (A.isAtlas g' (n + 2)) (A.isAtlas g n)
    (A.isAtlas g' (n + 2)) (A.isAtlas_cornerChart hm) (by omega) (by omega)
    (fun w' => glueNonsep_cornerSnd he h i w') hS₁ hwS fun j hj w' heq => ?_⟩
  rcases corner_eq_or_fixed he h (by omega) i j w w' hlt (congrArg Prod.snd heq)
    (congrArg Prod.fst heq) with h' | h'
  · exact hj (congrArg Sigma.fst h')
  · exact hfix h'

end StableMappingClass.Recon

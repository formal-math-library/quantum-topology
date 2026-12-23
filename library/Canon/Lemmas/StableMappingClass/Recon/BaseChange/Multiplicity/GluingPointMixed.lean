/-
Transversal points of the pieces with a loop on one side of a separating node.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointMixed.Presentation
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingWeights

/-!
# Transversal points of non-separating against separating gluing

In every nonempty open subset of a piece with a loop on one side of a separating node there is a
point over two smooth curves near which the weight of the glued curve is constant, and there the
two gluing maps meet transversally, whichever of them is pulled back.

## Main results

* `exists_transversalPoint_glueNonsep_labelGlue`: separating pulled back by non-separating.
* `exists_transversalPoint_labelGlue_glueNonsep`: the other way round.
-/

open Function Set Filter Topology AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} [∀ g n, T2Space (M.space g n)]
  [∀ g n, CompactSpace (M.space g n)] {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) (A : FamilyAtlases M e) {g g' n g₁ n₁ g₂ n₂ m : ℕ}
include he

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- The curve of a piece glued at both places has the nodes of the two and two more. -/
private theorem moduliNodes_loopSide (h : g' + 1 = g) (hg : g₁ + g₂ = g)
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (i : LoopSide g₁ g₂)
    (z : LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) :
    moduliNodes (e g n (M.glueNonsep (n := n) h (loopSideFst M h hg l i z))) =
      moduliNodes (e _ _ z.1) + moduliNodes (e _ _ z.2) + 2 := by
  rw [he.moduliNodes_glueNonsep]
  rcases i with j | j <;> exact congrArg (· + 1) (he.moduliNodes_labelGlue _ _ z)

/-- Every nonempty open set of a piece has a point over two smooth curves near which the weight
of the glued curve is constant. -/
private theorem exists_generalPoint (h : g' + 1 = g) (hg : g₁ + g₂ = g)
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (i : LoopSide g₁ g₂) (hs : 2 < 2 * g + n)
    {U : Set (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, moduliNodes (e _ _ z.1) = 0 ∧ moduliNodes (e _ _ z.2) = 0 ∧
      ∀ᶠ z' in 𝓝 z, A.weight g n (M.glueNonsep (n := n) h (loopSideFst M h hg l i z')) =
        A.weight g n (M.glueNonsep (n := n) h (loopSideFst M h hg l i z)) := by
  set V : Set (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i) :=
    {z | moduliNodes (e g n (M.glueNonsep (n := n) h (loopSideFst M h hg l i z))) < 3}
  have hnodes := moduliNodes_loopSide he h hg l i
  have hV : IsOpen V := by
    rw [← isClosed_compl_iff]
    simp only [V, compl_ofPred, not_lt]
    exact (isClosed_le_moduliNodes hs 3).preimage ((e g n).continuous.comp
      ((M.glueNonsep (n := n) h).hom.continuous.comp (loopSideFst M h hg l i).continuous))
  obtain ⟨z, hz, hz₁, hz₂⟩ : ∃ z ∈ U, moduliNodes (e _ _ z.1) = 0 ∧
      moduliNodes (e _ _ z.2) = 0 :=
    ((dense_smoothLocus M e _ _).prod (dense_smoothLocus M e _ _)).exists_mem_open
      hU hne |>.imp fun z hz => ⟨hz.2, hz.1⟩
  obtain ⟨z, ⟨hzU, hzV⟩, hconst⟩ := exists_mem_eventually_weight_eq (A.isAtlas g n)
    ((M.glueNonsep (n := n) h).hom.comp (loopSideFst M h hg l i)) (hU.inter hV)
    ⟨z, hz, show _ < 3 by rw [hnodes, hz₁, hz₂]; omega⟩
  have : _ < 3 := hzV
  rw [hnodes] at this
  exact ⟨z, hzU, by omega, by omega, hconst⟩

variable (h : g' + 1 = g) (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
  (s₁ : 2 < 2 * g₁ + (n₁ + 1)) (s₂ : 2 < 2 * g₂ + (n₂ + 1)) {dP : ℕ}
  (hdP : 3 * g₁ + (n₁ + 1) - 3 + (3 * g₂ + (n₂ + 1) - 3) = dP) (i : LoopSide g₁ g₂)
  (hdZ : 3 * (loopSideType g₁ n₁ g₂ n₂ i).1.1 + (loopSideType g₁ n₁ g₂ n₂ i).1.2 - 3 +
    (3 * (loopSideType g₁ n₁ g₂ n₂ i).2.1 + (loopSideType g₁ n₁ g₂ n₂ i).2.2 - 3) = m)
  {U : Set (LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i)} (hU : IsOpen U) (hne : U.Nonempty)

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- The fibre product of the two maps lies over curves with two nodes. -/
private theorem two_le_moduliNodes {x : M.space g' (n + 2)}
    {y : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    (hxy : (M.glueNonsep (n := n) h).hom x = labelGlue M hg l y) :
    2 ≤ moduliNodes (e g n ((M.glueNonsep (n := n) h).hom x)) := by
  obtain ⟨j, w, -, rfl⟩ := exists_loopSide_of_glueNonsep_eq_labelGlue he h hg l x y hxy
  exact le_of_le_of_eq le_add_self (moduliNodes_loopSide he h hg l j w).symm

include s₁ s₂ hU hne

/-- **A transversal point of a piece, separating gluing pulled back by non-separating.** -/
theorem exists_transversalPoint_glueNonsep_labelGlue :
    ∃ z ∈ U, z.1 ∉ M.toModularGluingData.boundary _ _ ∧ z.2 ∉ M.toModularGluingData.boundary _ _ ∧
      Nonempty (TransversalPoint (A.weight g' (n + 2)) (A.chart g' (n + 2))
      (A.weight g n) (A.chart g n) (A.pairWeight g₁ (n₁ + 1) g₂ (n₂ + 1)) (A.pairChart hdP)
      (A.pairWeight _ _ _ _) (A.pairChart hdZ) (M.glueNonsep (n := n) h).hom (labelGlue M hg l)
      (loopSideFst M h hg l i) (loopSideSnd M g₁ n₁ g₂ n₂ i) z) := by
  have hn := card_labels l
  have hs : 2 < 2 * g' + (n + 2) := by omega
  have hsY : 2 < 2 * g + n := by omega
  obtain ⟨z, hz, hz₁, hz₂, hconst⟩ := exists_generalPoint he A h hg l i hsY hU hne
  let F := A.nonsepPresentation he h hs
  let G := A.labelPresentation he hg l s₁ s₂ hdP
  have hF : F.joins.ncard = 1 := ncard_singleton _
  have hG : G.joins.ncard = 1 := ncard_singleton _
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_loopSide he A hg l s₁ s₂ i hdZ
    ((M.glueNonsep (n := n) h).hom.comp (loopSideFst M h hg l i))
    (glueNonsep_loopSideFst he h hg l i)
  have hd := (loopSideType_dim hg l s₁ s₂ i).2.2
  have hcomm : ∀ w, labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i w) =
      (M.glueNonsep (n := n) h).hom (loopSideFst M h hg l i w) :=
    fun w => (glueNonsep_loopSideFst he h hg l i w).symm
  have h2 : moduliNodes (e g n ((M.glueNonsep (n := n) h).hom (loopSideFst M h hg l i z))) = 2 := by
    rw [moduliNodes_loopSide he h hg l i z, hz₁, hz₂]
  have hfib := fun (w : M.space g' (n + 2) × (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)))
    (hw : (M.glueNonsep (n := n) h).hom w.1 = labelGlue M hg l w.2) =>
      two_le_moduliNodes he h hg l hw
  exact ⟨z, hz, he.moduliNodes_eq_zero_iff.1 hz₁, he.moduliNodes_eq_zero_iff.1 hz₂,
    exists_transversalPoint_of_gluingPresentations hsY (by omega) (by omega) (by omega)
      (A.isChartOf g n hsY) F G Q hF hG hQ hcomm h2 hconst (Eventually.of_forall hfib)
      (fun z' hq hη => eq_of_heq (Sigma.mk.inj_iff.1 (loopSide_eq_of_notMem_boundary he h hg l i i
        z z' (he.moduliNodes_eq_zero_iff.1 hz₁) (he.moduliNodes_eq_zero_iff.1 hz₂) hη hq)).2)
      (weight_mul_weight_eq_of_separating hsY (A.isChartOf g n hsY) hF hG hQ hcomm h2
        (Eventually.of_forall hfib) (Or.inr (inferInstanceAs (Nontrivial Bool))))⟩

/-- **A transversal point of a piece, non-separating gluing pulled back by separating.** -/
theorem exists_transversalPoint_labelGlue_glueNonsep :
    ∃ z ∈ U, z.1 ∉ M.toModularGluingData.boundary _ _ ∧ z.2 ∉ M.toModularGluingData.boundary _ _ ∧
      Nonempty (TransversalPoint (A.pairWeight g₁ (n₁ + 1) g₂ (n₂ + 1)) (A.pairChart hdP)
      (A.weight g n) (A.chart g n) (A.weight g' (n + 2)) (A.chart g' (n + 2))
      (A.pairWeight _ _ _ _) (A.pairChart hdZ) (labelGlue M hg l) (M.glueNonsep (n := n) h).hom
      (loopSideSnd M g₁ n₁ g₂ n₂ i) (loopSideFst M h hg l i) z) := by
  have hn := card_labels l
  have hs : 2 < 2 * g' + (n + 2) := by omega
  have hsY : 2 < 2 * g + n := by omega
  obtain ⟨z, hz, hz₁, hz₂, hconst⟩ := exists_generalPoint he A h hg l i hsY hU hne
  let F := A.nonsepPresentation he h hs
  let G := A.labelPresentation he hg l s₁ s₂ hdP
  have hF : F.joins.ncard = 1 := ncard_singleton _
  have hG : G.joins.ncard = 1 := ncard_singleton _
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_loopSide he A hg l s₁ s₂ i hdZ
    ((labelGlue M hg l).comp (loopSideSnd M g₁ n₁ g₂ n₂ i)) fun _ => rfl
  have hd := (loopSideType_dim hg l s₁ s₂ i).2.2
  have hcomm := glueNonsep_loopSideFst he h hg l i
  have h2 : moduliNodes (e g n (labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i z))) = 2 := by
    rw [← hcomm, moduliNodes_loopSide he h hg l i z, hz₁, hz₂]
  have hconst' : ∀ᶠ z' in 𝓝 z, A.weight g n (labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i z')) =
      A.weight g n (labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i z)) := by
    simpa only [← hcomm] using hconst
  have hfib := fun (w : (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) × M.space g' (n + 2))
    (hw : labelGlue M hg l w.1 = (M.glueNonsep (n := n) h).hom w.2) =>
      le_of_le_of_eq (two_le_moduliNodes he h hg l hw.symm)
        (congrArg (fun y => moduliNodes (e g n y)) hw.symm)
  exact ⟨z, hz, he.moduliNodes_eq_zero_iff.1 hz₁, he.moduliNodes_eq_zero_iff.1 hz₂,
    exists_transversalPoint_of_gluingPresentations hsY (by omega) (by omega) (by omega)
      (A.isChartOf g n hsY) G F Q hG hF hQ hcomm h2 hconst' (Eventually.of_forall hfib)
      (fun z' hη hq => eq_of_heq (Sigma.mk.inj_iff.1 (loopSide_eq_of_notMem_boundary he h hg l i i
        z z' (he.moduliNodes_eq_zero_iff.1 hz₁) (he.moduliNodes_eq_zero_iff.1 hz₂) hη hq)).2)
      (weight_mul_weight_eq_of_separating hsY (A.isChartOf g n hsY) hG hF hQ hcomm h2
        (Eventually.of_forall hfib) (Or.inl (inferInstanceAs (Nontrivial Bool))))⟩

end StableMappingClass.Recon

/-
The two-join presentation of a piece with a loop on one side of a separating node.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointGeneral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointMixed.Values
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.NonsepSep

/-!
# Presentations of the pieces with a loop on a side

The map of a piece to the curves with both nodes is gluing along the loop and the separating
node, on either side.

## Main definitions

* `loopSidePresentation`: the presentation by the pattern.

## Main results

* `exists_gluingPresentation_loopSide`: the presentations.
-/

open Function Set AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} [∀ g n, T2Space (M.space g n)]
  [∀ g n, CompactSpace (M.space g n)] {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}

variable (he : IsGluingHomeomorph M e) {g n z g₁ g₂ n₁ n₂ m : ℕ}
include he

/-- **A map which glues a loop and a separating node is presented by the pattern**, through a
parametrisation of its source by the classes of the two curves glued. -/
def loopSidePresentation (h₁ : z + 1 = g₁) (hg : g₁ + g₂ = g)
    (σ : Equiv.Perm (Fin (n₁ + 1 + 2))) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) {Z : Type 1}
    [TopologicalSpace Z] {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart m Z} (F : C(Z, M.space g n))
    {point : (∀ b, StableNodalCurve.Moduli (cond b g₂ z) (cond b (n₂ + 1) (n₁ + 1 + 2))) → Z}
    (hX : ClassProduct wZ chartZ (fun b => cond b g₂ z)
      (fun b => cond b (n₂ + 1) (n₁ + 1 + 2)) point)
    (hF : ∀ w, F (point w) = labelGlue M hg l (M.glueNonsep (n := n₁ + 1) h₁
      (M.relabel (g := z) σ ((e z (n₁ + 1 + 2)).symm (w false))),
      (e g₂ (n₂ + 1)).symm (w true))) :
    GluingPresentation (e g n) wZ chartZ F :=
  GluingPresentation.ofPattern (isGluingPattern_loopSide h₁ hg σ l) hX fun w => by
    choose Cs hCs using fun b => exists_mk_eq (w b)
    obtain rfl : (fun b => StableNodalCurve.Moduli.mk (Cs b)) = w := funext hCs
    obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_loopSide h₁ hg σ l) Cs
    rw [glueMap_eq (isGluingPattern_loopSide h₁ hg σ l) hC, hF]
    exact he.apply_labelGlue_glueNonsep h₁ hg σ l Cs C hC

/-- **The presentations of the maps of a piece to the curves with both nodes.** -/
theorem exists_gluingPresentation_loopSide (A : FamilyAtlases M e)
    (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (s₁ : 2 < 2 * g₁ + (n₁ + 1))
    (s₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : LoopSide g₁ g₂)
    (hdZ : 3 * (loopSideType g₁ n₁ g₂ n₂ i).1.1 + (loopSideType g₁ n₁ g₂ n₂ i).1.2 - 3 +
      (3 * (loopSideType g₁ n₁ g₂ n₂ i).2.1 + (loopSideType g₁ n₁ g₂ n₂ i).2.2 - 3) = m)
    (F : C(LoopSideSpace M (n₁ := n₁) (n₂ := n₂) i, M.space g n))
    (hF : ∀ w, F w = labelGlue M hg l (loopSideSnd M g₁ n₁ g₂ n₂ i w)) :
    ∃ Q : GluingPresentation (e g n) (A.pairWeight _ _ _ _) (A.pairChart hdZ) F,
      Q.joins.ncard = 2 := by
  rcases i with ⟨⟨z, hz⟩, hz'⟩ | ⟨⟨z, hz⟩, hz'⟩ <;> simp only at hz'
  · exact ⟨loopSidePresentation he hz' hg
      (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2))) l F
      (A.classProduct_pair_either (gs := fun b => cond b g₂ z)
        (ns := fun b => cond b (n₂ + 1) (n₁ + 1 + 2)) false
        (show 2 < 2 * z + (n₁ + 1 + 2) by omega) s₂ hdZ) fun w => hF _,
      ncard_loopSideJoins _⟩
  · exact ⟨loopSidePresentation he hz' (add_comm g₂ g₁ ▸ hg)
      (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))
      ((Equiv.sumComm _ _).trans l) F
      (A.classProduct_pair_either (gs := fun b => cond b g₁ z)
        (ns := fun b => cond b (n₁ + 1) (n₂ + 1 + 2)) true
        s₁ (show 2 < 2 * z + (n₂ + 1 + 2) by omega) hdZ)
      fun w => (hF _).trans (DFunLike.congr_fun (labelGlue_swap M hg (add_comm g₂ g₁ ▸ hg) l)
        (glueNonsepNew M (n := n₂) hz' _, _)).symm, ncard_loopSideJoins _⟩

end StableMappingClass.Recon

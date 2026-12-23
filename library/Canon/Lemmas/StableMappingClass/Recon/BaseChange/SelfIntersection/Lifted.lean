/-
The self-intersection of non-separating gluing through two spheres in the node.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Labels
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Maps

/-!
# The self-intersection pulled back to the middle of two spheres

With two further points the cut between the two spheres in the node is far from the diagonal of
the corners, and the branch there has trivial normal class, as the two spheres deform into one.
So the self-intersection of non-separating gluing is the pull-back along that cut of the corners
alone of the gluing with the two further points: the curves with two nodes.

## Main definitions

* `StableMappingClass.Recon.middleLift`, `forgetNew`: the cut between the spheres, among the
  curves with two further points before the branches, and its left inverse.
* `StableMappingClass.Recon.NonsepNonsepLifted M`: the statement.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g g' n : ℕ} (M : ModuliIntersectionData.{1})

/-- The cut between the two spheres, with the branches labelled last. -/
def middleLift (pt : M.space 0 3) : C(M.space g' (n + 2), M.space g' (n + 2 + 2)) :=
  (M.relabel (g := g') (pairExchange n)).hom.comp (middleCut M pt)

/-- Forgetting the two points before the branches. -/
def forgetNew (hs' : 2 < 2 * g' + (n + 2)) : C(M.space g' (n + 2 + 2), M.space g' (n + 2)) :=
  (M.forget hs').comp ((M.forget (show 2 < 2 * g' + (n + 3) by omega)).comp
    (M.relabel (g := g') (pairExchange n)).hom)

/-- **The self-intersection is the pull-back of the corners with two further points**, along the
cut between two spheres in the node. -/
def NonsepNonsepLifted : Prop :=
  ∀ g g' n (h : g' + 1 = g), 1 ≤ n → ∀ (hs' : 2 < 2 * g' + (n + 2)) (pt : M.space 0 3)
    (y : ComplexCohomology (M.space g' (n + 2))),
  ComplexCohomology.pullback
    (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom y = y →
  ∀ (γ₁ : {z : Fin g' // (z : ℕ) + 1 = g'} → ComplexCohomology (M.space g' (n + 2 + 2)))
    (γ₂ : LegSplit g' (n + 2) 1 1 → ComplexCohomology (M.space g' (n + 2 + 2))),
  (∀ z : {z : Fin g' // (z : ℕ) + 1 = g'}, IsPushforward (M.glueNonsep (n := n + 2 + 2) z.2).hom
    (M.integral (z.1 : ℕ) (n + 2 + 2 + 2)) (M.integral g' (n + 2 + 2))
    (ComplexCohomology.pullback ((M.glueNonsep (n := n + 2 + 2) z.2).hom.comp
      (M.relabel (g := (z.1 : ℕ)) (pairExchange (n + 2))).hom)
        (ComplexCohomology.pullback (forgetNew M hs') y)) (γ₁ z)) →
  (∀ t : LegSplit g' (n + 2) 1 1, IsPushforward (labelGlue M t.genus_eq (splitPair t.label))
    (pairIntegral M t.genusFst (t.legs.card + 1 + 1) t.genusSnd (t.legsᶜ.card + 1 + 1))
    (M.integral g' (n + 2 + 2))
    (ComplexCohomology.pullback ((labelGlue M t.genus_eq (splitPair t.label)).comp
      ((M.relabel (g := t.genusFst)
          (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))).hom.prodMap
        (M.relabel (g := t.genusSnd)
          (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
            (Fin.last (t.legsᶜ.card + 1)))).hom))
        (ComplexCohomology.pullback (forgetNew M hs') y)) (γ₂ t)) →
  ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (loopPush M h y) =
    ComplexCohomology.pullback (middleLift M pt) (∑ z, γ₁ z + (2 : ℂ) • ∑ t, γ₂ t)

variable {M}

/-- Gluing the cut gives the two spheres in the node. -/
theorem glueNonsep_comp_middleLift (h : g' + 1 = g) (pt : M.space 0 3) :
    (M.glueNonsep (g' := g') (n := n + 2) h).hom.comp (middleLift M pt) =
      doubleSphere M (n := n) h pt :=
  rfl

/-- **Forgetting the two points undoes the cut.** -/
theorem forgetNew_comp_middleLift (hM : M.IsDeligneMumford) (hs' : 2 < 2 * g' + (n + 2))
    (pt : M.space 0 3) : (forgetNew M hs').comp (middleLift M pt) = ContinuousMap.id _ := by
  refine Eq.trans ?_ (forget_forget_comp_middleCut hM hs' pt)
  rw [forgetNew, middleLift, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
  congr 2
  rw [← ContinuousMap.comp_assoc, relabel_hom_comp]
  rw [pairExchange_mul_self, M.relabel_one]
  rfl

end StableMappingClass.Recon

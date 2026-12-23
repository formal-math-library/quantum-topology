/-
Non-separating against non-separating from the lifted statement.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingCalculusOfParts
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.CornerSections
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.SelfIntersection.Lifted

/-!
# The self-intersection of non-separating gluing

The cut between the two spheres is two sections, one at either branch.  Along each the corners
with two further points lose one of them and gain twice the cotangent class at that branch, with
the opposite sign.  So the self-intersection is `-2(ψ' + ψ'')` and the corners.

## Main results

* `nonsepNonsepPieces_of_lifted`: the base change of non-separating gluing along itself.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g' n : ℕ}

/-- **The corners with two further points along the cut between the spheres.** -/
theorem pullback_middleLift_branchCorners (hM : M.IsDeligneMumford) (C : GluingPushFacts M)
    (H : IntersectionFacts M) (hSN : SepNonsepPieces M) (hSS : SepSepPieces M)
    (hs : 2 < 2 * g' + (n + 2)) (pt : M.space 0 3) (y : ComplexCohomology (M.space g' (n + 2)))
    (hy : ComplexCohomology.pullback
      (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom y = y) :
    ComplexCohomology.pullback (middleLift M pt)
        (branchCorners M (Fin.last (n + 2)).castSucc (Fin.last (n + 3))
          (ComplexCohomology.pullback (forgetNew M hs) y)) =
      -(2 : ℂ) • ((M.psiClass (Fin.last n).castSucc + M.psiClass (Fin.last (n + 1))) * y) +
        branchCorners M (Fin.last n).castSucc (Fin.last (n + 1)) y := by
  have : Subsingleton (M.space 0 3) := subsingleton_space_zero_three hM
  set a : Fin (n + 2) := (Fin.last n).castSucc
  set b : Fin (n + 2) := Fin.last (n + 1)
  have hab : a ≠ b := (Fin.castSucc_lt_last _).ne
  have hs₁ : 2 < 2 * g' + (n + 2 + 1) := by omega
  have hF : (forgetNew M hs).comp (M.relabel (g := g') (pairExchange n)).hom =
      (M.forget hs).comp (M.forget hs₁) := by
    rw [forgetNew, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, relabel_hom_comp,
      pairExchange_mul_self, M.relabel_one]
    rfl
  rw [middleLift, ← singularCohomologyRingMap_map,
    C.pullback_relabel_branchCorners H (show 2 < 2 * g' + (n + 2 + 2) by omega) (pairExchange n),
    pairExchange_symm_two, pairExchange_symm_three, singularCohomologyRingMap_map, hF,
    ← singularCohomologyRingMap_map, middleCut,
    ← singularCohomologyRingMap_map,
    C.branchCorners_comm H (show 2 < 2 * g' + (n + 2 + 2) by omega)
      (show b.castSucc.castSucc ≠ a.castSucc.castSucc from fun h =>
        hab (Fin.castSucc_injective _ (Fin.castSucc_injective _ h)).symm)]
  refine (congrArg (ComplexCohomology.pullback (sectionMap M (g := g') a pt))
    (pullback_sectionMap_branchCorners hM C H hSN hSS hs₁ (i := b.castSucc) (j := a.castSucc)
      (fun h => hab (Fin.castSucc_injective _ h)) pt
      (ComplexCohomology.pullback (M.forget hs) y))).trans ?_
  have hy' : ComplexCohomology.pullback
      (M.relabel (g := g') (Equiv.swap a.castSucc b.castSucc)).hom
        (ComplexCohomology.pullback (M.forget hs) y) =
      ComplexCohomology.pullback (M.forget hs) y := by
    rw [singularCohomologyRingMap_map, ← extendPerm_swap, forget_comp_relabel_extendPerm hM hs,
      ← singularCohomologyRingMap_map, hy]
  rw [hy', map_sub, map_smul, map_mul, pullback_sectionMap_psiClass_of_ne C.toPsiGluingFacts hs
      hab.symm pt, singularCohomologyRingMap_map, forget_comp_sectionMap hM hs a pt,
    singularCohomologyRingMap_id,
    C.branchCorners_comm H hs₁ (show a.castSucc ≠ b.castSucc from fun h =>
      hab (Fin.castSucc_injective _ h)),
    pullback_sectionMap_branchCorners hM C H hSN hSS hs hab.symm pt y, Equiv.swap_comm b a, hy,
    AlgHom.id_apply, add_mul]
  module

/-- **Non-separating against non-separating**, from the statement lifted to two further points. -/
theorem nonsepNonsepPieces_of_lifted (hM : M.IsDeligneMumford) (hψ : PsiGluingFacts M)
    (hSN : SepNonsepPieces M) (hSS : SepSepPieces M) (hL : NonsepNonsepLifted M) :
    NonsepNonsepPieces M := by
  intro g g' n h hn hs y hy γ₁ γ₂ hγ₁ hγ₂
  have C := gluingPushFacts_of_isDeligneMumford hM hψ
  have H := intersectionFacts_of_isDeligneMumford hM
  have hs₂ : 2 < 2 * g' + (n + 2 + 2) := by omega
  obtain ⟨pt⟩ : Nonempty (M.space 0 3) := by
    obtain ⟨e, -⟩ := hM
    obtain ⟨B, -⟩ := exists_threePointedSphere
    exact ⟨(e 0 3).symm (StableNodalCurve.Moduli.mk B)⟩
  rw [hL g g' n h hn hs pt y hy _ _
      (fun z => C.isPushforward_loopPush z.2 (by have := z.2; omega) _)
      (fun t => C.isPushforward_labelPush t.genus_eq (splitPair t.label) t.stable_fst t.stable_snd
        _),
    ← C.branchCorners_eq_pieces H h hs₂ _ _ _
      (fun z => C.isPushforward_loopPush z.2 (by have := z.2; omega) _)
      (fun t => C.isPushforward_labelPush t.genus_eq (splitPair t.label) t.stable_fst t.stable_snd
        _),
    pullback_middleLift_branchCorners hM C H hSN hSS hs pt y hy,
    C.branchCorners_eq_pieces H h hs y γ₁ γ₂ hγ₁ hγ₂]
  exact (add_assoc _ _ _).symm

end StableMappingClass.Recon

import Canon.Other.Proofs.Algebra.MoritaBicategory.StellarHom
import Canon.Other.Proofs.Algebra.MoritaBicategory.Frobenius

/-!
# Transferred structures and their tautological morphisms

A stellar structure maps to its transfer along any Morita context, and compatibility with a trace
passes to the transferred structures.
-/

open CategoryTheory Bicategory

universe u

namespace Canon

open Alg2

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- A stellar structure maps to its transfer along a Morita context by that context. -/
noncomputable def StellarHom.toTransfer (S : StellarStructure A) (f : A ≌ B) :
    StellarHom S (S.transfer f) where
  context := f
  iso := EquivalenceIso.refl _
  swap_comp := StellarHom.swap_comp_of_app _ _ fun y m x =>
    S.app_transferSwap_homIso f y m x

/-- Compatibility with a trace passes to a transferred stellar structure. -/
lemma StellarStructure.IsCompatible.transfer {S : StellarStructure A} {F : FrobeniusTriple k A}
    (h : S.IsCompatible F) {f : A ≌ B} {hF : F.IsSymmetric} {G : FrobeniusTriple k B}
    (hf : IsFrobeniusCompatible f F hF G) : (S.transfer f).IsCompatible G := by
  rw [isFrobeniusCompatible_iff] at hf
  intro (n : space (transferContext f S.context).inv) (m : space (transferContext f S.context).hom)
  change G.counit (unitPairing (transferContext f S.context)
      ((toConjInv (transferContext f S.context)).symm (app (S.transferSwap f).invIso.hom n)) m) =
    G.counit (unitPairing (transferContext f S.context) n
      ((toConj (transferContext f S.context)).symm (app (S.transferSwap f).homIso.hom m)))
  induction n using transferMkInv_induction with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | mk y' n x' =>
    induction m using transferMk_induction with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | mk y m x =>
      refine (congrArg (fun z => G.counit (unitPairing (transferContext f S.context)
          ((toConjInv (transferContext f S.context)).symm z) (transferMk f S.context y m x)))
            (S.app_transferSwap_invIso f y' n x')).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => G.counit (unitPairing (transferContext f S.context)
          (transferMkInv f S.context y' n x') ((toConj (transferContext f S.context)).symm z)))
            (S.app_transferSwap_homIso f y m x)).symm
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
        unitPairing_transferContext, unitPairing_transferContext, hf, hf, unitPairing_ract,
        unitPairing_ract, hF.trace (unitPairing f x x')]
      generalize unitPairing f y y' = q
      generalize unitPairing f x x' = p
      -- both sides are the trace of a pairing of `q • n • p`, with one factor swapped
      rw [← unitPairing_lact, ← hF.trace, ← unitPairing_lact]
      refine Eq.trans ?_ (h _ _)
      refine congrArg (fun z => F.counit (unitPairing S.context z m)) ?_
      obtain ⟨n', hn⟩ := (toConjInv S.context).surjective (app S.swap.invIso.hom n)
      rw [app_lact, app_ract, ← hn, ract_toConjInv, lact_toConjInv, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ract_lact]

end Canon

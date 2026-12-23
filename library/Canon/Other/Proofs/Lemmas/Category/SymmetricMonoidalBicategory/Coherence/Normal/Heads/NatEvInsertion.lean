import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatEvCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ElbowHeads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.InterchangeLift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Partners

/-!
# Interchange of a removal with a layer that removes nothing

A layer which does not shorten the list is an exchange or an insertion among exchanges. So its
interchange with a removal is robust once the zigzag on the second letter is compatible with
reduction, whatever holds for two removals.

## Main results

* `PairNormal.isRobust_natEv_of_length_le`.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

namespace PairNormal

/-- The interchange of a removal with a layer that removes nothing is robust once the zigzag on
the second letter is compatible with reduction. -/
theorem isRobust_natEv_of_length_le (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b)
    (hslide : ∀ (x y : O) {L L' : List O} (f : Layer (ElbowLayer a b) L L'),
      IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)))
    (hs : ∀ L, Compatible φ
      ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    {L L' : List O} (f : Layer (ElbowLayer a b) L L') (hf : L.length ≤ L'.length) :
    IsRobust φ ((ElbowMove.natEv f).eval (ElbowIsos.ofCusps φ' φ)) := by
  intro n
  induction n generalizing L L' f with
  | zero =>
    show Compatible φ _
    rcases exists_elbowForm H hφ hab f with ⟨v, ι, hv⟩ | ⟨K, K', g, u, w, κ, hκ⟩
    · exact (isRobust_natEv H hφ hab hv _).compatible
    · rw [← evHeadPathIso_single (ElbowIsos.ofCusps φ' φ), compatible_iff]
      intro N
      refine compatibleAt_evHeadPathIso_congr H hφ hab hκ (compatible_iff.1 ?_ N)
      refine IsExchangePath.compatible_evHeadPathIso_append H hφ hab (ElbowIsos.ofCusps φ' φ)
        (isExchangePath_path u) (IsExchangePath.compatible_evHeadPathIso H hφ hab
          (ElbowIsos.ofCusps φ' φ)
          (isExchangePath_path w) ?_)
      cases g with
      | ev =>
        have h₁ := u.length_eq
        have h₂ := w.length_eq
        simp only [List.length_cons] at h₁
        omega
      | coev => exact compatible_natEv_coev H hφ hab hslide hs _
  | succ n ih =>
    exact fun x => IsCompatibleUnder.lift_natEv H hφ hab hslide n x f
      (ih _ (Nat.succ_le_succ hf))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData

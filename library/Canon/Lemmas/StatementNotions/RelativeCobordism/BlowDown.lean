/-
A framed unknot twisted with a bundle of strands is blown down.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.Kirby.Handlebody.TwistFamily

/-!
# Blowing down an unknot around a bundle

A bundle and one half of an unknot of framing `1` or `-1` get a full twist of the same sign.  A
strand beside the unknot slides over it and joins the bundle, so all strands of the bundle slide
off and the separate unknot is deleted: up to front boundary equivalence nothing is left.

## Main results

* `Kirby.KirbyTangleCat.closing_bundleTwist_tensor`: one strand slides off.
* `Kirby.KirbyTangleCat.frontBoundaryRel_closing_bundleTwist`: the unknot is blown down.
-/

open CategoryTheory MonoidalCategory

namespace Kirby.KirbyTangleCat

attribute [local instance] strandPairing

/-- The full twists of a bundle with one or two further strands are parallels of a marked
strand. -/
theorem exists_markedStrand_bundleTwist (b : Bool) (A : KirbyTangleCat) :
    ∃ T : KirbyDiagram.MarkedStrand A.ends 0 A.ends 0,
      arcOne T = bundleTwist b (A ⊗ strand) ∧
        arcTwo T = bundleTwist b (A ⊗ (strand ⊗ strand)) := by
  obtain ⟨T, hT⟩ := isArcFamily_bundleTwist b A.ends
  obtain ⟨T', hT'⟩ := exists_markedStrand_cast (Nat.zero_add A.ends) (Nat.zero_add A.ends) T
  exact ⟨T', eq_of_heq ((hT' 1).trans ((hT 1).trans (unit_whiskerLeft_heq _))),
    eq_of_heq ((hT' 2).trans ((hT 2).trans (unit_whiskerLeft_heq _)))⟩

/-- A strand beside an unknot twisted with a bundle slides over the unknot and joins the
bundle. -/
theorem closing_bundleTwist_tensor (b : Bool) (A : KirbyTangleCat) :
    LoopTurn.closing (bundleTwist b ((A ⊗ strand) ⊗ strand)) =
      LoopTurn.closing (bundleTwist b (A ⊗ strand)) ▷ strand := by
  obtain ⟨T, h₁, h₂⟩ := exists_markedStrand_bundleTwist b A
  have e : bundleTwist b ((A ⊗ strand) ⊗ strand) = (α_ A strand strand).hom ≫
      bundleTwist b (A ⊗ (strand ⊗ strand)) ≫ (α_ A strand strand).inv := by
    have h : ∀ {P Q : KirbyTangleCat} (h : P = Q),
        bundleTwist b P = eqToHom h ≫ bundleTwist b Q ≫ eqToHom h.symm := by
      intro P Q h
      subst h
      simp
    rw [associator_eq]
    exact h (congrArg mk (Nat.add_assoc _ _ _))
  rw [← h₁, closing_whiskerRight_eq_slidForm, h₂, LoopTurn.slidForm_eq, e, LoopTurn.closing,
    LoopTurn.bendAt]
  monoidal

/-- **An unknot of framing `1` or `-1` twisted with a bundle is blown down.** -/
theorem frontBoundaryRel_closing_bundleTwist (b : Bool) (A : KirbyTangleCat) :
    FrontBoundaryRel (LoopTurn.closing (bundleTwist b (A ⊗ strand))) (𝟙 A) := by
  obtain ⟨n⟩ := A
  induction n with
  | zero =>
    have h : LoopTurn.closing (bundleTwist b (𝟙_ KirbyTangleCat ⊗ strand)) =
        homMk (KirbyDiagram.framedUnknot b) := by
      have e : bundleTwist b (𝟙_ KirbyTangleCat ⊗ strand) =
          𝟙_ KirbyTangleCat ◁ bundleTwist b strand :=
        (eq_of_heq (unit_whiskerLeft_heq (bundleTwist b strand))).symm
      rw [e, LoopTurn.closing, LoopTurn.bendAt]
      change _ = (cupOne ≫ bundleTwist b strand ▷ strand) ≫ capOne
      change _ = (η_ strand strand ≫ bundleTwist b strand ▷ strand) ≫ ε_ strand strand
      monoidal
    change FrontBoundaryRel (LoopTurn.closing (bundleTwist b (𝟙_ KirbyTangleCat ⊗ strand))) _
    rw [h]
    exact .blowUp b
  | succ n ih =>
    change FrontBoundaryRel (LoopTurn.closing (bundleTwist b (((KirbyTangleCat.mk n) ⊗ strand) ⊗
      strand))) (𝟙 ((KirbyTangleCat.mk n) ⊗ strand))
    rw [closing_bundleTwist_tensor, ← id_whiskerRight, ← tensorHom_id, ← tensorHom_id]
    exact ih.tensor (.refl _)

end Kirby.KirbyTangleCat

import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SelectedColour
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SheafColimits
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SumsAlong
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableFibres
import Canon.Lemmas.SatakeTheory.Existence.TupleSums

/-!
# Sums of sheaves in the members of tuples

In a family of all sheaves on spaces over the operations, maps out of a tuple keep a sum in one of
its members, as tensor products and pushes of sheaves preserve sums.

See more: Lurie, *Higher algebra*, Definition 3.1.1.18.

## Main results

* `SatakeTheory.HasSheafTuples.isSumAlong`: sums in one member.
* `SatakeTheory.HasSheafTuples.keepsSums`
-/

universe w u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- Functors equivalent up to an equivalence make the same legs invertible. -/
theorem hasInvertibleLegs_of_areNaturallyEquivalent {L X Y Z : SSet.{u}} [Quasicategory Y]
    [Quasicategory Z] {D : L ⊗ Δ[1] ⟶ X} {F : X ⟶ Z} {S : X ⟶ Y} {E : Y ⟶ Z}
    (hE : InfinityCat.IsEquivalence E) (e : AreNaturallyEquivalent F (S ≫ E))
    (h : HasInvertibleLegs (D ≫ F)) : HasInvertibleLegs (D ≫ S) := by
  obtain ⟨-, -, R, hR, -⟩ := hE
  obtain ⟨H, hH⟩ := areNaturallyEquivalent_iff.1 ((e.comp_right R).trans (hR.symm.comp_left S))
  exact HasInvertibleLegs.comp_of_areEquivalentMaps (h.comp R) (AreEquivalentMaps.of_homotopy H hH)

/-- The maps to inputs and outputs exist, with a universally left adjointable map to the output. -/
theorem HasAdjointablePush.exists_outputMaps {k : Type u} [Field k] [CharZero k]
    {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
    {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {hW : leftFibrations (lift ω a)}
    {Y Z : O} {f : Y ⟶ Z} {c : Fin (π.obj Z).card}
    (h : HasAdjointablePush hW (toOutputPosition f c)) :
    ∃ M : OutputMaps hW f c, Prestack.IsUniversallyLeftAdjointable M.toOutput := by
  obtain ⟨g, L, hω, ha, h₀, h₁, hg⟩ := h
  obtain ⟨M, rfl⟩ := SatakeTheory.exists_outputMaps hW (f := f) ⟨L, hω, ha, h₀, h₁⟩
  exact ⟨M, hg⟩

namespace HasSheafTuples

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  (h : HasSheafTuples ω a)
  {Λ : Type w} [Small.{u} Λ] {F : Λ → ((truncation 2).obj (sheafFamily ω a)).HomotopyCategory}
  {S : ((truncation 2).obj (sheafFamily ω a)).HomotopyCategory}

include h

/-- **Sums in one member of a tuple** are sums along the operators that use this member. -/
theorem isSumAlong {Y : FactorisationOperad.{u + 1}} {b : Fin Y.index.card}
    {c : FactorisationColour.{u + 1}} {f : Y ⟶ FactorisationOperad.single c}
    (hf : f.index b ≠ none)
    (hM : ∀ c, HasAdjointablePush h.leftFibrations
      (toOutputPosition (π := FactorisationOperad.toFinPtd) f c))
    (hS : (indexFunctor (sheafFamily.proj ω a)).obj S = Y) {i : ∀ l, F l ⟶ S}
    (hi : ∀ l, (indexFunctor (sheafFamily.proj ω a)).IsHomLift (𝟙 Y) (i l))
    (hb : IsSumAlong (indexFunctor (sheafFamily.proj ω a)) (positionMap Y b) i)
    (hm : ∀ b' ≠ b, ∃ (M : _) (m : S ⟶ M),
      (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian (positionMap Y b') m ∧
        ∀ l, (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian (positionMap Y b')
          (i l ≫ m)) :
    IsSumAlong (indexFunctor (sheafFamily.proj ω a)) f i := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  let J := ULift.{u + 1} (Shrink.{u} Λ)
  let σ : J ≃ Λ := Equiv.ulift.trans (equivShrink Λ).symm
  refine (isSumAlong_comp_equiv σ).1 ?_
  have hb' := (isSumAlong_comp_equiv σ).2 hb
  have hQ : ∀ X, Quasicategory (fibreQCat (sheafFamily.proj ω a) X).obj := fun X =>
    (fibreQCat (sheafFamily.proj ω a) X).property
  have hc : ∀ X, HasColimitsOfShape (DiscreteDiagram.sset J)
      (fibreQCat (sheafFamily.proj ω a) X).obj := fun X =>
    hasColimitsOfShape_of_isCocomplete (isCocomplete_fibre_sheafFamily h.leftFibrations _)
      (fun _ => inferInstanceAs (Small.{u} J))
  refine isSumAlong_of_transport (p := sheafFamily.proj ω a) (chosenTransport hq f)
    (chosenTransport hq (positionMap Y b))
    (fun b' : {b' // b' ≠ b} => chosenTransport hq (positionMap Y b'.1))
    ?_ (hc _) (hc _) hS (fun j => hi (σ j)) hb' fun ⟨b', hne⟩ => ?_
  · intro D d hD hDb hDm
    have hE := fun b' => (selectsPosition_positionMap Y b').exists_colourSheaf_comp
      h.leftFibrations (h.liftsAlongParts Y b') hq (carries_chosenTransport hq (positionMap Y b'))
    have := fun b' => Prestack.quasicategory_qcoh (colourPrestack h.leftFibrations Y b')
    have : ∀ X, Quasicategory (fibre (sheafFamily.proj ω a) (nerveEquiv.symm X) :
      SSet.{u + 1}) := hQ
    choose M hM using fun c => (hM c).exists_outputMaps
    refine isColimitCocone_sheafTransport h.leftFibrations hq M hM (carries_chosenTransport hq f)
      (fun _ => inferInstanceAs (Small.{u} J)) hD fun c' => ⟨b, ?_, ?_, fun b' hne _ => ?_⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hf
      exact hx.trans (congrArg some (Subsingleton.elim (α := Fin 1) x c'))
    · obtain ⟨E, hE, e⟩ := hE b
      exact (hE.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const _ hD)).1
        ((IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hD).1 hDb)
    · obtain ⟨E, hE, e⟩ := hE b'
      exact hasInvertibleLegs_of_areNaturallyEquivalent hE e (hDm ⟨b', hne⟩)
  · obtain ⟨M, m, hm, hl⟩ := hm b' hne
    exact ⟨M, m, hm, fun j => hl (σ j)⟩

/-- **Sums of sheaves are kept in the members of tuples.** -/
theorem keepsSums
    (hM : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) c, HasAdjointablePush h.leftFibrations
      (toOutputPosition (π := FactorisationOperad.toFinPtd) f c))
    {κ : ∀ l, F l ⟶ S}
    (hκ : ∀ l, (indexFunctor (sheafFamily.proj ω a)).IsHomLift (𝟙 (steps 1)) (κ l))
    (hS : IsFiberSum (indexFunctor (sheafFamily.proj ω a)) (steps 1) κ) :
    KeepsSums (indexFunctor (sheafFamily.proj ω a)) κ := by
  intro p b x G i m e hi hm he hie hb c D f hf hD
  have hs : ∀ b : Fin p, singleStep.{u + 1} b = positionMap (steps p) b := fun b =>
    selectSteps_eq_positionMap _
  have hx := IsHomLift.domain_eq (indexFunctor (sheafFamily.proj ω a)) (singleStep b) m
  have h₀ : IsSumAlong (indexFunctor (sheafFamily.proj ω a)) (singleStep b) i :=
    IsSumAlong.of_isStronglyCocartesian (isSumAlong_id_iff.2 hS) hκ hm he hie
  exact h.isSumAlong (hf b) (hM f) hx hi (hs b ▸ h₀) (fun b' hb' => hs b' ▸ hb b' hb') hD

end HasSheafTuples

end SatakeTheory

end

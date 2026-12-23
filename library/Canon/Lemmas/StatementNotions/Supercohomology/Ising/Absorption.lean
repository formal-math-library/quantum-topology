import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Cocycles
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Model

/-!
# The words of an Ising category absorb the lines of super vector spaces

In an Ising category the lines of super vector spaces act on the simple object of charge `-1`. As
the two values of the braiding of its square differ by the imaginary unit, all words absorb the
lines, naturally and compatibly with tensor products.

## Main results

* `FurtherProofs.EmergentFermions.FermionLines.nonempty_lineAbsorption`: the criterion.
* `StatementNotions.IsingCategory.nonempty_lineAbsorption`: the words of an Ising category.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat Limits

namespace FurtherProofs.EmergentFermions

/-- The lines of a fermion are absorbed if there is one more simple object, of charge one, and the
two values of the braiding of its square differ by the imaginary unit. -/
theorem FermionLines.nonempty_lineAbsorption {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] [IsFusion ℂ M] (F : FermionLines M)
    {σ : M} (hσ : Simple σ) (hσF : F.HasCharge 1 σ)
    (hall : ∀ X, Simple X → (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ σ))
    (t : σ ⊗ F.line 1 ≅ σ) {r : ℂ} (h0 : r ≠ 0)
    (hr : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom = r • f)
    (hr' : ∀ f : F.line 1 ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom = (Complex.I * r) • f) :
    Nonempty (LineAbsorption F) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have := IsFusion.simple_unit ℂ M
  obtain ⟨t, ht⟩ := exists_scaled_action hσ F.square t
  have hS : ∀ i, Simple (F.withObject σ i)
    | some a => F.simple_line a
    | none => hσ
  have h : ∀ a, IsEmpty (F.line a ≅ σ) := fun a => ⟨fun e => absurd
    (hσF.eq ((F.hasCharge_line a).of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩) (Simple.not_isZero σ))
    (by decide)⟩
  have hi : ∀ i j, Nonempty (F.withObject σ i ≅ F.withObject σ j) → i = j
    | some a, some b, ⟨e⟩ => congrArg some (F.eq_of_iso e)
    | some a, none, ⟨e⟩ => ((h a).false e).elim
    | none, some a, ⟨e⟩ => ((h a).false e.symm).elim
    | none, none, _ => rfl
  refine (LineAction.ofIso t ht).nonempty_lineAbsorption
    (FSymbol.homOrthogonal_of_simple (k := ℂ) _ hS hi)
    (fun i f => have := hS i; FSymbol.exists_eq_smul_id_of_simple _ f)
    (FSymbol.nonempty_decomposition_of_simple (k := ℂ) _ fun X hX => ?_) hσF
    (fun i => have := hS i; Simple.not_isZero _)
    fun f => comp_actTwice_of_braiding ht h0 f (hr f) hr'
  obtain ⟨a, h⟩ | h := hall X hX
  · exact ⟨some a, h⟩
  · exact ⟨none, h⟩

end FurtherProofs.EmergentFermions

namespace StatementNotions.IsingCategory

open DouglasReutter HigherFusion
open FurtherProofs.EmergentFermions FurtherProofs.MultifusionClassification

variable (I : IsingCategory)

/-- The words of an Ising category absorb the lines of super vector spaces. -/
theorem nonempty_lineAbsorption : Nonempty (LineAbsorption (superLines.map I.words)) := by
  let W := Delooping.toWord I.carrier
  have := Delooping.isFusion_signedWord ℂ I.carrier
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := SignedWord I.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := SignedWord I.carrier)
  have := I.simple_sigma
  have key {A : I.carrier} {r : ℂ}
      (h : ∀ f : A ⟶ I.sigma ⊗ I.sigma, f ≫ (β_ I.sigma I.sigma).hom = r • f)
      (f : W.obj A ⟶ W.obj I.sigma ⊗ W.obj I.sigma) : f ≫ (β_ _ _).hom = r • f := by
    obtain ⟨g, hg⟩ := W.map_surjective (f ≫ Functor.LaxMonoidal.μ W _ _)
    have h' := congrArg W.map (h g)
    rw [W.map_comp, hg, Category.assoc, Functor.LaxBraided.braided, W.map_smul, hg,
      ← Linear.smul_comp, ← Category.assoc, cancel_mono] at h'
    exact h'
  refine FermionLines.nonempty_lineAbsorption (superLines.map I.words)
    ((simple_obj_iff W I.sigma).2 I.simple_sigma)
    ((hasCharge_map_iff 1).2 ((I.hasCharge_toWord_iff _ _).2 I.hasCharge_sigma)) (fun X hX => ?_)
    (Functor.Monoidal.μIso W _ _ ≪≫ W.mapIso I.action) I.value_ne_zero (fun f => ?_)
    (key I.comp_braiding_line)
  · let F := SignedWord.forget I.carrier
    let i : X ≅ W.obj (F.obj X) := F.asEquivalence.unitIso.app X
    obtain ⟨a, ⟨u⟩⟩ | ⟨⟨u⟩⟩ := I.iso_line_or_iso_sigma (F.obj X) ((simple_obj_iff F X).2 hX)
    · exact .inl ⟨a, ⟨i ≪≫ W.mapIso u⟩⟩
    · exact .inr ⟨i ≪≫ W.mapIso u⟩
  · rw [← cancel_epi (Functor.Monoidal.εIso W).inv, ← Category.assoc, Linear.comp_smul]
    exact key I.comp_braiding_unit _

end StatementNotions.IsingCategory

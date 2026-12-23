import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdditive
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Isogenies
import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Canon.StatementNotions.WebsterWilliamson.Charts.Strata

/-!
# Isogenous complexes have the same fibres on the strata

The restrictions of complexes to the strata of the stack of a closed braid are additive functors, so
they preserve isogenies. Up to isogeny the cohomology sheaves of isogenous complexes on a stratum
agree, with the weights of the Frobenius automorphisms of their fibres.
-/

open CategoryTheory Limits MorphismProperty

noncomputable section

namespace WebsterWilliamson

open Charts

theorem exists_isogenies_foldr {C : Type*} [Category* C] [Preadditive C] {ℓ : ℕ} {ι : Type*}
    (G : ι → C ⥤ C) [∀ a, (G a).Additive] (l : List ι) {X Y : C} {f : X ⟶ Y}
    (hf : isogenies C ℓ f) : ∃ g : l.foldr (fun a ↦ (G a).obj) X ⟶ l.foldr (fun a ↦ (G a).obj) Y,
      isogenies C ℓ g := by
  induction l with
  | nil => exact ⟨f, hf⟩
  | cons a l ih => exact ih.elim fun g hg ↦ ⟨(G a).map g, isogenies_map _ hg⟩

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {ℓ : ℕ}

open QuotientStack

section

variable {S : QuotientStack k} (U : OpenPart S) (b : Bool)

instance : (closedPart F O U b).Additive :=
  match b with
  | true => inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive
  | false => inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive

instance : (extension F O U b).Additive :=
  match b with
  | true => inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive
  | false => inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive

end

variable {X Y : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)} {f : X ⟶ Y}
  {J : Finset (Fin w.length)} {b : Bool} {j : ℤ}

/-- Isogenous complexes have the same fibres on the strata. -/
theorem Charts.HasFibre.of_isogenies (hf : isogenies _ ℓ f) {V : ModuleCat.{0} O} {φ : Aut V}
    (h : HasFibre ℓ J b Y j φ) : HasFibre ℓ J b X j φ := by
  obtain ⟨h₁, h₂, g, hg⟩ := h
  obtain ⟨f₁, hf₁⟩ := exists_isogenies_foldr
    (fun a ↦ closedPart F O (braidStack.letter w k a).openPart b)
    ((List.finRange w.length).filter (· ∈ J)) hf
  obtain ⟨f₂, hf₂⟩ := exists_isogenies_foldr
    (fun a ↦ extension F O (braidStack.letter w k a).openPart false)
    ((List.finRange w.length).filter (· ∉ J)) hf₁
  exact ⟨h₁, h₂, _,
    isogenies_comp (isogenies_map (DerivedCategory.Plus.homologyFunctor _ j) hf₂) hg⟩

theorem Charts.HasStratumWeights.of_isogenies [IsDomain O] [CharZero O] (hf : isogenies _ ℓ f)
    {U : Set ℤ} (h : HasStratumWeights ℓ J b Y j U) : HasStratumWeights ℓ J b X j U := by
  obtain ⟨V, φ, h₁, h₂⟩ := h
  exact ⟨V, φ, h₁.of_isogenies hf, h₂⟩

end WebsterWilliamson

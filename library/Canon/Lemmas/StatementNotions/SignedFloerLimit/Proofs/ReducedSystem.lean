/-
Reduction modulo two of the Floer homology over the integers with its signs.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.ModTwoReduction
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ReducedSteps
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.SignedSystem

/-!
# Reduction modulo two of the group with signs

The composites of moves over the integers reduce to composites of moves over the field with two
elements, whatever their signs are.  So the group of a system with chosen signs has a natural map to
the direct limit of the Floer groups over this field: all members of a family have the same
reduction there.

## Main results

* `StatementNotions.SignedFloerLimit.IsSignedSystem.exists_semilinearMap`: reduction modulo two.
-/

open FloerAnalysis
open RefinedNotions.OpenBookClass (reducesToMoves_of_isSignedStepMap)
open scoped Polynomial

namespace StatementNotions.SignedFloerLimit

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- Reduction modulo two of the classes at a vertex is a map that is linear over the polynomials. -/
theorem exists_semilinearMap_integralGroup (n : FloerVertex X .hat s) (o : n.diagram.Orientations) :
    ∃ m : integralGroup n o →ₛₗ[Polynomial.mapRingHom (Int.castRingHom (ZMod 2))] n.floerGroup,
      ∀ a g, IsModTwoReduction a g ↔ m a = g := by
  have := AnalyticBridge.finite_generator n.diagram
  have : Finite HeegaardFloer.Flavour.hat.levels := Set.finite_singleton (0 : ℤ)
  have hf : Finite (n.diagram.spinGenerators s × HeegaardFloer.Flavour.hat.levels) := inferInstance
  exact exists_semilinearMap_isModTwoReduction_iff (fun x y k =>
    (FloerTheory.ContactClass.countsReduce_vertex n o x y k).symm) fun _ =>
    @Set.toFinite _ _ (@Subtype.finite _ hf _)

/-- **Reduction modulo two** of the group with signs is a map to the direct limit over the field
with two elements: it sends a family to the element that the reduction of any member represents. -/
theorem IsSignedSystem.exists_semilinearMap
    {Φ : ∀ p q : CanonicalPair s, p.group ≃ₗ[ℤ[X]] q.group} (h : IsSignedSystem Φ) :
    ∃ r : compatibleFamilies Φ →ₛₗ[Polynomial.mapRingHom (Int.castRingHom (ZMod 2))]
        FloerLimit X .hat s,
      ∀ (a : compatibleFamilies Φ) (p : CanonicalPair s) (g : p.1.1.floerGroup),
        IsModTwoReduction (a.1 p) g → r a = FloerLimit.of p.1.1 g := by
  obtain ⟨n₀, o₀, h₀⟩ := RefinedNotions.exists_isCanonicalOrientation X .hat s
  let p₀ : CanonicalPair s := ⟨⟨n₀, o₀⟩, isInCanonicalClass h₀⟩
  choose m hm using fun p : CanonicalPair s => exists_semilinearMap_integralGroup p.1.1 p.1.2
  refine ⟨(FloerLimit.of n₀).comp ((m p₀).comp
    (LinearMap.proj p₀ ∘ₗ (compatibleFamilies Φ).subtype)), fun a p g hg => ?_⟩
  change FloerLimit.of p₀.1.1 (m p₀ (a.1 p₀)) = _
  rw [← (hm p _ _).1 hg, ← a.2 p₀ p]
  rcases subsingleton_or_nontrivial p₀.group with h0 | h0
  · rw [Subsingleton.elim (a.1 p₀) 0]
    simp only [map_zero]
  · obtain ⟨e, he, hr⟩ := (h.isComposite p₀ p h0).mem
      ⟨fun i => .refl i.2, .symm, .trans⟩ reducesToMoves_of_isSignedStepMap
    exact (he.floerLimit_of_apply _).symm.trans
      (congrArg _ ((hm p _ _).1 (hr _ _ ((hm p₀ _ _).2 rfl))).symm)

end StatementNotions.SignedFloerLimit

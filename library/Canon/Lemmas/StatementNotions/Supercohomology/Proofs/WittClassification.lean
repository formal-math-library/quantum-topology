import Canon.HigherFusion.FusionTwo.EmergentFermions.Classification.Proofs
import Canon.Lemmas.StatementNotions.Supercohomology.WittModPoint

/-!
# Topological orders with emergent fermions and classes with coefficients in the Witt space

The topological orders with emergent fermions and a gapped boundary are classified by finite
supergroups `(G, ε)` with a class of `BG` in the Witt space over `sVect`, modulo those of the point.

* `StatementNotions.exists_orders_of_class`: the classification.
-/

open CategoryTheory Opposite HigherFusion FurtherProofs

namespace StatementNotions

/-- **Topological orders with emergent fermions are classified by classes of `sW`.**  Every class of
`BG` with coefficients in the Witt space over `sVect` gives a topological order with point particles
`Rep(G, ε)` that is the centre of a fusion 2-category.  These are all such centres with emergent
fermions, and two of them are equivalent exactly when an isomorphism of supergroups carries one
class to the other up to a class of the point. -/
theorem exists_orders_of_class (h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1}) {K : Superspace.{1}}
    [SSet.KanComplex K.X] (i : h ⋙ forget AddCommGrpCat ≅ Superspace.lift.op ⋙ mapClasses K)
    (hK : (witt ℂ).AreEquivalent K) :
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic →
        h.obj (op (classifyingSuperspace S)) → TopologicalOrder,
      (∀ S hS a, HasGappedBoundary (Φ S hS a).braiding ∧
        HasPointParticles ℂ (Φ S hS a).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS a, AreBraidedEquivalent ℂ A.braiding (Φ S hS a).braiding) ∧
      ∀ S hS a S' hS' a',
        AreBraidedEquivalent ℂ (Φ S hS a).braiding (Φ S' hS' a').braiding ↔
          ∃ (e : FiniteSupergroup.Iso S S') (w : _), h.map (classifyingMap S.toPoint).op w + a =
            h.map (classifyingMap ⟨e.1.toMonoidHom, e.2⟩).op a' := by
  obtain ⟨r, hr, h0, hn⟩ := exists_surjective_modPoint h i hK
  obtain ⟨Φ, h1, h2, h3⟩ := topologicalOrder_emergentFermions_classification_proved.2.2.2
  refine ⟨fun S hS a => Φ S hS (r S a), fun S hS a => h1 S hS _, fun A hA hA' => ?_,
    fun S hS a S' hS' a' => (h3 _ _ _ _ _ _).trans (exists_congr fun e => ?_)⟩
  · obtain ⟨S, hS, ω, hω⟩ := h2 A hA hA'
    obtain ⟨a, rfl⟩ := hr S ω
    exact ⟨S, hS, a, hω⟩
  · rw [← hn, ← sub_eq_zero, ← map_sub]
    exact (h0 S _).trans (exists_congr fun w => eq_sub_iff_add_eq)

end StatementNotions

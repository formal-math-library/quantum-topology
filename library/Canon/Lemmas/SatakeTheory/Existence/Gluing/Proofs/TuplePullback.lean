import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps

/-!
# Equivalences of sheaves over tuples of colours

## Main results

* `SatakeTheory.isEquivalence_tuplePullbackHo`: pullback of sheaves over a tuple of colours is an
  equivalence when it is one at each colour.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') [InnerFibration (sheafFamily.proj ω a)]
  [InnerFibration (sheafFamily.proj ω' a')]

/-- **Pullback of sheaves over a tuple is an equivalence** when it is one at each colour. -/
theorem isEquivalence_tuplePullbackHo {Y : FactorisationOperad.{u + 1}}
    (h : ∀ i, (colourPullbackHo hV hV' hω ha Y i).IsEquivalence) :
    (tuplePullbackHo hω ha Y).IsEquivalence := by
  have h' : (Functor.pi' (colourSheafHo hV' Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV' Y
  have := isEquivalence_pi'_of_iso (T := fun i => tuplePullbackHo hω ha Y ⋙ colourSheafHo hV' Y i)
    (G := fun i => 𝟭 _) (fun _ => inferInstance) h (isEquivalence_pi'_colourSheaf hV Y)
    fun i => (nonempty_tuplePullbackHo_comp hV hV' hω ha Y i).map (Functor.rightUnitor _ ≪≫ ·)
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (tuplePullbackHo hω ha Y)
    (Functor.pi' (colourSheafHo hV' Y)) h' this

end SatakeTheory

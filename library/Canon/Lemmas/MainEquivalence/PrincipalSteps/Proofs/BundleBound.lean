import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.StratumBound
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwistedRetracts

/-!
# Lower bounds for half-twisted crystals on one stratum

A half-twisted crystal on one stratum of the stack of bundles of a reductive group that is bounded
below on the charts in the larger open part is bounded below, up to the number of principal pieces
of the step between the two open parts.

## Main results

* `SatakeTheory.MainEquivalence.ge_of_isPrincipalStep`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits ClassicalLanglands DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

/-- Half-twisted crystals without maps to the half-twisted crystals that vanish over a set of points
have none to other crystals that vanish there. -/
theorem eq_zero_of_halfTwisted {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    (L : StackLine X) {O : Set (squareRootGerbe L).obj}
    {Q : StableHomotopy (isStableCategory_halfTwisted L)}
    (hQ : ∀ Z, ZeroOver O ((ofHalfTwisted L).obj Z) → ∀ f : Q ⟶ Z, f = 0)
    {Z : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)} (hZ : ZeroOver O Z)
    (f : (ofHalfTwisted L).obj Q ⟶ Z) : f = 0 := by
  by_contra hf
  obtain ⟨G, ⟨r⟩, g, hg⟩ := exists_retract_ofHalfTwisted hf
  exact hg (hQ G (hZ.of_retract r) g)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Lower bounds for half-twisted crystals on one stratum.** -/
theorem ge_of_isPrincipalStep (hG : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    {U V : ObjectProperty (squareRootGerbe L).obj} (hU : (squareRootGerbe L).IsOpenPart U)
    (hV : (squareRootGerbe L).IsOpenPart V) {N : ℕ} (h : (squareRootGerbe L).IsPrincipalStep N U V)
    {Q : StableHomotopy (isStableCategory_halfTwisted L)}
    (hQ : ZeroOver {a | U a} ((ofHalfTwisted L).obj Q))
    (hQ' : ∀ Z, ZeroOver {a | V a} ((ofHalfTwisted L).obj Z) → ∀ f : Q ⟶ Z, f = 0) {c : ℤ}
    (hc : ∀ w : Chart (squareRootGerbe L), V w.1 → ∀ m < c,
      IsZero ((chartHomology w).obj (((ofHalfTwisted L).obj Q)⟦m⟧))) :
    (halfTwistedTStructure hG L).ge (c + 1 - N) Q := by
  -- `obj` stands behind variables, so that its arguments are compared
  obtain ⟨F, hF⟩ : ∃ F, F = @CategoryTheory.Functor.obj.{u + 1, u, u + 1, u + 1} := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F, F = @CategoryTheory.Functor.obj.{u + 1, u + 1, u + 1, u + 1} := ⟨_, rfl⟩
  refine ((isReadOn_halfTwistedTStructure hG L).ge_iff _ _).2 fun w m hm => ?_
  have := w.2.1
  have h' := isZero_chartModule_of_isPrincipalStep hU hV (fun a _ => by
      obtain ⟨x, f, hx, -⟩ := SquareRootPoint.exists_descended a
        (BunG.exists_descend_bunStack X hG a.point)
      exact ⟨x, hx, ⟨f⟩⟩)
    (fun b hb hl => CoarseFunctor.exists_smooth_coproduct_of_lifting hG L hl) h hQ
    (fun Z hZ => eq_zero_of_halfTwisted L hQ' hZ) (fun w hw hl hVw m hm => by
      have h := hc ⟨w, hw, hl⟩ hVw m hm
      have e := (isZero_chartHomology_iff w hl (((ofHalfTwisted L).obj Q)⟦m⟧)).1
      rw [← hF, ← hF'] at h e ⊢
      exact e (id h)) w.2.2 hm
  have h : IsZero ((chartHomology w).obj (((ofHalfTwisted L).obj Q)⟦m⟧)) := by
    have e := (isZero_chartHomology_iff w.1 w.2.2 (((ofHalfTwisted L).obj Q)⟦m⟧)).2
    rw [← hF, ← hF'] at h' e ⊢
    exact e (id h')
  exact h.of_iso ((chartHomology w).mapIso (((ofHalfTwisted L).commShiftIso m).app Q))

end SatakeTheory.MainEquivalence

end

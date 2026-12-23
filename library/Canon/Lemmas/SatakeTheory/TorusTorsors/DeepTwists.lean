import Canon.Lemmas.SatakeTheory.TorusTorsors.PairSteps

/-!
# Deep twists of torus bundles

A torus bundle on a curve, twisted by an antidominant divisor that is large at one point, has no
sections of the lines of the positive roots.

## Main results

* `LanglandsStatement.CharacterPair.exists_isDeep`: twists by divisors that are large at a point.
* `LanglandsStatement.CharacterPair.exists_forall_isDeep`: twists at one point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.Scheme.Modules CurveBridge

namespace LanglandsStatement.CharacterPair

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Twists by a large cocharacter are deep.** -/
theorem exists_isDeep [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (w : CharacterPair P X) : ∃ l : Λ →+ ℤ, P.IsDominant l ∧ ∀ w' E p, (∀ q, P.IsDominant (E q)) →
      P.IsDominant (E p - l) → w.IsTwist w' (-E) → w'.IsDeep := by
  have := hG.1
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨ρ, hρ⟩ := exists_forall_positiveRoots_pos (P := P) hG
  obtain ⟨U, _, σ, hσ, -⟩ := exists_section_of_finset w.torsor ∅
  obtain ⟨M, hM⟩ := (P.finite_positiveRoots.image fun β ↦ (w.torsor.associatedBundle
    (FDComod.character k β)).sectionDegree X.hom (sectionFrame w.torsor hσ β)).bddAbove
  have hm : 0 < |M| + 1 := by positivity
  have hl {β} (hβ : β ∈ P.positiveRoots) : |M| + 1 ≤ ((|M| + 1) • ρ) β :=
    le_mul_of_one_le_right hm.le (hρ β hβ)
  refine ⟨(|M| + 1) • ρ, fun β hβ ↦ hm.le.trans (hl hβ), fun w' E p hE hp h ↦
    h.isDeep hσ fun β hβ ↦ ?_⟩
  have hp' : |M| + 1 ≤ E p β := (hl hβ).trans (sub_nonneg.1 (hp β hβ))
  refine (hM ⟨β, hβ, rfl⟩).trans_lt (((le_abs_self M).trans_lt (lt_add_one _)).trans_le (hp'.trans
    (Finset.single_le_sum (f := fun q ↦ E q β) (fun q _ ↦ hE q β hβ) ?_)))
  exact Finsupp.mem_support_iff.2 fun h ↦ (hm.trans_le hp').ne' (DFunLike.congr_fun h β)

/-- **Deep twists**: a pair has twists at one point whose lines of the positive roots have no
sections. -/
theorem exists_forall_isDeep [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) (w : CharacterPair P X) (p : testScheme (.of k k) ⟶ X) :
    ∃ l, P.IsDominant l ∧
      ∀ w' : CharacterPair P X, w.IsTwist w' (-Finsupp.single p l) → w'.IsDeep := by
  classical
  obtain ⟨l, hl, h⟩ := w.exists_isDeep hG
  refine ⟨l, hl, fun w' hw' ↦ h w' _ p (fun q ↦ ?_) ?_ hw'⟩
  · rw [Finsupp.single_apply]
    split_ifs
    exacts [hl, fun _ _ ↦ le_rfl]
  · rw [Finsupp.single_eq_same, sub_self]
    exact fun _ _ ↦ le_rfl

end LanglandsStatement.CharacterPair

end

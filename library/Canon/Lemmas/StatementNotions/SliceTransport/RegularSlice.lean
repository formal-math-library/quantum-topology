/-
The Hamiltonian variety `G × S` for a slice `S` of the regular orbits.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.KostantSlice
import Canon.Lemmas.StatementNotions.SliceForm.ClosedForm
import Canon.Lemmas.StatementNotions.SliceTransport.CotangentSlice
import Canon.Lemmas.StatementNotions.Transporter.Conjugate
import Canon.Lemmas.StatementNotions.Transporter.Slice

/-!
# The Hamiltonian variety `G × S` for a slice `S` of the regular orbits

The Hamiltonian algebra of `G × S₀` for a Kostant slice `S₀` is that of `G × S` for every affine
slice `S` of the regular coadjoint orbits.

## Main results

* `StatementNotions.exists_symplecticSubvariety_of_isRegularSlice`: the Hamiltonian algebra of
  `G × S`.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [ConnectedSpace (PrimeSpectrum G.functions)]
  [Algebra.Smooth ℂ G.functions] [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}

/-- The bundle of a Kostant slice is the restriction of `T*G` to `G × S`. -/
theorem isCotangentRestriction_bundle_of_isRegularSlice (hehf : IsPrincipalSl2Triple e h f)
    {S : AffineSubspace ℂ (Dual ℂ G.LieAlg)} (hS : IsRegularSlice S) :
    IsCotangentRestriction (Set.univ ×ˢ (S : Set (Dual ℂ G.LieAlg))) (bundle hehf) := by
  obtain ⟨κ, hκ, hκg, hκS⟩ := exists_eq_range_killingForm hS hehf.1 hehf.2
  obtain ⟨g, hg, hgκ⟩ := exists_transporter hehf.1 hehf.2 hκ (fun v ↦ by
    obtain ⟨g, hg⟩ := hκg v
    have h := isRegularForm_killingForm_add hehf.1 hehf.2 v.2 (killingVector.symm e)
    have h1 := finrank_orbitTangent_add (killingVector.symm e)
    have h2 := finrank_orbitTangent_add (killingVector.symm (e + (v : G.LieAlg)))
    have h3 := rank_le_finrank_ker_ad ℂ (e + (v : G.LieAlg))
    rw [LinearEquiv.apply_symm_apply] at h1 h2
    rw [← hg, ← one_smul ℂ (lieAdjointRepresentation ℂ G.functions g _),
      finrank_ker_ad_smul_adjoint one_ne_zero]
    exact h3.antisymm' (by have := hehf.2; omega)) fun P hP v ↦ by
      obtain ⟨g, hg⟩ := hκg v
      rw [← hg, hP.2]
  obtain ⟨A, -, hA⟩ := exists_logarithmicDerivative hg
  refine isCotangentRestriction_bundle hehf hg hgκ (A := A) (fun φ v w ↦ ?_) hκS fun v w w' ↦ ?_
  · rw [hA]
    exact (unitDerivative_eq (fun k ↦ (apply_rightShift (g v).ofConv k.ofConv φ).symm) _).symm
  · refine killingForm_logarithmicDerivative hehf.1 hehf.2
      (S := S.comap (killingForm ℂ G.LieAlg).toAffineMap) ?_ hg hgκ hA v w w'
    ext x
    rw [AffineSubspace.coe_comap, Set.mem_preimage, hκS]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, LinearMap.ker_eq_bot.1 (IsKilling.ker_killingForm_eq_bot ℂ G.LieAlg) hv⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩

/-- **The Hamiltonian algebra of `G × S₀` is that of `G × S`** for every affine slice `S` of the
regular coadjoint orbits. -/
theorem exists_symplecticSubvariety_of_isRegularSlice (hehf : IsPrincipalSl2Triple e h f)
    {S : AffineSubspace ℂ (Dual ℂ G.LieAlg)} (hS : IsRegularSlice S) :
    ∃ X : SymplecticSubvariety G, X.points = Set.univ ×ˢ (S : Set (Dual ℂ G.LieAlg)) ∧
      X.functions = bundle hehf :=
  (isCotangentRestriction_bundle_of_isRegularSlice hehf hS).exists_symplecticSubvariety
    (exists_prod_eq S)

end StatementNotions

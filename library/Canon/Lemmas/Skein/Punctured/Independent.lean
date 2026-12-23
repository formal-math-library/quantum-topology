/-
The monomials of the skein algebra of the once-punctured torus are linearly independent.
-/
import Canon.Lemmas.Skein.Punctured.StandardClass
import Canon.Lemmas.Skein.Punctured.StandardPeriod
import Canon.Lemmas.Skein.Punctured.NotIsotopic
import Canon.Lemmas.Skein.Punctured.CircleEssential
import Canon.Lemmas.Skein.Punctured.Rechart
import Canon.Lemmas.Skein.Fibred.ThickenedIndependent

/-!
# The monomials of the skein algebra of the once-punctured torus are linearly independent

The monomial `∂ ^ m * x_u ^ l` is the class of the standard system of `m` circles round the
puncture and `l` parallel curves of slope `u`.  None of these curves is contractible, and no
homeomorphism of the once-punctured torus homotopic to the identity carries the standard system
of one monomial to that of another.  By the independence of the classes of such systems in the
skein module of a thickened surface, which rests on the diagram map of the basis theorem for
`I`-bundles, the monomials are linearly independent.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The monomials are linearly independent** (from Przytycki's basis of the skein module of an
`I`-bundle: the monomials are the classes of pairwise non-isotopic systems of curves without
trivial components). -/
theorem linearIndependent_mono : LinearIndependent R (mono o' R A) := by
  have hco : ∀ q : ℕ × Option (ℕ × Slope), IsCoprime (stdDir q.2).1 (stdDir q.2).2 :=
    fun q => isCoprime_stdDir q.2
  have hmulti : ∀ q : ℕ × Option (ℕ × Slope),
      IsPMulti fun i : Fin (stdCard q) => stdCurve q.1 (stdDir q.2) i :=
    fun q => isPMulti_stdCurve q.1 (hco q) _
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  refine Fibred.linearIndependent_of_thickened hE o' rechart R A
    (n := stdCard) (fun q i s => proj (stdCurve q.1 (stdDir q.2) i s)) (fun q => ?_)
    (mono o' R A) (fun q => ?_) (fun q i => ?_) fun q q' ⟨φ, hφ, himg⟩ => ?_
  · exact isCoreSystem_liftCore (hmulti q) (z := fun _ _ => 0) (fun _ => contDiff_const)
      fun _ _ => rfl
  · rw [← pClass_stdCurve_eq_mono o' R A q]
    exact coreSpan_liftCore o' R A (hmulti q) (z := fun _ _ => 0) (fun _ => contDiff_const)
      fun _ _ => rfl
  · by_cases hi : (i : ℕ) < q.1
    · obtain ⟨ρ, h0, h1, he⟩ := exists_stdCurve_eq_circleLoop (stdDir q.2) hi
      rw [he]
      exact not_isContractibleCurve_circleLoop h0 h1
    · refine not_isContractibleCurve_of_period_ne_zero (isPLoop_stdCurve q.1 (hco q) i) ?_
      rw [stdPeriod, if_neg hi]
      intro h
      have h0 := hco q
      rw [h] at h0
      exact not_isCoprime_zero_zero h0
  · obtain ⟨σ, hσ⟩ := exists_equiv_of_homotopic_id (hmulti q) (hmulti q')
      (fun i => isPLoop_stdCurve q.1 (hco q) i) (fun i => isPLoop_stdCurve q'.1 (hco q') i) φ hφ
      himg
    exact eq_of_equiv_stdPeriod σ hσ

end Skein.Punctured

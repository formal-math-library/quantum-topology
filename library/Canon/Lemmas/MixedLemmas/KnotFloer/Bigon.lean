/-
The complex of the bigon in the first symmetric product of the plane, with two basepoints.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The bigon with two basepoints

The real axis and the unit circle without `-i` bound one bigon, from `-1` to `1`.  In the first
symmetric product of the plane, with its complex structure, the bigon is the one holomorphic disk
of Maslov index one, so the complex of the two curves and two basepoints has one arrow, weighted
by the variables of the basepoints in the bigon.

## Main results

* `MixedLemmas.KnotFloer.exists_bigon_generators`: the complex.
-/

open Complex HeegaardFloer HeegaardFloer.PlaneModel

open scoped Manifold ContDiff

namespace MixedLemmas.KnotFloer

/-- The real axis in the plane, as a family of one curve. -/
abbrev bigonLine : Fin 1 → Set ℂ := fun _ => {p | p.im = 0}

/-- The unit circle without `-i`, as a family of one curve. -/
abbrev bigonArc : Fin 1 → Set ℂ := fun _ => {p | ‖p‖ = 1 ∧ p ≠ -I}

/-- The complex structure of the first symmetric product of the plane, as a constant path. -/
noncomputable abbrev bigonPath : ℝ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- The bigon covers the point `p` of the plane `n` times: once when `p` lies in the open upper half
of the unit disc, and not at all when it lies in the lower half or outside, off the curves. -/
def BigonCovers (p : ℂ) (n : ℕ) : Prop :=
  ‖p‖ < 1 ∧ 0 < p.im ∧ n = 1 ∨ (‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) ∧ n = 0

/-- The multiplicity of the bigon at a point. -/
theorem BigonCovers.hasClassMultiplicity_iff {p : ℂ} {m : ℕ} (h : BigonCovers p m) (n : ℤ) :
    HasClassMultiplicity (fun x : Fin 1 → ℂ => x) bigonLine bigonArc p bigonClass n ↔ n = m := by
  rcases h with ⟨h, hi, rfl⟩ | ⟨h, rfl⟩
  · exact_mod_cast hasClassMultiplicity_bigonClass_iff_of_im_pos h hi
  · exact_mod_cast hasClassMultiplicity_bigonClass_iff_of_off h

/-- The complex of the bigon on the plane itself, the model of its first symmetric product. -/
theorem minusDifferential_model_bigon {w : Fin 2 → ℂ} {k : Fin 2 →₀ ℕ}
    (hk : ∀ i, BigonCovers (w i) (k i)) :
    minusDifferential.model (fun x : Fin 1 → ℂ => x) bigonLine bigonArc w standardStructure
        (Finsupp.single genMinus 1) = Finsupp.single genPlus (MvPolynomial.monomial k 1) ∧
      minusDifferential.model (fun x : Fin 1 → ℂ => x) bigonLine bigonArc w standardStructure
        (Finsupp.single genPlus 1) = 0 := by
  unfold minusDifferential.model
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]
  constructor
  · rw [finsum_eq_single _ genPlus]
    · congr 1
      rw [finsum_eq_single _ k, diskCount_bigon_of_pos
        ⟨fun μ hμ => (hasClassMaslovIndex_bigon_iff bigonClass μ).1 hμ,
          fun i n => (hk i).hasClassMultiplicity_iff n⟩]
      intro k' hk'
      rw [diskCount_bigon_of_neg, map_zero]
      rintro ⟨-, h⟩
      exact hk' (Finsupp.ext fun i => by
        exact_mod_cast ((hk i).hasClassMultiplicity_iff _).1 ((h i _).2 rfl))
    · intro y hy
      rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
      · simp [diskCount_same]
      · exact (hy rfl).elim
  · refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · simp [diskCount_reversed]
    · simp [diskCount_same]

/-- **The complex of the bigon.**  The line and the arc have two common points in the first
symmetric product of the plane.  For two basepoints that the bigon covers `k 0` and `k 1` times the
differential sends the one to `U ^ k 0 * V ^ k 1` times the other, and the other to zero. -/
theorem exists_bigon_generators :
    ∃ x y : ↥(torus bigonLine ∩ torus bigonArc), x ≠ y ∧ (∀ t, t = x ∨ t = y) ∧
      ∀ (w : Fin 2 → ℂ) (k : Fin 2 →₀ ℕ), (∀ i, BigonCovers (w i) (k i)) →
        minusDifferential bigonLine bigonArc w bigonPath (Finsupp.single x 1) =
            Finsupp.single y (MvPolynomial.monomial k 1) ∧
          minusDifferential bigonLine bigonArc w bigonPath (Finsupp.single y 1) = 0 := by
  set e := ComplexTransport.generatorEquiv (CoefficientDiffeomorph.plane ω).toEquiv
    (CoefficientDiffeomorph.plane_apply ω) bigonLine bigonArc
  refine ⟨e genMinus, e genPlus, fun h => genMinus_ne_genPlus (e.injective h), fun t => ?_,
    fun w k hk => ?_⟩
  · obtain ⟨t, rfl⟩ := e.surjective t
    exact (eq_genMinus_or_eq_genPlus t).imp (congrArg e) (congrArg e)
  · have htr := ComplexTransport.minusDifferential_model_domLCongr (CoefficientDiffeomorph.plane ω)
      (CoefficientDiffeomorph.plane_apply ω) bigonLine bigonArc
      (ModuliTransport.intertwines_smul_I _) w
    obtain ⟨hm, hp⟩ := minusDifferential_model_bigon hk
    constructor
    · have h := htr (Finsupp.single genMinus 1)
      rw [hm, Finsupp.domLCongr_single, Finsupp.domLCongr_single] at h
      exact h
    · have h := htr (Finsupp.single genPlus 1)
      rw [hp, Finsupp.domLCongr_single, map_zero] at h
      exact h

end MixedLemmas.KnotFloer

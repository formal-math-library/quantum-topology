import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing

/-!
# Setups with positive tubes

The tubes of a setup of a surgery and a link off it may be of either sign. Conjugating the discs
of the negative ones and reversing their new cores keeps the framings, the exterior map, the
images of the cores and of the tubes and their injectivity, so every setup has a positive one.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_positiveSetup`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Link

open SolidTorus (coverManifoldOrientation)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L U : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {fr : Fin L.numComponents → ℤ}

/-- A setup has one with positive tubes and the same framings, exterior map, images of the cores
and images of the tubes, with the new cores reversed where the tube was negative. -/
theorem IsSurgeryGluing.exists_positiveSetup (g : L.IsSurgeryGluing o τ ψ σ)
    (hτ : L.HasTubeFramings τ fr)
    (hinj : ∀ a b x y, coresLinkTubes δ ψ σ τU a x = coresLinkTubes δ ψ σ τU b y →
      a = b ∧ y.2 = x.2 ∧ ∃ m : ℤ, y.1 = x.1 + m) :
    ∃ (ε : Fin L.numComponents → ℤˣ)
      (τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ' : Fin L.numComponents → ℝ × ℂ → M),
      (∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i)) ∧
      L.HasTubeFramings τ' fr ∧ L.IsSurgeryGluing o τ' ψ σ' ∧
      (∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ' i) p) ∧
      (∀ i t z, σ' i (t, z) = σ i ((ε i : ℤ) * t, z)) ∧
      (∀ a b x y, coresLinkTubes δ ψ σ' τU a x = coresLinkTubes δ ψ σ' τU b y →
        a = b ∧ y.2 = x.2 ∧ ∃ m : ℤ, y.1 = x.1 + m) ∧
      (∀ i, range (fun t : ℝ => σ' i (t, 0)) = range fun t : ℝ => σ i (t, 0)) ∧
      ∀ a, range (coresLinkTubes δ ψ σ' τU a) = range (coresLinkTubes δ ψ σ τU a) := by
  choose ε hε using g.tubes.exists_unit_eq_tubeSign
  obtain ⟨hτ', g', hpos⟩ := g.signed hτ hε
  have hsq : ∀ i, (((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ)) = 1 := fun i => by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  let A : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℂ → ℝ × ℂ :=
    Sum.elim (fun i q => ((ε i : ℤ) * q.1, q.2)) fun _ q => q
  let σ' : Fin L.numComponents → ℝ × ℂ → M := fun i => σ i ∘ signedCore (ε i)
  have hA : ∀ a q, coresLinkTubes δ ψ σ' τU a q = coresLinkTubes δ ψ σ τU a (A a q) := by
    rintro (i | j) q
    · simp [σ', A, coresLinkTubes, signedCore_apply]
    · rfl
  have hAA : ∀ a q, A a (A a q) = q := by
    rintro (i | j) q
    · simp [A, ← mul_assoc, hsq]
    · rfl
  refine ⟨ε, _, σ', hε, hτ', g', hpos, fun i t z => congrArg (σ i) (signedCore_apply _ t z),
    fun a b x y e => ?_, fun i => ?_, fun a => ?_⟩
  · rw [hA, hA] at e
    obtain ⟨rfl, h₂, m, hm⟩ := hinj a b _ _ e
    rcases a with i | j
    · refine ⟨rfl, h₂, (ε i : ℤ) * m, ?_⟩
      simp only [A, Sum.elim_inl] at hm
      rw [Int.cast_mul, ← one_mul y.1, ← one_mul x.1, ← hsq i, mul_assoc, hm]
      ring
    · exact ⟨rfl, h₂, m, hm⟩
  · refine Subset.antisymm (range_subset_iff.2 fun t => ⟨(ε i : ℤ) * t, ?_⟩)
      (range_subset_iff.2 fun t => ⟨(ε i : ℤ) * t, ?_⟩)
    · simp [σ', signedCore_apply]
    · simp [σ', signedCore_apply, ← mul_assoc, hsq]
  · exact Subset.antisymm (range_subset_iff.2 fun q => ⟨A a q, (hA a q).symm⟩)
      (range_subset_iff.2 fun q => ⟨A a q, (hA a _).trans (by rw [hAA])⟩)

end Canon.Link

end

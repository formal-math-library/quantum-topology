import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.Subfactor.PimsnerPopa

/-!
# Subalgebras, expectations and bases under the standard representation

Let `N ⊆ M` be von Neumann algebras on a Hilbert space, with a trace `τ` of `M` given on `M` by
the vector-sum functional of `ξ`. The standard representation `gnsRep M ξ` on `gnsSpace M ξ`
carries the inclusion to von Neumann algebras in standard form, and this file transports the
structure of the inclusion along it:

* `VonNeumannAlgebra.isFactor_gnsImage_of_le`: the image of a subfactor is a factor;
* `VonNeumannAlgebra.isTrace_gnsImage`: the vector functional of the standard vector is a trace
  of the image of `M`;
* `VonNeumannAlgebra.traceExpectation_gnsRep`: the trace-preserving expectation onto the image
  of `N` is the image of the trace-preserving expectation onto `N`;
* `VonNeumannAlgebra.isQuasiBasis_gnsRep`: the image of a Pimsner–Popa basis is a Pimsner–Popa
  basis, with the same scalar sum (`VonNeumannAlgebra.sum_gnsRep_mul_star`).
-/

open scoped InnerProductSpace

open Subfactor

namespace VonNeumannAlgebra

variable {κ : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M N : VonNeumannAlgebra H} {ξ : lp (fun _ : κ => H) 2}

/-- The image of a subfactor under the standard representation of `M` is a factor. -/
theorem isFactor_gnsImage_of_le
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) (hNM : N ≤ M) (hN : N.IsFactorB) :
    (gnsImage M ξ N).IsFactorB := by
  intro z hz hz'
  obtain ⟨m, hm, rfl⟩ := (mem_gnsImage_iff htr hf hNM).mp hz
  have hmc : m ∈ N.commutant := by
    rw [mem_commutant_iff]
    intro g hg
    refine eq_of_gnsRep_eq hf (mul_mem (hNM hg) (hNM hm)) (mul_mem (hNM hm) (hNM hg)) ?_
    rw [gnsRep_mul M ξ g (hNM hm), gnsRep_mul M ξ m (hNM hg)]
    exact (mem_commutant_iff.mp hz') _ (gnsRep_mem_gnsImage hg)
  obtain ⟨c, rfl⟩ := hN m hm hmc
  exact ⟨c, by rw [gnsRep_smul, gnsRep_one]⟩

/-- The vector functional of the standard vector is a trace of the image of `M`. -/
theorem isTrace_gnsImage (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) (h1 : vecSum ξ 1 = 1) :
    (gnsImage M ξ M).IsTrace (fun x => ⟪gnsVec M ξ, x (gnsVec M ξ)⟫_ℂ) :=
  TracialVector.isTrace_of_isCyclic (norm_gnsVec h1) isCyclic_gnsImage
    (isTracial_gnsImage htr hf)

section expectation

variable {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- The expectation onto the image of `N` that preserves the functional of the standard vector
is the image of the expectation `E` of `M` onto `N` that preserves the trace. -/
theorem traceExpectation_gnsRep (hΞ : ∀ x ∈ M, τ x = vecSum ξ x)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) (h1 : vecSum ξ 1 = 1)
    (hE : IsExpectation N M E) (hEτ : ∀ x ∈ M, τ (E x) = τ x) {y : H →L[ℂ] H} (hy : y ∈ M) :
    traceExpectation (gnsImage M ξ N) (fun x => ⟪gnsVec M ξ, x (gnsVec M ξ)⟫_ℂ)
      (gnsRep M ξ y) = gnsRep M ξ (E y) := by
  have hNM := hE.le
  refine (isTrace_gnsImage htr hf h1).traceExpectation_eq (gnsImage_mono hNM)
    (gnsRep_mem_gnsImage hy) (gnsRep_mem_gnsImage (hE.map_mem hy)) fun a ha => ?_
  obtain ⟨k, hk, rfl⟩ := (mem_gnsImage_iff htr hf hNM).mp ha
  have hkM := hNM hk
  show ⟪gnsVec M ξ, (gnsRep M ξ (E y) * gnsRep M ξ k) (gnsVec M ξ)⟫_ℂ =
    ⟪gnsVec M ξ, (gnsRep M ξ y * gnsRep M ξ k) (gnsVec M ξ)⟫_ℂ
  rw [← gnsRep_mul M ξ _ hkM, ← gnsRep_mul M ξ _ hkM,
    inner_gnsVec_gnsRep_gnsVec (mul_mem (hE.map_mem' hy) hkM),
    inner_gnsVec_gnsRep_gnsVec (mul_mem hy hkM), ← hΞ _ (mul_mem (hE.map_mem' hy) hkM),
    ← hΞ _ (mul_mem hy hkM), ← hE.map_mul_right hy hk, hEτ _ (mul_mem hy hkM)]

variable {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}

/-- The image of a Pimsner–Popa basis of `M` over `N` under the standard representation is a
Pimsner–Popa basis of the image of `M` over the image of `N`. -/
theorem isQuasiBasis_gnsRep (hΞ : ∀ x ∈ M, τ x = vecSum ξ x)
    (htr : ∀ a ∈ M, ∀ b ∈ M, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ M, ampApply ξ a = 0 → a = 0) (h1 : vecSum ξ 1 = 1)
    (hE : IsExpectation N M E) (hEτ : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) :
    IsQuasiBasis (gnsImage M ξ M)
      (traceExpectation (gnsImage M ξ N) (fun x => ⟪gnsVec M ξ, x (gnsVec M ξ)⟫_ℂ))
      (fun i => gnsRep M ξ (b i)) := by
  refine ⟨fun i => gnsRep_mem_gnsImage (hb.mem i), fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_gnsImage_self_iff htr hf).mp hx
  have hterm : ∀ i, gnsRep M ξ (b i) *
      traceExpectation (gnsImage M ξ N) (fun x => ⟪gnsVec M ξ, x (gnsVec M ξ)⟫_ℂ)
        (star (gnsRep M ξ (b i)) * gnsRep M ξ y) = gnsRep M ξ (b i * E (star (b i) * y)) :=
    fun i => by
      have hmem : star (b i) * y ∈ M := mul_mem (star_mem (hb.mem i)) hy
      rw [← gnsRep_star, ← gnsRep_mul M ξ _ hy, traceExpectation_gnsRep hΞ htr hf h1 hE hEτ hmem,
        ← gnsRep_mul M ξ _ (hE.map_mem' hmem)]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← gnsRep_sum, hb.expansion hy]

/-- The standard representation carries the sum `∑ i, b i * star (b i)` of a family in `M` to
the corresponding sum of the images. -/
theorem sum_gnsRep_mul_star (hbM : ∀ i, b i ∈ M) {r : ℂ}
    (hr : ∑ i, b i * star (b i) = r • (1 : H →L[ℂ] H)) :
    ∑ i, gnsRep M ξ (b i) * star (gnsRep M ξ (b i)) =
      r • (1 : gnsSpace M ξ →L[ℂ] gnsSpace M ξ) := by
  have hterm : ∀ i, gnsRep M ξ (b i) * star (gnsRep M ξ (b i)) =
      gnsRep M ξ (b i * star (b i)) := fun i => by
    rw [← gnsRep_star, ← gnsRep_mul M ξ _ (star_mem (hbM i))]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← gnsRep_sum, hr, gnsRep_smul, gnsRep_one]

end expectation

end VonNeumannAlgebra

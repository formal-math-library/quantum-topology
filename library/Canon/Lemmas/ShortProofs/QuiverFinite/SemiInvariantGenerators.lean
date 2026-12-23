/-
Finitely many semi-invariants generate all of them over the classical semi-invariants.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.InvariantCoefficients
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Generators of the semi-invariants

`D_q(Mat(Q, d))°` is finite over the Noetherian ring `O(M_fr(Q, d)°)`, so finitely many
semi-invariants span, over it, all those of the weights `θ ^ (m k)`; with semi-invariant
coefficients they do so once a power of a semi-invariant of weight `θ ^ m` is allowed.

## Main results

* `ShortProofs.QuiverFinite.exists_semiInvariant_generators`.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverFinite

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ) {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

omit [LinearOrder Q.I₁] in
/-- The coordinate ring of the framed locus is Noetherian. -/
theorem isNoetherianRing_framedCoordinateRing :
    IsNoetherianRing (FramedCoordinateRing ℂ Q d) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (framedDeterminant ℂ Q d))
    (Localization.Away (framedDeterminant ℂ Q d)) inferInstance

variable [Fintype Q.I₀]
  (hgl : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q))
  (hc : ∀ z a, frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z)

include hgl hc in
set_option backward.isDefEq.respectTransparency false in
/-- **Finitely many semi-invariants generate**: every semi-invariant of weight `θ ^ (m k)`, times
`f ^ N`, is congruent to a combination of them with semi-invariant coefficients. -/
theorem exists_semiInvariant_generators {m : ℕ}
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → ℕ) (r : ι → DetLocalizedQuantumQuiverAlgebra q Q d)
      (N : ℕ), (∀ i, K i ≤ N) ∧
      (∀ i, r i ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * K i)) ∧
      ∀ k, ∀ n ∈ QuantumGlModuleAlgebra.semiInvariants
          (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k),
        ∃ b : ι → FramedCoordinateRing ℂ Q d,
          (∀ i, b i ∈ (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ
            (m * (k + N - K i))) ∧
          ∑ i, frobeniusEmbedding Q d hℓ hℓ1 hq (b i) * r i -
            frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ N * n ∈
              reductionIdeal q ξ := by
  classical
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  have := moduleFinite_frobeniusEmbedding hℓ hℓ1 hq hc
  have := isNoetherianRing_framedCoordinateRing (Q := Q) (d := d)
  let U : Set (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    {r | ∃ k : ℕ, r ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ (m * k) ∧
      r ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q
        fun v => (ℓ : ℤ) * (m * k : ℕ) * θ v * d v}
  obtain ⟨T, hTU, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset U).1
    ((isNoetherian_of_isNoetherianRing_of_finite (FramedCoordinateRing ℂ Q d)
      (DetLocalizedQuantumQuiverAlgebra q Q d)).noetherian
        (Submodule.span (FramedCoordinateRing ℂ Q d) U))
  choose K hK using fun i : (T : Set (DetLocalizedQuantumQuiverAlgebra q Q d)) => hTU i.2
  refine ⟨(T : Set (DetLocalizedQuantumQuiverAlgebra q Q d)), inferInstance, K, fun i => i,
    Finset.univ.sup K, fun i => Finset.le_sup (Finset.mem_univ i), fun i => (hK i).1,
    fun k n hn => ?_⟩
  obtain ⟨n', hn', hnn', hndeg⟩ := exists_homogeneous_congruent hℓ hℓ1 hq hn
  have hmem : n' ∈ Submodule.span (FramedCoordinateRing ℂ Q d)
      (Set.range fun i : (T : Set (DetLocalizedQuantumQuiverAlgebra q Q d)) =>
        (i : DetLocalizedQuantumQuiverAlgebra q Q d)) := by
    rw [Subtype.range_coe, ← hT]
    exact Submodule.subset_span ⟨k, hn', hndeg⟩
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
  obtain ⟨b, hb, hbn⟩ := exists_semiInvariant_coefficients hℓ hℓ1 hq hgl f K (fun i => (i : _))
    (fun i => (hK i).1) (fun i => (hK i).2) _ (fun i => Finset.le_sup (Finset.mem_univ i)) hn' hndeg
    z (by
      have e : ∑ i, frobeniusEmbedding Q d hℓ hℓ1 hq (z i) *
          (i : DetLocalizedQuantumQuiverAlgebra q Q d) = n' := hz
      rw [e, sub_self]
      exact zero_mem _)
  refine ⟨b, hb, ?_⟩
  convert sub_mem hbn (Submodule.smul_mem _
    (frobeniusEmbedding Q d hℓ hℓ1 hq (f : FramedCoordinateRing ℂ Q d) ^ Finset.univ.sup K) hnn')
    using 1
  simp only [smul_eq_mul, mul_sub]
  abel

end ShortProofs.QuiverFinite

end

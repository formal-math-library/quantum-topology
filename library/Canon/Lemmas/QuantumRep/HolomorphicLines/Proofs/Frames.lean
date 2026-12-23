/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.HolomorphicLines
import Canon.Lemmas.QuantumRep.HolomorphicLines.Proofs.Algebraic

/-!
# Holomorphic line bundles on a smooth moduli space

Let the moduli space of flat connections, for a point of Teichmüller space, be a closed complex
manifold with a positive line bundle, whose powers have the holomorphic sections of the powers of
the prequantum line bundle.  Then every holomorphic line bundle on it is a power of this one.

## Main result

* `QuantumRep.SUn.QuantumModuli.exists_isUnitAt_div_zpow`
-/

open FlatConnection FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {r m : ℕ} {X P ι : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin r)) X]

/-- **Every holomorphic line bundle on the moduli space is a power of the positive line bundle** `L`
if the holomorphic sections of the powers of `L` are those of the powers of the prequantum line
bundle, up to the powers of a function `N` without zeros. -/
theorem exists_isUnitAt_div_zpow [T2Space X] [CompactSpace X] [IsManifold (𝓡 r) ∞ X]
    (L : PositiveLine r m X P) (b : P ≃ Q.Total) {N : P → ℂ} (hN : ∀ p, N p ≠ 0)
    (hL : ∀ (k : ℕ+) (f : P → ℂ), f ∈ L.holomorphicSections k ↔
      (fun x => N (b.symm x) ^ (k : ℕ) * f (b.symm x)) ∈ Q.globalSections k h hh)
    (E : VectorBundleCore ℂ X ℂ ι)
    (hE : ∀ i j x, ∀ z ∈ (L.chart x).target, (L.chart x).symm z ∈ E.baseSet i →
      (L.chart x).symm z ∈ E.baseSet j →
        DifferentiableAt ℂ (fun w => E.coordChange i j ((L.chart x).symm w) 1) z) :
    ∃ (k : ℤ) (w : ι → P → ℂ),
      (∀ i, ∀ x ∈ E.baseSet i, L.IsUnitAt x fun p => w i p / L.frame x p ^ k) ∧
        ∀ i j p, L.proj p ∈ E.baseSet i ∩ E.baseSet j →
          w i p = E.coordChange i j (L.proj p) 1 * w j p := by
  refine L.exists_isUnitAt_div_zpow (fun a S T ha hST hS hT => ?_) E hE
  obtain ⟨q, r, τ, hτ, hu, h1⟩ := Q.exists_trivialisation hh (m := ⟨a, ha⟩)
    (S := (fun s x => s (b.symm x)) '' S)
    (T := (fun t x => N (b.symm x) ^ a * t (b.symm x)) '' T) (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      refine cast (congrArg (· ∈ Q.globalSections _ h hh) ?_) ((hL ⟨a, ha⟩ _).1 (hST s hs t ht))
      funext x
      exact mul_left_comm _ _ _)
    (fun p => (hS (b.symm p)).elim fun s hs => ⟨_, ⟨s, hs.1, rfl⟩, hs.2⟩)
    fun p => (hT (b.symm p)).elim fun t ht =>
      ⟨_, ⟨t, ht.1, rfl⟩, mul_ne_zero (pow_ne_zero a (hN _)) ht.2⟩
  refine ⟨q, r, fun p => N p ^ (q : ℕ) * τ (b p) / N p ^ (r : ℕ), fun p => div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (hN p)) (hτ _)) (pow_ne_zero _ (hN p)), fun p => ?_,
    fun s hs u hu => ?_⟩
  · obtain ⟨u, hu, h0⟩ := hu (b p)
    refine ⟨fun p => u (b p) / N p ^ (q : ℕ), (hL q _).2 ?_, div_ne_zero h0 (pow_ne_zero _ (hN p))⟩
    convert hu using 1
    funext x
    rw [b.apply_symm_apply, mul_div_cancel₀ _ (pow_ne_zero _ (hN _))]
  · refine (hL r _).2 ?_
    convert h1 _ ⟨s, hs, rfl⟩ _ ((hL q u).1 hu) using 1
    funext x
    have h2 := hN (b.symm x)
    simp only [Pi.mul_apply, b.apply_symm_apply]
    field_simp

end QuantumRep.SUn.QuantumModuli

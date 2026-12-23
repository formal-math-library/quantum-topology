/-
Ground states of on-site interactions.
-/
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Analysis.CStarAlgebra.States

/-!
# Ground states of on-site interactions

If the term of a site has a simple lowest eigenvalue with projection `p`, every ground state of
the interaction has value one on `p` at that site.

## Main results

* `Quantum.Lattice.IsGroundState.apply_site_eq_one`.
-/

open Filter Topology ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {ω : A →ₗ[ℂ] ℂ}

/-- The commutators of an element of a site with the Hamiltonians of an on-site interaction are
eventually that with the term of the site. -/
theorem IsQuasiLocalAlgebra.tendsto_commutator_onSite (hι : IsQuasiLocalAlgebra d ι)
    (h0 : ∀ X : Finset V, 2 ≤ X.card → Φ X = 0) (x : V) (a : VolumeOp d {x}) :
    Tendsto
      (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι {x} a - ι {x} a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 (ι {x} (Φ {x} * a - a * Φ {x}))) := by
  have hcard : ∀ Y : Finset V, ¬ Disjoint Y {x} → ¬ Y ⊆ {x} → 2 ≤ Y.card := fun Y hY hYx => by
    rw [Finset.not_subset] at hYx
    obtain ⟨y, hy, hyx⟩ := hYx
    obtain ⟨z, hz, hzx⟩ := Finset.not_disjoint_iff.1 hY
    rw [Finset.mem_singleton] at hyx hzx
    exact Finset.one_lt_card.2 ⟨y, hy, z, hz, fun h => hyx (h.trans hzx)⟩
  obtain ⟨c, hc⟩ := hι.exists_commutator_volumeHamiltonian_eq Φ {x} {x}
    (fun Y hY hYx => h0 Y (hcard Y hY hYx)) a
  refine tendsto_const_nhds.congr'
    ((eventually_ge_atTop ({x} : Finset V)).mono fun Λ hΛ => ?_)
  dsimp only
  rw [hc Λ hΛ, ← hc {x} subset_rfl, hι.apply_volumeHamiltonian,
    show ({x} : Finset V).powerset = {∅, {x}} by
      ext s; simp [Finset.subset_singleton_iff],
    Finset.sum_pair (Finset.singleton_ne_empty x).symm, add_mul, mul_add, map_sub, map_mul,
    map_mul, (hι.commute_apply (Finset.disjoint_empty_left _) (Φ ∅) a).eq, add_sub_add_left_eq_sub]

/-- **A ground state of an on-site interaction sits in the lowest eigenspace at each site.** The
operators `a k` map the other eigenspaces into the lowest one, with `∑ (a k)* a k = 1 - p`. -/
theorem IsGroundState.apply_site_eq_one (hω : IsGroundState ι Φ ω)
    (h0 : ∀ X : Finset V, 2 ≤ X.card → Φ X = 0) {x : V} {p : VolumeOp d {x}} {E δ : ℝ}
    (hδ : 0 < δ) {κ : Type*} (s : Finset κ) (a : κ → VolumeOp d {x})
    (ha : ∀ k ∈ s, Φ {x} * a k = (E : ℂ) • a k) (hsum : ∑ k ∈ s, star (a k) * a k = 1 - p)
    (hp : p * Φ {x} = (E : ℂ) • p)
    (hgap : ∃ b, star b * b = Φ {x} - (E : ℂ) • 1 - (δ : ℂ) • (1 - p)) :
    ω (ι {x} p) = 1 := by
  have hι := hω.isQuasiLocalAlgebra
  have hnn : ∀ k, 0 ≤ ω (ι {x} (star (a k) * (Φ {x} * a k - a k * Φ {x}))) := fun k => by
    obtain ⟨b, hb, hb'⟩ := hω.nonneg {x} (a k)
    rw [tendsto_nhds_unique hb (hι.tendsto_commutator_onSite h0 x (a k)), ← map_star,
      ← map_mul] at hb'
    exact hb'
  have h1 : 0 ≤ ω (ι {x} ((E : ℂ) • 1 - Φ {x})) := by
    have he : ∑ k ∈ s, star (a k) * (Φ {x} * a k - a k * Φ {x}) = (E : ℂ) • 1 - Φ {x} := by
      rw [Finset.sum_congr rfl fun k hk => by rw [ha k hk, mul_sub, mul_smul_comm, ← mul_assoc],
        Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul, hsum, smul_sub, sub_mul,
        one_mul, hp]
      abel
    rw [← he, map_sum, map_sum]
    exact Finset.sum_nonneg fun k _ => hnn k
  obtain ⟨b, hb⟩ := hgap
  have h2 : 0 ≤ ω (ι {x} (Φ {x} - (E : ℂ) • 1 - (δ : ℂ) • (1 - p))) := by
    rw [← hb, map_mul, map_star]
    exact hω.isState.apply_star_mul_self_nonneg _
  have h3 : 0 ≤ ω (ι {x} (1 - p)) := by
    rw [← hsum, map_sum, map_sum]
    exact Finset.sum_nonneg fun k _ => by
      rw [map_mul, map_star]
      exact hω.isState.apply_star_mul_self_nonneg _
  simp only [map_sub, map_smul, map_one, hω.isState.apply_one, smul_eq_mul, mul_one] at h1 h2 h3
  rw [Complex.nonneg_iff] at h1 h2 h3
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im, zero_mul, sub_zero] at h1 h2 h3
  refine Complex.ext ?_ ?_
  · rw [Complex.one_re]
    nlinarith [h1.1, h2.1, h3.1]
  · rw [Complex.one_im]
    linarith [h3.2]

end Quantum.Lattice

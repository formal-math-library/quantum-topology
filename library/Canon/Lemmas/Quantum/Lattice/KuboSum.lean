/-
The Kubo formula of finite volumes.
-/
import Canon.Lemmas.FurtherTheory.HallConductance.HalfPlanes
import Canon.Lemmas.FurtherTheory.HallConductance.UniqueGap
import Canon.Lemmas.FurtherTheory.TailFilter
import Canon.Lemmas.Quantum.Lattice.BoundaryCurrent

/-!
# The Kubo formula of finite volumes

The summands of the double series of the Kubo formula that belong to the terms of finite volumes add
up to the Kubo formula of the Hamiltonians of these volumes.  For growing volumes these sums tend to
the Hall conductance.

## Main results

* `Quantum.Lattice.sum_kuboSummand`: the Kubo formula of finite volumes.
* `Quantum.Lattice.tendsto_hallConductance`: the Hall conductance as a limit.
-/

open Filter MeasureTheory Topology

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}

open scoped Classical in
/-- The current of the terms of a volume through the boundary of any region. -/
theorem sum_boundaryCurrent_set (hι : IsQuasiLocalAlgebra d ι) (Φ : ∀ X : Finset V, VolumeOp d X)
    (Q : ∀ j : V, VolumeOp d {j}) (Λ : Finset V) (S : Set V) :
    ∑ Z ∈ Λ.powerset, boundaryCurrent hι Φ Q S Z =
      Complex.I • ⁅ι Λ (volumeHamiltonian Φ Λ), ∑ j ∈ Λ with j ∈ S, ι {j} (Q j)⁆ := by
  rw [← sum_boundaryCurrent hι Φ Q]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  have h : (Z.filter fun x => x ∈ S) =
      Z.filter fun x => x ∈ ((Λ.filter fun x => x ∈ S : Finset V) : Set V) :=
    Finset.filter_congr fun x hx => by
      simp [Finset.mem_powerset.1 hZ hx]
  simp only [boundaryCurrent, h]
  congr!

open scoped Classical in
/-- **The Kubo formula of finite volumes.**  The summands of all pairs of terms in the volumes `Λ₁`
and `Λ₂` add up to `i ψ ([J (i [H₁, Q₁]), J (i [H₂, Q₂])])`, for the Hamiltonians `H₁`, `H₂` of the
volumes, the charges `Q₁` of the part of `Λ₁` in `S₁` and `Q₂` of the part of `Λ₂` in `S₂`, and
`J a = ∫ W t • τ t a dt`. -/
theorem sum_kuboSummand {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) (ψ : A →ₗ[ℂ] ℂ) {W : ℝ → ℝ}
    (hW : Integrable W) (Q : ∀ j : V, VolumeOp d {j}) (S₁ S₂ : Set V) (Λ₁ Λ₂ : Finset V) :
    ∑ p ∈ Λ₁.powerset ×ˢ Λ₂.powerset, kuboSummand hτ ψ W Q S₁ S₂ p =
      Complex.I * ψ
        ⁅∫ t, (W t : ℂ) • τ t
            (Complex.I • ⁅ι Λ₁ (volumeHamiltonian Φ Λ₁), ∑ j ∈ Λ₁ with j ∈ S₁, ι {j} (Q j)⁆),
          ∫ t, (W t : ℂ) • τ t
            (Complex.I • ⁅ι Λ₂ (volumeHamiltonian Φ Λ₂), ∑ j ∈ Λ₂ with j ∈ S₂, ι {j} (Q j)⁆)⁆ := by
  have h (S : Set V) (Λ : Finset V) : ∫ t, (W t : ℂ) • τ t
      (Complex.I • ⁅ι Λ (volumeHamiltonian Φ Λ), ∑ j ∈ Λ with j ∈ S, ι {j} (Q j)⁆) =
      ∑ Z ∈ Λ.powerset, filteredEvolution τ W
        (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z) := by
    rw [← FurtherTheory.filteredEvolution_sum hτ.continuous hW,
      sum_boundaryCurrent_set hτ.isQuasiLocalAlgebra]
    rfl
  rw [h, h, Ring.lie_def, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (s := Λ₂.powerset), ← Finset.sum_sub_distrib, map_sum, Finset.mul_sum,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
  rfl

/-- **The Hall conductance is the limit of the Kubo formula of finite volumes.**  For bounded
charges it is the limit of `i ψ ([J (i [H, Q₁]), J (i [H, Q₂])])` over the finite volumes, with the
Hamiltonian `H` of a volume and the charges `Q₁`, `Q₂` of its parts in the half planes `c 0 ≤ x 0`
and `c 1 ≤ x 1`. -/
theorem tendsto_hallConductance {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}
    {W : ℝ → ℝ} (hτ : IsDynamics ι Φ τ) (hψ : HasBulkGap ι Φ ψ γ)
    (h : hallConductance.Regime ι Φ ψ γ W) {Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}}
    (hQ : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra Q Z) (ι Z (Φ Z)))
    (hb : BddAbove (Set.range fun j => ‖Q j‖)) (c : Fin 2 → ℤ) :
    Tendsto (fun Λ => Complex.I * ψ
      ⁅∫ t, (W t : ℂ) • τ t
          (Complex.I • ⁅ι Λ (volumeHamiltonian Φ Λ), ∑ j ∈ Λ with c 0 ≤ j 0, ι {j} (Q j)⁆),
        ∫ t, (W t : ℂ) • τ t
          (Complex.I • ⁅ι Λ (volumeHamiltonian Φ Λ), ∑ j ∈ Λ with c 1 ≤ j 1, ι {j} (Q j)⁆)⁆)
      atTop (𝓝 (hallConductance hτ hψ h Q hQ c)) := by
  classical
  have hW := (FurtherTheory.isTailFilter_iff hψ.pos).1 h.2.2.2
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, (x i - y i).natAbs ≤ R := by
    obtain ⟨D, hD⟩ := h.2.2.1
    refine ⟨⌈D⌉₊, fun X hX x hx y hy i => ?_⟩
    have h1 : dist (x i) (y i) ≤ ⌈D⌉₊ := (dist_le_pi_dist x y i).trans
      ((Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy).trans
        ((hD (Set.mem_image_of_mem _ hX)).trans (Nat.le_ceil D)))
    rw [Int.dist_eq', Int.abs_eq_natAbs] at h1
    exact_mod_cast h1
  obtain ⟨M, hM⟩ := h.2.1
  obtain ⟨q, hq⟩ := hb
  rw [mem_upperBounds, Set.forall_mem_range] at hM hq
  have hv := FurtherTheory.mul_variance_le
    (fun X hX x hx y hy => FurtherTheory.supGeometry_dist_le (hR X hX x hx y hy)) 0 hM hτ hψ h.1
  have hs : HasSum (kuboSummand hτ ψ W Q {x | c 0 ≤ x 0} {x | c 1 ≤ x 1})
      (hallConductance hτ hψ h Q hQ c) :=
    (FurtherTheory.summable_kuboSummand_of_isCut hR hM hτ hq hψ.isGroundState hψ.pos hv
      ⟨hW.1, hW.2.1, hW.2.2⟩ hQ zero_ne_one (FurtherTheory.isCut_halfPlane (le_max_left _ _) 0)
      (FurtherTheory.isCut_halfPlane (le_max_right (c 0).natAbs _) 1)).hasSum
  have ht : Tendsto (fun Λ : Finset (Fin 2 → ℤ) => Λ.powerset ×ˢ Λ.powerset) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun Λ Λ' hΛ => Finset.product_subset_product
      (Finset.powerset_mono.2 hΛ) (Finset.powerset_mono.2 hΛ)) fun p => ⟨p.1 ∪ p.2, ?_⟩
    simp
  refine (hs.comp ht).congr fun Λ => ?_
  refine (sum_kuboSummand hτ ψ hW.1 Q _ _ Λ Λ).trans ?_
  simp only [Set.mem_ofPred_eq]

end Quantum.Lattice

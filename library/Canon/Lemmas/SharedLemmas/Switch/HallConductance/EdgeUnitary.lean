/-
The flux unitaries of the two boundaries of a cut almost fix the ground vector.
-/
import Canon.Lemmas.LatticeDynamics.EvolutionComparison
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.System

/-!
# Boundary unitaries of a cut

The charge of the positive side less the local currents across both boundaries almost has the
ground vector as eigenvector.  Its exponential is a product of one unitary at each boundary; their
excess energies add, so each of them almost fixes the ground vector.

* `SharedLemmas.ChargedTerms.IsHallEstimate`: the bounds used.
* `SharedLemmas.ChargedTerms.IsHallEstimate.norm_orthPart_edge_le`: the two boundary unitaries.
-/

open Finset MeasureTheory LatticeDynamics Quantum.Lattice
open scoped InnerProductSpace

namespace SharedLemmas.ChargedTerms

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {D : V → ℕ}
  {emb : ∀ X : Finset V, VolumeOp D X →⋆ₐ[ℂ] (E →L[ℂ] E)} {hι : IsQuasiLocalAlgebra D emb}
  {ν : ∀ x, VolumeOp D {x}}

/-- Bounds on a system with a gapped ground vector: norms at most `B`, localisation of the currents
to radius `range + ℓ` with error `ε`, and restriction of the evolutions by generators with error
`η`. -/
structure IsHallEstimate (d : ChargedTerms hι ν κ) (W : ℝ → ℝ) (L ℓ : ℕ) (ψ : E)
    (e Δ B ε η : ℝ) : Prop where
  integrable : Integrable W
  fourier : ∀ ω : ℝ, Δ / 2 ≤ |ω| →
    ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω
  gapped : IsGappedVector (emb univ (volumeHamiltonian d.interaction univ)) ψ e Δ
  gap_pos : 0 < Δ
  range_le : d.range ≤ ℓ
  pos : 1 ≤ ℓ
  size : 256 * ℓ ≤ L
  one_le : 1 ≤ B
  eps_nonneg : 0 ≤ ε
  eta_nonneg : 0 ≤ η
  norm_hamiltonian_le : ‖emb univ (volumeHamiltonian d.interaction univ)‖ ≤ B
  norm_regionCharge_le : ∀ T, ‖regionCharge hι ν T‖ ≤ B
  norm_currentSum_le : ∀ u Z, ‖d.currentSum W (d.range + ℓ) u Z‖ ≤ B
  current_approx : ∀ u Z, ‖smearedEvolution W (emb univ (volumeHamiltonian d.interaction univ))
      (∑ i ∈ univ.filter (fun i => d.anchor i ∈ Z),
        boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ) -
        d.currentSum W (d.range + ℓ) u Z‖ ≤ ε
  evolution_restrict : ∀ u T T' Z Z', T' ⊆ T → Z' ⊆ Z → ∀ X, ∀ a ∈ d.P X,
    (∀ x ∈ X, ∀ y ∈ (T \ T') ∪ (Z \ Z'), 4 * ℓ ≤ d.G.dist x y) → ∀ t : ℝ, |t| ≤ 2 * Real.pi →
      ‖heisenberg (d.generator W (d.range + ℓ) u T Z) t a -
        heisenberg (d.generator W (d.range + ℓ) u T' Z') t a‖ ≤ η * ‖a‖

variable (d : ChargedTerms hι ν κ) (W : ℝ → ℝ) (L ℓ : ℕ) (u : V → ℤ)

/-- The charge of the positive side less all local currents. -/
noncomputable def correctedCharge : E →L[ℂ] E :=
  d.generator W (d.range + ℓ) u (posCut u) univ

/-- The generator at the near boundary. -/
noncomputable def nearGenerator : E →L[ℂ] E :=
  d.generator W (d.range + ℓ) u (posCut u ∩ nearCut u (16 * ℓ)) (nearCut u (3 * d.range))

/-- The generator at the far boundary. -/
noncomputable def farGenerator : E →L[ℂ] E :=
  d.generator W (d.range + ℓ) u (posCut u ∩ farCut L u (16 * ℓ))
    (univ \ nearCut u (3 * d.range))

namespace IsHallEstimate

variable {d W L ℓ u} {ψ : E} {e Δ B ε η : ℝ} (hd : d.IsHallEstimate W L ℓ ψ e Δ B ε η)

include hd

omit [FiniteDimensional ℂ E] in
/-- The constant relating excess energies to distances from the ground vector. -/
theorem one_add_div_le : 1 + 2 * B / Δ ≤ (1 + 2 / Δ) * B := by
  have := hd.one_le
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith

omit [FiniteDimensional ℂ E] in
/-- A number whose square times the gap is below `2 B` times a square is below `(1 + 2 / Δ) B`
times its root. -/
theorem le_of_gap_mul_sq_le {x y : ℝ} (hy : 0 ≤ y) {a : ℝ} (ha : a ≤ B)
    (h : Δ * x ^ 2 ≤ 2 * a * y ^ 2) : x ≤ (1 + 2 / Δ) * B * y := by
  have hB : 0 ≤ B := zero_le_one.trans hd.one_le
  have hc : 0 ≤ 2 * B / Δ := div_nonneg (by linarith) hd.gap_pos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd.one_add_div_le hy)
  have h1 : x ^ 2 ≤ 2 * B / Δ * y ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd.gap_pos]
    nlinarith [sq_nonneg y]
  refine le_of_sq_le_sq (h1.trans ?_) (mul_nonneg (by linarith) hy)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg y)

/-- The corrected charge almost has the ground vector as eigenvector. -/
theorem norm_orthPart_correctedCharge_le :
    ‖orthPart ψ (d.correctedCharge W ℓ u ψ)‖ ≤ ε := by
  set r := d.range + ℓ
  set K₀ := smearedEvolution W (emb univ (volumeHamiltonian d.interaction univ))
    (∑ i, boundaryCurrent hι (d.part i) ν {x | 0 ≤ u x} univ)
  have h0 : orthPart ψ (K₀ ψ) = orthPart ψ (regionCharge hι ν (posCut u) ψ) := by
    simp only [K₀, d.sum_boundaryCurrent]
    exact hd.gapped.orthPart_smearedEvolution hd.gap_pos (half_le_self hd.gap_pos.le) hd.integrable
      hd.fourier _
  have happ : ‖K₀ - d.currentSum W r u univ‖ ≤ ε := by
    simpa [K₀, r] using hd.current_approx u univ
  rw [correctedCharge, generator, sub_apply, orthPart_sub, ← h0, ← orthPart_sub, ← sub_apply]
  refine (norm_orthPart_le hd.gapped.norm_eq_one _ 0).trans ?_
  rw [zero_smul, sub_zero]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq
    (by rw [hd.gapped.norm_eq_one, mul_one])).trans happ

omit [FiniteDimensional ℂ E] in
/-- The corrected charge is bounded. -/
theorem norm_generator_le (v : V → ℤ) (T Z : Finset V) :
    ‖d.generator W (d.range + ℓ) v T Z‖ ≤ 2 * B :=
  (norm_sub_le _ _).trans (by linarith [hd.norm_regionCharge_le T, hd.norm_currentSum_le v Z])

variable (hu : IsCut d.G L u)

include hu

omit [FiniteDimensional ℂ E] in
/-- The local currents of centres near the near boundary live in a near strip. -/
theorem currentSum_mem_nearCut {Z : Finset V} (hZ : Disjoint Z (farCut L u (3 * d.range))) :
    d.currentSum W (d.range + ℓ) u Z ∈ d.P (nearCut u (5 * ℓ)) := by
  have hR := hd.range_le
  refine d.currentSum_mem hd.integrable (Nat.le_add_right _ _) hu fun a ha hb => ?_
  rcases mem_union.1 hb with hb | hb
  · exact hu.ball_subset_nearCut hb (by omega)
  · exact absurd hb (disjoint_left.1 hZ ha)

omit [FiniteDimensional ℂ E] in
/-- The local currents of centres off the near boundary live in a far strip. -/
theorem currentSum_mem_farCut {Z : Finset V} (hZ : Disjoint Z (nearCut u (3 * d.range))) :
    d.currentSum W (d.range + ℓ) u Z ∈ d.P (farCut L u (5 * ℓ)) := by
  have hR := hd.range_le
  refine d.currentSum_mem hd.integrable (Nat.le_add_right _ _) hu fun a ha hb => ?_
  rcases mem_union.1 hb with hb | hb
  · exact absurd hb (disjoint_left.1 hZ ha)
  · exact hu.ball_subset_farCut hb (by omega)

omit [FiniteDimensional ℂ E] in
/-- The generator at the near boundary is supported in a near strip. -/
theorem nearGenerator_mem : d.nearGenerator W ℓ u ∈ d.P (nearCut u (16 * ℓ)) :=
  sub_mem (d.regionCharge_mem inter_subset_right)
    (d.isCommutingNet.mono (nearCut_mono u (by omega)) (hd.currentSum_mem_nearCut hu
      (disjoint_nearCut_farCut (by have := hd.range_le; have := hd.size; have := hd.pos; omega))))

omit [FiniteDimensional ℂ E] in
/-- The generator at the far boundary is supported in a far strip. -/
theorem farGenerator_mem : d.farGenerator W L ℓ u ∈ d.P (farCut L u (16 * ℓ)) :=
  sub_mem (d.regionCharge_mem inter_subset_right)
    (d.isCommutingNet.mono (farCut_mono L u (by omega))
      (hd.currentSum_mem_farCut hu sdiff_disjoint))

omit [FiniteDimensional ℂ E] in
/-- The exponential of the corrected charge is the product of the boundary unitaries. -/
theorem fluxUnitary_correctedCharge : fluxUnitary (d.correctedCharge W ℓ u) =
    fluxUnitary (d.nearGenerator W ℓ u) * fluxUnitary (d.farGenerator W L ℓ u) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  set N := posCut u ∩ nearCut u (16 * ℓ)
  set F := posCut u ∩ farCut L u (16 * ℓ)
  have hNF : Disjoint N F :=
    (disjoint_nearCut_farCut (by omega)).mono inter_subset_right inter_subset_right
  have hsub : N ∪ F ⊆ posCut u := union_subset inter_subset_left inter_subset_left
  have hsplit : d.correctedCharge W ℓ u =
      d.nearGenerator W ℓ u + d.farGenerator W L ℓ u + regionCharge hι ν (posCut u \ (N ∪ F)) := by
    have h1 : regionCharge hι ν (posCut u \ (N ∪ F)) + (regionCharge hι ν N + regionCharge hι ν F) =
        regionCharge hι ν (posCut u) := by
      simp only [regionCharge, ← sum_union hNF, sum_sdiff hsub]
    have h2 := d.currentSum_sdiff W (d.range + ℓ) u (subset_univ (nearCut u (3 * d.range)))
    rw [correctedCharge, nearGenerator, farGenerator, generator, generator, generator, ← h1, ← h2]
    abel
  have hshell : ∀ w, w = nearCut u (5 * ℓ) ∨ w = farCut L u (5 * ℓ) → ∀ a ∈ d.P w,
      Commute a (regionCharge hι ν (posCut u \ (N ∪ F))) := by
    intro w hw a ha
    refine (d.commute_regionCharge ha (.inr ?_)).symm
    rw [disjoint_left]
    intro x hx hx'
    simp only [N, F, Finset.mem_sdiff, mem_union, mem_inter] at hx'
    rcases hw with rfl | rfl
    · exact hx'.2 (.inl ⟨hx'.1, nearCut_mono u (by omega) hx⟩)
    · exact hx'.2 (.inr ⟨hx'.1, farCut_mono L u (by omega) hx⟩)
  have hcQ : ∀ T Z, (∃ w, (w = nearCut u (5 * ℓ) ∨ w = farCut L u (5 * ℓ)) ∧
      d.currentSum W (d.range + ℓ) u Z ∈ d.P w) →
      Commute (d.generator W (d.range + ℓ) u T Z) (regionCharge hι ν (posCut u \ (N ∪ F))) := by
    rintro T Z ⟨w, hw, hZ⟩
    exact (commute_regionCharge_regionCharge _ _).sub_left (hshell w hw _ hZ)
  rw [hsplit, d.fluxUnitary_add_regionCharge, fluxUnitary_add]
  · exact d.isCommutingNet.commute (disjoint_nearCut_farCut (by omega)) _
      (hd.nearGenerator_mem hu) _ (hd.farGenerator_mem hu)
  · exact (hcQ _ _ ⟨_, .inl rfl, hd.currentSum_mem_nearCut hu
      (disjoint_nearCut_farCut (by omega))⟩).add_left
        (hcQ _ _ ⟨_, .inr rfl, hd.currentSum_mem_farCut hu sdiff_disjoint⟩)

/-- **Both boundary unitaries almost fix the ground vector.** -/
theorem norm_orthPart_edge_le :
    ‖orthPart ψ (fluxUnitary (d.nearGenerator W ℓ u) ψ)‖ ≤ 8 * (1 + 2 / Δ) * B * ε ∧
      ‖orthPart ψ (fluxUnitary (d.farGenerator W L ℓ u) ψ)‖ ≤ 8 * (1 + 2 / Δ) * B * ε := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hN := hd.nearGenerator_mem hu
  have hF := hd.farGenerator_mem hu
  have hNsa := d.isSelfAdjoint_generator W (d.range + ℓ) u (posCut u ∩ nearCut u (16 * ℓ))
    (nearCut u (3 * d.range))
  have hFsa := d.isSelfAdjoint_generator W (d.range + ℓ) u (posCut u ∩ farCut L u (16 * ℓ))
    (univ \ nearCut u (3 * d.range))
  set H := emb univ (volumeHamiltonian d.interaction univ)
  set Vn := fluxUnitary (d.nearGenerator W ℓ u)
  set Vf := fluxUnitary (d.farGenerator W L ℓ u)
  have hVn : Vn ∈ unitary (E →L[ℂ] E) := fluxUnitary_mem_unitary hNsa
  have hVf : Vf ∈ unitary (E →L[ℂ] E) := fluxUnitary_mem_unitary hFsa
  have hVn' : Vn ∈ d.P (nearCut u (16 * ℓ)) := fluxUnitary_mem d.isCommutingNet hN
  have hD : Commute (star Vn * H * Vn - H) Vf := by
    refine d.isCommutingNet.commute (S := nearCut u (16 * ℓ + 2 * d.range))
      (disjoint_nearCut_farCut (w' := 16 * ℓ) (by omega)) _ ?_ _
      (fluxUnitary_mem d.isCommutingNet hF)
    have h1 : star Vn * H * Vn - H = star Vn * (H * Vn - Vn * H) := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, Unitary.star_mul_self_of_mem hVn, one_mul]
    rw [h1]
    refine mul_mem (d.isCommutingNet.mono (nearCut_mono u (by omega)) (star_mem hVn'))
      (d.commutator_hamiltonian_mem hVn' (nearCut_mono u (by omega)) fun a ha => ?_)
    exact hu.ball_subset_nearCut (w := 16 * ℓ + d.range)
      (by_contra fun h => ha (hu.disjoint_ball_nearCut h le_rfl)) (by omega)
  set Q := d.correctedCharge W ℓ u
  have hQsa : IsSelfAdjoint Q := d.isSelfAdjoint_generator W _ u _ _
  set τ := (⟪ψ, Q ψ⟫_ℂ).re
  set z := Complex.exp (Complex.I * ((2 * Real.pi) * τ : ℝ))
  have hτ : (τ : ℂ) = ⟪ψ, Q ψ⟫_ℂ := by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [inner_conj_symm]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hQsa ψ ψ
  have hclose : ‖Vn (Vf ψ) - z • ψ‖ ≤ 8 * ε := by
    have h1 := norm_exp_apply_sub_le hQsa ψ (2 * Real.pi) τ
    have h2 : NormedSpace.exp ((Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • Q) = Vn * Vf := by
      rw [← hd.fluxUnitary_correctedCharge hu, fluxUnitary_eq_exp]
      congr 2
      push_cast
      ring
    rw [h2, mul_apply_eq_comp, hτ, ← orthPart] at h1
    refine h1.trans (mul_le_mul ?_ hd.norm_orthPart_correctedCharge_le (norm_nonneg _)
      (by norm_num))
    rw [abs_of_nonneg (by positivity)]
    linarith [Real.pi_le_four]
  have hsum := congrArg Complex.re (hd.gapped.excess_mul hVn hVf hD)
  rw [Complex.add_re] at hsum
  have h0 := hd.gapped.excess_le (Vn (Vf ψ)) z
  have h1 := hd.gapped.gap_orthPart (Vn ψ)
  have h2 := hd.gapped.gap_orthPart (Vf ψ)
  have hΔ := hd.gap_pos
  have he := hd.gapped.abs_energy_le
  have key : ∀ x : ℝ, Δ * x ^ 2 ≤ 2 * ‖H‖ * ‖Vn (Vf ψ) - z • ψ‖ ^ 2 →
      x ≤ 8 * (1 + 2 / Δ) * B * ε := fun x hx => by
    refine (hd.le_of_gap_mul_sq_le (norm_nonneg _) hd.norm_hamiltonian_le hx).trans ?_
    have hB : 0 ≤ (1 + 2 / Δ) * B :=
      mul_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_two hΔ.le))
        (zero_le_one.trans hd.one_le)
    calc _ ≤ (1 + 2 / Δ) * B * (8 * ε) := mul_le_mul_of_nonneg_left hclose hB
      _ = _ := by ring
  have hs := sq_nonneg ‖Vn (Vf ψ) - z • ψ‖
  have hn := mul_nonneg hΔ.le (sq_nonneg ‖orthPart ψ (Vn ψ)‖)
  have hf := mul_nonneg hΔ.le (sq_nonneg ‖orthPart ψ (Vf ψ)‖)
  constructor <;> exact key _ (by nlinarith)

end IsHallEstimate

end SharedLemmas.ChargedTerms


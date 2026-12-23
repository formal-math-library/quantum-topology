/-
The dynamics of bounded interactions of finite range.
-/
import Canon.Lemmas.LatticeDynamics.DecayingInteraction
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.LatticeDynamics.LimitDynamics
import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.VolumeFlow
import Canon.Quantum.Lattice.KuboHall

/-!
# The dynamics of bounded interactions of finite range

The finite-volume evolutions of an interaction whose norms are dominated by a summable weight
closed under convolution converge along all finite volumes, uniformly for bounded times, and their
limits form the dynamics of the interaction on the quasi-local algebra.  Bounded terms of finite
range on a lattice with balls of polynomial growth are dominated by a power of the distance.

* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isDynamics_of_dominated`: dominated interactions.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isDynamics_of_finiteRange`: bounded terms of finite
  range.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isDynamics_intLattice`: their case on `ℤ ^ ν`.
-/

open Filter Topology LatticeDynamics

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {Φ : ∀ X : Finset V, VolumeOp d X}
include hι

/-- The Hamiltonian of a volume is self-adjoint. -/
theorem isSelfAdjoint_apply_volumeHamiltonian (hsa : ∀ X, IsSelfAdjoint (Φ X)) (Λ : Finset V) :
    IsSelfAdjoint (ι Λ (volumeHamiltonian Φ Λ)) := by
  rw [hι.apply_volumeHamiltonian]
  exact Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A)
    fun X _ => (hsa X).map (ι X)

variable {F : V → V → ℝ} {b : Finset V → ℝ} (hF : IsSummableWeight F) (hb : ∀ X, ‖Φ X‖ ≤ b X)
  (hpair : ∃ K, 0 ≤ K ∧ ∀ (x y : V) (S : Finset (Finset V)), (∀ X ∈ S, x ∈ X ∧ y ∈ X) →
    ∑ X ∈ S, b X ≤ K * F x y) (hsa : ∀ X, IsSelfAdjoint (Φ X))
include hF hb hpair hsa

/-- The finite-volume evolutions are Cauchy along all finite volumes, uniformly for bounded
times. -/
theorem exists_forall_norm_heisenberg_sub_lt (T : ℝ) (a : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ₀ : Finset V, ∀ Λ Λ', Λ₀ ⊆ Λ → Λ₀ ⊆ Λ' → ∀ t, |t| ≤ T →
      ‖heisenberg (ι Λ (volumeHamiltonian Φ Λ)) t a -
        heisenberg (ι Λ' (volumeHamiltonian Φ Λ')) t a‖ < ε := by
  obtain ⟨K, hK0, hK⟩ := hpair
  set c : ℝ := max T 1 with hc
  have hc0 : 0 < c := lt_max_of_lt_right one_pos
  set Ψ : Finset V → ℝ → A := fun X _ => (c : ℂ) • ι X (Φ X) with hΨ
  have hΨd : IsDominatedPath (localRange ι) F (fun X => c * b X) Ψ :=
    { mem := fun X _ => SMulMemClass.smul_mem _ (apply_mem_localRange X _)
      isSelfAdjoint :=
          fun X _ => IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff]) ((hsa X).map (ι X))
      continuous := fun X => continuous_const
      norm_le := fun X _ => by
        simp only [Ψ, norm_smul, hι.norm_apply, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hc0]
        exact mul_le_mul_of_nonneg_left (hb X) hc0.le
      pair := ⟨c * K, by positivity, fun x y S hS => by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK x y S hS) hc0.le⟩ }
  have hprop : ∀ Λ, IsVolumePropagator Ψ Λ
      (fun s t => expPropagator (ι Λ (volumeHamiltonian Φ Λ)) (c * (s - t))) := fun Λ => by
    set H := ι Λ (volumeHamiltonian Φ Λ) with hH
    have hHsa := hι.isSelfAdjoint_apply_volumeHamiltonian hsa Λ
    refine ⟨fun s => by simp, fun s t => expPropagator_mem_unitary hHsa _, fun s t => ?_,
      fun r s t => ?_⟩
    · have hd : HasDerivAt (fun t : ℝ => c * (s - t)) (-c) t := by
        simpa using ((hasDerivAt_id t).const_sub s).const_mul c
      refine ((hasDerivAt_expPropagator H _).scomp t hd).congr_deriv ?_
      have hsum : -∑ X ∈ Λ.powerset, Ψ X t = -((c : ℂ) • H) := by
        simp only [Ψ, hH, hι.apply_volumeHamiltonian, Finset.smul_sum]
      simp only [generatorField, hsum, neg_mul, smul_neg, neg_neg, smul_mul_assoc, neg_smul,
        ← Complex.coe_smul c]
      rw [smul_comm]
    · let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      simp only [expPropagator]
      rw [← NormedSpace.exp_add_of_commute
        ((((Commute.refl H).smul_left _).smul_right _).neg_left.neg_right),
        ← neg_add, ← add_smul, ← mul_add, ← Complex.ofReal_add, ← mul_add]
      ring_nf
  obtain ⟨Λ₀, h⟩ := exists_forall_norm_conj_sub_lt hι.isLocalNet_localRange hι.dense_localRange hF
    hΨd a hε
  refine ⟨Λ₀, fun Λ Λ' hΛ hΛ' t ht => ?_⟩
  have hc' : |t| ≤ c := ht.trans (le_max_left _ _)
  have hmem : ∀ u : ℝ, u ≤ c → max (u / c) 0 ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_max_right _ _, max_le ((div_le_one hc0).2 hu) zero_le_one⟩
  have hdiff : c * (max (t / c) 0 - max (-t / c) 0) = t := by
    rw [neg_div]
    rcases le_total 0 (t / c) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]; field_simp; ring
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]; field_simp; ring
  have := h Λ Λ' hΛ hΛ' _ _ (hprop Λ) (hprop Λ') (max (t / c) 0)
    (hmem t ((le_abs_self t).trans hc')) (max (-t / c) 0)
    (hmem (-t) ((neg_le_abs t).trans hc'))
  simpa only [← heisenberg_eq_conj (hι.isSelfAdjoint_apply_volumeHamiltonian hsa _), hdiff]
    using this

/-- **Dynamics of dominated interactions.** The limits of the finite-volume evolutions form the
dynamics of the interaction. -/
theorem exists_isDynamics_of_dominated : ∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ := by
  set H : Finset V → A := fun Λ => ι Λ (volumeHamiltonian Φ Λ) with hH
  have hHsa : ∀ Λ, IsSelfAdjoint (H Λ) := hι.isSelfAdjoint_apply_volumeHamiltonian hsa
  have hC := fun T a ε (hε : (0 : ℝ) < ε) =>
    hι.exists_forall_norm_heisenberg_sub_lt hF hb hpair hsa T a hε
  set L : ℝ → A → A := fun t a => limUnder atTop fun Λ => heisenberg (H Λ) t a with hL
  have hlim : ∀ t a, Tendsto (fun Λ => heisenberg (H Λ) t a) atTop (𝓝 (L t a)) := fun t a =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨Λ₀, h⟩ := hC |t| a ε hε
      exact ⟨Λ₀, fun m hm n hn => by rw [dist_eq_norm]; exact h m n hm hn t le_rfl⟩))
  have hsub : ∀ Λ t (a b : A),
      heisenberg (H Λ) t a - heisenberg (H Λ) t b = heisenberg (H Λ) t (a - b) :=
    fun Λ t a b => by simp only [heisenberg, mul_sub, sub_mul]
  have hgroup : ∀ (s t : ℝ) (a : A), L (s + t) a = L s (L t a) := fun s t a => by
    refine tendsto_nhds_unique (hlim (s + t) a) ?_
    simp only [heisenberg_add_time]
    refine tendsto_of_tendsto_of_dist (hlim s (L t a)) (squeeze_zero (fun _ => dist_nonneg)
      (fun Λ => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 (hlim t a)))
    rw [dist_comm, dist_eq_norm, hsub]
    exact norm_heisenberg_le (hHsa Λ) _ _
  have hzero : ∀ a, L 0 a = a := fun a =>
    tendsto_nhds_unique (hlim 0 a) (by simp only [heisenberg_zero_time]; exact tendsto_const_nhds)
  let φ : ℝ → (A →⋆ₐ[ℂ] A) := fun t =>
    { toFun := L t
      map_one' := tendsto_nhds_unique (hlim t 1) (tendsto_const_nhds.congr fun Λ => by
        rw [heisenberg_eq_conj (hHsa Λ), mul_one,
          Unitary.star_mul_self_of_mem (expPropagator_mem_unitary (hHsa Λ) t)])
      map_mul' := fun a b => tendsto_nhds_unique (hlim t (a * b))
        (((hlim t a).mul (hlim t b)).congr fun Λ => (heisenberg_mul_mul (hHsa Λ) t a b).symm)
      map_zero' := tendsto_nhds_unique (hlim t 0) (tendsto_const_nhds.congr fun Λ => by
        simp [heisenberg])
      map_add' := fun a b => tendsto_nhds_unique (hlim t (a + b))
        (((hlim t a).add (hlim t b)).congr fun Λ => by simp [heisenberg, mul_add, add_mul])
      commutes' := fun r => tendsto_nhds_unique (hlim t _) (tendsto_const_nhds.congr fun Λ => by
        rw [heisenberg_eq_conj (hHsa Λ), mul_assoc, Algebra.commutes, ← mul_assoc,
          Unitary.star_mul_self_of_mem (expPropagator_mem_unitary (hHsa Λ) t), one_mul])
      map_star' := fun a => tendsto_nhds_unique (hlim t (star a))
        ((hlim t a).star.congr fun Λ => by
          simp [heisenberg_eq_conj (hHsa Λ), star_mul, mul_assoc]) }
  have hinv : ∀ t a, L (-t) (L t a) = a := fun t a => by rw [← hgroup, neg_add_cancel, hzero]
  let τ : ℝ → (A ≃⋆ₐ[ℂ] A) := fun t => StarAlgEquiv.ofBijective (φ t)
    ⟨Function.LeftInverse.injective (g := L (-t)) (hinv t),
      fun a => ⟨L (-t) a, (by simpa using hinv (-t) a : L t (L (-t) a) = a)⟩⟩
  refine ⟨τ, hι, hsa, hgroup, fun a => ?_, fun t X a => hlim t (ι X a)⟩
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  have hu : TendstoUniformlyOn (fun Λ t => heisenberg (H Λ) t a) (fun t => L t a) atTop
      (Set.Icc (t₀ - 1) (t₀ + 1)) :=
    UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (Metric.uniformCauchySeqOn_iff.2 fun ε hε => by
      obtain ⟨Λ₀, h⟩ := hC (|t₀| + 1) a ε hε
      refine ⟨Λ₀, fun m hm n hn t ht => ?_⟩
      rw [dist_eq_norm]
      refine h m n hm hn t (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [ht.1, ht.2, le_abs_self t₀, neg_abs_le t₀]) fun t _ => hlim t a
  exact (hu.continuousOn (Frequently.of_forall fun Λ => (continuous_heisenberg continuous_const
    continuous_id continuous_const).continuousOn)).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

end Quantum.Lattice.IsQuasiLocalAlgebra

namespace Quantum.Lattice.IsQuasiLocalAlgebra

section Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {Φ : ∀ X : Finset V, VolumeOp d X}
include hι

open scoped Classical in
/-- **Dynamics of bounded interactions of finite range.** Self-adjoint terms of norm at most `M`,
each inside the ball of radius `R` around every one of its sites, have a dynamics on the
quasi-local algebra of a lattice whose balls grow polynomially. -/
theorem exists_isDynamics_of_finiteRange (G : SiteGeometry V) {M : ℝ} (R : ℕ)
    (hM : ∀ X, ‖Φ X‖ ≤ M) (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
    (hsa : ∀ X, IsSelfAdjoint (Φ X)) : ∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ∅)
  have hF : IsSummableWeight (decayWeight G 0 (G.dim + 2)) :=
    { nonneg := decayWeight_nonneg G 0 _
      convolution := ⟨convConst G.growth (G.dim + 2), convConst_pos G.growth_nonneg _,
        fun x y W => sum_decayWeight_mul_le G le_rfl le_rfl x y W⟩
      summable := fun x => summable_of_sum_le (fun y => decayWeight_nonneg G 0 _ x y) fun s => by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
          (sum_inv_one_add_dist_pow_le G le_rfl x s)
        simp [decayWeight] }
  set N : ℕ := ⌈G.growth * (1 + R : ℝ) ^ G.dim⌉₊ with hN
  refine hι.exists_isDynamics_of_dominated (b := fun X => if Φ X = 0 then 0 else M) hF
    (fun X => ?_) ⟨2 ^ N * M * (1 + R : ℝ) ^ (G.dim + 2), by positivity, fun x y S hS => ?_⟩ hsa
  · split_ifs with h
    · simp [h]
    · exact hM X
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    set S' := S.filter fun X => ¬ Φ X = 0
    rcases S'.eq_empty_or_nonempty with h0 | ⟨X₁, hX₁⟩
    · rw [h0, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (decayWeight_nonneg G 0 _ x y)
    · obtain ⟨hX₁S, hX₁0⟩ := Finset.mem_filter.1 hX₁
      have hcard : S'.card ≤ 2 ^ N := by
        refine (Finset.card_le_card (t := (G.ball x R).powerset) fun X hX => ?_).trans ?_
        · obtain ⟨hXS, hX0⟩ := Finset.mem_filter.1 hX
          exact Finset.mem_powerset.2 fun z hz =>
            (G.mem_ball x R z).2 (hR X hX0 x (hS X hXS).1 z hz)
        · rw [Finset.card_powerset]
          refine Nat.pow_le_pow_right two_pos ?_
          exact (Nat.cast_le (α := ℝ)).1 ((G.card_ball_le x R).trans (Nat.le_ceil _))
      have hw : 1 ≤ (1 + R : ℝ) ^ (G.dim + 2) * decayWeight G 0 (G.dim + 2) x y := by
        have hd : (G.dist x y : ℝ) ≤ R := by
          exact_mod_cast hR X₁ hX₁0 x (hS X₁ hX₁S).1 y (hS X₁ hX₁S).2
        rw [decayWeight, zero_mul, neg_zero, Real.exp_zero, ← mul_div_assoc, mul_one,
          one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      calc (S'.card : ℝ) * M ≤ 2 ^ N * M * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM0
        _ ≤ 2 ^ N * M * ((1 + R : ℝ) ^ (G.dim + 2) * decayWeight G 0 (G.dim + 2) x y) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
        _ = _ := by ring

end Lattice

/-- **Dynamics on `ℤ ^ ν`.** Self-adjoint terms of norm at most `M`, two sites of one term differing
by at most `R` in every coordinate, have a dynamics on the quasi-local algebra of `ℤ ^ ν`. -/
theorem exists_isDynamics_intLattice {ν : Type*} [Fintype ν] [DecidableEq ν] {d : (ν → ℤ) → ℕ}
    {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset (ν → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) {Φ : ∀ X : Finset (ν → ℤ), VolumeOp d X} {M : ℝ} (R : ℕ)
    (hM : ∀ X, ‖Φ X‖ ≤ M)
    (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, ∀ i, (x i - y i).natAbs ≤ R)
    (hsa : ∀ X, IsSelfAdjoint (Φ X)) : ∃ τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ := by
  refine hι.exists_isDynamics_of_finiteRange (supGeometry ν) R hM (fun X h x hx y hy => ?_) hsa
  simpa [supGeometry] using fun i => hR X h x hx y hy i

end Quantum.Lattice.IsQuasiLocalAlgebra

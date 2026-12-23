/-
The infinite-volume spectral flow carries the gapped ground states of a smooth path.
-/
import Canon.Lemmas.LatticeDynamics.StateTransport
import Canon.Lemmas.Quantum.Lattice.FlowConvergence
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Quantum.Lattice.KuboHall

/-!
# Automorphic equivalence within gapped phases in the bulk

If the states along an admissible path of interactions on `ℤ ^ ν` are ground states with one gap
and are differentiable on the elements approximated by `exp (-N ^ η)` in the cubes of radius `N`
around a site, with derivative bounded by the norm of approximation, then the infinite-volume
spectral flow carries the first state to the last.  No gap of the finite volumes is needed.

* `Quantum.Lattice.IsAdmissibleFamily.apply_eq_apply_limit_flow`: the transport.
-/

open Set Filter Topology MeasureTheory LatticeDynamics Quantum.SpectralFlow
open scoped CStarAlgebra ComplexOrder

namespace Quantum.Lattice

variable {ν : ℕ} {d : (Fin ν → ℤ) → ℕ} {R C : ℝ}
  {Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}

/-- The commutator of a local element with the Hamiltonian of a volume only involves the terms of
the small nonempty sets. -/
theorem IsQuasiLocalAlgebra.commutator_volumeHamiltonian_eq_sum (hι : IsQuasiLocalAlgebra d ι)
    {Ψ : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X} {R' : ℕ}
    (hΨ : ∀ X : Finset (Fin ν → ℤ),
      (∃ x ∈ X, ∃ y ∈ X, R' < (supGeometry (Fin ν)).dist x y) → Ψ X = 0)
    {Λ : ℕ → Finset (Fin ν → ℤ)} (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n)
    {S : Finset (Fin ν → ℤ)} {x : A} (hx : x ∈ localRange ι S) (n : ℕ) :
    LatticeDynamics.volumeHamiltonian (supGeometry (Fin ν))
          (smallSetSequence (supGeometry (Fin ν)) R' Λ hΛ hΛ') (fun i => ι i.1 (Ψ i.1)) n * x -
        x * LatticeDynamics.volumeHamiltonian (supGeometry (Fin ν))
          (smallSetSequence (supGeometry (Fin ν)) R' Λ hΛ hΛ') (fun i => ι i.1 (Ψ i.1)) n =
      ι (Λ n) (volumeHamiltonian Ψ (Λ n)) * x - x * ι (Λ n) (volumeHamiltonian Ψ (Λ n)) := by
  have hc : Commute (ι ∅ (Ψ ∅)) x := hι.isLocalNet_localRange.commute
    (Finset.disjoint_empty_left S) _ (apply_mem_localRange ∅ _) x hx
  have hH : ι (Λ n) (volumeHamiltonian Ψ (Λ n)) = ι ∅ (Ψ ∅) +
      LatticeDynamics.volumeHamiltonian (supGeometry (Fin ν))
        (smallSetSequence (supGeometry (Fin ν)) R' Λ hΛ hΛ') (fun i => ι i.1 (Ψ i.1)) n := by
    rw [hι.apply_volumeHamiltonian, sum_powerset_eq_add_sum_smallSetsIn (G := supGeometry (Fin ν))
      (R := R') (Λ n) (fun X => ι X (Ψ X)) fun X hX => by rw [hΨ X hX, map_zero],
      LatticeDynamics.volumeHamiltonian]
    exact congrArg _ (Finset.sum_coe_sort (smallSetsIn (supGeometry (Fin ν)) R' (Λ n))
      fun i => ι i.1 (Ψ i.1)).symm
  rw [hH, add_mul, mul_add, hc.eq, add_sub_add_left_eq_sub]

/-- **The spectral flow transports gapped ground states.**  The states `ω s` of an admissible path
are ground states with gap `γ` and differentiable, with derivative at most `Cω (‖a‖ + K)`, on every
`a` within `K exp (-N ^ η)` of the cube of radius `N ≥ 1` around `x₀`; the weight inverts outside
the gap and decays as a stretched exponential.  Then the limit of the conjugations by the
propagators of the spectral flow carries the state at `0` to the state at `1`. -/
theorem IsAdmissibleFamily.apply_eq_apply_limit_flow (hΦ : IsAdmissibleFamily dist R C Φ)
    (hι : IsQuasiLocalAlgebra d ι) {Λ : ℕ → Finset (Fin ν → ℤ)} (hΛ : Monotone Λ)
    (hΛ' : ∀ x, ∃ n, x ∈ Λ n) {W : ℝ → ℝ} (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t)
    {K ηW : ℝ} (hηW : 0 < ηW) (hdec : ∀ t, |W t| ≤ K * Real.exp (-(ηW * logDampedExponent |t|)))
    {γ : ℝ} (htr : ∀ x : ℝ, γ ≤ |x| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * x * t) = -Complex.I / x)
    {D : ∀ n, ℝ → VolumeOp d (Λ n)}
    (hD : ∀ n s, D n s = generator W (volumeHamiltonian (Φ s) (Λ n))
      (volumeHamiltonian (derivInteraction Φ s) (Λ n)))
    {U : ∀ n, ℝ → ℝ → VolumeOp d (Λ n)}
    (hU : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (D n) s (U n s)) {α : A → A}
    (hlim : ∀ a, Tendsto (fun n => star (ι (Λ n) (U n 0 1)) * a * ι (Λ n) (U n 0 1)) atTop
      (𝓝 (α a)))
    {ω : ℝ → A →ₗ[ℂ] ℂ} (hω : ∀ s ∈ Icc (0 : ℝ) 1, IsGappedGroundState ι (Φ s) (ω s) γ)
    (x₀ : Fin ν → ℤ) {η Cω : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ (a : A) (K : ℝ),
      (∀ N : ℕ, 1 ≤ N → ∃ b ∈ localRange ι ((supGeometry (Fin ν)).ball x₀ N),
        ‖a - b‖ ≤ K * Real.exp (-((N : ℝ) ^ η))) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ e : ℂ, HasDerivWithinAt (fun r => ω r a) e (Icc 0 1) s ∧
        ‖e‖ ≤ Cω * (‖a‖ + K))
    (a : A) : ω 1 a = ω 0 (α a) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hC : 0 ≤ C := (norm_nonneg _).trans (hΦ.norm_le 0 h0 ∅)
  let G := supGeometry (Fin ν)
  let R' := ⌊max R 0⌋₊
  have hR : ∀ x y : Fin ν → ℤ, R' < G.dist x y → R < dist x y := fun x y h => by
    rw [dist_eq_supGeometry]
    exact (le_max_left _ _).trans_lt (Nat.lt_of_floor_lt h)
  let E := smallSetSequence G R' Λ hΛ hΛ'
  set P := localRange ι
  have hP := hι.isLocalNet_localRange
  have hdense : Dense (⋃ S, (P S : Set A)) := hι.dense
  have hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (S : Finset (Fin ν → ℤ)), ∀ x ∈ P S, ∀ n,
      LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ s i.1)) n * x -
        x * LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ s i.1)) n =
      ι (Λ n) (volumeHamiltonian (Φ s) (Λ n)) * x -
        x * ι (Λ n) (volumeHamiltonian (Φ s) (Λ n)) := fun s hs S x hx n =>
    hι.commutator_volumeHamiltonian_eq_sum (fun X ⟨p, hp, q, hq, hpq⟩ =>
      hΦ.eq_zero_of_lt s hs X ⟨p, hp, q, hq, hR p q hpq⟩) hΛ hΛ' hx n
  have hΛt : Tendsto Λ atTop atTop := tendsto_atTop_finset_of_monotone hΛ hΛ'
  -- the commutators with the finite volumes are eventually the limit one
  have hev : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (S : Finset (Fin ν → ℤ)) (a : VolumeOp d S) (b : A),
      Tendsto (fun X => ι X (volumeHamiltonian (Φ s) X) * ι S a -
        ι S a * ι X (volumeHamiltonian (Φ s) X)) atTop (𝓝 b) →
      ∀ᶠ n in atTop, LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ s i.1)) n * ι S a -
        ι S a * LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ s i.1)) n = b := by
    intro s hs S a b hb
    obtain ⟨N, hN⟩ := exists_forall_commutator_eq E hP (X := S)
    have hev' := (eventually_ge_atTop N).mono fun n hn =>
      hN (fun i => ι i.1 (Φ s i.1)) (fun i => apply_mem_localRange i.1 _) _
        (apply_mem_localRange S a) n hn
    have hb' := (hb.comp hΛt).congr fun n => (hcomm s hs S _ (apply_mem_localRange S a) n).symm
    have heq := tendsto_nhds_unique hb' (tendsto_const_nhds.congr' (hev'.mono fun n hn => hn.symm))
    exact hev'.mono fun n hn => hn.trans heq.symm
  have hnn : ∀ r ∈ Icc (0 : ℝ) 1, ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      0 ≤ ω r (star x *
        (LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ (clamp r) i.1)) n * x -
          x * LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ (clamp r) i.1)) n)) := by
    rintro r hr S _ ⟨a, rfl⟩
    rw [clamp_of_mem hr]
    obtain ⟨b, hb, hpos⟩ := (hω r hr).isGroundState.nonneg S a
    exact (hev r hr S a b hb).mono fun n hn => hn ▸ hpos
  have hgap : ∀ r ∈ Icc (0 : ℝ) 1, ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      γ * ((ω r (star x * x)).re - ‖ω r x‖ ^ 2) ≤ (ω r (star x *
        (LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ (clamp r) i.1)) n * x -
          x * LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ (clamp r) i.1)) n))).re := by
    rintro r hr S _ ⟨a, rfl⟩
    rw [clamp_of_mem hr]
    obtain ⟨b, hb, -⟩ := (hω r hr).isGroundState.nonneg S a
    exact (hev r hr S a b hb).mono fun n hn => hn ▸ (hω r hr).le_apply S a b hb
  have hder : ∀ (i : SmallSet G R'), ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u => ι i.1 (Φ (clamp u) i.1))
        (ι i.1 (derivInteraction Φ (clamp r) i.1)) r := by
    intro i r hr
    rw [clamp_of_mem (Ioo_subset_Icc_self hr)]
    refine ((hΦ.hasDerivWithinAt_map (ι i.1) (Ioo_subset_Icc_self hr)).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu
    rw [clamp_of_mem hu]
  have hreg' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (a : A) (K : ℝ),
      (∀ N : ℕ, ∃ b ∈ P (G.ball x₀ N), ‖a - b‖ ≤ K * Real.exp (-((N : ℝ) ^ η))) →
      DifferentiableWithinAt ℝ (fun u => ω u a) (Icc 0 1) r ∧
        ‖derivWithin (fun u => ω u a) (Icc 0 1) r‖ ≤ Cω * (‖a‖ + K) := fun r hr a K ha => by
    obtain ⟨e, he, hle⟩ := hreg a K (fun N _ => ha N) r hr
    exact ⟨he.differentiableWithinAt,
      by rwa [he.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)]⟩
  choose V hV1 hVu hV hVm hVc hVD using fun n => exists_flowPropagator hΦ (Λ n) hW
  have hUV : ∀ n, U n 0 1 = V n 0 1 := fun n =>
    (hVD n (D n) (hD n)).2 0 h0 (U n 0) (hU n 0 h0) 1 h1
  have hgen : ∀ n r, ι (Λ n) (clampedGenerator Φ W (Λ n) r) = smearedEvolution W
      (LatticeDynamics.volumeHamiltonian G E (fun i => ι i.1 (Φ (clamp r) i.1)) n)
      (LatticeDynamics.volumeHamiltonian G E
        (fun i => ι i.1 (derivInteraction Φ (clamp r) i.1)) n) := fun n r => by
    rw [clampedGenerator_eq hΦ (Λ n) hR hW hodd r, map_smearedEvolution _ hW
      (LatticeDynamics.isSelfAdjoint_sum _ _ fun i _ => by
        rw [← includeHom_apply]
        exact (hΦ.isSelfAdjoint _ (clamp_mem r) _).map _), map_sum, map_sum]
    simp only [hι.apply_includeOp]
    rfl
  have hflow : ∀ S, ∀ b ∈ P S, IsSelfAdjoint b → ω 1 b = ω 0 (α b) := fun S b hb hbsa => by
    refine tendsto_nhds_unique (tendsto_apply_flow (E := E) (P := P) (x₀ := x₀) (η := η) (Cω := Cω)
      (h := fun i r => ι i.1 (Φ (clamp r) i.1))
      (dh := fun i r => ι i.1 (derivInteraction Φ (clamp r) i.1))
      (fun r hr => (hω r hr).isGroundState.isState) hη.1.le hη.2 hreg' hP hC hdense hW hodd hηW
      hdec (fun i r => apply_mem_localRange i.1 _)
      (fun i r => (hΦ.isSelfAdjoint _ (clamp_mem r) i.1).map _)
      (fun i r => hΦ.norm_map_le _ (clamp_mem r)) (fun i r => apply_mem_localRange i.1 _)
      (fun i r => (hΦ.isSelfAdjoint_derivInteraction i.1 (clamp_mem r)).map _)
      (fun i r => hΦ.norm_map_deriv_le _ (clamp_mem r)) hder (hω 0 h0).pos htr hnn hgap
      (fun i => hΦ.continuous_map_clamp _) (fun i => hΦ.continuous_map_deriv_clamp _)
      (U := fun j s t => ι (Λ j) (V j s t)) (fun j s => by rw [hV1, map_one])
      (fun j s t => Unitary.map_mem _ (hVu j s t)) (fun j s t => apply_mem_localRange (Λ j) _)
      (fun j s t => hasDerivAt_map_propagator (ι (Λ j)) (hgen j t) (hV j s t))
      (fun j r s t => by rw [← map_mul, hVm]) hb hbsa) ?_
    let f : StrongDual ℂ A := (ω 0).mkContinuous 1 fun x => by
      rw [one_mul]; exact (hω 0 h0).isGroundState.isState.norm_apply_le x
    refine ((f.continuous.tendsto _).comp (hlim b)).congr fun n => ?_
    show ω 0 _ = ω 0 _
    simp only [hUV]
  -- linearity and density
  let T : ℕ → A →ₗ[ℂ] A := fun n =>
    LinearMap.mulLeftRight ℂ (star (ι (Λ n) (U n 0 1)), ι (Λ n) (U n 0 1))
  have hT : ∀ n x, T n x = star (ι (Λ n) (U n 0 1)) * x * ι (Λ n) (U n 0 1) := fun n x => by
    simp [T]
  have hadd : ∀ x y, α (x + y) = α x + α y := fun x y => tendsto_nhds_unique (hlim (x + y))
    (((hlim x).add (hlim y)).congr fun n => by rw [← hT, ← hT, ← hT, map_add])
  have hsmul : ∀ (z : ℂ) x, α (z • x) = z • α x := fun z x => tendsto_nhds_unique (hlim (z • x))
    (((hlim x).const_smul z).congr fun n => by rw [← hT, ← hT, map_smul])
  have hlip : LipschitzWith 1 α := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    refine le_of_tendsto ((hlim x).sub (hlim y)).norm (.of_forall fun n => ?_)
    rw [← sub_mul, ← mul_sub]
    exact norm_star_mul_mul_le (Unitary.map_mem _ (hUV n ▸ hVu n 0 1)) _
  have hcont : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (ω s) := fun s hs =>
    ((ω s).mkContinuous 1 fun x => by
      rw [one_mul]; exact (hω s hs).isGroundState.isState.norm_apply_le x).continuous
  refine congrFun (Continuous.ext_on hdense (hcont 1 h1)
    ((hcont 0 h0).comp hlip.continuous) ?_) a
  intro x hx
  obtain ⟨S, hx⟩ := mem_iUnion.1 hx
  show ω 1 x = ω 0 (α x)
  set p := (1 / 2 : ℂ) • (x + star x)
  set q := (-Complex.I / 2) • (x - star x)
  have hp : IsSelfAdjoint p := by simp [p, isSelfAdjoint_iff, add_comm]
  have hq : IsSelfAdjoint q := by
    simp only [q, isSelfAdjoint_iff, star_smul, star_sub, star_star, star_div₀, star_neg,
      RCLike.star_def, Complex.conj_I, Complex.conj_ofNat, neg_neg]
    rw [neg_div, neg_smul, ← smul_neg, neg_sub]
  have hpmem : p ∈ P S := SMulMemClass.smul_mem _ (add_mem hx (star_mem hx))
  have hqmem : q ∈ P S := SMulMemClass.smul_mem _ (sub_mem hx (star_mem hx))
  have hxpq : x = p + Complex.I • q := by
    simp only [p, q, smul_smul, ← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg, smul_sub,
      smul_add]
    rw [add_add_sub_cancel, ← add_smul]
    norm_num
  rw [hxpq, hadd, hsmul Complex.I q, map_add (ω 1), map_smul (ω 1) Complex.I q, map_add (ω 0),
    map_smul (ω 0) Complex.I (α q), hflow S p hpmem hp, hflow S q hqmem hq]

end Quantum.Lattice

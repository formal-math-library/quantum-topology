/-
The spectral flows of growing volumes converge in the quasi-local algebra.
-/
import Canon.Lemmas.LatticeDynamics.FlowLimit
import Canon.Lemmas.LatticeDynamics.InfiniteVolume
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet

/-!
# Infinite-volume spectral flow

For an admissible path of interactions on `ℤ ^ ν` and a weight with stretched exponential decay,
the conjugations by the images of the finite-volume propagators of the spectral flow are uniformly
Cauchy on the local elements of a quasi-local algebra, so they converge to a continuous cocycle of
star automorphisms.

* `LatticeDynamics.map_smearedEvolution`: averaged evolutions pass through star homomorphisms.
* `Quantum.Lattice.uniformCauchySeqOn_flow`: the Cauchy property on local elements.
* `Quantum.Lattice.exists_limit_flow`: the limit automorphisms.
-/

open Set Filter Topology MeasureTheory LatticeDynamics Quantum.SpectralFlow
open scoped CStarAlgebra

namespace LatticeDynamics

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- A star homomorphism carries evolutions to evolutions. -/
theorem map_heisenberg (f : A →⋆ₐ[ℂ] B) (H : A) (t : ℝ) (a : A) :
    f (heisenberg H t a) = heisenberg (f H) t (f a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  simp only [heisenberg, map_mul, NormedSpace.map_exp f (map_continuous f), map_neg, map_smul]

/-- A star homomorphism carries averaged evolutions to averaged evolutions. -/
theorem map_smearedEvolution (f : A →⋆ₐ[ℂ] B) {W : ℝ → ℝ} (hW : Integrable W) {H : A}
    (hH : IsSelfAdjoint H) (a : A) :
    f (smearedEvolution W H a) = smearedEvolution W (f H) (f a) := by
  let L : A →L[ℝ] B :=
    { f.toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous f }
  change L (smearedEvolution W H a) = _
  rw [smearedEvolution, ← L.integral_comp_comm (integrable_heisenberg hW hH a)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [map_smul]
  exact congrArg (W t • ·) (map_heisenberg f H t a)

end LatticeDynamics

namespace Quantum.Lattice

variable {ν : ℕ} {d : (Fin ν → ℤ) → ℕ} {R C : ℝ}
  {Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin ν → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}

/-- **The flows of the finite volumes are Cauchy on local elements**, uniformly in the two
parameters. -/
theorem uniformCauchySeqOn_flow (hΦ : IsAdmissibleFamily dist R C Φ)
    (hι : IsQuasiLocalAlgebra d ι) {Λ : ℕ → Finset (Fin ν → ℤ)} (hΛ : Monotone Λ)
    (hΛ' : ∀ x, ∃ n, x ∈ Λ n) {W : ℝ → ℝ} (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t)
    {K η : ℝ} (hη : 0 < η) (hdec : ∀ t, |W t| ≤ K * Real.exp (-(η * logDampedExponent |t|)))
    {U : ∀ n, ℝ → ℝ → VolumeOp d (Λ n)} (hU1 : ∀ n s, U n s s = 1)
    (hUu : ∀ n s t, U n s t ∈ unitary (VolumeOp d (Λ n)))
    (hU : ∀ n s t,
      HasDerivAt (U n s) (generatorField (clampedGenerator Φ W (Λ n)) t (U n s t)) t)
    (hUm : ∀ n r s t, U n r t * U n s r = U n s t) {b : A}
    (hb : b ∈ ⋃ X, Set.range (ι X)) :
    UniformCauchySeqOn
      (fun n (p : ℝ × ℝ) => star (ι (Λ n) (U n p.1 p.2)) * b * ι (Λ n) (U n p.1 p.2)) atTop
      (Icc 0 1 ×ˢ Icc 0 1) := by
  obtain ⟨X, b, rfl⟩ := mem_iUnion.1 hb
  have hC : 0 ≤ C := (norm_nonneg _).trans (hΦ.norm_le 0 (left_mem_Icc.2 zero_le_one) ∅)
  let G := supGeometry (Fin ν)
  let R' := ⌊max R 0⌋₊
  have hR : ∀ x y : Fin ν → ℤ, R' < G.dist x y → R < dist x y := fun x y h => by
    rw [dist_eq_supGeometry]
    exact (le_max_left _ _).trans_lt (Nat.lt_of_floor_lt h)
  let E := smallSetSequence G R' Λ hΛ hΛ'
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_norm_flow_sub_le G E hι.isLocalNet_localRange hC hη hW hdec X
    (show 0 < ε / 2 / (‖ι X b‖ + 1) by positivity)
  have hmem : ∀ (i : SmallSet G R') (a : VolumeOp d i.1), ι i.1 a ∈ localRange ι (E.supp i) :=
    fun i a => apply_mem_localRange i.1 a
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
  have key : ∀ m n, N ≤ m → m ≤ n → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      dist (star (ι (Λ m) (U m p.1 p.2)) * ι X b * ι (Λ m) (U m p.1 p.2))
        (star (ι (Λ n) (U n p.1 p.2)) * ι X b * ι (Λ n) (U n p.1 p.2)) < ε := by
    intro m n hm hmn p hp
    have h := hN m n hm hmn (fun i r => ι i.1 (Φ (clamp r) i.1))
      (fun i r => ι i.1 (derivInteraction Φ (clamp r) i.1))
      (fun i r => hmem i _) (fun i r => (hΦ.isSelfAdjoint _ (clamp_mem r) i.1).map _)
      (fun i r => hΦ.norm_map_le _ (clamp_mem r)) (fun i r => hmem i _)
      (fun i r => (hΦ.isSelfAdjoint_derivInteraction i.1 (clamp_mem r)).map _)
      (fun i r => hΦ.norm_map_deriv_le _ (clamp_mem r)) (fun i => hΦ.continuous_map_clamp _)
      (fun i => hΦ.continuous_map_deriv_clamp _) (fun j s t => ι (Λ j) (U j s t))
      (fun j s => by rw [hU1, map_one]) (fun j s t => Unitary.map_mem _ (hUu j s t))
      (fun j s t => hasDerivAt_map_propagator (ι (Λ j)) (hgen j t) (hU j s t))
      (fun j r s t => by rw [← map_mul, hUm]) (ι X b) (apply_mem_localRange X b) p.1 hp.1 p.2 hp.2
    rw [dist_eq_norm, norm_sub_rev]
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (ι X b)]
  refine ⟨N, fun m hm n hn p hp => ?_⟩
  rcases le_total m n with h | h
  · exact key m n hm h p hp
  · rw [dist_comm]; exact key n m hn h p hp

/-- **The infinite-volume spectral flow.** Any propagators of the finite volumes are unitary, and
their conjugations converge uniformly to a continuous cocycle of star automorphisms. -/
theorem exists_limit_flow (hΦ : IsAdmissibleFamily dist R C Φ) (hι : IsQuasiLocalAlgebra d ι)
    {Λ : ℕ → Finset (Fin ν → ℤ)} (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n) {W : ℝ → ℝ}
    (hW : Integrable W) (hodd : ∀ t, W (-t) = -W t) {K η : ℝ} (hη : 0 < η)
    (hdec : ∀ t, |W t| ≤ K * Real.exp (-(η * logDampedExponent |t|)))
    {D : ∀ n, ℝ → VolumeOp d (Λ n)}
    (hD : ∀ n s, D n s = generator W (volumeHamiltonian (Φ s) (Λ n))
      (volumeHamiltonian (derivInteraction Φ s) (Λ n)))
    {U : ∀ n, ℝ → ℝ → VolumeOp d (Λ n)}
    (hU : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, IsPropagator (D n) s (U n s)) :
    (∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, U n s t ∈ unitary (VolumeOp d (Λ n))) ∧
    ∃ α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A,
      (∀ a : A, TendstoUniformlyOn
        (fun n (p : ℝ × ℝ) => star (ι (Λ n) (U n p.1 p.2)) * a * ι (Λ n) (U n p.1 p.2))
        (fun p => α p.1 p.2 a) atTop (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ a, α s s a = a) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a,
        α s t a = α s r (α r t a)) ∧
      ∀ a : A, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (Icc 0 1 ×ˢ Icc 0 1) := by
  choose V hV1 hVu hV hVm hVc hVD using fun n => exists_flowPropagator hΦ (Λ n) hW
  have heq : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, U n s t = V n s t :=
    fun n s hs t ht => (hVD n (D n) (hD n)).2 s hs (U n s) (hU n s hs) t ht
  refine ⟨fun n s hs t ht => heq n s hs t ht ▸ hVu n s t, ?_⟩
  obtain ⟨α, hα, hid, hcomp, hcont⟩ := exists_limit_automorphisms (S := Icc (0 : ℝ) 1)
    (U := fun n s t => ι (Λ n) (V n s t)) (fun n s _ t _ => Unitary.map_mem _ (hVu n s t))
    (fun n s _ => by rw [hV1, map_one]) (fun n r _ s _ t _ => by rw [← map_mul, hVm])
    (fun n => ((map_continuous (ι (Λ n))).comp (hVc n)).continuousOn) hι.dense
    (fun b hb => uniformCauchySeqOn_flow hΦ hι hΛ hΛ' hW hodd hη hdec hV1 hVu hV hVm hb)
  refine ⟨α, fun a => (hα a).congr (.of_forall fun n p hp => ?_), hid,
    fun s hs r hr t ht => hcomp r hr s hs t ht, hcont⟩
  simp only [heq n p.1 hp.1 p.2 hp.2]

end Quantum.Lattice

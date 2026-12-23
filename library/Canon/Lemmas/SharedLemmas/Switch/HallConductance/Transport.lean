/-
The charge transported at a corner is near an integer and near the commutator of two currents.
-/
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.AlmostFixed
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.Corner
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.CutIndependence

/-!
# The index of a pair of cuts

The full unitary at the near boundary of one cut moves the corrected charge of another by charges
localised at the two corners; their excess energies add, so the one at the near corner almost has
the ground vector as eigenvector.  Its exponential is the corner conjugate of the boundary unitary,
so its eigenvalue is near an integer.  To first order in the generator it is `2 π i` times the
expectation of the commutator of the two near currents, and the higher orders vanish up to the
errors.

* `SharedLemmas.ChargedTerms.IsHallEstimate.exists_int_norm_transportedCharge_sub_le`.
* `SharedLemmas.ChargedTerms.IsHallEstimate.exists_int_norm_currentPair_sub_le`: the index.
-/

open Finset MeasureTheory LatticeDynamics Quantum.Lattice
open scoped InnerProductSpace

namespace SharedLemmas.ChargedTerms

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {D : V → ℕ}
  {emb : ∀ X : Finset V, VolumeOp D X →⋆ₐ[ℂ] (E →L[ℂ] E)} {hι : IsQuasiLocalAlgebra D emb}
  {ν : ∀ x, VolumeOp D {x}}

namespace IsHallEstimate

variable {d : ChargedTerms hι ν κ} {W : ℝ → ℝ} {L ℓ : ℕ} {u v : V → ℤ} {ψ : E}
  {e Δ B ε η : ℝ} (hd : d.IsHallEstimate W L ℓ ψ e Δ B ε η)
  (hu : IsCut d.G L u) (hv : IsCut d.G L v)

include hd hu hv

omit [FiniteDimensional ℂ E] in
/-- The commutator of the corner generator with the corner charge, up to commutators with the
corrected charges, is that of the two near currents. -/
theorem commutator_cornerGenerator_cornerCharge :
    d.cornerGenerator W ℓ u v * d.cornerCharge W ℓ u v -
        d.cornerCharge W ℓ u v * d.cornerGenerator W ℓ u v =
      (d.correctedCharge W ℓ u *
          d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ)) -
        d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ)) *
          d.correctedCharge W ℓ u) -
      (d.correctedCharge W ℓ v *
          d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ)) -
        d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ)) *
          d.correctedCharge W ℓ v) +
      (d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range)) *
          d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range)) -
        d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range)) *
          d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range))) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  set r := d.range + ℓ
  set Zc := nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ) with hZc
  set Zn := nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ)
  set T := posCut v ∩ nearCut v (16 * ℓ) ∩ nearCut u (32 * ℓ)
  have hKc : d.currentSum W r v Zc ∈ d.P (nearCut v (5 * ℓ) ∩ nearCut u (34 * ℓ)) :=
    hd.cornerCurrent_mem hu hv
  have hKm : d.currentSum W r u (nearCut u (3 * d.range)) ∈ d.P (nearCut u (5 * ℓ)) :=
    hd.currentSum_mem_nearCut hu (disjoint_nearCut_farCut (by omega))
  have hKn : d.currentSum W r u Zn ∈ d.P (nearCut u (5 * ℓ) ∩ nearCut v (9 * ℓ)) := by
    refine d.currentSum_mem hd.integrable (Nat.le_add_right _ _) hu fun a ha _ => ?_
    exact subset_inter (hu.ball_subset_nearCut (mem_inter.1 ha).1 (by omega))
      (hv.ball_subset_nearCut (mem_inter.1 ha).2 (by omega))
  have h1 : Commute (regionCharge hι ν (posCut v \ T)) (d.currentSum W r u Zn) := by
    refine d.commute_regionCharge hKn (.inr (disjoint_left.2 fun x hx hx' => ?_))
    rw [mem_inter] at hx
    simp only [T, Finset.mem_sdiff, mem_inter, not_and] at hx'
    exact hx'.2 ⟨hx'.1, nearCut_mono v (by omega) hx.2⟩ (nearCut_mono u (by omega) hx.1)
  have h2 : Commute (d.currentSum W r v (univ \ Zc)) (d.currentSum W r u Zn) := by
    refine d.commute_currentSum hd.integrable (Nat.le_add_right _ _) hv hKn fun a ha hb => ?_
    rcases mem_union.1 hb with hb | hb
    · have hau : a ∉ nearCut u (32 * ℓ) := fun h =>
        (Finset.mem_sdiff.1 ha).2 (hZc ▸ mem_inter.2 ⟨hb, h⟩)
      exact (hu.disjoint_ball_nearCut hau (by omega)).mono_right inter_subset_left
    · exact ((disjoint_nearCut_farCut (by omega : 2 * (9 * ℓ) + 2 * (5 * ℓ) < L)).symm).mono
        (hv.ball_subset_farCut hb (by omega)) inter_subset_right
  have h3 : Commute (d.currentSum W r u (univ \ nearCut u (3 * d.range)))
      (d.currentSum W r v Zc) := by
    refine d.commute_currentSum hd.integrable (Nat.le_add_right _ _) hu hKc fun a ha hb => ?_
    rcases mem_union.1 hb with hb | hb
    · exact absurd hb (Finset.mem_sdiff.1 ha).2
    · exact ((disjoint_nearCut_farCut (by omega : 2 * (34 * ℓ) + 2 * (5 * ℓ) < L)).symm).mono
        (hu.ball_subset_farCut hb (by omega)) inter_subset_right
  have h4 : Commute (d.currentSum W r v (nearCut v (3 * d.range) \ Zc))
      (d.currentSum W r u (nearCut u (3 * d.range))) := by
    refine d.commute_currentSum hd.integrable (Nat.le_add_right _ _) hv hKm fun a ha _ => ?_
    rw [hZc, sdiff_inter_self_left, Finset.mem_sdiff] at ha
    exact hu.disjoint_ball_nearCut ha.2 (by omega)
  have h5 := commute_regionCharge_regionCharge (hι := hι) (ν := ν) T (posCut u)
  have eP : regionCharge hι ν (posCut v) = regionCharge hι ν (posCut v \ T) + regionCharge hι ν T :=
    (sum_sdiff (inter_subset_left.trans inter_subset_left)).symm
  have eU := (d.currentSum_sdiff W r v (subset_univ Zc)).symm
  have eN := (d.currentSum_sdiff W r v (inter_subset_left : Zc ⊆ nearCut v (3 * d.range))).symm
  have eK := (d.currentSum_sdiff W r u (subset_univ (nearCut u (3 * d.range)))).symm
  simp only [cornerGenerator, cornerCharge, correctedCharge, generator]
  rw [eP, eU, eN, eK]
  generalize regionCharge hι ν (posCut v \ T) = A₁ at h1 ⊢
  generalize regionCharge hι ν T = A₂ at h5 ⊢
  generalize regionCharge hι ν (posCut u) = C at h5 ⊢
  generalize d.currentSum W r u Zn = Kn at h1 h2 ⊢
  generalize d.currentSum W r v (univ \ Zc) = B₁ at h2 ⊢
  generalize d.currentSum W r v Zc = Kc at h3 ⊢
  generalize d.currentSum W r u (univ \ nearCut u (3 * d.range)) = Ku at h3 ⊢
  generalize d.currentSum W r v (nearCut v (3 * d.range) \ Zc) = B₂ at h4 ⊢
  generalize d.currentSum W r u (nearCut u (3 * d.range)) = Km at h4 ⊢
  rw [← sub_eq_zero]
  calc _ = (A₁ * Kn - Kn * A₁) + (A₂ * C - C * A₂) - (B₁ * Kn - Kn * B₁) + (Ku * Kc - Kc * Ku) +
        (B₂ * Km - Km * B₂) := by noncomm_ring
    _ = 0 := by simp only [h1.eq, h2.eq, h3.eq, h4.eq, h5.eq, sub_self, add_zero]

omit [FiniteDimensional ℂ E] in
/-- The commutator of the corner generator with the corner charge lives at the corner. -/
theorem commutator_cornerGenerator_cornerCharge_mem :
    d.cornerGenerator W ℓ u v * d.cornerCharge W ℓ u v -
        d.cornerCharge W ℓ u v * d.cornerGenerator W ℓ u v ∈
      d.P (nearCut u (12 * ℓ) ∩ nearCut v (9 * ℓ)) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  set r := d.range + ℓ
  set Zc := nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ)
  set Zn := nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ)
  set S := nearCut u (12 * ℓ) ∩ nearCut v (9 * ℓ)
  set T := posCut v ∩ nearCut v (16 * ℓ) ∩ nearCut u (32 * ℓ)
  have hKn : d.currentSum W r u Zn ∈ d.P (nearCut u (5 * ℓ) ∩ nearCut v (9 * ℓ)) := by
    refine d.currentSum_mem hd.integrable (Nat.le_add_right _ _) hu fun a ha _ => ?_
    exact subset_inter (hu.ball_subset_nearCut (mem_inter.1 ha).1 (by omega))
      (hv.ball_subset_nearCut (mem_inter.1 ha).2 (by omega))
  have h5 : nearCut u (5 * ℓ) ∩ nearCut v (9 * ℓ) ⊆ S :=
    inter_subset_inter (nearCut_mono u (by omega)) subset_rfl
  have h1 := d.isCommutingNet.mono h5 (d.commutator_regionCharge_mem (T := T) hKn)
  have h2 : regionCharge hι ν (posCut u) * d.currentSum W r v Zc -
      d.currentSum W r v Zc * regionCharge hι ν (posCut u) ∈ d.P S := by
    refine d.commutator_regionCharge_currentSum_mem hd.integrable (Nat.le_add_right _ _) hv
      fun a ha _ => ?_
    rw [mem_inter] at ha
    by_cases hn : a ∈ nearCut u (6 * ℓ)
    · exact .inr (subset_inter (hu.ball_subset_nearCut hn (by omega))
        (hv.ball_subset_nearCut ha.1 (by omega)))
    exact .inl (hd.ball_dichotomy_of_notMem hu hn
      (disjoint_left.1 (disjoint_nearCut_farCut (by omega)) ha.2))
  have h3 : d.currentSum W r v Zc * d.currentSum W r u Zn -
      d.currentSum W r u Zn * d.currentSum W r v Zc ∈ d.P S := by
    refine d.commutator_currentSum_mem hd.integrable (Nat.le_add_right _ _) hv hKn h5
      fun a ha _ hdis => ?_
    refine subset_inter ?_ (hv.ball_subset_nearCut (mem_inter.1 ha).1 (by omega))
    exact hu.ball_subset_nearCut (w := 7 * ℓ) (by_contra fun h => hdis
      ((hu.disjoint_ball_nearCut h (by omega)).mono_right inter_subset_left)) (by omega)
  have hq := (commute_regionCharge_regionCharge (hι := hι) (ν := ν) T (posCut u)).eq
  convert add_mem (add_mem (neg_mem h1) h2) h3 using 1
  simp only [cornerGenerator, cornerCharge, generator, sub_mul, mul_sub, T, hq]
  abel

omit [FiniteDimensional ℂ E] hu in
/-- The near generator of `v` evolves elements at the corner as the corrected charge does. -/
theorem heisenberg_correctedCharge {a : E →L[ℂ] E} (ha : a ∈ d.P (nearCut v (16 * ℓ))) (t : ℝ) :
    heisenberg (d.correctedCharge W ℓ v) t a = heisenberg (d.nearGenerator W ℓ v) t a := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  set r := d.range + ℓ
  set T₀ := posCut v ∩ nearCut v (16 * ℓ)
  set Z₀ := nearCut v (3 * d.range)
  have hsplit : d.correctedCharge W ℓ v =
      d.nearGenerator W ℓ v + d.generator W r v (posCut v \ T₀) (univ \ Z₀) :=
    (d.generator_sdiff W r v (inter_subset_left : T₀ ⊆ posCut v) (subset_univ Z₀)).symm
  have hcomm : ∀ b ∈ d.P (nearCut v (16 * ℓ)),
      Commute (d.generator W r v (posCut v \ T₀) (univ \ Z₀)) b := by
    intro b hb
    refine Commute.sub_left (d.commute_regionCharge hb (.inr (disjoint_left.2 fun x hx hx' => ?_)))
      (d.isCommutingNet.commute (disjoint_nearCut_farCut (by omega)).symm _
        (hd.currentSum_mem_farCut hv sdiff_disjoint) _ hb)
    rw [Finset.mem_sdiff] at hx'
    exact hx'.2 (mem_inter.2 ⟨hx'.1, hx⟩)
  rw [hsplit]
  exact heisenberg_add_of_commute (hcomm _ (hd.nearGenerator_mem hv)).symm (hcomm a ha) t

/-- The expectation of the transported charge is near that of the commutator of the near currents,
times `2 π i`. -/
theorem norm_expectation_transportedCharge_sub_le :
    ‖expectation ψ (d.transportedCharge W ℓ u v) - 2 * Real.pi * Complex.I *
      expectation ψ (d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range)) *
          d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range)) -
        d.currentSum W (d.range + ℓ) u (nearCut u (3 * d.range)) *
          d.currentSum W (d.range + ℓ) v (nearCut v (3 * d.range)))‖ ≤
      1100 * B ^ 2 * (ε + η) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hψ := hd.gapped.norm_eq_one
  have hB := hd.one_le
  have hε := hd.eps_nonneg
  have hη := hd.eta_nonneg
  set r := d.range + ℓ
  set G := d.cornerGenerator W ℓ u v
  set Q := d.cornerCharge W ℓ u v
  set C := Complex.I • (G * Q - Q * G)
  have hGsa : IsSelfAdjoint G := d.isSelfAdjoint_cornerGenerator W ℓ u v
  have hCmem : C ∈ d.P (nearCut u (12 * ℓ) ∩ nearCut v (9 * ℓ)) :=
    SMulMemClass.smul_mem _ (hd.commutator_cornerGenerator_cornerCharge_mem hu hv)
  have hCn : ‖C‖ ≤ 8 * B ^ 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    have hy : ‖G‖ ≤ 2 * B := hd.norm_generator_le v _ _
    have hq : ‖Q‖ ≤ 2 * B := hd.norm_generator_le u _ _
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_mul_le G Q, norm_mul_le Q G, norm_nonneg G, norm_nonneg Q]
  have hπ : |-(2 * Real.pi)| ≤ 8 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    linarith [Real.pi_le_four]
  have hτ := ofReal_re_expectation (ψ := ψ)
    (d.isSelfAdjoint_generator W r v (posCut v) univ)
  have hflow := norm_expectation_heisenberg_sub_add_le (ψ := ψ) hGsa Q (t := -(2 * Real.pi))
    (c := η * (8 * B ^ 2) + 16 * ε * (8 * B ^ 2)) fun s hs => by
    have hs' : |s| ≤ 2 * Real.pi := by
      rwa [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hs
    have h1 : ‖heisenberg (d.nearGenerator W ℓ v) s C - heisenberg G s C‖ ≤ η * (8 * B ^ 2) := by
      refine (hd.evolution_restrict v _ _ _ _ inter_subset_left inter_subset_left _ _ hCmem
        (fun x hx y hy => ?_) s hs').trans (mul_le_mul_of_nonneg_left hCn hη)
      rw [sdiff_inter_self_left, sdiff_inter_self_left] at hy
      have hyN : y ∉ nearCut u (32 * ℓ) := by
        rcases mem_union.1 hy with h | h <;> exact (Finset.mem_sdiff.1 h).2
      exact le_trans (by omega) (hu.le_dist_of_mem_nearCut (mem_inter.1 hx).1 hyN)
    have h2 : ‖expectation ψ (heisenberg (d.nearGenerator W ℓ v) s C) - expectation ψ C‖ ≤
        16 * ε * (8 * B ^ 2) := by
      rw [← hd.heisenberg_correctedCharge hv
        (d.isCommutingNet.mono (inter_subset_right.trans (nearCut_mono v (by omega))) hCmem)]
      refine (norm_expectation_heisenberg_sub_le hψ (d.isSelfAdjoint_generator W r v _ _) C s
        (expectation ψ (d.correctedCharge W ℓ v)).re).trans ?_
      rw [correctedCharge, hτ]
      have h := hd.norm_orthPart_correctedCharge_le (u := v)
      rw [correctedCharge, orthPart] at h
      calc _ ≤ 2 * 8 * ε * (8 * B ^ 2) := by
            gcongr
            · exact hs'.trans (by linarith [Real.pi_le_four])
            · exact h
        _ = _ := by ring
    have h3 : ‖expectation ψ (heisenberg (d.nearGenerator W ℓ v) s C) -
        expectation ψ (heisenberg G s C)‖ ≤ η * (8 * B ^ 2) := by
      refine le_trans ?_ h1
      have h := (norm_expectation_le hψ
        (heisenberg (d.nearGenerator W ℓ v) s C - heisenberg G s C)).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hψ, mul_one]))
      simpa [expectation, inner_sub_right] using h
    calc _ ≤ ‖expectation ψ (heisenberg G s C) -
          expectation ψ (heisenberg (d.nearGenerator W ℓ v) s C)‖ +
          ‖expectation ψ (heisenberg (d.nearGenerator W ℓ v) s C) - expectation ψ C‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (by rwa [norm_sub_rev]) h2
  have hid := hd.commutator_cornerGenerator_cornerCharge hu hv
  set Kc := d.currentSum W r v (nearCut v (3 * d.range) ∩ nearCut u (32 * ℓ))
  set Kn := d.currentSum W r u (nearCut u (3 * d.range) ∩ nearCut v (7 * ℓ))
  set Km := d.currentSum W r u (nearCut u (3 * d.range))
  set Km' := d.currentSum W r v (nearCut v (3 * d.range))
  have ha : ‖expectation ψ (d.correctedCharge W ℓ u * Kc - Kc * d.correctedCharge W ℓ u)‖ ≤
      2 * ε * B :=
    (norm_expectation_commutator_le hψ (d.isSelfAdjoint_generator W r u _ _)
      (d.isSelfAdjoint_currentSum W r v _)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hd.norm_orthPart_correctedCharge_le (u := u)) zero_le_two)
      (hd.norm_currentSum_le _ _) (norm_nonneg _) (by linarith))
  have hb : ‖expectation ψ (d.correctedCharge W ℓ v * Kn - Kn * d.correctedCharge W ℓ v)‖ ≤
      2 * ε * B :=
    (norm_expectation_commutator_le hψ (d.isSelfAdjoint_generator W r v _ _)
      (d.isSelfAdjoint_currentSum W r u _)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hd.norm_orthPart_correctedCharge_le (u := v)) zero_le_two)
      (hd.norm_currentSum_le _ _) (norm_nonneg _) (by linarith))
  have hT : expectation ψ (d.transportedCharge W ℓ u v) =
      expectation ψ (heisenberg G (-(2 * Real.pi)) Q) - expectation ψ Q := by
    rw [transportedCharge, star_fluxUnitary_mul_mul hGsa]
    simp [expectation, inner_sub_right, G, Q]
  have hC : ((-(2 * Real.pi) : ℝ) : ℂ) * expectation ψ C =
      2 * Real.pi * Complex.I * expectation ψ (Km' * Km - Km * Km') +
        2 * Real.pi * Complex.I *
          (expectation ψ (d.correctedCharge W ℓ v * Kn - Kn * d.correctedCharge W ℓ v) -
            expectation ψ (d.correctedCharge W ℓ u * Kc - Kc * d.correctedCharge W ℓ u)) := by
    simp only [C, G, Q, hid, expectation, smul_apply, add_apply, sub_apply, inner_smul_right,
      inner_add_right, inner_sub_right]
    push_cast
    ring
  rw [hT]
  set a := expectation ψ (d.correctedCharge W ℓ u * Kc - Kc * d.correctedCharge W ℓ u)
  set b := expectation ψ (d.correctedCharge W ℓ v * Kn - Kn * d.correctedCharge W ℓ v)
  have hba : ‖2 * (Real.pi : ℂ) * Complex.I * (b - a)‖ ≤ 8 * (4 * ε * B) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one, Complex.norm_ofNat]
    exact mul_le_mul (by linarith [Real.pi_le_four])
      ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by norm_num)
  calc _ = ‖(expectation ψ (heisenberg G (-(2 * Real.pi)) Q) - expectation ψ Q -
        ((-(2 * Real.pi) : ℝ) : ℂ) * expectation ψ C) + 2 * Real.pi * Complex.I * (b - a)‖ := by
        rw [hC]
        congr 1
        ring
    _ ≤ 8 * (η * (8 * B ^ 2) + 16 * ε * (8 * B ^ 2)) + 8 * (4 * ε * B) :=
        (norm_add_le _ _).trans (add_le_add
          (hflow.trans (mul_le_mul_of_nonneg_right hπ (by positivity))) hba)
    _ ≤ _ := by
        have h1 : ε * B ≤ ε * B ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε
        nlinarith [mul_nonneg hη (sq_nonneg B), mul_nonneg hε (sq_nonneg B)]

/-- **The transported charge almost has the ground vector as eigenvector.** -/
theorem norm_orthPart_transportedCharge_le :
    ‖orthPart ψ (d.transportedCharge W ℓ u v ψ)‖ ≤
      64 * (1 + 2 / Δ) ^ 2 * B ^ 3 * (ε + η) := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hψ := hd.gapped.norm_eq_one
  have hB := hd.one_le
  have hε := hd.eps_nonneg
  have hη := hd.eta_nonneg
  have hΔ := hd.gap_pos
  have hc : (1 : ℝ) ≤ 1 + 2 / Δ := le_add_of_nonneg_right (div_nonneg zero_le_two hΔ.le)
  set c := 1 + 2 / Δ
  set T := d.transportedCharge W ℓ u v
  set T' := d.farTransportedCharge W L ℓ u v
  have hdis : ∀ w w', w ≤ 36 * ℓ → w' ≤ 36 * ℓ → Disjoint (nearCut u w) (farCut L u w') :=
    fun w w' h h' => disjoint_nearCut_farCut (by omega)
  have h12 : Commute T T' := d.isCommutingNet.commute (hdis _ _ (by omega) (by omega)) _
    (hd.transportedCharge_mem hu hv) _ (hd.farTransportedCharge_mem hu hv)
  set H := emb univ (volumeHamiltonian d.interaction univ)
  have hH : Commute T (H * T' - T' * H) := by
    refine d.isCommutingNet.commute (hdis _ (36 * ℓ) (by omega) le_rfl) _
      (hd.transportedCharge_mem hu hv) _
      (d.commutator_hamiltonian_mem (hd.farTransportedCharge_mem hu hv)
        (farCut_mono L u (by omega)) fun a ha => ?_)
    exact hu.ball_subset_farCut (w := 34 * ℓ + d.range)
      (by_contra fun h => ha (hu.disjoint_ball_farCut h le_rfl)) (by omega)
  have hsq := hd.gapped.norm_orthPart_sq_le_of_add (d.isSelfAdjoint_transportedCharge W ℓ u v)
    (d.isSelfAdjoint_farTransportedCharge W L ℓ u v) h12 hH hΔ.le
  have hx := hd.le_of_gap_mul_sq_le (norm_nonneg _) hd.norm_hamiltonian_le hsq
  set Q := d.correctedCharge W ℓ u with hQ
  set U := fluxUnitary (d.nearGenerator W ℓ v)
  have hU : U ∈ unitary (E →L[ℂ] E) := fluxUnitary_mem_unitary (d.isSelfAdjoint_generator W _ v _ _)
  have hδ : ‖orthPart ψ (Q ψ)‖ ≤ ε := hd.norm_orthPart_correctedCharge_le
  have hconj : ‖orthPart ψ ((star U * Q * U) ψ)‖ ≤ ε + 4 * B * (8 * c * B * ε) := by
    refine (norm_orthPart_conj_apply_le hψ hU Q).trans (add_le_add hδ ?_)
    refine mul_le_mul ?_ (hd.norm_orthPart_edge_le hv).1 (norm_nonneg _) (by positivity)
    linarith [hd.norm_generator_le u (posCut u) univ, show ‖Q‖ = ‖d.generator W (d.range + ℓ) u
      (posCut u) univ‖ from rfl]
  have herr : ‖star U * Q * U - (Q + T + T')‖ ≤ 64 * B ^ 2 * η :=
    hd.norm_conj_nearGenerator_sub_le hu hv
  have hy : ‖orthPart ψ ((T + T') ψ)‖ ≤ 64 * c * B ^ 2 * (ε + η) := by
    have heq : (T + T') ψ =
        (star U * Q * U) ψ - Q ψ - (star U * Q * U - (Q + T + T')) ψ := by
      simp only [add_apply, sub_apply]
      abel
    have he : ‖(star U * Q * U - (Q + T + T')) ψ‖ ≤ 64 * B ^ 2 * η :=
      ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hψ, mul_one])).trans herr
    rw [heq, orthPart_sub, orthPart_sub]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hconj hδ))
      ((norm_orthPart_le_norm hψ _).trans he)).trans ?_)
    have h1 : 1 ≤ c * B ^ 2 := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hB)
    nlinarith [mul_le_mul_of_nonneg_right h1 hε, mul_le_mul_of_nonneg_right hc
      (mul_nonneg hη (sq_nonneg B)),
      mul_nonneg (mul_nonneg (zero_le_one.trans hc) hε) (sq_nonneg B)]
  refine hx.trans ((mul_le_mul_of_nonneg_left hy (mul_nonneg (zero_le_one.trans hc)
    (zero_le_one.trans hB))).trans (le_of_eq ?_))
  ring

/-- The phase of the transported charge is that of the ground vector, up to the errors. -/
theorem norm_fluxUnitary_transported_apply_sub_le :
    ‖fluxUnitary (d.correctedCharge W ℓ u + d.transportedCharge W ℓ u v) ψ -
        fluxUnitary (d.correctedCharge W ℓ u) ψ‖ ≤ η + 48 * (1 + 2 / Δ) * B * ε := by
  have hR := hd.range_le
  have hL := hd.size
  have hp := hd.pos
  have hψ := hd.gapped.norm_eq_one
  have hf := hd.fluxUnitary_correctedCharge hu
  set G := d.cornerGenerator W ℓ u v
  set Uc := fluxUnitary G
  set U := fluxUnitary (d.nearGenerator W ℓ v)
  set Vn := fluxUnitary (d.nearGenerator W ℓ u)
  set Vf := fluxUnitary (d.farGenerator W L ℓ u)
  have hG : IsSelfAdjoint G := d.isSelfAdjoint_cornerGenerator W ℓ u v
  have hXsa : IsSelfAdjoint (d.nearGenerator W ℓ v) := d.isSelfAdjoint_generator W _ v _ _
  have hUc : Uc ∈ unitary (E →L[ℂ] E) := fluxUnitary_mem_unitary hG
  have hU : U ∈ unitary (E →L[ℂ] E) := fluxUnitary_mem_unitary hXsa
  have hVn : Vn ∈ unitary (E →L[ℂ] E) :=
    fluxUnitary_mem_unitary (d.isSelfAdjoint_generator W _ u _ _)
  have hVf : Vf ∈ unitary (E →L[ℂ] E) :=
    fluxUnitary_mem_unitary (d.isSelfAdjoint_generator W _ u _ _)
  have hVn' : Vn ∈ d.P (nearCut u (16 * ℓ)) :=
    fluxUnitary_mem d.isCommutingNet (hd.nearGenerator_mem hu)
  have hcom : Commute Uc Vf := d.isCommutingNet.commute (disjoint_nearCut_farCut (by omega)) _
    (fluxUnitary_mem d.isCommutingNet (hd.cornerGenerator_mem hu hv)) _
    (fluxUnitary_mem d.isCommutingNet (hd.farGenerator_mem hu))
  have hnorm1 : ‖Vn‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hVn, one_mul]
  have hdiff : ‖star U * Vn * U - star Uc * Vn * Uc‖ ≤ η := by
    rw [star_fluxUnitary_mul_mul hXsa, star_fluxUnitary_mul_mul hG]
    refine (hd.evolution_restrict v _ _ _ _ inter_subset_left inter_subset_left _ _ hVn'
      (fun x hx y hy => ?_) _ ?_).trans (mul_le_of_le_one_right hd.eta_nonneg hnorm1)
    · rw [sdiff_inter_self_left, sdiff_inter_self_left] at hy
      have hyN : y ∉ nearCut u (32 * ℓ) := by
        rcases mem_union.1 hy with h | h <;> exact (Finset.mem_sdiff.1 h).2
      exact le_trans (by omega) (hu.le_dist_of_mem_nearCut hx hyN)
    · rw [abs_neg, abs_of_nonneg (by positivity)]
  have hLHS : fluxUnitary (d.correctedCharge W ℓ u + d.transportedCharge W ℓ u v) =
      star Uc * Vn * Uc * Vf := by
    rw [← hd.conj_cornerGenerator hu hv, fluxUnitary_conj hUc, hf, ← mul_assoc,
      mul_assoc (star Uc * Vn) Vf Uc, ← hcom.eq, ← mul_assoc]
  rw [hLHS, hf, mul_apply_eq_comp _ Vf, mul_apply_eq_comp Vn]
  obtain ⟨hn, hfar⟩ := hd.norm_orthPart_edge_le hu
  have hv' := (hd.norm_orthPart_edge_le hv).1
  set β := 8 * (1 + 2 / Δ) * B * ε with hβ
  set zn := expectation ψ Vn
  set zf := expectation ψ Vf
  have hb : 0 ≤ β := (norm_nonneg _).trans hn
  have hzn : ‖zn‖ ≤ 1 := norm_expectation_le_one hψ hVn
  have hzf : ‖zf‖ ≤ 1 := norm_expectation_le_one hψ hVf
  set A' := star U * Vn * U
  have hA' : A' ∈ unitary (E →L[ℂ] E) := mul_mem (mul_mem (Unitary.star_mem hU) hVn) hU
  have hwf : ‖Vf ψ - zf • ψ‖ ≤ β := hfar
  have h1 : ‖(star Uc * Vn * Uc) (Vf ψ) - A' (Vf ψ)‖ ≤ η := by
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hVf, hψ, mul_one, norm_sub_rev]
    exact hdiff
  have h2 : ‖A' (Vf ψ) - (zn * zf) • ψ‖ ≤ 4 * β := by
    have h : A' (Vf ψ) - (zn * zf) • ψ = A' (Vf ψ - zf • ψ) + zf • (A' ψ - zn • ψ) := by
      rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm zn zf]
      abel
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hA', norm_smul]
    have h3 := norm_conj_apply_sub_le hψ hU hVn
    nlinarith [norm_nonneg (A' ψ - zn • ψ), norm_nonneg zf]
  have h3 : ‖Vn (Vf ψ) - (zn * zf) • ψ‖ ≤ 2 * β := by
    have h : Vn (Vf ψ) - (zn * zf) • ψ = Vn (Vf ψ - zf • ψ) + zf • (Vn ψ - zn • ψ) := by
      rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm zn zf]
      abel
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hVn, norm_smul]
    have h4 : ‖Vn ψ - zn • ψ‖ ≤ β := hn
    nlinarith [norm_nonneg (Vn ψ - zn • ψ), norm_nonneg zf]
  calc ‖(star Uc * Vn * Uc) (Vf ψ) - Vn (Vf ψ)‖
      ≤ ‖(star Uc * Vn * Uc) (Vf ψ) - A' (Vf ψ)‖ +
        (‖A' (Vf ψ) - (zn * zf) • ψ‖ + ‖Vn (Vf ψ) - (zn * zf) • ψ‖) := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (A' (Vf ψ)) _).trans (add_le_add le_rfl ?_)
        rw [norm_sub_rev (Vn (Vf ψ)) ((zn * zf) • ψ)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η + (4 * β + 2 * β) := add_le_add h1 (add_le_add h2 h3)
    _ = _ := by rw [hβ]; ring

/-- **The transported charge is near an integer.** -/
theorem exists_int_norm_transportedCharge_sub_le :
    ∃ n : ℤ, ‖expectation ψ (d.transportedCharge W ℓ u v) - (n : ℂ)‖ ≤
      150 * (1 + 2 / Δ) ^ 2 * B ^ 3 * (ε + η) := by
  have hψ := hd.gapped.norm_eq_one
  have hB := hd.one_le
  have hε := hd.eps_nonneg
  have hη := hd.eta_nonneg
  have hc : (1 : ℝ) ≤ 1 + 2 / Δ := le_add_of_nonneg_right (div_nonneg zero_le_two hd.gap_pos.le)
  have hθ := hd.norm_orthPart_transportedCharge_le hu hv
  have hphase := hd.norm_fluxUnitary_transported_apply_sub_le hu hv
  have hδ := hd.norm_orthPart_correctedCharge_le (u := u)
  have hQsa : IsSelfAdjoint (d.correctedCharge W ℓ u) := d.isSelfAdjoint_generator W _ u _ _
  have hTsa := d.isSelfAdjoint_transportedCharge W ℓ u v
  set c := 1 + 2 / Δ
  set Q := d.correctedCharge W ℓ u
  set T := d.transportedCharge W ℓ u v
  set r := (expectation ψ Q).re
  set τ := (expectation ψ T).re
  have hr : (r : ℂ) = expectation ψ Q := ofReal_re_expectation hQsa
  have hτ : (τ : ℂ) = expectation ψ T := ofReal_re_expectation hTsa
  have h1 := norm_fluxUnitary_apply_sub_le hQsa ψ r
  have h2 := norm_fluxUnitary_apply_sub_le (hQsa.add hTsa) ψ (r + τ)
  have hQ : ‖Q ψ - (r : ℂ) • ψ‖ ≤ ε := by rw [hr]; exact hδ
  have hQT : ‖(Q + T) ψ - ((r + τ : ℝ) : ℂ) • ψ‖ ≤ ε + 64 * c ^ 2 * B ^ 3 * (ε + η) := by
    rw [Complex.ofReal_add, hτ, add_apply, add_smul, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hQ hθ)
  set z := Complex.exp (Complex.I * (2 * Real.pi * r : ℝ))
  set z' := Complex.exp (Complex.I * (2 * Real.pi * (r + τ) : ℝ))
  have hz : ‖(z' - z) • ψ‖ ≤ 8 * (ε + 64 * c ^ 2 * B ^ 3 * (ε + η)) + (η + 48 * c * B * ε) +
      8 * ε := by
    rw [sub_smul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fluxUnitary (Q + T) ψ) _).trans ?_
    rw [norm_sub_rev (z' • ψ), add_assoc]
    refine add_le_add (h2.trans (by linarith)) ?_
    exact (norm_sub_le_norm_sub_add_norm_sub _ (fluxUnitary Q ψ) _).trans
      (add_le_add hphase (h1.trans (by linarith)))
  obtain ⟨n, hn⟩ := exists_int_abs_sub_le τ
  refine ⟨n, ?_⟩
  rw [← hτ, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hfac : z' - z = z * (Complex.exp (Complex.I * (2 * Real.pi * τ : ℝ)) - 1) := by
    simp only [z', z]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [norm_smul, hψ, mul_one, hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul] at hz
  have hcB : 1 ≤ c ^ 2 * B ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ hB)
  have hcB' : c * B ≤ c ^ 2 * B ^ 3 := by
    have h1 : c ≤ c ^ 2 := by nlinarith
    have h2 : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
    exact mul_le_mul h1 h2 (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hcB hε, mul_le_mul_of_nonneg_right hcB hη,
    mul_le_mul_of_nonneg_right hcB' hε, mul_nonneg (zero_le_one.trans hcB) hη]

/-- **The index of a pair of cuts.**  `2 π i` times the expectation of the commutator of the near
currents of two cuts is near an integer. -/
theorem exists_int_norm_currentPair_sub_le (hεB : ε ≤ B) :
    ∃ n : ℤ, ‖2 * Real.pi * Complex.I *
        expectation ψ (d.nearCurrent W v * d.nearCurrent W u -
          d.nearCurrent W u * d.nearCurrent W v) - (n : ℂ)‖ ≤
      2000 * (1 + 2 / Δ) ^ 2 * B ^ 3 * (ε + η) := by
  obtain ⟨n, hn⟩ := hd.exists_int_norm_transportedCharge_sub_le hu hv
  refine ⟨n, ?_⟩
  have hflow := hd.norm_expectation_transportedCharge_sub_le hu hv
  have hψ := hd.gapped.norm_eq_one
  have hB := hd.one_le
  have hε := hd.eps_nonneg
  have hη := hd.eta_nonneg
  have hc : (1 : ℝ) ≤ 1 + 2 / Δ := le_add_of_nonneg_right (div_nonneg zero_le_two hd.gap_pos.le)
  set r := d.range + ℓ
  set Nu := nearCut u (3 * d.range)
  set Nv := nearCut v (3 * d.range)
  set a := d.nearCurrent W v
  set b := d.nearCurrent W u
  set a' := d.currentSum W r v Nv
  set b' := d.currentSum W r u Nu
  have ha : ‖a - a'‖ ≤ ε := hd.current_approx v Nv
  have hb : ‖b - b'‖ ≤ ε := hd.current_approx u Nu
  have han : ‖a‖ ≤ 2 * B := by
    have := norm_add_le (a - a') a'
    rw [sub_add_cancel] at this
    linarith [hd.norm_currentSum_le v Nv]
  have hb'n : ‖b'‖ ≤ B := hd.norm_currentSum_le u Nu
  have hdiff : ‖expectation ψ (a * b - b * a) - expectation ψ (a' * b' - b' * a')‖ ≤ 6 * ε * B := by
    have h : expectation ψ (a * b - b * a) - expectation ψ (a' * b' - b' * a') =
        expectation ψ ((a - a') * b' - b' * (a - a') + (a * (b - b') - (b - b') * a)) := by
      simp only [expectation, mul_apply_eq_comp, sub_apply, add_apply, map_sub, inner_sub_right,
        inner_add_right]
      ring
    rw [h]
    refine (norm_expectation_le hψ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    rw [hψ, mul_one]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
    nlinarith [norm_mul_le (a - a') b', norm_mul_le b' (a - a'), norm_mul_le a (b - b'),
      norm_mul_le (b - b') a, mul_le_mul ha hb'n (norm_nonneg _) hε,
      mul_le_mul hb han (norm_nonneg _) hε]
  set x := expectation ψ (a * b - b * a)
  set y := expectation ψ (a' * b' - b' * a')
  set T := expectation ψ (d.transportedCharge W ℓ u v)
  have hxy : ‖2 * (Real.pi : ℂ) * Complex.I * (x - y)‖ ≤ 8 * (6 * ε * B) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one, Complex.norm_ofNat]
    exact mul_le_mul (by linarith [Real.pi_le_four]) hdiff (norm_nonneg _) (by norm_num)
  calc ‖2 * Real.pi * Complex.I * x - (n : ℂ)‖
      = ‖2 * Real.pi * Complex.I * (x - y) + ((2 * Real.pi * Complex.I * y - T) +
          (T - (n : ℂ)))‖ := by
        congr 1
        ring
    _ ≤ 8 * (6 * ε * B) + (1100 * B ^ 2 * (ε + η) +
          150 * (1 + 2 / Δ) ^ 2 * B ^ 3 * (ε + η)) :=
        (norm_add_le _ _).trans (add_le_add hxy ((norm_add_le _ _).trans
          (add_le_add (by rwa [norm_sub_rev]) hn)))
    _ ≤ _ := by
        have hc2 : (1 : ℝ) ≤ (1 + 2 / Δ) ^ 2 := one_le_pow₀ hc
        have h1 : B ^ 2 ≤ (1 + 2 / Δ) ^ 2 * B ^ 3 :=
          (pow_le_pow_right₀ hB (by norm_num)).trans
            (le_mul_of_one_le_left (by positivity) hc2)
        have h2 : B ≤ (1 + 2 / Δ) ^ 2 * B ^ 3 := (le_self_pow₀ hB two_ne_zero).trans h1
        nlinarith [mul_le_mul_of_nonneg_right h1 (add_nonneg hε hη),
          mul_le_mul_of_nonneg_right h2 hε, mul_nonneg (le_trans (zero_le_one.trans hB) h2) hη]

end IsHallEstimate

end SharedLemmas.ChargedTerms

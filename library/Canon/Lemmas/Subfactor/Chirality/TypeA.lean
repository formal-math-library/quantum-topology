import Canon.Lemmas.Subfactor.Chirality.JonesDimensionUpper
import Canon.Lemmas.Subfactor.Chirality.Pairing
import Canon.Lemmas.Subfactor.Gap.ChainBound
import Canon.Lemmas.Subfactor.Gap.Dual

/-!
# The lattices with the dimensions of a path

If the dimensions of the algebras `A 0 k` are the Catalan numbers below the first zero `K` of the
Chebyshev values at the modulus, the Jones projections generate the whole lattice, which is then
determined by its modulus.

## Main results

* `LambdaLattice.isomorphic_of_finrank_eq_catalan`: the uniqueness.
-/

open Module Polynomial

namespace LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  (L : LambdaLattice 𝔄) {L' : LambdaLattice 𝔅}

/-- At the first zero of the Chebyshev values the unit lies in the ideal of the Jones
projection. -/
theorem one_mem_basicIdeal_of_eval_eq_zero {K : ℕ}
    (hS : ∀ j < K, (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0)
    (h0 : (Chebyshev.S ℝ (K : ℤ)).eval L.modulus = 0) :
    (1 : 𝔄) ∈ L.basicIdeal K := by
  rcases K with _ | _ | m
  · simp at h0
  · rw [Nat.cast_one, Chebyshev.S_one, eval_X] at h0
    exact absurd h0 L.modulus_pos.ne'
  obtain ⟨f, g, hfG, hfp, hf0, hfe, hcond, hfg, -⟩ :=
    L.exists_jonesWenzl_of_eval_ne_zero (K := m + 1) (fun j hj => hS j (by omega)) m le_rfl
  have hfA := L.jonesAlg_le_alg _ _ hfG
  have hd := L.modulus_pos.ne'
  have ha := hS m (by omega)
  have hb := hS (m + 1) (by omega)
  have hc0 := div_ne_zero hb (mul_ne_zero hd ha)
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ :=
    L.jonesWenzl_step (m := m + 1) (by omega) hc0 hfA hfp hfe hcond hfg
  set p := f - (((Chebyshev.S ℝ ((m + 1 : ℕ) : ℤ)).eval L.modulus /
    (L.modulus * (Chebyshev.S ℝ (m : ℤ)).eval L.modulus) : ℝ) : ℂ)⁻¹ •
      (f * L.e (m + 1) * f) with hp
  have hnew : 1 - (L.modulus ^ 2 * ((Chebyshev.S ℝ ((m + 1 : ℕ) : ℤ)).eval L.modulus /
      (L.modulus * (Chebyshev.S ℝ (m : ℤ)).eval L.modulus)))⁻¹ = 0 := by
    rw [show ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two,
      eval_sub, eval_mul, eval_X, sub_eq_zero] at h0
    have h1 : (Chebyshev.S ℝ (m : ℤ)).eval L.modulus =
        L.modulus * (Chebyshev.S ℝ ((m + 1 : ℕ) : ℤ)).eval L.modulus := by
      rw [Nat.cast_add, Nat.cast_one]; exact h0.symm
    field_simp
    rw [h1]
    ring
  have hp0 : p = 0 := by
    refine L.eq_zero_of_tr_star_mul_self ?_
    rw [hp2.isSelfAdjoint.star_eq, hp2.isIdempotentElem.eq, ← L.tr_cond 0 (m + 1), hp4, hnew,
      Complex.ofReal_zero, zero_smul, map_zero]
  have hfI : f ∈ L.basicIdeal (m + 1 + 1) := by
    rw [hp, sub_eq_zero] at hp0
    rw [hp0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨f, L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) hfA, f,
        L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _) hfA, rfl⟩)
  have hfs : star f = f := hfp.isSelfAdjoint.star_eq
  have hes : star (L.e (m + 1 + 1 - 1)) = L.e (m + 1 + 1 - 1) :=
    (L.e_isStarProjection (m + 1) (by omega)).isSelfAdjoint.star_eq
  have key : ∀ z ∈ L.jonesAlg 0 (m + 1),
      ∃ a : ℂ, f * z = a • f ∧ z * f = a • f ∧ z - a • 1 ∈ L.basicIdeal (m + 1 + 1) := by
    intro z hz
    induction hz using StarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j, h₁, h₂, rfl⟩ := ha
      have h3 := congrArg star (hfe j h₁ h₂)
      rw [star_mul, hfs, (L.e_isStarProjection j h₁).isSelfAdjoint.star_eq, star_zero] at h3
      exact ⟨0, by rw [hfe j h₁ h₂, zero_smul], by rw [h3, zero_smul], by
        rw [zero_smul, sub_zero]; exact L.e_mem_span_mul_mul rfl h₁ (by omega)⟩
    | algebraMap r => exact ⟨r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add v w _ _ hv hw =>
      obtain ⟨a, a₁, a₂, a₃⟩ := hv
      obtain ⟨b, b₁, b₂, b₃⟩ := hw
      refine ⟨a + b, by rw [mul_add, a₁, b₁, add_smul], by rw [add_mul, a₂, b₂, add_smul], ?_⟩
      rw [add_smul, add_sub_add_comm]
      exact add_mem a₃ b₃
    | mul v w hv' hw' hv hw =>
      obtain ⟨a, a₁, a₂, a₃⟩ := hv
      obtain ⟨b, b₁, b₂, b₃⟩ := hw
      refine ⟨a * b, by rw [← mul_assoc, a₁, smul_mul_assoc, b₁, smul_smul],
        by rw [mul_assoc, b₂, mul_smul_comm, a₂, smul_smul, mul_comm b a], ?_⟩
      rw [show v * w - (a * b) • (1 : 𝔄) = (v - a • 1) * w + a • (w - b • 1) by
        rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]; abel]
      exact add_mem (L.mul_mem_basicIdeal' (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ _)
        (L.jonesAlg_le_alg _ _ hw')) a₃) (Submodule.smul_mem _ _ b₃)
    | star v _ hv =>
      obtain ⟨a, a₁, a₂, a₃⟩ := hv
      refine ⟨star a, ?_, ?_, ?_⟩
      · simpa [hfs] using congrArg star a₂
      · simpa [hfs] using congrArg star a₁
      · rw [show star v - star a • (1 : 𝔄) = star (v - a • 1) by
          rw [star_sub, star_smul, star_one]]
        exact star_mem_span_mul_mul rfl hes a₃
  obtain ⟨a, ha, -, haI⟩ := key f hfG
  rw [hfp.isIdempotentElem.eq] at ha
  rw [← smul_left_injective ℂ hf0 ((one_smul ℂ f).trans ha), one_smul] at haI
  simpa using sub_mem hfI haI

/-- Catalan dimensions below the first zero make every level Temperley-Lieb. -/
theorem alg_zero_le_jonesAlg {K : ℕ}
    (hS : ∀ j < K, (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0)
    (h0 : (Chebyshev.S ℝ (K : ℤ)).eval L.modulus = 0)
    (hdim : ∀ k < K, finrank ℂ (L.alg 0 k) = catalan k) (k : ℕ) :
    L.alg 0 k ≤ L.jonesAlg 0 k := by
  induction k with
  | zero => rw [L.alg_eq_bot 0 0 le_rfl]; exact bot_le
  | succ k ih =>
    intro z hz
    rcases Nat.lt_or_ge (k + 1) K with hk | hk
    · have : FiniteDimensional ℂ (L.alg 0 (k + 1)).toSubalgebra.toSubmodule := L.alg_finite _ _
      have heq : (L.jonesAlg 0 (k + 1)).toSubalgebra.toSubmodule =
          (L.alg 0 (k + 1)).toSubalgebra.toSubmodule :=
        Submodule.eq_of_le_of_finrank_le (fun w hw => L.jonesAlg_le_alg _ _ hw) (by
          show finrank ℂ (L.alg 0 (k + 1)) ≤ finrank ℂ (L.jonesAlg 0 (k + 1))
          rw [L.finrank_jonesAlg_eq_catalan fun j hj => hS j (by omega), hdim _ hk])
      exact heq.ge hz
    · have hone : ∀ i, K ≤ i → (1 : 𝔄) ∈ L.basicIdeal i := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => exact L.one_mem_basicIdeal_of_eval_eq_zero hS h0
        | succ i _ ih => exact L.basicIdeal_le_succ i ih
      have hz' : z ∈ L.basicIdeal (k + 1) := by
        simpa using L.mul_mem_basicIdeal' hz (hone (k + 1) hk)
      have hspan : Submodule.span ℂ {a | ∃ u ∈ L.alg 0 k, ∃ v ∈ L.alg 0 k, a = u * L.e k * v} ≤
          (L.jonesAlg 0 (k + 1)).toSubalgebra.toSubmodule := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨u, hu, v, hv, rfl⟩
        show u * L.e k * v ∈ L.jonesAlg 0 (k + 1)
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · rw [L.e_zero, mul_zero, zero_mul]; exact zero_mem _
        · have hle := L.jonesAlg_mono le_rfl (Nat.le_succ k) (i := 0) (k := 0)
          exact mul_mem (mul_mem (hle (ih hu)) (L.e_mem_jonesAlg hk' (Nat.lt_succ_self k)))
            (hle (ih hv))
      exact hspan (L.basicIdeal_succ_le_span k hz')

/-- The same for the second row. -/
theorem alg_one_le_jonesAlg {K : ℕ}
    (hS : ∀ j < K, (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0)
    (h0 : (Chebyshev.S ℝ (K : ℤ)).eval L.modulus = 0)
    (hdim : ∀ k < K, finrank ℂ (L.alg 0 k) = catalan k) (k : ℕ) :
    L.alg 1 k ≤ L.jonesAlg 1 k := by
  rcases k with _ | j
  · rw [L.alg_eq_bot 1 0 (by omega)]; exact bot_le
  have hle : L.dual.jonesAlg 0 j ≤ (L.jonesAlg 1 (j + 1)).comap L.dualCarrier.subtype := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨i, h₁, h₂, rfl⟩
    show ((L.dual.e i : L.dualCarrier) : 𝔄) ∈ L.jonesAlg 1 (j + 1)
    rw [L.dual_e h₁]
    exact L.e_mem_jonesAlg (by omega) (by omega)
  have hdual : ∀ i < K, finrank ℂ (L.dual.alg 0 i) = catalan i := fun i hi => by
    rw [← hdim i hi, L.finrank_alg_succ 0 i (Nat.zero_le i)]
    exact finrank_comap_subtype (L.alg_succ_le_dualCarrier 0 i)
  intro z hz
  exact hle (L.dual.alg_zero_le_jonesAlg (K := K) hS h0 hdual j
    (show (⟨z, L.alg_succ_le_dualCarrier 0 j hz⟩ : L.dualCarrier) ∈ L.dual.alg 0 j from hz))

variable {L}

/-- **Uniqueness for a path.** -/
theorem isomorphic_of_finrank_eq_catalan {K : ℕ} (hd : L.modulus = L'.modulus)
    (hS : ∀ j < K, (Chebyshev.S ℝ (j : ℤ)).eval L.modulus ≠ 0)
    (h0 : (Chebyshev.S ℝ (K : ℤ)).eval L.modulus = 0)
    (hdim : ∀ k < K, finrank ℂ (L.alg 0 k) = catalan k)
    (hdim' : ∀ k < K, finrank ℂ (L'.alg 0 k) = catalan k) : L.Isomorphic L' := by
  have hS' : ∀ j < K, (Chebyshev.S ℝ (j : ℤ)).eval L'.modulus ≠ 0 := hd ▸ hS
  have h0' : (Chebyshev.S ℝ (K : ℤ)).eval L'.modulus = 0 := hd ▸ h0
  set Q := StarAlgebra.adjoin ℂ {z : 𝔄 × 𝔅 | ∃ m, 0 < m ∧ z = (L.e m, L'.e m)} with hQdef
  have hle : ∀ k, jonesPairing L L' k ≤ Q := fun k => StarAlgebra.adjoin_mono
    fun z ⟨m, h₁, _, h₂⟩ => ⟨m, h₁, h₂⟩
  have hlev : ∀ z ∈ Q, ∃ k, z ∈ jonesPairing L L' k := by
    intro z hz
    induction hz using StarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨m, hm, rfl⟩ := ha
      exact ⟨m + 1, StarAlgebra.subset_adjoin ℂ _ ⟨m, hm, Nat.lt_succ_self m, rfl⟩⟩
    | algebraMap c => exact ⟨0, algebraMap_mem _ c⟩
    | add u v _ _ hu hv =>
      obtain ⟨i, hu⟩ := hu
      obtain ⟨j, hv⟩ := hv
      exact ⟨max i j,
        add_mem (jonesPairing_mono (le_max_left _ _) hu) (jonesPairing_mono (le_max_right _ _) hv)⟩
    | mul u v _ _ hu hv =>
      obtain ⟨i, hu⟩ := hu
      obtain ⟨j, hv⟩ := hv
      exact ⟨max i j,
        mul_mem (jonesPairing_mono (le_max_left _ _) hu) (jonesPairing_mono (le_max_right _ _) hv)⟩
    | star u _ hu =>
      obtain ⟨i, hu⟩ := hu
      exact ⟨i, star_mem hu⟩
  have htr : ∀ z ∈ Q, L.tr z.1 = L'.tr z.2 := fun z hz => by
    obtain ⟨k, hk⟩ := hlev z hz
    exact (isPairing_jonesPairing hd k).tr_eq z hk
  have hrow : ∀ i ≤ 1, ∀ j,
      (∀ a ∈ L.alg i j, ∃ w ∈ Q, w.1 = a ∧ w.2 ∈ L'.alg i j) ∧
        ∀ b ∈ L'.alg i j, ∃ w ∈ Q, w.2 = b ∧ w.1 ∈ L.alg i j := by
    intro i hi j
    have hA : L.alg i j ≤ L.jonesAlg i j ∧ L'.alg i j ≤ L'.jonesAlg i j := by
      interval_cases i
      · exact ⟨L.alg_zero_le_jonesAlg hS h0 hdim j, L'.alg_zero_le_jonesAlg hS' h0' hdim' j⟩
      · exact ⟨L.alg_one_le_jonesAlg hS h0 hdim j, L'.alg_one_le_jonesAlg hS' h0' hdim' j⟩
    set s : Set (𝔄 × 𝔅) := {z | ∃ m, i < m ∧ m < j ∧ z = (L.e m, L'.e m)}
    have hs : StarAlgebra.adjoin ℂ s ≤ Q :=
      StarAlgebra.adjoin_mono fun z ⟨m, h₁, _, h₂⟩ => ⟨m, by omega, h₂⟩
    have hmem : ∀ w ∈ StarAlgebra.adjoin ℂ s, w.1 ∈ L.alg i j ∧ w.2 ∈ L'.alg i j := by
      intro w hw
      induction hw using StarAlgebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨m, h₁, h₂, rfl⟩ := ha
        exact ⟨L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem m (by omega)),
          L'.alg_mono _ _ _ _ (by omega) (by omega) (L'.e_mem m (by omega))⟩
      | algebraMap c => exact ⟨algebraMap_mem _ c, algebraMap_mem _ c⟩
      | add u v _ _ hu hv => exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
      | mul u v _ _ hu hv => exact ⟨mul_mem hu.1 hv.1, mul_mem hu.2 hv.2⟩
      | star u _ hu => exact ⟨star_mem hu.1, star_mem hu.2⟩
    constructor
    · intro a ha
      obtain ⟨w, hw, rfl⟩ := exists_fst_eq_of_mem_adjoin (s := s) (by
        rintro _ ⟨m, h₁, h₂, rfl⟩
        exact ⟨(L.e m, L'.e m), StarAlgebra.subset_adjoin ℂ _ ⟨m, h₁, h₂, rfl⟩, rfl⟩) (hA.1 ha)
      exact ⟨w, hs hw, rfl, (hmem w hw).2⟩
    · intro b hb
      obtain ⟨w, hw, rfl⟩ := exists_snd_eq_of_mem_adjoin (s := s) (by
        rintro _ ⟨m, h₁, h₂, rfl⟩
        exact ⟨(L.e m, L'.e m), StarAlgebra.subset_adjoin ℂ _ ⟨m, h₁, h₂, rfl⟩, rfl⟩) (hA.2 hb)
      exact ⟨w, hs hw, rfl, (hmem w hw).1⟩
  refine isomorphic_of_pairing Q htr (fun a => ?_) (fun b => ?_)
    (fun j hj => StarAlgebra.subset_adjoin ℂ _ ⟨j, hj, rfl⟩)
    (fun i hi j z hz => ⟨fun h1 => ?_, fun h2 => ?_⟩)
  · obtain ⟨k, hk⟩ := L.exists_mem_alg a
    obtain ⟨w, hw, hwa, -⟩ := (hrow 0 (Nat.zero_le 1) k).1 a hk
    exact ⟨w, hw, hwa⟩
  · obtain ⟨k, hk⟩ := L'.exists_mem_alg b
    obtain ⟨w, hw, hwb, -⟩ := (hrow 0 (Nat.zero_le 1) k).2 b hk
    exact ⟨w, hw, hwb⟩
  · obtain ⟨w, hw, hwz, hw2⟩ := (hrow i hi j).1 _ h1
    rwa [← snd_eq_of_fst_eq htr hw hz hwz]
  · obtain ⟨w, hw, hwz, hw1⟩ := (hrow i hi j).2 _ h2
    rwa [← fst_eq_of_snd_eq htr hw hz hwz]

end LambdaLattice

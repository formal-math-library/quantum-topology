/-
Windows of the spectrum of symmetric operators with compact graph-bounded sets.
-/
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.SpectralFlow.Flow
import Canon.Lemmas.SpectralFlow.DirectSum
import Canon.Lemmas.SpectralFlow.Hilbert
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Windows of the spectrum of a regular operator

A symmetric operator `T` on an inner product space `S`, not assumed complete, is regular here when
sequences bounded in the graph norm have Cauchy subsequences and when a Cauchy sequence that
`T - μ` kills weakly converges in `S`. An elliptic symmetric operator on the smooth sections over a
closed manifold has both properties, by Rellich's theorem and by elliptic regularity.

Minimising `‖(T - c) v‖` on the orthogonal complement of a window shows that neither completeness
of `S` nor an eigenbasis is needed: a window has a finite-dimensional spectral subspace, and on
its orthogonal complement `T - c` is bounded below by more than the radius of the window. The
number of eigenvalues in a window is thus stable under relatively bounded perturbations.

## Main results

* `SpectralFlow.RegularOperator.finiteDimensional_spectralSubspace`: windows are finite.
* `SpectralFlow.RegularOperator.exists_lt_norm_sub_of_orthogonal`: the bound on the complement.
* `SpectralFlow.RegularOperator.exists_pos_eigenCount_eq`: stability of the count in a window.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- A symmetric operator on an inner product space whose graph-bounded sequences have Cauchy
subsequences and for which a Cauchy sequence killed weakly by `T - μ` converges. -/
structure RegularOperator (T : End ℝ S) : Prop where
  /-- The operator is symmetric. -/
  isSymmetric : T.IsSymmetric
  /-- A sequence bounded in the graph norm has a Cauchy subsequence. -/
  exists_cauchySeq_subseq : ∀ (C : ℝ) (u : ℕ → S), (∀ n, ‖u n‖ ≤ C) → (∀ n, ‖T (u n)‖ ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (u ∘ φ)
  /-- A Cauchy sequence killed weakly by `T - μ` converges in the space. -/
  exists_tendsto : ∀ (μ : ℝ) (u : ℕ → S), CauchySeq u →
    (∀ v, Tendsto (fun n => ⟪u n, T v - μ • v⟫) atTop (𝓝 0)) → ∃ a, Tendsto u atTop (𝓝 a)

/-- Membership in the eigenspace of an operator defined everywhere. -/
theorem mem_eigenspace_toPMap_iff {T : End ℝ S} {μ : ℝ} {v : S} :
    v ∈ eigenspace (T.toPMap ⊤) μ ↔ T v = μ • v := by
  rw [eigenspace_toPMap, Module.End.mem_eigenspace_iff]

/-- On the spectral subspace for a set the operator `T - c` is bounded by the greatest distance
from `c` to the eigenvalues in the set. -/
theorem norm_sub_smul_le_of_mem_spectralSubspace {T : End ℝ S} (hT : T.IsSymmetric) {s : Set ℝ}
    {c ρ : ℝ} (hρ : ∀ μ ∈ s, eigenspace (T.toPMap ⊤) μ ≠ ⊥ → |μ - c| ≤ ρ) {v : S}
    (hv : v ∈ spectralSubspace (T.toPMap ⊤) s) : ‖T v - c • v‖ ≤ |ρ| * ‖v‖ := by
  classical
  rw [spectralSubspace, Submodule.mem_iSup_iff_exists_finsupp] at hv
  obtain ⟨f, hf, rfl⟩ := hv
  have hμ : ∀ μ ∈ f.support, T (f μ) = μ • f μ ∧ |μ - c| ≤ |ρ| := by
    intro μ hμ
    have h0 : f μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
    have hs : μ ∈ s := by
      by_contra h
      exact h0 (by simpa [h] using hf μ)
    have he : f μ ∈ eigenspace (T.toPMap ⊤) μ := by simpa [hs] using hf μ
    exact ⟨mem_eigenspace_toPMap_iff.mp he,
      (hρ μ hs ((Submodule.ne_bot_iff _).mpr ⟨_, he, h0⟩)).trans (le_abs_self ρ)⟩
  have he : ∀ μ, f μ ∈ Module.End.eigenspace T μ := fun μ => by
    by_cases h : μ ∈ f.support
    · exact Module.End.mem_eigenspace_iff.mpr (hμ μ h).1
    · simp [Finsupp.notMem_support_iff.mp h]
  have hO := hT.orthogonalFamily_eigenspaces
  have h1 : ‖∑ μ ∈ f.support, f μ‖ ^ 2 = ∑ μ ∈ f.support, ‖f μ‖ ^ 2 :=
    hO.norm_sum (fun μ => ⟨f μ, he μ⟩) f.support
  have h2 : ‖∑ μ ∈ f.support, (μ - c) • f μ‖ ^ 2 =
      ∑ μ ∈ f.support, ‖(μ - c) • f μ‖ ^ 2 :=
    hO.norm_sum (fun μ => ⟨(μ - c) • f μ, Submodule.smul_mem _ _ (he μ)⟩) f.support
  have heq : T (f.sum fun _ x => x) - c • (f.sum fun _ x => x) =
      ∑ μ ∈ f.support, (μ - c) • f μ := by
    simp only [Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [(hμ μ h).1, sub_smul]
  rw [heq, Finsupp.sum]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [h2, mul_pow, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ h => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hμ μ h).2 2) (sq_nonneg _)

/-- An operator maps each of its spectral subspaces to itself. -/
theorem apply_mem_spectralSubspace {T : End ℝ S} {s : Set ℝ} {v : S}
    (hv : v ∈ spectralSubspace (T.toPMap ⊤) s) : T v ∈ spectralSubspace (T.toPMap ⊤) s := by
  have hle : spectralSubspace (T.toPMap ⊤) s ≤
      (spectralSubspace (T.toPMap ⊤) s).comap T := by
    refine iSup₂_le fun μ hμ w hw => ?_
    rw [Submodule.mem_comap, mem_eigenspace_toPMap_iff.mp hw]
    exact Submodule.smul_mem _ _ (eigenspace_le_spectralSubspace _ hμ hw)
  exact hle hv

namespace RegularOperator

variable {T T' : End ℝ S}

/-- The spectral subspace of a regular operator for a window is finite-dimensional. -/
theorem finiteDimensional_spectralSubspace (hT : RegularOperator T) (x y : ℝ) :
    FiniteDimensional ℝ (spectralSubspace (T.toPMap ⊤) (Set.Icc x y)) := by
  by_contra h
  obtain ⟨R, f, -, hf, hdist⟩ := exists_seq_norm_le_one_le_norm_sub h
  have hρ : ∀ μ ∈ Set.Icc x y, eigenspace (T.toPMap ⊤) μ ≠ ⊥ → |μ - 0| ≤ |x| + |y| := by
    intro μ hμ _
    rw [sub_zero, abs_le]
    exact ⟨by linarith [neg_abs_le x, hμ.1, abs_nonneg y],
      by linarith [le_abs_self y, hμ.2, abs_nonneg x]⟩
  obtain ⟨φ, hφ, hC⟩ := hT.exists_cauchySeq_subseq (max R ((|x| + |y|) * R)) (fun n => (f n : S))
    (fun n => (hf n).trans (le_max_left _ _)) fun n => by
      have h1 := norm_sub_smul_le_of_mem_spectralSubspace hT.isSymmetric hρ (f n).2
      rw [zero_smul, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (hf n) (by positivity))).trans (le_max_right _ _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hC 1 one_pos
  have h1 := hN (N + 1) N.le_succ
  rw [dist_eq_norm] at h1
  exact absurd h1 (not_lt.mpr (hdist (hφ.injective.ne N.succ_ne_self)))

/-- A minimiser of `‖T v - c • v‖` on the orthogonal complement of a window exists as an
eigenvector, so that its value exceeds the radius of the window. -/
theorem exists_lt_norm_sub_of_orthogonal (hT : RegularOperator T) (c r : ℝ) :
    ∃ m, r < m ∧ 0 ≤ m ∧
      ∀ v ∈ (spectralSubspace (T.toPMap ⊤) (Set.Icc (c - r) (c + r)))ᗮ,
        m * ‖v‖ ≤ ‖T v - c • v‖ := by
  set W := spectralSubspace (T.toPMap ⊤) (Set.Icc (c - r) (c + r)) with hW
  have := hT.finiteDimensional_spectralSubspace (c - r) (c + r)
  rcases eq_or_ne Wᗮ ⊥ with hb | hb
  · refine ⟨|r| + 1, by linarith [le_abs_self r], by positivity, fun v hv => ?_⟩
    rw [(Submodule.eq_bot_iff _).mp hb v hv]
    simp
  set A : End ℝ S := T - c • 1 with hA
  have hAv : ∀ v, A v = T v - c • v := fun v => by simp [hA]
  have hAsym : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫ := fun v w => by
    simp only [hAv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hT.isSymmetric v w]
  set K : Set ℝ := (fun v => ‖A v‖) '' {v | v ∈ Wᗮ ∧ ‖v‖ = 1} with hK
  have hKne : K.Nonempty := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hb
    exact ⟨_, ‖v‖⁻¹ • v, ⟨Submodule.smul_mem _ _ hv, norm_smul_inv_norm hv0⟩, rfl⟩
  have hKbdd : BddBelow K := ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _⟩
  set m := sInf K with hm
  have hm0 : 0 ≤ m := le_csInf hKne (by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg _)
  have hbound : ∀ v ∈ Wᗮ, m * ‖v‖ ≤ ‖A v‖ := fun v hv => by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hle : m ≤ ‖A (‖v‖⁻¹ • v)‖ :=
      csInf_le hKbdd ⟨_, ⟨Submodule.smul_mem _ _ hv, norm_smul_inv_norm hv0⟩, rfl⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul,
      le_div_iff₀ (norm_pos_iff.mpr hv0)] at hle
    exact hle
  refine ⟨m, ?_, hm0, fun v hv => by rw [← hAv]; exact hbound v hv⟩
  obtain ⟨g, -, hg, hgK⟩ := exists_seq_tendsto_sInf hKne hKbdd
  choose u hu hug using hgK
  have hu1 : ∀ n, ‖u n‖ = 1 := fun n => (hu n).2
  have hnA : Tendsto (fun n => ‖A (u n)‖) atTop (𝓝 m) := by
    simpa only [hug] using hg
  obtain ⟨C, hC⟩ := hnA.bddAbove_range
  obtain ⟨φ, hφ, hCau⟩ := hT.exists_cauchySeq_subseq (max 1 (C + |c|)) u
    (fun n => (hu1 n).le.trans (le_max_left _ _)) fun n => by
      have h1 : T (u n) = A (u n) + c • u n := by simp [hAv]
      rw [h1]
      refine le_trans ((norm_add_le _ _).trans ?_) (le_max_right _ _)
      rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]
      exact add_le_add (hC ⟨n, rfl⟩) le_rfl
  set w := u ∘ φ with hw
  have hwW : ∀ n, w n ∈ Wᗮ := fun n => (hu _).1
  have hwe : Tendsto (fun n => ‖A (w n)‖ ^ 2 - m ^ 2) atTop (𝓝 0) := by
    have h := ((hnA.comp hφ.tendsto_atTop).pow 2).sub_const (m ^ 2)
    rwa [sub_self] at h
  set e := fun n => ‖A (w n)‖ ^ 2 - m ^ 2 with he
  have hAcau : CauchySeq fun n => A (w n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hCau ⊢
    have h1 : Tendsto (fun p : ℕ × ℕ => √(2 * e p.1 + 2 * e p.2 + m ^ 2 * dist (w p.1) (w p.2) ^ 2))
        atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq] at hCau ⊢
      have := ((((hwe.comp tendsto_fst).const_mul 2).add ((hwe.comp tendsto_snd).const_mul 2)).add
        ((hCau.pow 2).const_mul (m ^ 2))).sqrt
      simpa using this
    refine squeeze_zero (fun p => dist_nonneg) (fun p => Real.le_sqrt_of_sq_le ?_) h1
    have hab := hbound _ (Submodule.add_mem _ (hwW p.1) (hwW p.2))
    have hp1 := parallelogram_law_with_norm ℝ (A (w p.1)) (A (w p.2))
    have hp2 := parallelogram_law_with_norm ℝ (w p.1) (w p.2)
    have hn1 : ‖w p.1‖ = 1 := hu1 _
    have hn2 : ‖w p.2‖ = 1 := hu1 _
    rw [map_add] at hab
    have hsq := pow_le_pow_left₀ (by positivity) hab 2
    simp only [he, dist_eq_norm, hn1, hn2] at hp2 ⊢
    nlinarith [hp1, hp2, hsq]
  have hweak : ∀ z, Tendsto (fun n => ⟪A (w n) + m • w n, A z - m • z⟫) atTop (𝓝 0) := by
    intro z
    obtain ⟨p, hp, q, hq, rfl⟩ := W.exists_add_mem_mem_orthogonal z
    have hp' : A p - m • p ∈ W := by
      rw [hAv]
      exact sub_mem (sub_mem (apply_mem_spectralSubspace hp) (Submodule.smul_mem _ _ hp))
        (Submodule.smul_mem _ _ hp)
    have hzero : ∀ n, ⟪A (w n) + m • w n, A (p + q) - m • (p + q)⟫ =
        ⟪A (w n), A q⟫ - m ^ 2 * ⟪w n, q⟫ := by
      intro n
      have hpp : ⟪A (w n) + m • w n, A p - m • p⟫ = 0 := by
        have hAW : A (w n) + m • w n ∈ Wᗮ := by
          refine (Submodule.mem_orthogonal W _).mpr fun d hd => ?_
          have hAd : A d ∈ W := by
            rw [hAv]
            exact sub_mem (apply_mem_spectralSubspace hd) (Submodule.smul_mem _ _ hd)
          rw [inner_add_right, ← hAsym, real_inner_smul_right,
            (Submodule.mem_orthogonal W _).mp (hwW n) _ hAd,
            (Submodule.mem_orthogonal W _).mp (hwW n) _ hd]
          simp
        exact Submodule.inner_left_of_mem_orthogonal hp' hAW
      have hsplit : A (p + q) - m • (p + q) = (A p - m • p) + (A q - m • q) := by
        rw [map_add, smul_add]; abel
      rw [hsplit, inner_add_right, hpp, zero_add]
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hAsym (w n) q]
      ring
    simp only [hzero]
    have hdisc : ∀ n, (⟪A (w n), A q⟫ - m ^ 2 * ⟪w n, q⟫) ^ 2 ≤
        e n * (‖A q‖ ^ 2 - m ^ 2 * ‖q‖ ^ 2) := by
      intro n
      have hn1 : ‖w n‖ = 1 := hu1 _
      have hd := discrim_le_zero (a := ‖A q‖ ^ 2 - m ^ 2 * ‖q‖ ^ 2)
        (b := 2 * (⟪A (w n), A q⟫ - m ^ 2 * ⟪w n, q⟫)) (c := e n) fun s => by
        have h1 := pow_le_pow_left₀ (by positivity)
          (hbound _ (Submodule.add_mem _ (hwW n) (Submodule.smul_mem _ s hq))) 2
        rw [map_add, map_smul, mul_pow, norm_add_sq_real, norm_add_sq_real] at h1
        simp only [norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs, hn1] at h1
        simp only [he]
        nlinarith [h1]
      rw [discrim] at hd
      nlinarith [hd]
    refine squeeze_zero_norm (a := fun n => √(e n * (‖A q‖ ^ 2 - m ^ 2 * ‖q‖ ^ 2)))
      (fun n => Real.le_sqrt_of_sq_le ?_) ?_
    · rw [Real.norm_eq_abs, sq_abs]
      exact hdisc n
    · simpa using (hwe.mul_const (‖A q‖ ^ 2 - m ^ 2 * ‖q‖ ^ 2)).sqrt
  have hker : ∀ {a : S} {k : ℝ}, (∀ z, ⟪a, A z - k • z⟫ = 0) → A a = k • a := by
    intro a k h
    refine sub_eq_zero.mp (ext_inner_right ℝ fun z => ?_)
    rw [inner_zero_left, ← h z]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hAsym a z]
  have hout : ∀ {a : S} {k : ℝ}, a ∈ Wᗮ → a ≠ 0 → A a = k • a →
      c + k ∉ Set.Icc (c - r) (c + r) := by
    intro a k haW ha0 hk hmem
    have haw : a ∈ W := eigenspace_le_spectralSubspace _ hmem
      (mem_eigenspace_toPMap_iff.mpr (by rw [add_smul, ← hk, hAv]; abel))
    exact ha0 (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal haw haW))
  have hlim : ∀ {f : ℕ → S} {a : S}, Tendsto f atTop (𝓝 a) → (∀ n, f n ∈ Wᗮ) → a ∈ Wᗮ :=
    fun hf h => W.isClosed_orthogonal.mem_of_tendsto hf (Eventually.of_forall h)
  obtain ⟨a, ha⟩ := hT.exists_tendsto (c + m) _ (hAcau.add ((uniformContinuous_const_smul m).comp_cauchySeq hCau)) fun z => by
    have hz : T z - (c + m) • z = A z - m • z := by rw [hAv, add_smul]; abel
    simpa only [hz, Pi.add_apply, Function.comp_apply] using hweak z
  have haW : a ∈ Wᗮ := hlim ha fun n => by
    refine (Submodule.mem_orthogonal W _).mpr fun d hd => ?_
    have hAd : A d ∈ W := by
      rw [hAv]
      exact sub_mem (apply_mem_spectralSubspace hd) (Submodule.smul_mem _ _ hd)
    show ⟪d, A (w n) + m • w n⟫ = 0
    rw [inner_add_right, ← hAsym, real_inner_smul_right,
      (Submodule.mem_orthogonal W _).mp (hwW n) _ hAd,
      (Submodule.mem_orthogonal W _).mp (hwW n) _ hd]
    simp
  by_cases ha0 : a = 0
  · subst ha0
    have hv : ∀ z, Tendsto (fun n => ⟪w n, T z - (c - m) • z⟫) atTop (𝓝 0) := by
      intro z
      have h1 : Tendsto (fun n => ⟪A (w n) + m • w n, z⟫) atTop (𝓝 0) := by
        simpa using ha.inner (tendsto_const_nhds (x := z))
      refine h1.congr fun n => ?_
      rw [inner_add_left, hAsym, real_inner_smul_left, ← real_inner_smul_right, ← inner_add_right,
        hAv, sub_smul]
      congr 1
      abel
    obtain ⟨v, hv'⟩ := hT.exists_tendsto (c - m) _ hCau hv
    have hv1 : ‖v‖ = 1 := tendsto_nhds_unique hv'.norm
      (by simpa only [hw, Function.comp_apply, hu1] using tendsto_const_nhds)
    have hvk : A v = (-m) • v := hker fun z => by
      refine tendsto_nhds_unique (hv'.inner (tendsto_const_nhds (x := A z - (-m) • z))) ?_
      have hz : T z - (c - m) • z = A z - (-m) • z := by rw [hAv, sub_smul, neg_smul]; abel
      simpa only [hz] using hv z
    have hno := hout (hlim hv' hwW) (fun h => by simp [h] at hv1) hvk
    by_contra hcon
    exact hno ⟨by linarith, by linarith⟩
  · have hak : A a = m • a := hker fun z =>
      tendsto_nhds_unique (ha.inner tendsto_const_nhds) (hweak z)
    have hno := hout haW ha0 hak
    by_contra hcon
    exact hno ⟨by linarith, by linarith⟩

/-- Away from its eigenvalues a regular operator is bounded below. -/
theorem exists_pos_le_norm_sub (hT : RegularOperator T) {x : ℝ}
    (hx : eigenspace (T.toPMap ⊤) x = ⊥) :
    ∃ m, 0 < m ∧ ∀ v, m * ‖v‖ ≤ ‖T v - x • v‖ := by
  obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal x 0
  refine ⟨m, hm, fun v => hb v ?_⟩
  have h : spectralSubspace (T.toPMap ⊤) (Set.Icc (x - 0) (x + 0)) = ⊥ := by
    simp [spectralSubspace, hx]
  rw [h, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- A number that is not an eigenvalue of a regular operator is not one of the symmetric operators
near it in the sense of relative bounds. -/
theorem exists_pos_eigenspace_eq_bot (hT : RegularOperator T) {x : ℝ}
    (hx : eigenspace (T.toPMap ⊤) x = ⊥) :
    ∃ ε, 0 < ε ∧ ∀ T' : End ℝ S, (∀ v, ‖T' v - T v‖ ≤ ε * (‖v‖ + ‖T v‖)) →
      eigenspace (T'.toPMap ⊤) x = ⊥ := by
  obtain ⟨m, hm, hb⟩ := hT.exists_pos_le_norm_sub hx
  have hD : 0 < m + |x| + 1 := by positivity
  refine ⟨m / (2 * (m + |x| + 1)), by positivity, fun T' hd => ?_⟩
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have h1 : ‖T v - x • v‖ ≤ m / (2 * (m + |x| + 1)) * (‖v‖ + ‖T v‖) := by
    have h := hd v
    rwa [mem_eigenspace_toPMap_iff.mp hv, norm_sub_rev] at h
  have h2 : ‖T v‖ ≤ ‖T v - x • v‖ + |x| * ‖v‖ := by
    simpa [norm_smul] using norm_le_norm_sub_add (T v) (x • v)
  have h3 := hb v
  by_contra hv0
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hm.le, mul_le_mul_of_nonneg_left h3 (hD.le),
    abs_nonneg x, mul_pos hm hn, norm_nonneg (T v - x • v)]

/-- **Stability of the count in a window.** If the ends of a window are not eigenvalues of a
regular operator, then every regular operator that is relatively close to it has as many
eigenvalues in the window. -/
theorem exists_pos_eigenCount_eq (hT : RegularOperator T) {x y : ℝ}
    (hx : eigenspace (T.toPMap ⊤) x = ⊥) (hy : eigenspace (T.toPMap ⊤) y = ⊥) :
    ∃ ε, 0 < ε ∧ ∀ T' : End ℝ S, RegularOperator T' →
      (∀ v, ‖T' v - T v‖ ≤ ε * (‖v‖ + ‖T v‖)) →
      eigenCount (T'.toPMap ⊤) (Set.Icc x y) = eigenCount (T.toPMap ⊤) (Set.Icc x y) := by
  rcases lt_or_ge y x with hxy | hxy
  · refine ⟨1, one_pos, fun T' _ _ => ?_⟩
    have h : ∀ U : End ℝ S, eigenCount (U.toPMap ⊤) (Set.Icc x y) = 0 := fun U => by
      rw [eigenCount, spectralSubspace, Set.Icc_eq_empty (not_le.mpr hxy), iSup_emptyset,
        finrank_bot]
    rw [h, h]
  rcases hxy.eq_or_lt with rfl | hlt
  · obtain ⟨ε, hε, h⟩ := hT.exists_pos_eigenspace_eq_bot hx
    refine ⟨ε, hε, fun T' _ hd => ?_⟩
    rw [eigenCount, eigenCount, spectralSubspace, spectralSubspace, Set.Icc_self, iSup_singleton,
      iSup_singleton, h T' hd, hx]
  obtain ⟨c, r, hcr, hr, rfl, rfl⟩ : ∃ c r, c = (x + y) / 2 ∧ 0 < r ∧ x = c - r ∧ y = c + r :=
    ⟨(x + y) / 2, (y - x) / 2, rfl, by linarith, by ring, by ring⟩
  clear hcr hlt hxy
  have := hT.finiteDimensional_spectralSubspace (c - r) (c + r)
  set W := spectralSubspace (T.toPMap ⊤) (Set.Icc (c - r) (c + r)) with hW
  have hF := finite_setOf_eigenspace_ne_bot (T.toPMap ⊤) (Set.Icc (c - r) (c + r))
  obtain ⟨ρ, hρ0, hρr, hρ⟩ : ∃ ρ, 0 ≤ ρ ∧ ρ < r ∧
      ∀ μ ∈ Set.Icc (c - r) (c + r), eigenspace (T.toPMap ⊤) μ ≠ ⊥ → |μ - c| ≤ ρ := by
    obtain ⟨μ₀, hμ₀, hmax⟩ := Finset.exists_max_image (insert c hF.toFinset) (fun μ => |μ - c|)
      (Finset.insert_nonempty _ _)
    refine ⟨|μ₀ - c|, abs_nonneg _, ?_, fun μ hμ hne =>
      hmax μ (Finset.mem_insert_of_mem (hF.mem_toFinset.mpr ⟨hμ, hne⟩))⟩
    rcases Finset.mem_insert.mp hμ₀ with rfl | h
    · simpa using hr
    · obtain ⟨⟨h1, h2⟩, hne⟩ := hF.mem_toFinset.mp h
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · rcases h1.eq_or_lt with rfl | h1
        · exact absurd hx hne
        · linarith
      · rcases h2.eq_or_lt with rfl | h2
        · exact absurd hy hne
        · linarith
  obtain ⟨m, hm, hm0, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal c r
  set D := 2 + |c| + m with hD
  have hDpos : 0 < D := by positivity
  refine ⟨min (r - ρ) (m - r) / (2 * D), div_pos (lt_min (by linarith) (by linarith))
    (by positivity), fun T' hT' hd => ?_⟩
  set ε := min (r - ρ) (m - r) / (2 * D) with hε
  have hε0 : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) (by positivity)
  have hεD : 2 * ε * D ≤ r - ρ ∧ 2 * ε * D ≤ m - r := by
    have h : 2 * ε * D = min (r - ρ) (m - r) := by rw [hε]; field_simp
    exact ⟨h ▸ min_le_left _ _, h ▸ min_le_right _ _⟩
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε, div_le_iff₀ (by positivity)]
    nlinarith [min_le_right (r - ρ) (m - r), abs_nonneg c]
  have hTv : ∀ v, ‖T v‖ ≤ ‖T v - c • v‖ + |c| * ‖v‖ := fun v => by
    simpa [norm_smul] using norm_le_norm_sub_add (T v) (c • v)
  have hd' : ∀ v, ‖(T' v - c • v) - (T v - c • v)‖ ≤
      ε * ((1 + |c|) * ‖v‖ + ‖T v - c • v‖) := fun v => by
    rw [sub_sub_sub_cancel_right]
    exact (hd v).trans (mul_le_mul_of_nonneg_left (by linarith [hTv v]) hε0.le)
  have := hT'.finiteDimensional_spectralSubspace (c - r) (c + r)
  set W' := spectralSubspace (T'.toPMap ⊤) (Set.Icc (c - r) (c + r)) with hW'
  have hle : ∀ v ∈ W', v ∈ Wᗮ → v = 0 := fun v hv hvo => by
    by_contra hv0
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 := norm_sub_smul_le_of_mem_spectralSubspace hT'.isSymmetric (c := c) (ρ := r)
      (fun μ hμ _ => abs_le.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩) hv
    rw [abs_of_pos hr] at h1
    have h2 := hb v hvo
    have h3 := norm_sub_norm_le (T v - c • v) (T' v - c • v)
    have h4 := hd' v
    rw [norm_sub_rev] at h4
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - ε by linarith), mul_pos hε0 hn,
      mul_le_mul_of_nonneg_right hεD.2 hn.le, mul_pos (sub_pos.mpr hm) hn, abs_nonneg c]
  have hge : ∀ v ∈ W, v ∈ W'ᗮ → v = 0 := fun v hv hvo => by
    by_contra hv0
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨m', hm', -, hb'⟩ := hT'.exists_lt_norm_sub_of_orthogonal c r
    have h1 := norm_sub_smul_le_of_mem_spectralSubspace hT.isSymmetric hρ hv
    rw [abs_of_nonneg hρ0] at h1
    have h2 := hb' v hvo
    have h3 := norm_sub_norm_le (T' v - c • v) (T v - c • v)
    have h4 := hd' v
    nlinarith [mul_lt_mul_of_pos_right hm' hn, mul_le_mul_of_nonneg_left h1 hε0.le,
      mul_le_mul_of_nonneg_right hεD.1 hn.le, mul_pos hε0 hn, abs_nonneg c,
      mul_le_mul_of_nonneg_left (show ρ ≤ m by linarith) (mul_pos hε0 hn).le]
  exact le_antisymm (finrank_le_of_forall_mem_orthogonal_eq_zero hle).2
    (finrank_le_of_forall_mem_orthogonal_eq_zero hge).2

end RegularOperator

end SpectralFlow

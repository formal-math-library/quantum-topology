import Canon.Other.Proofs.Lemmas.Analysis.Jet.Identity
import Canon.Other.Proofs.Lemmas.Analysis.SimplePole.Inverse
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.ComplexIdentities
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.LeftConjugator

/-!
# The left-bracketed solution at a complex parameter

The value at an ordered configuration of the left-bracketed solution of `z` times a family of
chords is defined, invertible and holomorphic at every `z` at which no sum of the chords between
two disjoint sets of points is resonant. Its jet at zero is the value for the nilpotent family of
jets.

## Main definitions

* `Canon.NilpotentODE.separatedDomain`: the parameters at which no such sum is resonant.

## Main results

* `Canon.NilpotentODE.jet_leftConjugator`: the jet at zero.
-/

noncomputable section

open Set Filter Topology NormedSpace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (map_merge merge merge_of_ne)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

section Linear

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] (L : 𝔸 →ₗ[ℂ] 𝔹)

/-- A linear map commutes with the Taylor coefficients of the regular part of a pair. -/
theorem map_pairCoeff (i : Fin n) (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (p : Fin n → ℝ) (j : ℕ) :
    pairCoeff i (fun a b => L (T a b)) p j = L (pairCoeff i T p j) := by
  simp only [pairCoeff, crossSum, LinearMap.map_smul_of_tower, map_sum, apply_ite L, map_zero]

end Linear

/-- Near zero the first pair of an ordered configuration lies in a disc where the series of its
regular part converges. -/
theorem exists_leftPair_bound (T : Fin (n + 2) → Fin (n + 2) → 𝔸) {x : Fin (n + 2) → ℝ}
    (hx : x ∈ orderedConfigs (n + 2)) :
    ∃ ρ M, |x 1 - x 0| < ρ ∧ ∀ j, ‖pairCoeff 0 T (leftCentre x) j‖ * ρ ^ j ≤ M := by
  have h01 : 0 ≤ x 1 - x 0 := sub_nonneg.2 (hx (by simp : (0 : Fin (n + 2)) < 1)).le
  have hm : splitPair 0 (leftCentre x) (x 1 - x 0) ∈
      clusterDomain (0 : Fin (n + 1)).predAbove := by
    rw [splitPair_leftCentre]
    exact orderedConfigs_subset_clusterDomain (Fin.predAbove_right_monotone _) hx
  obtain ⟨ρ, hρ, ⟨M, hM⟩, -, -⟩ :=
    exists_pairCoeff_radius (T := T) 0 (leftCentre_mem hx) h01 hm
  exact ⟨ρ, M, by rwa [abs_of_nonneg h01], hM⟩

/-- The parameters at which no sum of chords between two disjoint sets of points is resonant. -/
def separatedDomain (T : Fin n → Fin n → 𝔸) : Set ℂ :=
  ⋂ p : {p : Finset (Fin n) × Finset (Fin n) // Disjoint p.1 p.2},
    SimplePole.nonResonantSet (∑ a ∈ p.1.1, ∑ b ∈ p.1.2, T a b)

/-- A parameter of the domain is one for every merged family. -/
theorem separatedDomain_subset_merge (T : Fin n → Fin n → 𝔸) {m : ℕ} (f : Fin n → Fin m) :
    separatedDomain T ⊆ separatedDomain (merge f T) := by
  rintro z hz
  refine mem_iInter.2 fun ⟨(S, S'), hd⟩ => ?_
  have hsum : ∑ a ∈ S, ∑ b ∈ S', merge f T a b =
      ∑ k with f k ∈ S, ∑ l with f l ∈ S', T k l := by
    have key : ∀ (U : Finset (Fin m)) (F : Fin n → 𝔸),
        ∑ p ∈ U, ∑ k with f k = p, F k = ∑ k with f k ∈ U, F k := fun U F => by
      rw [← Finset.sum_biUnion fun p _ q _ hpq => Finset.disjoint_filter.2 fun k _ h h' =>
        hpq (h.symm.trans h')]
      exact Finset.sum_congr (Finset.ext fun k => by simp) fun _ _ => rfl
    rw [← key S]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_congr rfl fun b hb => merge_of_ne f T (a := a) (b := b) fun h =>
      Finset.disjoint_left.1 hd ha (h ▸ hb), Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => key S' (T k)
  show z ∈ SimplePole.nonResonantSet (∑ a ∈ S, ∑ b ∈ S', merge f T a b)
  rw [hsum]
  exact mem_iInter.1 hz
    ⟨(Finset.univ.filter fun k => f k ∈ S, Finset.univ.filter fun l => f l ∈ S'),
      Finset.disjoint_filter.2 fun _ _ h h' => Finset.disjoint_left.1 hd h h'⟩

/-- A parameter of the domain is one of non-resonance for the first pair. -/
theorem separatedDomain_subset_pairChord (T : Fin (n + 2) → Fin (n + 2) → 𝔸) :
    separatedDomain T ⊆ SimplePole.nonResonantSet (pairChord 0 T) := fun z hz => by
  simpa [pairChord] using mem_iInter.1 hz ⟨({(0 : Fin (n + 1)).castSucc}, {(0 : Fin (n + 1)).succ}),
    by simp⟩

variable [CompleteSpace 𝔸]

/-- The domain is open. -/
theorem isOpen_separatedDomain (T : Fin n → Fin n → 𝔸) : IsOpen (separatedDomain T) :=
  isOpen_iInter_of_finite fun _ => SimplePole.isOpen_nonResonantSet _

/-- Zero lies in the domain. -/
theorem zero_mem_separatedDomain (T : Fin n → Fin n → 𝔸) : (0 : ℂ) ∈ separatedDomain T :=
  mem_iInter.2 fun _ => SimplePole.zero_mem_nonResonantSet _

omit [CompleteSpace 𝔸] in
/-- The product at multiples of a family, one factor at a time. -/
theorem leftConjugator_succ_smul (T : Fin (n + 2) → Fin (n + 2) → 𝔸) (x : Fin (n + 2) → ℝ)
    (z : ℂ) : leftConjugator (n + 1) (fun a b => z • T a b) x =
      SimplePole.solution (z • pairChord 0 T) (fun j => z • pairCoeff 0 T (leftCentre x) j)
          (x 1 - x 0) *
        leftConjugator n (fun a b => z • merge (0 : Fin (n + 1)).predAbove T a b)
          (leftCentre x) := by
  have h₁ := map_merge (LinearMap.lsmul ℂ 𝔸 z) (0 : Fin (n + 1)).predAbove T
  have h₂ : pairCoeff 0 (fun a b => z • T a b) (leftCentre x) =
      fun j => z • pairCoeff 0 T (leftCentre x) j :=
    funext (map_pairCoeff (LinearMap.lsmul ℂ 𝔸 z) 0 T (leftCentre x))
  simp only [LinearMap.lsmul_apply] at h₁
  rw [leftConjugator, h₁, h₂]

/-- On its domain the product is invertible. -/
theorem isUnit_leftConjugator_smul :
    ∀ {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → 𝔸) {x : Fin (n + 1) → ℝ},
      x ∈ orderedConfigs (n + 1) → ∀ {z : ℂ}, z ∈ separatedDomain T →
        IsUnit (leftConjugator n (fun a b => z • T a b) x)
  | 0, _, _, _, _, _ => isUnit_one
  | n + 1, T, x, hx, z, hz => by
    obtain ⟨ρ, M, hρ, hM⟩ := exists_leftPair_bound T hx
    rw [leftConjugator_succ_smul]
    exact (SimplePole.isUnit_solution (C := z • pairChord 0 T)
      (separatedDomain_subset_pairChord T hz) (M := ‖z‖ * M) (fun j => by
        rw [norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM j) (norm_nonneg z)) hρ).mul
      (isUnit_leftConjugator_smul _ (leftCentre_mem hx) (separatedDomain_subset_merge T _ hz))

/-- The solution at multiples of an equation is holomorphic where the residue is
non-resonant. -/
theorem differentiableOn_smul_solution (C : 𝔸) {r : ℕ → 𝔸} {ρ M : ℝ}
    (hr : ∀ j, ‖r j‖ * ρ ^ j ≤ M) {t : ℝ} (ht : |t| < ρ) :
    DifferentiableOn ℂ (fun z : ℂ => SimplePole.solution (z • C) (fun j => z • r j) t)
      (SimplePole.nonResonantSet C) := by
  refine DifferentiableOn.mul (SimplePole.differentiableOn_holomorphicPart
    (SimplePole.isOpen_nonResonantSet C) (differentiableOn_id.smul_const C)
    (fun j => differentiableOn_id.smul_const (r j)) (fun _ h => h)
    (fun z _ => ⟨(‖z‖ + 1) * M, ?_⟩) (by simpa using ht)) ?_
  · filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw j
    rw [norm_smul, mul_assoc]
    refine mul_le_mul ?_ (hr j) (mul_nonneg (norm_nonneg _)
      (pow_nonneg ((abs_nonneg t).trans ht.le) _)) (by positivity)
    show ‖w‖ ≤ ‖z‖ + 1
    linarith [norm_le_norm_add_norm_sub' w z, mem_ball_iff_norm.1 hw]
  · have h : (fun z : ℂ => logExp (z • C) t) = fun z => exp (z • ((Real.log t : ℂ) • C)) :=
      funext fun z => by rw [logExp, smul_comm]
    simp only [h]
    exact (SimplePole.differentiable_exp_smul _).differentiableOn

/-- On its domain the product is holomorphic. -/
theorem differentiableOn_leftConjugator_smul :
    ∀ {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → 𝔸) {x : Fin (n + 1) → ℝ},
      x ∈ orderedConfigs (n + 1) →
        DifferentiableOn ℂ (fun z : ℂ => leftConjugator n (fun a b => z • T a b) x)
          (separatedDomain T)
  | 0, _, _, _ => differentiableOn_const _
  | n + 1, T, x, hx => by
    obtain ⟨ρ, M, hρ, hM⟩ := exists_leftPair_bound T hx
    simp only [leftConjugator_succ_smul]
    exact ((differentiableOn_smul_solution _ hM hρ).mono
      (separatedDomain_subset_pairChord T)).mul
      ((differentiableOn_leftConjugator_smul _ (leftCentre_mem hx)).mono
        (separatedDomain_subset_merge T _))

/-- The product is analytic at zero in the parameter. -/
theorem analyticAt_leftConjugator_smul (T : Fin (n + 1) → Fin (n + 1) → 𝔸)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ orderedConfigs (n + 1)) :
    AnalyticAt ℂ (fun z : ℂ => leftConjugator n (fun a b => z • T a b) x) 0 :=
  (differentiableOn_leftConjugator_smul T hx).analyticAt
    ((isOpen_separatedDomain T).mem_nhds (zero_mem_separatedDomain T))

/-- The jet at zero of the product at multiples of a family is the product for the nilpotent
family of the jets. -/
theorem jet_leftConjugator (N : ℕ) :
    ∀ {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → 𝔸) {x : Fin (n + 1) → ℝ},
      x ∈ orderedConfigs (n + 1) →
        Jet.jet N (fun z : ℂ => leftConjugator n (fun a b => z • T a b) x) =
          leftConjugator n (fun a b => Jet.shift N (T a b)) x
  | 0, _, _, _ => Jet.jet_one N
  | n + 1, T, x, hx => by
    obtain ⟨ρ, M, hρ, hM⟩ := exists_leftPair_bound T hx
    set L : 𝔸 →ₗ[ℂ] Matrix (Fin N) (Fin N) 𝔸 :=
      ⟨⟨Jet.shift N, Jet.shift_add⟩, fun c y => Jet.shift_smul c y⟩
    have h₁ : merge (0 : Fin (n + 1)).predAbove (fun a b => Jet.shift N (T a b)) =
        fun a b => Jet.shift N (merge (0 : Fin (n + 1)).predAbove T a b) := map_merge L _ T
    have h₂ : pairCoeff 0 (fun a b => Jet.shift N (T a b)) (leftCentre x) =
        fun j => Jet.shift N (pairCoeff 0 T (leftCentre x) j) :=
      funext (map_pairCoeff L 0 T (leftCentre x))
    simp only [leftConjugator_succ_smul]
    rw [leftConjugator, h₁, h₂, Jet.jet_mul
      (((differentiableOn_smul_solution _ hM hρ).mono Subset.rfl).analyticAt
        ((SimplePole.isOpen_nonResonantSet _).mem_nhds (SimplePole.zero_mem_nonResonantSet _)))
      (analyticAt_leftConjugator_smul _ (leftCentre_mem hx)),
      SimplePole.jet_smul_solution _ hM hρ, jet_leftConjugator N _ (leftCentre_mem hx)]

end Canon.NilpotentODE

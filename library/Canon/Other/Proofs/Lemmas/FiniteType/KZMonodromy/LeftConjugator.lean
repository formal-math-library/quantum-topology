import Canon.Other.Proofs.Lemmas.Analysis.SimplePole.Nilpotent
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.Collapse
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.HalfTurnTransport

/-!
# The value of the left-bracketed solution

The solution normalised by collapsing the first two points again and again is, at any ordered
configuration, a product of normalised solutions of equations in one variable: the distance of the
first two points, then that of their centre and the next point, and so on. Each factor is a power
series times a power, so it makes sense at every non-resonant complex parameter.

## Main definitions

* `Canon.NilpotentODE.pairCoeff`: the Taylor coefficients of the regular part of a pair.
* `Canon.NilpotentODE.leftConjugator`: the product.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

open IsInfinitesimalBraidFamily (merge merge_mem merge_isInfinitesimalBraidFamily)

variable {n : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {T : Fin (n + 1) → Fin (n + 1) → 𝔸}

/-- The Taylor coefficients in the distance of the pair of its regular part about centres `p`. -/
def pairCoeff (i : Fin n) (T : Fin (n + 1) → Fin (n + 1) → 𝔸) (p : Fin n → ℝ) (j : ℕ) : 𝔸 :=
  crossSum i.predAbove T fun a b => dlogSub (p ∘ i.predAbove) a b (splitDir i) *
    (-dlogSub (p ∘ i.predAbove) a b (splitDir i)) ^ j

/-- Cross sums of convergent series converge. -/
theorem hasSum_crossSum {m : ℕ} {f : Fin n → Fin m} {T : Fin n → Fin n → 𝔸} {ι : Type*}
    {c : ι → Fin n → Fin n → ℝ} {C : Fin n → Fin n → ℝ}
    (h : ∀ a b, f a ≠ f b → HasSum (fun j => c j a b) (C a b)) :
    HasSum (fun j => crossSum f T (c j)) (crossSum f T C) := by
  refine HasSum.const_smul _ (hasSum_sum fun a _ => hasSum_sum fun b _ => ?_)
  split_ifs with hab
  · exact hasSum_zero
  · exact (h a b hab).smul_const _

/-- Cross sums are linear in their coefficients. -/
theorem smul_crossSum {m : ℕ} (f : Fin n → Fin m) (T : Fin n → Fin n → 𝔸) (r : ℝ)
    (c : Fin n → Fin n → ℝ) : r • crossSum f T c = crossSum f T fun a b => r * c a b := by
  simp only [crossSum]
  rw [smul_comm r, Finset.smul_sum (r := r)]
  simp only [Finset.smul_sum, smul_ite, smul_zero, smul_smul]

/-- If a pair configuration is in the cluster domain, the opening is small against the gaps. -/
theorem abs_mul_lt_of_mem_clusterDomain {i : Fin n} {p : Fin n → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hm : splitPair i p w ∈ clusterDomain i.predAbove) {a b : Fin (n + 1)}
    (hab : i.predAbove a ≠ i.predAbove b) :
    |splitDir i a - splitDir i b| * w < |p (i.predAbove a) - p (i.predAbove b)| := by
  wlog h : i.predAbove a < i.predAbove b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (p _)]
    exact this hab.symm (lt_of_le_of_ne (le_of_not_gt h) hab.symm)
  have h₁ := hm a b h
  have h₂ := hm (pairSwap i a) (pairSwap i b) (by rwa [predAbove_pairSwap, predAbove_pairSwap])
  simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    predAbove_pairSwap, splitDir_pairSwap] at h₁ h₂
  rw [← abs_of_nonneg hw, ← abs_mul, abs_lt]
  have h₃ : p (i.predAbove a) - p (i.predAbove b) < 0 := by linarith
  rw [abs_of_neg h₃]
  constructor <;> linarith

/-- The Taylor series has radius beyond every distance at which the pair is in the cluster domain:
there it is bounded and sums to the regular part. -/
theorem exists_pairCoeff_radius (i : Fin n) {p : Fin n → ℝ} (hp : p ∈ orderedConfigs n) {w : ℝ}
    (hw : 0 ≤ w) (hm : splitPair i p w ∈ clusterDomain i.predAbove) :
    ∃ ρ > w, (∃ M, ∀ j, ‖pairCoeff i T p j‖ * ρ ^ j ≤ M) ∧
      (∀ u ∈ Ico 0 ρ, splitPair i p u ∈ clusterDomain i.predAbove) ∧
      ∀ u ∈ Ico 0 ρ, SimplePole.regularPart (pairCoeff i T p) u = pairRegular i T p u := by
  have hev : ∀ᶠ ρ in 𝓝 w, ∀ a b, i.predAbove a ≠ i.predAbove b →
      |splitDir i a - splitDir i b| * ρ < |p (i.predAbove a) - p (i.predAbove b)| := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : i.predAbove a = i.predAbove b
    · exact Eventually.of_forall fun _ h => absurd hab h
    · filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
        (eventually_lt_nhds (abs_mul_lt_of_mem_clusterDomain hw hm hab))] with ρ hρ _
      exact hρ
  obtain ⟨ρ, hρ, hwρ⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi w))).and self_mem_nhdsWithin).exists
  have hwρ : w < ρ := hwρ
  set q := fun a b => dlogSub (p ∘ i.predAbove) a b (splitDir i)
  have hq : ∀ a b, i.predAbove a ≠ i.predAbove b → ∀ u, |u| ≤ ρ → |-(q a b * u)| < 1 :=
    fun a b hab u hu => by
      have hd : 0 < |p (i.predAbove a) - p (i.predAbove b)| :=
        abs_pos.2 (sub_ne_zero.2 (hp.injective.ne hab))
      simp only [q, dlogSub, Function.comp_apply, abs_neg, abs_mul, abs_div, div_mul_eq_mul_div]
      rw [div_lt_one hd]
      exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_lt (hρ a b hab)
  have hsum : ∀ u, |u| ≤ ρ → HasSum (fun j => u ^ j • pairCoeff i T p j)
      (crossSum i.predAbove T fun a b => q a b * (1 - -(q a b * u))⁻¹) := fun u hu => by
    simp only [pairCoeff, smul_crossSum]
    refine hasSum_crossSum fun a b hab => ?_
    have e : (fun j => u ^ j * (q a b * (-q a b) ^ j)) =
        fun j => q a b * (-(q a b * u)) ^ j := funext fun j => by
      rw [← neg_mul, mul_pow]
      ring
    rw [show (fun j => u ^ j * (dlogSub (p ∘ i.predAbove) a b (splitDir i) *
      (-dlogSub (p ∘ i.predAbove) a b (splitDir i)) ^ j)) = _ from e]
    exact (hasSum_geometric_of_abs_lt_one (hq a b hab u hu)).mul_left (q a b)
  refine ⟨ρ, hwρ, ?_, fun u hu a b hab => ?_, fun u hu => ?_⟩
  · obtain ⟨M, hM⟩ := (hsum ρ (abs_of_pos (hw.trans_lt hwρ)).le).summable.tendsto_atTop_zero.norm
      |>.bddAbove_range
    refine ⟨M, fun j => le_of_eq_of_le ?_ (hM ⟨j, rfl⟩)⟩
    show _ = ‖ρ ^ j • pairCoeff i T p j‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hw.trans hwρ.le) _), mul_comm]
  · have h₁ : p (i.predAbove a) < p (i.predAbove b) := hp hab
    have h₂ : |(splitDir i a - splitDir i b) * u| < p (i.predAbove b) - p (i.predAbove a) := by
      rw [abs_mul, abs_of_nonneg hu.1]
      refine (mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg _)).trans_lt ?_
      simpa [abs_of_neg (sub_neg.2 h₁)] using hρ a b hab.ne
    simp only [splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    linarith [(abs_lt.1 h₂).2]
  · rw [SimplePole.regularPart, pairRegular, crossForm]
    refine HasSum.tsum_eq ?_
    have h := hsum u (by rw [abs_of_nonneg hu.1]; exact hu.2.le)
    simp only [← Complex.ofReal_pow, Complex.coe_smul]
    convert h using 1
    simp only [crossSum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · rfl
    congr 1
    have hne : p (i.predAbove a) - p (i.predAbove b) ≠ 0 := sub_ne_zero.2 (hp.injective.ne hab)
    simp only [q, dlogSub, splitPair, Pi.add_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, sub_neg_eq_add]
    field_simp
    ring_nf

/-- The configuration with the first two points replaced by their midpoint. -/
def leftCentre (x : Fin (n + 2) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if k = 0 then (x 0 + x 1) / 2 else x k.succ

/-- A configuration is its first pair about the midpoint. -/
theorem splitPair_leftCentre (x : Fin (n + 2) → ℝ) :
    splitPair 0 (leftCentre x) (x 1 - x 0) = x := by
  funext k
  simp only [splitPair, leftCentre, Pi.add_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    splitDir_val, Fin.ext_iff, predAbove_val]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · simp; ring
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · simp; ring
  · simp [Fin.val_succ]

/-- The midpoint of the first pair stays left of the other points. -/
theorem leftCentre_mem {x : Fin (n + 2) → ℝ} (hx : x ∈ orderedConfigs (n + 2)) :
    leftCentre x ∈ orderedConfigs (n + 1) := by
  intro a b hab
  have hb : b ≠ 0 := fun h => by simp [h] at hab
  simp only [leftCentre, hb, if_false]
  split_ifs with ha
  · have h₁ : x 1 < x b.succ := hx (by
      rw [Fin.lt_def]
      simp [Nat.pos_of_ne_zero fun h => hb (Fin.ext h)])
    linarith [hx (show (0 : Fin (n + 2)) < 1 by simp)]
  · exact hx (Fin.succ_lt_succ_iff.2 hab)

/-- The product of the normalised solutions of the one-variable equations met on collapsing the
first two points again and again. -/
def leftConjugator : ∀ n, (Fin (n + 1) → Fin (n + 1) → 𝔸) → (Fin (n + 1) → ℝ) → 𝔸
  | 0, _, _ => 1
  | n + 1, T, x => SimplePole.solution (pairChord 0 T) (pairCoeff 0 T (leftCentre x)) (x 1 - x 0) *
      leftConjugator n (merge (0 : Fin (n + 1)).predAbove T) (leftCentre x)

variable [CompleteSpace 𝔸] {J : Submodule ℂ 𝔸} {N : ℕ}

/-- Near an ordered configuration of a pair lies an interval on which the series of the first pair
is the tangential solution. -/
theorem exists_tangential_leftPair (hN : IsNilpotentSpace J N)
    {T : Fin (n + 2) → Fin (n + 2) → 𝔸} (hJ : ∀ a b, T a b ∈ J)
    {x : Fin (n + 2) → ℝ} (hx : x ∈ orderedConfigs (n + 2)) :
    ∃ ρ, x 1 - x 0 ∈ Ioo 0 ρ ∧
      (∀ u ∈ Ico 0 ρ, splitPair 0 (leftCentre x) u ∈ clusterDomain (0 : Fin (n + 1)).predAbove) ∧
      IsTangentialSolution (pairChord 0 T) (pairRegular 0 T (leftCentre x))
        (SimplePole.solution (pairChord 0 T) (pairCoeff 0 T (leftCentre x))) ρ := by
  have hx01 : x 0 < x 1 := hx (by simp)
  have hm : splitPair 0 (leftCentre x) (x 1 - x 0) ∈ clusterDomain (0 : Fin (n + 1)).predAbove := by
    rw [splitPair_leftCentre]
    exact orderedConfigs_subset_clusterDomain (Fin.predAbove_right_monotone _) hx
  obtain ⟨ρ, hρ, ⟨M, hM⟩, hord, hreg⟩ :=
    exists_pairCoeff_radius (T := T) 0 (leftCentre_mem hx) (sub_nonneg.2 hx01.le) hm
  have hsol := SimplePole.isTangentialSolution_solution hN (C := pairChord 0 T) (hJ _ _) hM
    ((sub_pos.2 hx01).trans hρ) le_rfl
  exact ⟨ρ, ⟨sub_pos.2 hx01, hρ⟩, hord, fun u hu => (hsol.1 u hu).congr_deriv (by
    simp only [poleCoeff, hreg u (Ioo_subset_Ico_self hu)]), hsol.2⟩

/-- The product is invertible at ordered configurations. -/
theorem isUnit_leftConjugator (hN : IsNilpotentSpace J N) :
    ∀ {n : ℕ} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}, (∀ a b, T a b ∈ J) →
      ∀ {x : Fin (n + 1) → ℝ}, x ∈ orderedConfigs (n + 1) → IsUnit (leftConjugator n T x)
  | 0, _, _, _, _ => isUnit_one
  | n + 1, T, hJ, x, hx => by
    obtain ⟨ρ, hρ, hord, hg⟩ := exists_tangential_leftPair hN hJ hx
    exact (hg.isUnit hN (hJ _ _) (continuousOn_pairRegular 0 _ hord)
      (fun u _ => pairRegular_mem 0 hJ _ u) hρ).mul
      (isUnit_leftConjugator hN (merge_mem hJ _) (leftCentre_mem hx))

/-- The product solves the KZ form. -/
theorem isJointSolutionOn_leftConjugator (hN : IsNilpotentSpace J N) :
    ∀ {n : ℕ} {T : Fin (n + 1) → Fin (n + 1) → 𝔸}, IsInfinitesimalBraidFamily T →
      (∀ a b, T a b ∈ J) → IsJointSolutionOn (configForm T) (leftConjugator n T)
        (orderedConfigs (n + 1))
  | 0, T, _, _ => fun x _ => by
    show HasFDerivAt (fun _ => (1 : 𝔸)) _ x
    refine (hasFDerivAt_const _ _).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have hz : configForm T x v = 0 := by simp [configForm_apply, dlogSub]
    simp [hz]
  | n + 1, T, hT, hJ => by
    have hT' := merge_isInfinitesimalBraidFamily hT (0 : Fin (n + 1)).predAbove
    have hJ' : ∀ a b, merge (0 : Fin (n + 1)).predAbove T a b ∈ J := merge_mem hJ _
    have hprev := isJointSolutionOn_leftConjugator hN hT' hJ'
    obtain ⟨G, hG, hc⟩ := exists_isCollapse 0 hN hT hJ hprev (p₀ := fun k => ((k : ℕ) : ℝ))
      (Nat.strictMono_cast.comp Fin.val_strictMono)
    have heq : EqOn (leftConjugator (n + 1) T) G (orderedConfigs (n + 2)) := fun x hx => by
      obtain ⟨ρ, hρ, hord, hg⟩ := exists_tangential_leftPair hN hJ hx
      have := hc.eq_mul_of_isTangentialSolution 0 hN hT hJ hG (leftCentre_mem hx)
        (fun u hu => splitPair_mem_orderedConfigs 0 (hord u (Ioo_subset_Ico_self hu)) hu.1) hg hρ
      rw [splitPair_leftCentre] at this
      exact this.symm
    exact fun x hx => by
      rw [heq hx]
      exact (hG x hx).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_orderedConfigs.mem_nhds hx) heq)

/-- The product collapses at the first pair to the product for the merged family. -/
theorem isCollapse_leftConjugator (hN : IsNilpotentSpace J N)
    {T : Fin (n + 2) → Fin (n + 2) → 𝔸} (hJ : ∀ a b, T a b ∈ J) :
    IsCollapse 0 T (leftConjugator (n + 1) T)
      (leftConjugator n (merge (0 : Fin (n + 1)).predAbove T)) := by
  intro p hp
  obtain ⟨b, hb, hmem⟩ := exists_splitPair_interval 0 hp
  have hm : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
  have hord : ∀ u ∈ Ioo 0 b, splitPair 0 p u ∈ orderedConfigs (n + 2) := fun u hu =>
    splitPair_mem_orderedConfigs 0 (hmem u (Ioo_subset_Ico_self hu)) hu.1
  obtain ⟨g, hg⟩ := exists_isTangentialSolution hN hb (C := pairChord 0 T) (hJ _ _)
    (continuousOn_pairRegular (T := T) 0 p hmem) fun u _ => pairRegular_mem 0 hJ _ u
  have hlim := hg.2.mul_const (leftConjugator n (merge (0 : Fin (n + 1)).predAbove T) p)
  rw [one_mul] at hlim
  refine hlim.congr' (eventually_of_mem (Ioo_mem_nhdsGT hb) fun u hu => ?_)
  have hcen : leftCentre (splitPair 0 p u) = p := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [leftCentre, splitPair, splitDir_val]
      ring
    · simp [leftCentre, hk, splitPair, splitDir_val, Fin.ext_iff]
  have hw : splitPair 0 p u 1 - splitPair 0 p u 0 = u := by
    simpa using splitPair_succ_sub (0 : Fin (n + 1)) p u
  obtain ⟨ρ, hρ, hordρ, hgρ⟩ := exists_tangential_leftPair hN hJ (hord u hu)
  rw [hcen] at hgρ hordρ
  rw [hw] at hρ
  show _ = _ * (SimplePole.solution _ _ _ * leftConjugator n _ _)
  rw [hcen, hw, ← mul_assoc]
  congr 2
  have hmin : u ∈ Ioo 0 (min b ρ) := ⟨hu.1, lt_min hu.2 hρ.2⟩
  exact IsTangentialSolution.eqOn hN (hJ _ _) (fun v _ => pairRegular_mem 0 hJ _ v)
    ⟨fun v hv => hg.1 v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩, hg.2⟩
    ⟨fun v hv => hgρ.1 v ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩, hgρ.2⟩ hmin

end Canon.NilpotentODE

/-
Bounds for the curvature and its derivatives up to a finite time.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Tensor.FlowBridge
import Canon.Lemmas.RicciFlow.Setting

/-!
# A curvature bound extends to all derivatives

For a Ricci flow on `[0, T)` on a closed manifold:

* `Riemannian.IsRicciFlowOn.exists_curvatureNorm_le_of_frequently`: if the curvature is bounded at
  times arbitrarily close to `T`, it is bounded on all of `[0, T)`;
* `Riemannian.IsRicciFlowOn.exists_derivSq_le`: a bound of the curvature on `[0, T)` gives a bound
  there of `|∇^k Rm|²` for every `k`;
* `Riemannian.IsRicciFlowOn.exists_derivSq_le_of_frequently`: the two together.

The second is proved by induction on `k` with the maximum principle for
`|∇^k Rm|² + A |∇^(k-1) Rm|²`; as the time interval is finite and starts at smooth data, no
smoothing weights are needed.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

variable {n : ℕ}

/-- The terms of the evolution of `|∇^k Rm|²` when the lower derivatives are bounded. -/
theorem quadTerm_le {k i : ℕ} (hi : i ≤ k) (f : ℕ → ℝ) {S : ℝ} (hS : 1 ≤ S)
    (hk : ∀ j < k, √(f j) ≤ S) (h0 : 0 ≤ f k) (hk0 : 0 < k) :
    √(f i) * √(f (k - i)) * √(f k) ≤ S ^ 2 * (1 + f k) := by
  have hsq : √(f k) * √(f k) = f k := Real.mul_self_sqrt h0
  have hroot : √(f k) ≤ 1 + f k := by nlinarith [sq_nonneg (√(f k) - 1)]
  have hS2 : S ≤ S ^ 2 := by nlinarith
  rcases eq_or_lt_of_le hi with h | h
  · subst h
    rw [Nat.sub_self]
    calc √(f i) * √(f 0) * √(f i) = √(f 0) * f i := by rw [mul_comm √(f i), mul_assoc, hsq]
      _ ≤ S ^ 2 * (1 + f i) :=
        mul_le_mul ((hk 0 hk0).trans hS2) (by linarith) h0 (by positivity)
  · rcases Nat.eq_zero_or_pos i with h' | h'
    · subst h'
      rw [Nat.sub_zero, mul_assoc, hsq]
      exact mul_le_mul ((hk 0 hk0).trans hS2) (by linarith) h0 (by positivity)
    · rw [sq]
      exact mul_le_mul (mul_le_mul (hk i h) (hk _ (by omega)) (Real.sqrt_nonneg _) (by linarith))
        hroot (Real.sqrt_nonneg _) (by positivity)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T : ℝ}

/-- One step of the induction: bounds of `|∇^i Rm|²` for `i < k` give one for `i = k`. -/
theorem IsRicciFlowOn.exists_derivSq_le_step (hg : IsRicciFlowOn g (Ico 0 T)) {k : ℕ}
    (hB : ∀ i ≤ k, ∃ B, ∀ t ∈ Ico 0 T, ∀ x, Global.derivSq (g t) i x ≤ B) :
    ∃ B, ∀ t ∈ Ico 0 T, ∀ x, Global.derivSq (g t) (k + 1) x ≤ B := by
  choose B hB using fun i : Fin (k + 1) => hB i.1 (Nat.lt_succ_iff.1 i.2)
  set S : ℝ := 1 + ∑ i, |B i| with hS
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  obtain ⟨c, hc, hkey⟩ := Coord.exists_heat_derivSq_le n (k + 1)
  obtain ⟨c', hc', hkey'⟩ := Coord.exists_heat_derivSq_le n k
  set A : ℝ := c * (k + 2) * S ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨C₁, hC₁⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    ((Global.contMDiff_derivSq (g 0) (k + 1)).continuous.add
      ((Global.contMDiff_derivSq (g 0) k).continuous.const_mul A) |>.continuousOn)
  refine ⟨C₁ + (A + A * (c' * ((k + 1) * S ^ 3))) * T, fun t ht x => ?_⟩
  have key := Global.le_add_mul_of_chart (g := g) (T := T)
    (u := fun s z => Global.derivSq (g s) (k + 1) z + A * Global.derivSq (g s) k z)
    (A := C₁) (C := A + A * (c' * ((k + 1) * S ^ 3)))
    (fun e s y => Coord.derivSq (chartMetric (g s).inner e) (k + 1) y +
      A * Coord.derivSq (chartMetric (g s).inner e) k y)
    (fun e he => ((hg.isMetricFamilyOn_chart he).contDiffOn_derivSq (k + 1)).add
      (contDiffOn_const.mul ((hg.isMetricFamilyOn_chart he).contDiffOn_derivSq k)))
    (fun e he s _ z hz => by
      simp only [Global.derivSq_eq (g s) he hz]) ?_
    (fun z => (le_abs_self _).trans (hC₁ z (mem_univ z))) ht x
  · have h0 := mul_nonneg hA0 (Global.derivSq_nonneg (g t) k x)
    have h1 : (A + A * (c' * ((k + 1) * S ^ 3))) * t ≤ (A + A * (c' * ((k + 1) * S ^ 3))) * T :=
      mul_le_mul_of_nonneg_left ht.2.le (by positivity)
    linarith
  intro e he s hs y hy d hd _ hlap
  have hs' : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
  have hm := isMetricOn_chartMetric (g s) he
  set f : ℕ → ℝ := fun i => Coord.derivSq (chartMetric (g s).inner e) i y with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => Coord.compSq_nonneg hm hy _
  have hfS : ∀ i < k + 1, √(f i) ≤ S := by
    intro i hi
    have h1 : f i ≤ |B ⟨i, hi⟩| := by
      have h2 := hB ⟨i, hi⟩ s hs' (e.symm y)
      rw [Global.derivSq_eq (g s) he (e.map_target hy), e.right_inv hy] at h2
      exact h2.trans (le_abs_self _)
    have h3 : |B ⟨i, hi⟩| ≤ ∑ j, |B j| :=
      Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [hf0 i]
  have hI' := hg.nontrivial
  obtain ⟨d₁, hd₁, hle₁⟩ :=
    hkey _ _ _ (hg.isFlowOn_chart he) hg.ordConnected hI' s hs' y hy
  obtain ⟨d₀, hd₀, hle₀⟩ :=
    hkey' _ _ _ (hg.isFlowOn_chart he) hg.ordConnected hI' s hs' y hy
  have hd' : d = d₁ + A * d₀ :=
    (uniqueDiffOn_Ico 0 T s hs').eq_deriv _ hd (hd₁.add (hd₀.const_mul A))
  have hs1 : ContDiffOn ℝ ∞ (Coord.derivSq (chartMetric (g s).inner e) (k + 1)) e.target :=
    Coord.contDiffOn_derivSq hm _
  have hs0 : ContDiffOn ℝ ∞ (Coord.derivSq (chartMetric (g s).inner e) k) e.target :=
    Coord.contDiffOn_derivSq hm _
  have hsA : ContDiffOn ℝ ∞ (A • Coord.derivSq (chartMetric (g s).inner e) k) e.target :=
    hs0.const_smul A
  have hlap' : Coord.lap (chartMetric (g s).inner e)
      (Coord.derivSq (chartMetric (g s).inner e) (k + 1)) y + A * Coord.lap
        (chartMetric (g s).inner e) (Coord.derivSq (chartMetric (g s).inner e) k) y ≤ 0 := by
    refine le_of_eq_of_le ?_ hlap
    rw [show (fun z => Coord.derivSq (chartMetric (g s).inner e) (k + 1) z +
        A * Coord.derivSq (chartMetric (g s).inner e) k z) =
      Coord.derivSq (chartMetric (g s).inner e) (k + 1) +
        A • Coord.derivSq (chartMetric (g s).inner e) k from rfl,
      Coord.lap_add e.open_target hs1 hsA hy,
      Coord.lap_const_smul e.open_target hs0 hy]
  have h1 : (∑ i ∈ Finset.range (k + 1 + 1), √(f i) * √(f (k + 1 - i))) * √(f (k + 1)) ≤
      (k + 2) * (S ^ 2 * (1 + f (k + 1))) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => quadTerm_le
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) f hS1 hfS (hf0 _) (Nat.succ_pos k)).trans
      (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have h0 : (∑ i ∈ Finset.range (k + 1), √(f i) * √(f (k - i))) * √(f k) ≤ (k + 1) * S ^ 3 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ (S ^ 3) fun i hi => ?_).trans (le_of_eq (by simp))
    rw [Finset.mem_range] at hi
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (hfS i hi) (hfS _ (by omega)) (Real.sqrt_nonneg _) (by linarith))
      (hfS k (Nat.lt_succ_self k)) (Real.sqrt_nonneg _) (by positivity)
  have h1' := mul_le_mul_of_nonneg_left h1 hc
  have h0' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 hc') hA0
  have hA' : c * ((k + 2) * (S ^ 2 * (1 + f (k + 1)))) = A * (1 + f (k + 1)) := by
    rw [hA]; ring
  have hle₀' := mul_le_mul_of_nonneg_left hle₀ hA0
  rw [hd']
  simp only [hf] at h1' h0' hA' hle₀' hle₁ ⊢
  nlinarith [hf0 (k + 1 + 1), mul_nonneg hA0 (hf0 (k + 1))]

/-- **A bound of the curvature gives bounds of all its derivatives.** -/
theorem IsRicciFlowOn.exists_derivSq_le (hg : IsRicciFlowOn g (Ico 0 T))
    (hK : ∃ K, ∀ t ∈ Ico 0 T, ∀ x, curvatureNorm (g t) x ≤ K) (k : ℕ) :
    ∃ B, ∀ t ∈ Ico 0 T, ∀ x, Global.derivSq (g t) k x ≤ B := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · obtain ⟨K, hK⟩ := hK
      refine ⟨K ^ 2, fun t ht x => ?_⟩
      have h := hK t ht x
      rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h
      nlinarith [Real.sq_sqrt (Global.derivSq_nonneg (g t) 0 x),
        Real.sqrt_nonneg (Global.derivSq (g t) 0 x)]
    · exact hg.exists_derivSq_le_step fun i hi => ih i (Nat.lt_succ_of_le hi)

/-- The function `s ↦ -1/√(s + 1)` and its derivative, for nonnegative `s`. -/
theorem hasDerivAt_neg_inv_sqrt {r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun s => -(√(s + 1))⁻¹) ((2 * ((r + 1) * √(r + 1)))⁻¹) r := by
  have h1 : 0 < r + 1 := by linarith
  have h2 := (((hasDerivAt_id r).add_const 1).sqrt h1.ne').inv (Real.sqrt_pos.2 h1).ne'
  refine h2.neg.congr_deriv ?_
  have h3 := Real.sq_sqrt h1.le
  have h4 := Real.sqrt_pos.2 h1
  simp only [id]
  field_simp
  rw [h3]

/-- **The curvature cannot double in a short time**: a bound at time `0` gives one for a time that
depends on it alone. -/
theorem exists_doubling_time (n : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (T K : ℝ),
      IsRicciFlowOn g (Ico 0 T) → (∀ x, curvatureNorm (g 0) x ≤ K) →
        c * T * √(K ^ 2 + 1) ≤ 1 → ∀ t ∈ Ico 0 T, ∀ x,
          curvatureNorm (g t) x ≤ 2 * √(K ^ 2 + 1) := by
  obtain ⟨c, hc, hkey⟩ := Coord.exists_heat_derivSq_le n 0
  refine ⟨c + 1, by linarith, ?_⟩
  intro M _ _ _ _ g T K hg hK hT t ht x
  set φ : ℝ → ℝ := fun s => -(√(s + 1))⁻¹ with hφ
  have hφs : ContDiffOn ℝ ∞ φ (Ioi (-1)) := fun s hs => by
    have h1 : 0 < s + 1 := by rw [mem_Ioi] at hs; linarith
    exact ((((contDiffAt_id.add contDiffAt_const).sqrt h1.ne').inv
      (Real.sqrt_pos.2 h1).ne').neg).contDiffWithinAt
  have hQ : 0 < √(K ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have key := Global.le_add_mul_of_chart (g := g) (T := T)
    (u := fun s z => φ (Global.derivSq (g s) 0 z)) (A := -(√(K ^ 2 + 1))⁻¹) (C := c / 2)
    (fun e s y => φ (Coord.derivSq (chartMetric (g s).inner e) 0 y))
    (fun e he => hφs.comp ((hg.isMetricFamilyOn_chart he).contDiffOn_derivSq 0) fun p hp =>
      show (-1 : ℝ) < _ from
        lt_of_lt_of_le (by norm_num) (Coord.compSq_nonneg (isMetricOn_chartMetric _ he) hp.2 _))
    (fun e he s _ z hz => by simp only [Global.derivSq_eq (g s) he hz]) ?_ ?_ ht x
  · have hcT : c / 2 * t ≤ (2 * √(K ^ 2 + 1))⁻¹ := by
      have h1 : (c + 1) * t * √(K ^ 2 + 1) ≤ (c + 1) * T * √(K ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2.le (by linarith)) hQ.le
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg ht.1 hQ.le]
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero]
    refine (Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := Global.derivSq (g t) 0 x)
      (zero_le_one (α := ℝ)))).trans ?_
    have hu : 0 < √(Global.derivSq (g t) 0 x + 1) :=
      Real.sqrt_pos.2 (by linarith [Global.derivSq_nonneg (g t) 0 x])
    rw [← inv_le_inv₀ (by positivity) hu]
    have e : (√(K ^ 2 + 1))⁻¹ = 2 * (2 * √(K ^ 2 + 1))⁻¹ := by field_simp
    simp only [hφ] at key
    linarith
  · intro e he s hs y hy d hd hpd hlap
    have hs' : s ∈ Ico 0 T := ⟨hs.1.le, hs.2⟩
    have hm := isMetricOn_chartMetric (g s) he
    set f := Coord.derivSq (chartMetric (g s).inner e) 0 with hf
    have hfs : ContDiffOn ℝ ∞ f e.target := Coord.contDiffOn_derivSq hm _
    have hf0 : 0 ≤ f y := Coord.compSq_nonneg hm hy _
    have h1 : (-1 : ℝ) < f y := by linarith
    set D := (2 * ((f y + 1) * √(f y + 1)))⁻¹ with hD
    have hD0 : 0 < D := by positivity
    have hdf := Coord.differentiableAt_of_contDiffOn e.open_target hfs hy
    have hev : ∀ᶠ r in 𝓝 (f y), HasDerivAt φ ((2 * ((r + 1) * √(r + 1)))⁻¹) r := by
      filter_upwards [isOpen_Ioi.mem_nhds h1] with r hr using hasDerivAt_neg_inv_sqrt hr
    have hφ2 : DifferentiableAt ℝ (fun r => (2 * ((r + 1) * √(r + 1)))⁻¹) (f y) := by
      have h2 : (0 : ℝ) < f y + 1 := by linarith
      exact ((((differentiableAt_id.add_const 1).mul
        ((differentiableAt_id.add_const 1).sqrt h2.ne'))).const_mul 2).inv
        (show (2 : ℝ) * ((f y + 1) * √(f y + 1)) ≠ 0 by positivity)
    have hgrad : ∀ i, Coord.pd i f y = 0 := fun i => by
      have h3 := hpd i
      rw [show (fun z => φ (f z)) = φ ∘ f from rfl,
        Coord.pd_comp_hasDerivAt hdf (hasDerivAt_neg_inv_sqrt h1)] at h3
      exact (mul_eq_zero.1 h3).resolve_left hD0.ne'
    have hlapf : Coord.lap (chartMetric (g s).inner e) f y ≤ 0 := by
      rw [show (fun z => φ (f z)) = φ ∘ f from rfl,
        Coord.lap_comp e.open_target hfs hy hev hφ2.hasDerivAt,
        show Coord.gradInner (chartMetric (g s).inner e) f f y = 0 by
          simp [Coord.gradInner, hgrad], mul_zero, add_zero] at hlap
      exact nonpos_of_mul_nonpos_right hlap hD0
    obtain ⟨d₀, hd₀, hle⟩ :=
      hkey _ _ _ (hg.isFlowOn_chart he) hg.ordConnected hg.nontrivial s hs' y hy
    have hd₁ : HasDerivWithinAt (fun r => φ (Coord.derivSq (chartMetric (g r).inner e) 0 y))
        (D * d₀) (Ico 0 T) s :=
      HasDerivAt.comp_hasDerivWithinAt (h₂ := φ)
        (h := fun r => Coord.derivSq (chartMetric (g r).inner e) 0 y) s
        (hasDerivAt_neg_inv_sqrt h1) hd₀
    have hd' : d = D * d₀ := (uniqueDiffOn_Ico 0 T s hs').eq_deriv _ hd hd₁
    have hd₀' : d₀ ≤ c * ((f y + 1) * √(f y + 1)) := by
      have h4 : 0 ≤ Coord.derivSq (chartMetric (g s).inner e) (0 + 1) y :=
        Coord.compSq_nonneg hm hy _
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero] at hle
      rw [Real.mul_self_sqrt hf0] at hle
      have h5 : f y * √(f y) ≤ (f y + 1) * √(f y + 1) :=
        mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
          (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h5 hc]
    rw [hd', hD, inv_mul_le_iff₀ (by positivity)]
    linarith
  · intro z
    simp only [hφ, neg_le_neg_iff]
    have h := hK z
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h
    have h0 := Global.derivSq_nonneg (g 0) 0 z
    refine inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (Global.derivSq (g 0) 0 z)]

/-- **A curvature bound at times arbitrarily close to `T` gives one on all of `[0, T)`.** -/
theorem IsRicciFlowOn.exists_curvatureNorm_le_of_frequently (hg : IsRicciFlowOn g (Ico 0 T))
    (hT : 0 < T) (hK : ∃ K, ∃ᶠ t in 𝓝[<] T, ∀ x, curvatureNorm (g t) x ≤ K) :
    ∃ K, ∀ t ∈ Ico 0 T, ∀ x, curvatureNorm (g t) x ≤ K := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨c, hc, hdbl⟩ := exists_doubling_time n
  set δ : ℝ := 1 / (c * √(K ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨t₀, hKt, ht₀⟩ :=
    (hK.and_eventually (Ioo_mem_nhdsLT (max_lt hT (sub_lt_self T hδ0)))).exists
  have ht₀0 : 0 ≤ t₀ := ((le_max_left _ _).trans_lt ht₀.1).le
  have hflow : IsRicciFlowOn (fun s => g (s - -t₀)) (Ico 0 (T - t₀)) :=
    (hg.comp_sub (-t₀)).mono
      (fun s hs => show s - -t₀ ∈ Ico 0 T from
        ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      ordConnected_Ico
      (nontrivial_of_lt (left_mem_Ico.2 (sub_pos.2 ht₀.2))
        (show (T - t₀) / 2 ∈ Ico 0 (T - t₀) from
          ⟨by linarith [ht₀.2], by linarith [ht₀.2]⟩) (by linarith [ht₀.2]))
  have hcT : c * (T - t₀) * √(K ^ 2 + 1) ≤ 1 := by
    have h1 : T - t₀ ≤ δ := by linarith [(le_max_right _ _).trans_lt ht₀.1]
    rw [hδ, le_div_iff₀ (by positivity)] at h1
    linarith
  have hlate : ∀ t ∈ Ico t₀ T, ∀ x, curvatureNorm (g t) x ≤ 2 * √(K ^ 2 + 1) := fun t ht x => by
    have h := hdbl M (fun s => g (s - -t₀)) (T - t₀) K hflow (by simpa using hKt) hcT (t - t₀)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
    simpa using h
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    ((hg.continuousOn_derivSq 0).mono (prod_mono (show Icc 0 t₀ ⊆ Ico 0 T from
      fun s hs => ⟨hs.1, hs.2.trans_lt ht₀.2⟩) subset_rfl))
  refine ⟨max (√B) (2 * √(K ^ 2 + 1)), fun t ht x => ?_⟩
  rcases le_total t t₀ with h | h
  · rw [Global.curvatureNorm_eq_sqrt_derivSq_zero]
    exact (Real.sqrt_le_sqrt ((le_abs_self _).trans
      (hB (t, x) ⟨⟨ht.1, h⟩, mem_univ x⟩))).trans (le_max_left _ _)
  · exact (hlate t ⟨h, ht.2⟩ x).trans (le_max_right _ _)

/-- If the curvature is bounded at times arbitrarily close to a finite `T`, all derivatives of the
curvature are bounded on `[0, T)`. -/
theorem IsRicciFlowOn.exists_derivSq_le_of_frequently (hg : IsRicciFlowOn g (Ico 0 T))
    (hT : 0 < T) (hK : ∃ K, ∃ᶠ t in 𝓝[<] T, ∀ x, curvatureNorm (g t) x ≤ K) (k : ℕ) :
    ∃ B, ∀ t ∈ Ico 0 T, ∀ x, Global.derivSq (g t) k x ≤ B :=
  hg.exists_derivSq_le (hg.exists_curvatureNorm_le_of_frequently hT hK) k

end Riemannian

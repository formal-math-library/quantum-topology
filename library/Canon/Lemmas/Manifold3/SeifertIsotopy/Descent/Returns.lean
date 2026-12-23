/-
Two returns of a null circle to the bottom circle, one of them of winding zero.
-/
import Canon.Lemmas.FundamentalGroup.CutCocycle
import Canon.Lemmas.GroupTheory.TrivialSyllables
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CircleCuts
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Segments

/-!
# Returns of a circle that bounds in the bottom side

A circle of the level that bounds a disc in the bottom side and crosses the bottom circle reads a
trivial word in the free group on a turn of the winding and a passage through the disc. So the
passages are even in number and some segment returns to its bank with winding zero, and the sides
turn both ways, so there are returns at both classes of spots.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_spotWinding`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_returns`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The class of an integral spot. -/
theorem zero_mem_spots : (0 : ℂ) ∈ spots := ⟨0, 0, by simp, by simp⟩

/-- Integrality of the first coordinate is a property of the class. -/
theorem re_eq_floor_iff_of_class {p q : ℂ} (h : latticeClass p = latticeClass q) :
    p.re = ⌊p.re⌋ ↔ q.re = ⌊q.re⌋ := by
  obtain ⟨m, n, rfl⟩ := latticeClass_eq_iff.1 h
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
    mul_zero, Complex.I_im, zero_mul, sub_zero, add_zero, Int.floor_add_intCast, Int.cast_add,
    add_left_inj]

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- A segment between two crossings of the bottom circle that comes back to its class of spots. -/
structure IsReturn (γ : ℝ → M) (a b : ℝ) (c : ℝ → ℂ) : Prop where
  lt : a < b
  continuousOn : ContinuousOn c (Icc a b)
  mem_start : c a ∈ spots
  class_eq : latticeClass (c a) = latticeClass (c b)
  lift : ∀ t ∈ Ioo a b, c t ∉ spots ∧ F.chart (c t) = γ t

open Classical in
/-- **The winding at a spot.** Near a spot the chart runs on one side of the disc in its
neighbourhood, and the lift of the winding differs there from that of the neighbourhood by an
integer, which the lattice shifts by the winding of the shift. -/
theorem exists_spotWinding : ∃ (W : M → Circle) (ℓ : ℂ → ℝ) (N : Set M) (s m : M → ℝ)
    (K : ℂ → ℤ), ContinuousOn W (A \ D) ∧ ContinuousOn ℓ spotsᶜ ∧
    (∀ z ∉ spots, W (F.chart z) = Circle.exp (2 * π * ℓ z)) ∧
    IsOpen N ∧ D ⊆ N ∧ ContinuousOn s (A ∩ N) ∧ (∀ x ∈ A ∩ N, s x = 0 ↔ x ∈ D) ∧
    ContinuousOn m ((A ∩ N) \ D) ∧
    (∀ x ∈ (A ∩ N) \ D, W x = Circle.exp (2 * π * m x)) ∧
    (∀ p ∈ spots, ∀ᶠ z in 𝓝[≠] p, z ∉ spots ∧ F.chart z ∈ (A ∩ N) \ D ∧
      0 < s (F.chart z) * (if p.re = ⌊p.re⌋ then 1 else -1) ∧ ℓ z - m (F.chart z) = K p) ∧
    ∀ p ∈ spots, ∀ i j : ℤ, K (p + (i + j * Complex.I)) = K p + (α 0 * i - β 0 * j) := by
  obtain ⟨W, ℓ, N, s, m, hW, hℓ, he, hadd, hN, hDN, hs, hs0, hm, hWm, hsign⟩ := F.bottom_winding
  have hloc : ∀ p ∈ spots, ∃ K : ℤ, ∀ᶠ z in 𝓝[≠] p, z ∉ spots ∧ F.chart z ∈ (A ∩ N) \ D ∧
      0 < s (F.chart z) * (if p.re = ⌊p.re⌋ then 1 else -1) ∧ ℓ z - m (F.chart z) = K := by
    intro p hp
    have hev : ∀ u : Circle, ∀ᶠ q : ℝ × Circle in 𝓝[>] 0 ×ˢ 𝓝 u,
        F.chart (p + q.1 * q.2) ∈ N ∧
          0 < s (F.chart (p + q.1 * q.2)) * (if p.re = ⌊p.re⌋ then 1 else -1) := fun u =>
      ((F.tendsto_bank p hp u).eventually (hN.mem_nhds (hDN
        ((F.range_bank p hp).le (mem_range_self u)).1))).and (hsign p hp u)
    obtain ⟨r, hr, hball⟩ : ∃ r > 0, r < 1 / 4 ∧ ∀ t ∈ Ioo (0 : ℝ) r, ∀ u : Circle,
        F.chart (p + t * u) ∈ N ∧
          0 < s (F.chart (p + t * u)) * (if p.re = ⌊p.re⌋ then 1 else -1) := by
      have h := isCompact_univ.eventually_forall_of_forall_eventually
        (x₀ := (0 : ℝ)) (P := fun (t : ℝ) (u : Circle) => 0 < t → F.chart (p + t * u) ∈ N ∧
          0 < s (F.chart (p + t * u)) * (if p.re = ⌊p.re⌋ then 1 else -1)) fun u _ => ?_
      · obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.1 h
        refine ⟨min ε (1 / 5), lt_min hε (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num), fun t ht u => hh ?_ u (mem_univ u) ht.1⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left _ _)
      · have h := hev u
        rw [← nhdsWithin_univ u, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h
        filter_upwards [h] with q hq hq0
        exact hq ⟨hq0, mem_univ _⟩
    obtain ⟨hr4, hball⟩ := hball
    set P : Set ℂ := (fun q : ℝ × Circle => p + q.1 * q.2) '' Ioo (0 : ℝ) r ×ˢ univ
    have hP : IsPreconnected P := by
      have := Circle.exp_surjective.connectedSpace Circle.exp.continuous
      exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
    have hsub : ∀ z ∈ P, z ∉ spots ∧ F.chart z ∈ (A ∩ N) \ D ∧
        0 < s (F.chart z) * (if p.re = ⌊p.re⌋ then 1 else -1) := by
      rintro _ ⟨⟨t, u⟩, ⟨ht, -⟩, rfl⟩
      have hns : p + t * u ∉ spots := add_notMem_spots hp (by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg ht.1.le]
        linarith [ht.2]) (mul_ne_zero (Complex.ofReal_ne_zero.2 ht.1.ne') (Circle.coe_ne_zero u))
      have := F.chart_mem hns
      exact ⟨hns, ⟨⟨(F.level_subset this.1).1, (hball t ht u).1⟩, this.2⟩, (hball t ht u).2⟩
    have hint : ∀ z ∈ P, ∃ k : ℤ, ℓ z - m (F.chart z) = k := fun z hz => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
        ((he z (hsub z hz).1).symm.trans (hWm _ (hsub z hz).2.1))
      exact ⟨k, by nlinarith [Real.pi_pos]⟩
    have hc : ContinuousOn (fun z => ℓ z - m (F.chart z)) P :=
      (hℓ.mono fun z hz => (hsub z hz).1).sub (hm.comp
        (fun z hz => (F.continuousAt_chart (hsub z hz).1).continuousWithinAt)
        fun z hz => (hsub z hz).2.1)
    have hz₀ : p + ((r / 2 : ℝ) : ℂ) * (1 : Circle) ∈ P :=
      ⟨(r / 2, 1), ⟨⟨half_pos hr, half_lt_self hr⟩, mem_univ _⟩, rfl⟩
    obtain ⟨K, hK⟩ := hint _ hz₀
    refine ⟨K, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr), self_mem_nhdsWithin]
      with z hz hzp
    have hne : z - p ≠ 0 := sub_ne_zero.2 hzp
    have hzP : z ∈ P := ⟨(‖z - p‖, ⟨(z - p) / (‖z - p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hne)])⟩),
      ⟨⟨norm_pos_iff.2 hne, (dist_eq_norm z p).symm.trans_lt hz⟩, mem_univ _⟩, by
        simp [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne))]⟩
    refine ⟨(hsub z hzP).1, (hsub z hzP).2.1, (hsub z hzP).2.2, ?_⟩
    by_contra hne'
    obtain ⟨k, hk⟩ := hint z hzP
    have hkK : k ≠ K := fun e => hne' (e ▸ hk)
    -- a value between two different integers
    rcases lt_or_gt_of_ne hkK with h | h
    · obtain ⟨w, hw, hwv⟩ := hP.intermediate_value hzP hz₀ hc
        (show (k : ℝ) + 1 / 2 ∈ _ from ⟨by simp only [hk]; linarith, by
          simp only [hK]; linarith [(by exact_mod_cast h : (k : ℝ) + 1 ≤ K)]⟩)
      obtain ⟨j, hj⟩ := hint w hw
      simp only [hj] at hwv
      have h1 : (2 : ℝ) * j = 2 * k + 1 := by linarith
      have h2 : 2 * j = 2 * k + 1 := by exact_mod_cast h1
      omega
    · obtain ⟨w, hw, hwv⟩ := hP.intermediate_value hz₀ hzP hc
        (show (K : ℝ) + 1 / 2 ∈ _ from ⟨by simp only [hK]; linarith, by
          simp only [hk]; linarith [(by exact_mod_cast h : (K : ℝ) + 1 ≤ k)]⟩)
      obtain ⟨j, hj⟩ := hint w hw
      simp only [hj] at hwv
      have h1 : (2 : ℝ) * j = 2 * K + 1 := by linarith
      have h2 : 2 * j = 2 * K + 1 := by exact_mod_cast h1
      omega
  choose K hK using hloc
  refine ⟨W, ℓ, N, s, m, fun p => if h : p ∈ spots then K p h else 0, hW, hℓ, he, hN, hDN, hs,
    hs0, hm, hWm, fun p hp => by simpa only [dif_pos hp] using hK p hp, fun p hp i j => ?_⟩
  have hclass : latticeClass p = latticeClass (p + (i + j * Complex.I)) :=
    latticeClass_eq_iff.2 ⟨i, j, rfl⟩
  have hq := mem_spots_of_class hp hclass
  simp only [dif_pos hp, dif_pos hq]
  have hshift : Tendsto (fun z => z + (i + j * Complex.I)) (𝓝[≠] p)
      (𝓝[≠] (p + (i + j * Complex.I))) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const _).tendsto p).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz h => hz (add_right_cancel h)⟩
  obtain ⟨z, ⟨hz, -, -, hz1⟩, hz', -, -, hz2⟩ :=
    ((hK p hp).and (hshift.eventually (hK _ hq))).exists
  have hchart : F.chart (z + (i + j * Complex.I)) = F.chart z :=
    ((F.chart_eq_iff z hz _ hz').2 ⟨i, j, rfl⟩).symm
  rw [hchart, hadd z hz i j] at hz2
  have : ((K (p + (i + j * Complex.I)) hq : ℤ) : ℝ) = (K p hp + (α 0 * i - β 0 * j) : ℤ) := by
    push_cast at hz2 ⊢
    linarith
  exact_mod_cast this

/-- **Two returns.** A circle that bounds in the bottom side and crosses the bottom circle
transversally crosses it an even number of times and has returns at both classes of spots, one of
which has winding zero. -/
theorem exists_returns [T2Space M] (hS : Port.HasPlaneCharts L) (hD : IsClosed D) {E : Set M}
    (g : C(ℝ, closedBall (0 : ℂ) 1)) (k : C(closedBall (0 : ℂ) 1, M)) (hg : Periodic g 1)
    (hk : ∀ z, k z ∈ A) (hL : ∀ t, k (g t) ∈ L) (hE : ∀ t, k (g t) ∈ E)
    (hinj : InjOn (k ∘ g) (Ico 0 1))
    (hcross : ∀ x : L, (x : M) ∈ E → (x : M) ∈ D → ∃ c : OpenPartialHomeomorph L ℂ,
      x ∈ c.source ∧ c x = 0 ∧
        c '' ((Subtype.val ⁻¹' E) ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
        c '' ((Subtype.val ⁻¹' D) ∩ c.source) = {z | z.re = 0} ∩ c.target)
    {n : ℕ} {ν : ℕ → ℝ} (hn : 0 < n) (hν : StrictMono ν) (hνn : ∀ i, ν (i + n) = ν i + 1)
    (hνD : ∀ i, k (g (ν i)) ∈ D) (hνoff : ∀ i, ∀ t ∈ Ioo (ν i) (ν (i + 1)), k (g t) ∉ D) :
    Even n ∧ ∃ j j', j < n ∧ j' < n ∧ ∃ c c' : ℝ → ℂ,
      F.IsReturn (k ∘ g) (ν j) (ν (j + 1)) c ∧ F.IsReturn (k ∘ g) (ν j') (ν (j' + 1)) c' ∧
      latticeClass (c (ν j)) = latticeClass 0 ∧
      latticeClass (c' (ν j')) = latticeClass (1 / 2 : ℝ) ∧
      ((∃ i l : ℤ, c (ν (j + 1)) = c (ν j) + (i + l * Complex.I) ∧ α 0 * i - β 0 * l = 0) ∨
        ∃ i l : ℤ, c' (ν (j' + 1)) = c' (ν j') + (i + l * Complex.I) ∧ α 0 * i - β 0 * l = 0) := by
  classical
  obtain ⟨W, ℓ, N, s, m, K, hW, hℓ, he, hN, hDN, hs, hs0, hm, hWm, hK, hKadd⟩ :=
    F.exists_spotWinding
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ spots := by simpa using add_half_mem_spots zero_mem_spots
  set γ : ℝ → L := fun t => ⟨k (g t), hL t⟩
  have hγ : Continuous γ := (k.continuous.comp g.continuous).subtype_mk _
  have hperk : Periodic (k ∘ g) 1 := fun t => congrArg k (hg t)
  -- the sides at the crossings
  have hlocinj : ∀ a : ℝ, InjOn γ (Icc (a - 1 / 4) (a + 1 / 4)) := by
    intro a x hx y hy h
    have h' : k (g (Int.fract x)) = k (g (Int.fract y)) := by
      have hfr : ∀ t, k (g (Int.fract t)) = k (g t) := fun t => by
        have := hperk.sub_int_mul_eq ⌊t⌋ (x := t)
        rwa [mul_one, Int.self_sub_floor] at this
      rw [hfr, hfr]
      exact congrArg Subtype.val h
    have hd := hinj ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ ⟨Int.fract_nonneg y,
      Int.fract_lt_one y⟩ h'
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hd
    have hz1 : |(z : ℝ)| < 1 := by
      rw [← hz, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hz1)
    rw [this, Int.cast_zero] at hz
    linarith
  choose δ w σ hδ _ hσ hw hwa hside using fun i => F.exists_sides hS zero_mem_spots hγ
    (by norm_num : (0 : ℝ) < 1 / 4) (hlocinj (ν i)) hE (hνD i) (hcross _ (hE _) (hνD i))
  set after : ℕ → ℂ := fun i => if 0 < σ i then 0 else ((1 / 2 : ℝ) : ℂ)
  set before : ℕ → ℂ := fun i => if 0 < σ i then ((1 / 2 : ℝ) : ℂ) else 0
  have hspot : ∀ i, after i ∈ spots ∧ before i ∈ spots := fun i => by
    by_cases h : 0 < σ i <;> simp only [after, before, h, if_true, if_false] <;>
      exact ⟨by first | exact zero_mem_spots | exact hhalf,
        by first | exact zero_mem_spots | exact hhalf⟩
  have hlim : ∀ i, Tendsto (F.torusPoint ∘ (k ∘ g)) (𝓝[>] ν i) (𝓝 (latticeClass (after i))) ∧
      Tendsto (F.torusPoint ∘ (k ∘ g)) (𝓝[<] ν i) (𝓝 (latticeClass (before i))) := by
    intro i
    have hwt := (hw i).continuousAt (Icc_mem_nhds (by linarith [hδ i]) (by linarith [hδ i]))
    have hmem : ∀ᶠ t in 𝓝 (ν i), w i t ∈ bankBand ∧ F.bankMap 0 (w i t) = k (g t) :=
      eventually_of_mem (Icc_mem_nhds (by linarith [hδ i] : ν i - δ i < ν i)
        (by linarith [hδ i] : ν i < ν i + δ i)) fun t ht => ⟨(hside i t ht).1, (hside i t ht).2.1⟩
    have hR := F.tendsto_torusPoint_of_sides zero_mem_spots (l := 𝓝[>] ν i) (γ := k ∘ g)
      (hwt.tendsto.mono_left nhdsWithin_le_nhds) (hwa i) (hmem.filter_mono nhdsWithin_le_nhds)
    have hL' := F.tendsto_torusPoint_of_sides zero_mem_spots (l := 𝓝[<] ν i) (γ := k ∘ g)
      (hwt.tendsto.mono_left nhdsWithin_le_nhds) (hwa i) (hmem.filter_mono nhdsWithin_le_nhds)
    rw [zero_add] at hR hL'
    have hIr : ∀ᶠ t in 𝓝[>] ν i, 0 < σ i * (1 - ‖w i t‖) := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith [hδ i] : ν i < ν i + δ i)] with t ht
      have := (hside i t ⟨by linarith [ht.1, hδ i], ht.2.le⟩).2.2 ht.1.ne'
      nlinarith [ht.1]
    have hIl : ∀ᶠ t in 𝓝[<] ν i, σ i * (1 - ‖w i t‖) < 0 := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith [hδ i] : ν i - δ i < ν i)] with t ht
      have := (hside i t ⟨ht.1.le, by linarith [ht.2, hδ i]⟩).2.2 ht.2.ne
      nlinarith [ht.2]
    rcases hσ i with h | h
    · simp only [after, before, h, zero_lt_one, if_true]
      exact ⟨hR.1 (hIr.mono fun t ht => by rw [h] at ht; linarith),
        hL'.2 (hIl.mono fun t ht => by rw [h] at ht; linarith)⟩
    · simp only [after, before, h, show ¬(0 : ℝ) < -1 by norm_num, if_false]
      exact ⟨hR.2 (hIr.mono fun t ht => by rw [h] at ht; linarith),
        hL'.1 (hIl.mono fun t ht => by rw [h] at ht; linarith)⟩
  -- the lifts
  choose c hc hca hcb hcbQ hclift using fun i => F.exists_segment_lift
    (k.continuous.comp g.continuous) (hν (Nat.lt_succ_self i))
    (fun t ht => ⟨hL t, hνoff i t ht⟩) (hspot (i + 1)).2 (hlim i).1 (hlim (i + 1)).2
  -- the signs and the windings near the crossings
  let sgn : ℂ → ℝ := fun p => if p.re = ⌊p.re⌋ then 1 else -1
  have hstart : ∀ i, ∀ᶠ t in 𝓝[>] ν i, k (g t) ∈ (A ∩ N) \ D ∧
      0 < s (k (g t)) * sgn (c i (ν i)) ∧ ℓ (c i t) - m (k (g t)) = K (c i (ν i)) := by
    intro i
    have hi := hν (Nat.lt_succ_self i)
    have hcsp : c i (ν i) ∈ spots := hca i ▸ (hspot i).1
    have ht : Tendsto (c i) (𝓝[>] ν i) (𝓝[≠] (c i (ν i))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((hc i).continuousWithinAt (left_mem_Icc.2 hi.le)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsGT hi) Ioo_subset_Icc_self), ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hi] with t ht h
      exact (hclift i t ht).1 (h.symm ▸ hcsp)
    filter_upwards [ht.eventually (hK _ hcsp), Ioo_mem_nhdsGT hi] with t h1 h2
    rw [(hclift i t h2).2] at h1
    exact h1.2
  have hend : ∀ i, ∀ᶠ t in 𝓝[<] ν (i + 1), k (g t) ∈ (A ∩ N) \ D ∧
      0 < s (k (g t)) * sgn (c i (ν (i + 1))) ∧
        ℓ (c i t) - m (k (g t)) = K (c i (ν (i + 1))) := by
    intro i
    have hi := hν (Nat.lt_succ_self i)
    have ht : Tendsto (c i) (𝓝[<] ν (i + 1)) (𝓝[≠] (c i (ν (i + 1)))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((hc i).continuousWithinAt (right_mem_Icc.2 hi.le)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT hi) Ioo_subset_Icc_self), ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hi] with t ht h
      exact (hclift i t ht).1 (h.symm ▸ hcb i)
    filter_upwards [ht.eventually (hK _ (hcb i)), Ioo_mem_nhdsLT hi] with t h1 h2
    rw [(hclift i t h2).2] at h1
    exact h1.2
  have hnN : ∀ i, ∀ᶠ t in 𝓝 (ν i), k (g t) ∈ N := fun i =>
    (k.continuous.comp g.continuous).continuousAt.eventually (hN.mem_nhds (hDN (hνD i)))
  -- one small time
  obtain ⟨d, hd, hdall⟩ : ∃ d > 0, ∀ i ≤ n,
      2 * d < ν (i + 1) - ν i ∧
      (k (g (ν i + d)) ∈ (A ∩ N) \ D ∧ 0 < s (k (g (ν i + d))) * sgn (c i (ν i)) ∧
        ℓ (c i (ν i + d)) - m (k (g (ν i + d))) = K (c i (ν i))) ∧
      (k (g (ν (i + 1) - d)) ∈ (A ∩ N) \ D ∧
        0 < s (k (g (ν (i + 1) - d))) * sgn (c i (ν (i + 1))) ∧
        ℓ (c i (ν (i + 1) - d)) - m (k (g (ν (i + 1) - d))) = K (c i (ν (i + 1)))) ∧
      ∀ t ∈ Icc (ν (i + 1) - d) (ν (i + 1) + d), k (g t) ∈ N := by
    have hall : ∀ i ∈ Iic n, ∀ᶠ d : ℝ in 𝓝[>] 0, 2 * d < ν (i + 1) - ν i ∧
        (k (g (ν i + d)) ∈ (A ∩ N) \ D ∧ 0 < s (k (g (ν i + d))) * sgn (c i (ν i)) ∧
          ℓ (c i (ν i + d)) - m (k (g (ν i + d))) = K (c i (ν i))) ∧
        (k (g (ν (i + 1) - d)) ∈ (A ∩ N) \ D ∧
          0 < s (k (g (ν (i + 1) - d))) * sgn (c i (ν (i + 1))) ∧
          ℓ (c i (ν (i + 1) - d)) - m (k (g (ν (i + 1) - d))) = K (c i (ν (i + 1)))) ∧
        ∀ t ∈ Icc (ν (i + 1) - d) (ν (i + 1) + d), k (g t) ∈ N := by
      intro i _
      refine ((eventually_nhdsWithin_of_eventually_nhds ?_).and (Filter.Eventually.and ?_
        (Filter.Eventually.and ?_ (eventually_nhdsWithin_of_eventually_nhds ?_))))
      · exact (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2) |>.eventually
          (gt_mem_nhds (sub_pos.2 (hν (Nat.lt_succ_self i))))
      · refine (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun d hd =>
          by show ν i < ν i + d; exact lt_add_of_pos_right _ hd⟩).eventually (hstart i)
        exact ((continuous_const.add continuous_id).tendsto' 0 (ν i) (add_zero _)).mono_left
          nhdsWithin_le_nhds
      · refine (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun d hd =>
          by show ν (i + 1) - d < ν (i + 1); exact sub_lt_self _ hd⟩).eventually (hend i)
        exact ((continuous_const.sub continuous_id).tendsto' 0 (ν (i + 1)) (sub_zero _)).mono_left
          nhdsWithin_le_nhds
      · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hnN (i + 1))
        filter_upwards [gt_mem_nhds hε] with d hd t ht
        refine hball ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
    obtain ⟨d, hd, hpos⟩ := (((finite_Iic n).eventually_all).2 hall |>.and
      (eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => hd)).exists
    exact ⟨d, hpos, fun i hi => hd i hi⟩
  set ε : ℕ → Bool := fun i => decide (0 < s (k (g (ν i + d))))
  have hεper : Periodic ε n := fun i => by
    simp only [ε]
    rw [hνn, show ν i + 1 + d = ν i + d + 1 by ring, hg]
  have hcl0 : latticeClass ((1 / 2 : ℝ) : ℂ) ≠ latticeClass 0 := fun h => by
    obtain ⟨i, l, hil⟩ := latticeClass_eq_iff.1 h
    have h2 : (0 : ℝ) = 1 / 2 + i := by simpa using congrArg Complex.re hil
    have h3 : (2 * i + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * i + 1 : ℝ) = 0)
    omega
  have hsgn : ∀ p, (latticeClass p = latticeClass 0 → sgn p = 1) ∧
      (latticeClass p = latticeClass ((1 / 2 : ℝ) : ℂ) → sgn p = -1) := fun p =>
    ⟨fun h => if_pos ((re_eq_floor_iff_of_class h).2 (by simp)), fun h => if_neg fun hp => by
      have := (re_eq_floor_iff_of_class h).1 hp
      norm_num at this⟩
  have hεσ : ∀ i ≤ n, (ε i = true ↔ 0 < σ i) := by
    intro i hi
    obtain ⟨-, ⟨-, h1, -⟩, -⟩ := hdall i hi
    rw [hca i] at h1
    by_cases h : 0 < σ i
    · simp only [after, if_pos h, (hsgn 0).1 rfl, mul_one] at h1
      simp [ε, h1, h]
    · simp only [after, if_neg h, (hsgn _).2 rfl, mul_neg_one, neg_pos] at h1
      simp [ε, h1.not_gt, h]
  have hreturn : ∀ i < n, ε i ≠ ε (i + 1) →
      F.IsReturn (k ∘ g) (ν i) (ν (i + 1)) (c i) ∧
      latticeClass (c i (ν i)) = latticeClass (if ε i then 0 else ((1 / 2 : ℝ) : ℂ)) := by
    intro i hi hne
    have h1 := hεσ i hi.le
    have h2 := hεσ (i + 1) hi
    refine ⟨⟨hν (Nat.lt_succ_self i), hc i, hca i ▸ (hspot i).1, ?_, hclift i⟩, ?_⟩
    · rw [hca i, hcbQ i]
      congr 1
      by_cases p : 0 < σ i <;> by_cases q : 0 < σ (i + 1)
      · exact absurd ((h1.2 p).trans (h2.2 q).symm) hne
      · simp only [after, before, if_pos p, if_neg q]
      · simp only [after, before, if_neg p, if_pos q]
      · exact absurd ((Bool.eq_false_iff.2 fun e => p (h1.1 e)).trans
          (Bool.eq_false_iff.2 fun e => q (h2.1 e)).symm) hne
    · rw [hca i]
      congr 1
      by_cases p : 0 < σ i
      · simp only [after, if_pos p, h1.2 p, if_true]
      · simp only [after, if_neg p, Bool.eq_false_iff.2 fun e => p (h1.1 e), Bool.false_eq_true,
          if_false]
  -- the word
  set kw : ℕ → ℤ := fun i => K (c (i % n) (ν (i % n + 1))) - K (c (i % n) (ν (i % n)))
  let kA : C(closedBall (0 : ℂ) 1, A) := ⟨fun z => ⟨k z, hk z⟩, k.continuous.subtype_mk _⟩
  let eA : C(ℝ, A) := kA.comp g
  obtain ⟨Φ, hΦ, hoff, hon⟩ := VanKampen.exists_isCocycleOn_cut (H := FreeGroup Bool)
    (D := (Subtype.val : A → M) ⁻¹' D) (N := Subtype.val ⁻¹' N) (W := W ∘ Subtype.val)
    (s := s ∘ Subtype.val) (m := m ∘ Subtype.val)
    (hD.preimage continuous_subtype_val) (hN.preimage continuous_subtype_val) (preimage_mono hDN)
    (hW.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩)
    (hs.comp continuous_subtype_val.continuousOn fun x hx => ⟨x.2, hx⟩)
    (fun x hx => hs0 x ⟨x.2, hx⟩)
    (hm.comp continuous_subtype_val.continuousOn fun x hx => ⟨⟨x.2, hx.1⟩, hx.2⟩)
    (fun x hx => hWm x ⟨⟨x.2, hx.1⟩, hx.2⟩) (FreeGroup.of false) (FreeGroup.of true)
  have hline : ∀ {u v : ℝ}, u ≤ v → ∀ r : unitInterval, Path.segment u v r ∈ Icc u v :=
    fun huv r => by
      rw [← segment_eq_Icc huv (𝕜 := ℝ), ← Path.range_segment]
      exact mem_range_self r
  have hblock : ∀ i < n, Φ _ _ ((Path.segment (ν i + d) (ν (i + 1) + d)).map eA.continuous) =
      (FreeGroup.of false : FreeGroup Bool) ^ kw i * FreeGroup.mk [(true, ε (i + 1))] := by
    intro i hi
    obtain ⟨hgap, ⟨hu1, -, hu3⟩, ⟨hv1, hv2, hv3⟩, hN'⟩ := hdall i hi.le
    have hsplit : Φ _ _ ((Path.segment (ν i + d) (ν (i + 1) + d)).map eA.continuous) =
        Φ _ _ ((Path.segment (ν i + d) (ν (i + 1) - d)).map eA.continuous) *
          Φ _ _ ((Path.segment (ν (i + 1) - d) (ν (i + 1) + d)).map eA.continuous) := by
      rw [← hΦ.map_trans eA fun _ => mem_univ _]
      exact hΦ.map_eq eA (fun _ => mem_univ _) _ _
    rw [hsplit]
    congr 1
    · have hio : ∀ r, Path.segment (ν i + d) (ν (i + 1) - d) r ∈ Ioo (ν i) (ν (i + 1)) := fun r =>
        have hr := hline (u := ν i + d) (v := ν (i + 1) - d) (by linarith) r
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      refine hoff _ (fun r => ℓ (c i (Path.segment (ν i + d) (ν (i + 1) - d) r))) (kw i)
        (fun r => (hνoff i _ (hio r))) ((hℓ.comp ((hc i).mono Ioo_subset_Icc_self)
          fun t ht => (hclift i t ht).1).comp_continuous (Path.segment _ _).continuous hio)
        (fun r => ?_) hu1.1.2 hv1.1.2 ?_
      · rw [← he _ (hclift i _ (hio r)).1, (hclift i _ (hio r)).2]
        rfl
      · simp only [Path.source, Path.target, kw, Nat.mod_eq_of_lt hi, Int.cast_sub, comp_apply]
        rw [← hu3, ← hv3]
        rfl
    · rw [hon ((Path.segment (ν (i + 1) - d) (ν (i + 1) + d)).map eA.continuous) fun r =>
        hN' _ (hline (by linarith) r)]
      have hsv : 0 < s (k (g (ν (i + 1) + d))) ↔ ε (i + 1) = true := by simp [ε]
      have hsu : 0 < s (k (g (ν (i + 1) - d))) ↔ ε (i + 1) = false := by
        rw [← Bool.not_eq_true, hεσ (i + 1) hi]
        by_cases h : 0 < σ (i + 1)
        · have hb : sgn (c i (ν (i + 1))) = -1 := (hsgn _).2 (by simp [hcbQ i, before, h])
          rw [hb, mul_neg_one, neg_pos] at hv2
          simp [h, hv2.not_gt]
        · have hb : sgn (c i (ν (i + 1))) = 1 := (hsgn _).1 (by simp [hcbQ i, before, h])
          rw [hb, mul_one] at hv2
          simp [h, hv2]
      show (if 0 < s (k (g (ν (i + 1) - d))) then _ else _)⁻¹ *
        (if 0 < s (k (g (ν (i + 1) + d))) then _ else _) = _
      cases h : ε (i + 1) with
      | false =>
        rw [if_pos (hsu.2 h), if_neg (fun hh => by simp [hsv.1 hh] at h), mul_one]
        rfl
      | true =>
        rw [if_neg (fun hh => by simp [hsu.1 hh] at h), if_pos (hsv.2 h), inv_one, one_mul]
        rfl
  have hword : ((List.range n).map fun i =>
      (FreeGroup.of false : FreeGroup Bool) ^ kw i * FreeGroup.mk [(true, ε (i + 1))]).prod = 1 := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    rw [List.map_congr_left fun i hi => (hblock i (List.mem_range.1 hi)).symm,
      hΦ.prod_segments eA (fun i => ν i + d) n]
    refine hΦ.segment_of_factor g kA ?_
    have := hνn 0
    rw [zero_add] at this
    rw [this, show ν 0 + 1 + d = ν 0 + d + 1 by ring, hg]
  refine ⟨?_, ?_⟩
  · have hodd : ∀ b : Bool,
        FreeGroup.lift (fun b => if b then Multiplicative.ofAdd (1 : ZMod 2) else 1)
          (FreeGroup.mk [(true, b)]) = Multiplicative.ofAdd 1 := by
      decide
    have h2 := congrArg
      (FreeGroup.lift fun b => if b then Multiplicative.ofAdd (1 : ZMod 2) else 1) hword
    simp only [map_list_prod, List.map_map, Function.comp_def, _root_.map_mul, _root_.map_zpow,
      FreeGroup.lift_apply_of, Bool.false_eq_true, if_false, one_zpow, one_mul, hodd,
      List.map_const', List.prod_replicate, List.length_range, _root_.map_one] at h2
    rw [← ofAdd_nsmul, nsmul_one] at h2
    exact ZMod.natCast_eq_zero_iff_even.1 h2
  obtain ⟨i, -, hi, -, -, ⟨hk0, hε0⟩, -⟩ := FreeGroup.exists_two_pinches hn kw
    (fun i => ε (i + 1)) (fun i => by simp [kw])
    (fun i => by
      show ε (i + n + 1) = ε (i + 1)
      rw [show i + n + 1 = i + 1 + n by omega, hεper]) hword
  -- the pinch and the opposite turn
  set j := (i + 1) % n with hj
  have hjn : j < n := Nat.mod_lt _ hn
  have hε1 : ∀ q, ε ((i + 1) % n + q) = ε (i + 1 + q) := fun q => by
    rw [← hεper.map_mod_nat (i + 1 + q), ← hεper.map_mod_nat ((i + 1) % n + q), Nat.mod_add_mod]
  have hjne : ε j ≠ ε (j + 1) := by
    rw [show ε (j + 1) = ε (i + 1 + 1) from hε1 1, show ε j = ε (i + 1) from hεper.map_mod_nat (i + 1)]
    exact hε0
  have hkj : K (c j (ν (j + 1))) = K (c j (ν j)) := by
    have : kw j = 0 := by
      simp only [kw, hj, Nat.mod_mod]
      exact hk0
    simp only [kw, Nat.mod_eq_of_lt hjn] at this
    linarith
  obtain ⟨hret, hcls⟩ := hreturn j hjn hjne
  obtain ⟨u, v, huv⟩ := latticeClass_eq_iff.1 hret.class_eq
  have hzero : α 0 * u - β 0 * v = 0 := by
    have := hKadd _ hret.mem_start u v
    rw [← huv, hkj] at this
    linarith
  obtain ⟨p, q, hp, hq, hp1, hp2, hq1, hq2⟩ := FreeGroup.exists_opposite_turns hn hεper hjne
  cases hεj : ε j with
  | true =>
    obtain ⟨hret', hcls'⟩ := hreturn q hq (by simp [hq1, hq2])
    exact ⟨j, q, hjn, hq, c j, c q, hret, hret', by simpa [hεj] using hcls,
      by simpa [hq1] using hcls', Or.inl ⟨u, v, huv, hzero⟩⟩
  | false =>
    obtain ⟨hret', hcls'⟩ := hreturn p hp (by simp [hp1, hp2])
    exact ⟨p, j, hp, hjn, c p, c j, hret', hret, by simpa [hp1] using hcls',
      by simpa [hεj] using hcls, Or.inr ⟨u, v, huv, hzero⟩⟩

end LevelFrame

end Manifold3.SeifertIsotopy

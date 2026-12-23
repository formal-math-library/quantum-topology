/-
The strips crossed by the pieces of a circle and its crossings with the bottom circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Strips crossed and crossings with the bottom circle

Twice the real part of the chart glues with the first coordinates of the tori of the parts to one
map of a circle of the level to the circle. Its turns over a period are the strips crossed by the
pieces. Between two crossings with the bottom circle a lift runs from spot to spot, and at a
crossing the class of spots changes, so modulo two there are as many turns as crossings.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.two_dvd_sum_crossed_sub`
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Two real lifts of one map on an open interval have one increase over it. -/
private theorem sub_eq_sub_of_exp {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Ioo a b, Circle.exp (2 * π * f t) = Circle.exp (2 * π * g t)) :
    f b - f a = g b - g a := by
  obtain ⟨z, hz⟩ := nonempty_Ioo.2 hab
  have hd : EqOn (fun t => f t - g t) (fun _ => f z - g z) (Icc a b) :=
    EqOn.of_subset_closure (fun t ht => eq_of_intValued isPreconnected_Ioo
      ((hf.sub hg).mono Ioo_subset_Icc_self) (fun s hs => by
        obtain ⟨m, hm⟩ := exists_int_of_exp_eq (h s hs)
        exact ⟨m, by simp only [Pi.sub_apply]; linarith⟩) ht hz) (hf.sub hg) continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge
  have h₀ := hd (left_mem_Icc.2 hab.le)
  have h₁ := hd (right_mem_Icc.2 hab.le)
  simp only at h₀ h₁
  linarith

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- **Strips crossed and crossings.** Over a period the strips crossed by the pieces add up, modulo
two, to the number of crossings with the bottom circle. -/
theorem IsTautCircle.two_dvd_sum_crossed_sub (hT : F.IsTautCircle γ) {W : Fin 3 → M → Circle}
    {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → F.IsPartMap i (W i) (G i) (R i)) {n : ℕ} {μ : ℕ → ℝ} (hμ : StrictMono μ)
    (hμn : μ n = μ 0 + 1) (hμD : ∀ i ≤ n, (γ (μ i) : M) ∈ D)
    (hμoff : ∀ i < n, ∀ t ∈ Ioo (μ i) (μ (i + 1)), (γ t : M) ∉ D) {N : ℕ} {ν : ℕ → ℝ}
    (hν : StrictMono ν) (hνN : ν N = ν 0 + 1) {τ : ℕ → Fin 3}
    (hpiece : ∀ p, τ p ≠ 0 ∧ F.IsPiece (fun t => (γ t : M)) (τ p) (ν p) (ν (p + 1)))
    {θ : ℕ → ℝ → ℂ} (hθ : ∀ p, ContinuousOn (θ p) (Icc (ν p) (ν (p + 1))))
    (hθG : ∀ p, ∀ t ∈ Icc (ν p) (ν (p + 1)), G (τ p) (γ t) =
      (Circle.exp (2 * π * (θ p t).re), Circle.exp (2 * π * (θ p t).im)))
    {x : ℕ → ℤ} (hx : ∀ p, (θ p (ν (p + 1))).re - (θ p (ν p)).re = x p) :
    (2 : ℤ) ∣ (∑ p ∈ Finset.range N, x p) - n := by
  classical
  have hγ := hT.isCrossingCircle
  have hcont : Continuous fun t => (γ t : M) := continuous_subtype_val.comp γ.continuous
  -- the glued map
  set H : ℝ → Circle := fun t =>
    if (γ t : M) ∈ F.part 1 then (G 1 (γ t)).1 else (G 2 (γ t)).1 with hH
  have hHi : ∀ i : Fin 3, i ≠ 0 → ∀ t, (γ t : M) ∈ F.part i → H t = (G i (γ t)).1 := by
    intro i hi t ht
    simp only [hH]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [if_pos ht]
    · split_ifs with h1
      · have hD' := ((Set.ext_iff.1 F.inter_part _).1 ⟨h1, ht⟩).2
        rw [((hM 1 (by decide)).eq_one_iff _ ⟨h1, (γ t).2⟩).2 hD',
          ((hM 2 (by decide)).eq_one_iff _ ⟨ht, (γ t).2⟩).2 hD']
      · rfl
  have hcover : ∀ t, (γ t : M) ∈ F.part 1 ∨ (γ t : M) ∈ F.part 2 := fun t =>
    F.union_part.ge (F.level_subset (γ t).2).2
  have hHc : Continuous H := by
    rw [← continuousOn_univ, ← eq_univ_of_forall (s := {t | (γ t : M) ∈ F.part 1} ∪
      {t | (γ t : M) ∈ F.part 2}) hcover]
    have hon : ∀ i : Fin 3, i ≠ 0 → ContinuousOn H {t | (γ t : M) ∈ F.part i} := fun i hi =>
      (((hM i hi).continuousOn.comp hcont.continuousOn fun t ht => ⟨ht, (γ t).2⟩).fst).congr
        fun t ht => hHi i hi t ht
    exact (hon 1 (by decide)).union_of_isClosed (hon 2 (by decide))
      ((F.isClosed_part 1 (by decide)).preimage hcont)
      ((F.isClosed_part 2 (by decide)).preimage hcont)
  have hHchart : ∀ {z : ℂ} {t : ℝ}, z ∉ spots → F.chart z = γ t →
      H t = Circle.exp (2 * π * (2 * z.re)) := by
    intro z t hz ht
    have hmem : z ∈ spotStrip ⌊2 * z.re⌋ \ spots := ⟨⟨by linarith [Int.floor_le (2 * z.re)],
      by linarith [Int.lt_floor_add_one (2 * z.re)]⟩, hz⟩
    have hk : stripPart ⌊2 * z.re⌋ ≠ 0 := by unfold stripPart; split_ifs <;> decide
    have hin : (γ t : M) ∈ F.part (stripPart ⌊2 * z.re⌋) :=
      ht ▸ F.image_strip _ (mem_image_of_mem _ hmem)
    rw [hHi _ hk t hin, ← ht, (hM _ hk).chart_eq _ rfl z hmem]
  -- its lift
  set lo := min (μ 0) (ν 0)
  set hi := max (μ 0) (ν 0)
  have hlh : lo ≤ hi + 1 := (min_le_left _ _).trans (by linarith [le_max_left (μ 0) (ν 0)])
  obtain ⟨φ, hφ, hφe⟩ := exists_real_lift hlh hHc.continuousOn
  have hperH : ∀ t, H (t + 1) = H t := fun t => by simp only [hH, hγ.periodic t]
  have hper : φ (ν 0 + 1) - φ (ν 0) = φ (μ 0 + 1) - φ (μ 0) :=
    eq_of_intValued (isPreconnected_Icc (a := lo) (b := hi))
      (f := fun t => φ (t + 1) - φ t)
      ((hφ.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub
        (hφ.mono (Icc_subset_Icc le_rfl (by linarith))))
      (fun t ht => by
        obtain ⟨m, hm⟩ := exists_int_of_exp_eq (((hφe (t + 1) ⟨by linarith [ht.1],
          by linarith [ht.2]⟩).symm.trans (hperH t)).trans
            (hφe t ⟨ht.1, by linarith [ht.2]⟩))
        exact ⟨m, by linarith⟩)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
  -- over the pieces
  have hpieces : (((∑ p ∈ Finset.range N, x p : ℤ)) : ℝ) = φ (ν N) - φ (ν 0) := by
    rw [Int.cast_sum, ← Finset.sum_range_sub (fun p => φ (ν p)) N]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hI : Icc (ν p) (ν (p + 1)) ⊆ Icc lo (hi + 1) := Icc_subset_Icc
      ((min_le_right _ _).trans (hν.monotone (Nat.zero_le p)))
      ((hν.monotone (Finset.mem_range.1 hp)).trans (by linarith [le_max_right (μ 0) (ν 0)]))
    rw [← hx p]
    refine (sub_eq_sub_of_exp (hν p.lt_succ_self) (hφ.mono hI)
      (Complex.continuous_re.comp_continuousOn (hθ p)) fun t ht => ?_).symm
    have ht' := Ioo_subset_Icc_self ht
    rw [← hφe t (hI ht'), hHi _ (hpiece p).1 t ((hpiece p).2.mapsTo ht').1, hθG p t ht']
    rfl
  -- the classes of spots beside the crossings
  have hcls : ∀ i ≤ n, ∃ e : ℤ,
      Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] μ i) (𝓝 (latticeClass ⟨e / 2, 0⟩)) ∧
        Tendsto (fun s => F.torusPoint (γ s)) (𝓝[<] μ i)
          (𝓝 (latticeClass ⟨(e + 1) / 2, 0⟩)) := by
    intro i hi'
    have h₀ : (⟨((0 : ℤ) : ℝ) / 2, 0⟩ : ℂ) = 0 := Complex.ext (by simp) (by simp)
    have h₁ : (⟨(((0 : ℤ) : ℝ) + 1) / 2, 0⟩ : ℂ) = 0 + ((1 / 2 : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp)
    have h₂ : latticeClass (⟨(((1 : ℤ) : ℝ) + 1) / 2, 0⟩ : ℂ) = latticeClass 0 :=
      latticeClass_eq_iff.2 ⟨-1, 0, Complex.ext (by norm_num) (by simp)⟩
    obtain ⟨-, -, -, -, ⟨-, hr, hl⟩ | ⟨-, hl, hr⟩⟩ :=
      hγ.exists_sides_cases F zero_mem_spots (hμD i hi')
    · exact ⟨0, by rwa [h₀], by rwa [h₁]⟩
    · refine ⟨1, ?_, by rwa [h₂]⟩
      rwa [show (⟨((1 : ℤ) : ℝ) / 2, 0⟩ : ℂ) = 0 + ((1 / 2 : ℝ) : ℂ) from
        Complex.ext (by simp) (by simp)]
  have : Nonempty ℤ := ⟨0⟩
  choose! e he using hcls
  have hstep : ∀ i < n, ∃ m : ℤ,
      φ (μ (i + 1)) - φ (μ i) = ((e (i + 1) + 1 - e i + 2 * m : ℤ) : ℝ) := by
    intro i hi'
    have hspot : (⟨((e (i + 1) : ℝ) + 1) / 2, 0⟩ : ℂ) ∈ spots :=
      ⟨e (i + 1) + 1, 0, by simp, by simp⟩
    obtain ⟨c, hc, hca, -, hcb, hlift⟩ := F.exists_segment_lift (γ := fun s => (γ s : M)) hcont
      (hμ i.lt_succ_self) (fun t ht => ⟨(γ t).2, hμoff i hi' t ht⟩) hspot (he i hi'.le).1
      (he (i + 1) hi').2
    obtain ⟨m, l', hm⟩ := latticeClass_eq_iff.1 hcb.symm
    have hre : (c (μ (i + 1))).re = ((e (i + 1) : ℝ) + 1) / 2 + m := by
      have := congrArg Complex.re hm
      simpa using this
    have hI : Icc (μ i) (μ (i + 1)) ⊆ Icc lo (hi + 1) := Icc_subset_Icc
      ((min_le_left _ _).trans (hμ.monotone (Nat.zero_le i)))
      ((hμ.monotone hi').trans (by linarith [le_max_left (μ 0) (ν 0)]))
    refine ⟨m, ?_⟩
    rw [sub_eq_sub_of_exp (hμ i.lt_succ_self) (hφ.mono hI)
      (g := fun t => 2 * (c t).re) (continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn hc)) fun t ht => by
        rw [← hφe t (hI (Ioo_subset_Icc_self ht)), hHchart (hlift t ht).1 (hlift t ht).2]]
    simp only [hre, hca]
    push_cast
    ring
  choose! m hm using hstep
  have hcross : φ (μ n) - φ (μ 0) =
      ((e n - e 0 + n + 2 * ∑ i ∈ Finset.range n, m i : ℤ) : ℝ) := by
    rw [← Finset.sum_range_sub (fun i => φ (μ i)) n,
      Finset.sum_congr rfl fun i hi' => hm i (Finset.mem_range.1 hi'), ← Int.cast_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => e i) n]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    ring
  -- the class returns after a period
  obtain ⟨l, hl⟩ : ∃ l : ℤ, e n = e 0 + 2 * l := by
    have hsh : Tendsto (fun s : ℝ => s - 1) (𝓝[>] μ n) (𝓝[>] μ 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : μ n < s) =>
        show μ 0 < s - 1 by linarith⟩
      exact ((continuous_sub_right (1 : ℝ)).tendsto' _ _ (by linarith)).mono_left nhdsWithin_le_nhds
    have h : Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] μ n)
        (𝓝 (latticeClass ⟨e 0 / 2, 0⟩)) := ((he 0 (Nat.zero_le n)).1.comp hsh).congr fun s => by
      simp only [Function.comp_apply, hγ.periodic.sub_eq s]
    obtain ⟨i, l', hi'⟩ := latticeClass_eq_iff.1 (tendsto_nhds_unique h (he n le_rfl).1)
    refine ⟨i, ?_⟩
    have := congrArg Complex.re hi'
    simp at this
    exact_mod_cast (show (e n : ℝ) = e 0 + 2 * i by linarith)
  have hsum : ∑ p ∈ Finset.range N, x p = e n - e 0 + n + 2 * ∑ i ∈ Finset.range n, m i := by
    have : φ (ν N) - φ (ν 0) = φ (μ n) - φ (μ 0) := by rw [hνN, hμn, hper]
    exact_mod_cast hpieces.trans (this.trans hcross)
  exact ⟨l + ∑ i ∈ Finset.range n, m i, by rw [hsum, hl]; ring⟩

end LevelFrame

end Manifold3.SeifertIsotopy

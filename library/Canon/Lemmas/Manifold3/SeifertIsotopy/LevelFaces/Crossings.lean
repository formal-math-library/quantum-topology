/-
The transverse crossings of a periodic function, and two paths that cross in a strip.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossings

A function of period one that crosses a value transversely crosses it `2 m` times a period, up and
down alternately. Two paths across a strip with ends in opposite orders on the two edges meet.

## Main results

* `Manifold3.SeifertIsotopy.exists_crossings`
* `Manifold3.SeifertIsotopy.exists_meet_of_crossed`
-/

open Set Function Filter Topology
open scoped Real unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A function that crosses up at `a` and at `b` has a zero between them. -/
theorem exists_zero_of_deriv_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (ha : f a = 0) (hb : f b = 0) {fa fb : ℝ} (hda : HasDerivAt f fa a) (hdb : HasDerivAt f fb b)
    (hfa : 0 < fa) (hfb : 0 < fb) : ∃ x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x, hx, hax, hxb⟩ : ∃ x, 0 < f x ∧ a < x ∧ x < (a + b) / 2 := by
    have h := ((hasDerivAt_iff_tendsto_slope.1 hda).mono_left
      (nhdsWithin_mono a (fun x hx => (ne_of_gt hx : x ≠ a) : Ioi a ⊆ {a}ᶜ))).eventually
        (lt_mem_nhds hfa)
    obtain ⟨x, hx, hax, hxm⟩ := (h.and ((eventually_mem_nhdsWithin (a := a) (s := Ioi a)).and
      (nhdsWithin_le_nhds (gt_mem_nhds (show a < (a + b) / 2 by linarith))))).exists
    rw [slope_def_field, ha, sub_zero] at hx
    exact ⟨x, (div_pos_iff_of_pos_right (sub_pos.2 hax)).1 hx, hax, hxm⟩
  obtain ⟨y, hy, hyb, hby⟩ : ∃ y, f y < 0 ∧ y < b ∧ (a + b) / 2 < y := by
    have h := ((hasDerivAt_iff_tendsto_slope.1 hdb).mono_left
      (nhdsWithin_mono b (fun x hx => (ne_of_lt hx : x ≠ b) : Iio b ⊆ {b}ᶜ))).eventually
        (lt_mem_nhds hfb)
    obtain ⟨y, hy, hyb, hby⟩ := (h.and ((eventually_mem_nhdsWithin (a := b) (s := Iio b)).and
      (nhdsWithin_le_nhds (lt_mem_nhds (show (a + b) / 2 < b by linarith))))).exists
    rw [slope_def_field, hb, sub_zero] at hy
    refine ⟨y, ?_, hyb, hby⟩
    rcases lt_or_ge (f y) 0 with h' | h'
    · exact h'
    · exact absurd (div_nonpos_of_nonneg_of_nonpos h' (sub_nonpos.2 (le_of_lt hyb))) hy.not_ge
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (by linarith : x ≤ y) hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨hy.le, hx.le⟩)
  exact ⟨z, ⟨hax.trans_le hz.1, hz.2.trans_lt hyb⟩, hz0⟩

/-- **The crossings of a periodic function** are enumerated in order, an even number a period,
up and down alternately. -/
theorem exists_crossings {f : ℝ → ℝ} (hf : Continuous f) (hper : Periodic f 1) {f' : ℝ → ℝ}
    (hd : ∀ s, f s = 0 → HasDerivAt f (f' s) s) (hne : ∀ s, f s = 0 → f' s ≠ 0)
    (hex : ∃ s, f s = 0) :
    ∃ (m : ℕ) (ζ : ℤ → ℝ), 0 < m ∧ StrictMono ζ ∧ (∀ s, f s = 0 ↔ ∃ i, ζ i = s) ∧
      (∀ i, ζ (i + (2 * m : ℕ)) = ζ i + 1) ∧
      ∀ i j, (0 < f' (ζ i) ↔ 0 < f' (ζ j)) ↔ Even (j - i) := by
  classical
  have hfin : ({s | f s = 0} ∩ Icc 0 1).Finite := by
    have hiso : ∀ s : ℝ, ∃ V ∈ 𝓝 s, ∀ x ∈ V, f x = 0 → x = s := fun s => by
      by_cases hs : f s = 0
      · exact ⟨_, eventually_nhdsWithin_iff.1 ((hd s hs).eventually_ne (c := (0 : ℝ)) (hne s hs)),
          fun x hx hx0 => by_contra fun h => hx h hx0⟩
      · exact ⟨_, hf.continuousAt.eventually_ne hs, fun x hx hx0 => absurd hx0 hx⟩
    choose V hV hVs using hiso
    obtain ⟨T, -, hT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover V fun s _ => hV s
    refine T.finite_toSet.subset fun s hs => ?_
    obtain ⟨r, hr, hsr⟩ := mem_iUnion₂.1 (hT hs.2)
    exact (hVs r s hsr hs.1) ▸ hr
  set Z : Finset ℝ := hfin.toFinset.filter fun s => s < 1
  have hZ : ∀ s, s ∈ Z ↔ f s = 0 ∧ s ∈ Ico (0 : ℝ) 1 := fun s => by
    simp only [Z, Finset.mem_filter, Set.Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq, mem_Icc,
      mem_Ico]
    exact ⟨fun ⟨⟨h, ⟨h0, _⟩⟩, h1⟩ => ⟨h, h0, h1⟩, fun ⟨h, h0, h1⟩ => ⟨⟨h, h0, h1.le⟩, h1⟩⟩
  have hN : 0 < Z.card := by
    obtain ⟨s, hs⟩ := hex
    refine Finset.card_pos.2 ⟨Int.fract s, (hZ _).2 ⟨?_, Int.fract_nonneg s, Int.fract_lt_one s⟩⟩
    rw [← hs, Int.fract, show s - (⌊s⌋ : ℝ) = s - (⌊s⌋ : ℤ) * 1 by rw [mul_one]]
    exact hper.sub_int_mul_eq ⌊s⌋
  set N := Z.card
  let e := Z.orderEmbOfFin (rfl : Z.card = N)
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  let res : ℤ → Fin N := fun i => ⟨(i % N).toNat, by
    have := Int.emod_lt_of_pos i hNZ
    have := Int.emod_nonneg i hNZ.ne'
    omega⟩
  let ζ : ℤ → ℝ := fun i => e (res i) + (i / N : ℤ)
  have heI : ∀ l, e l ∈ Ico (0 : ℝ) 1 := fun l => ((hZ _).1 (Z.orderEmbOfFin_mem rfl l)).2
  have hmono : StrictMono ζ := fun i i' hii => by
    rcases (Int.ediv_le_ediv hNZ hii.le).eq_or_lt with heq | hlt
    · simp only [ζ, heq, add_lt_add_iff_right]
      refine e.strictMono (Fin.mk_lt_mk.2 ?_)
      have := Int.ediv_mul_add_emod i N
      have := Int.ediv_mul_add_emod i' N
      have := Int.emod_nonneg i hNZ.ne'
      rw [heq] at *
      omega
    · have : ((i / N : ℤ) : ℝ) + 1 ≤ (i' / N : ℤ) := by exact_mod_cast hlt
      linarith [(heI (res i)).2, (heI (res i')).1]
  have hzero : ∀ s, f s = 0 ↔ ∃ i, ζ i = s := fun s => by
    constructor
    · intro hs
      have hmem : Int.fract s ∈ Z := by
        refine (hZ _).2 ⟨?_, Int.fract_nonneg s, Int.fract_lt_one s⟩
        rw [← hs, Int.fract, show s - (⌊s⌋ : ℝ) = s - (⌊s⌋ : ℤ) * 1 by rw [mul_one]]
        exact hper.sub_int_mul_eq ⌊s⌋
      obtain ⟨l, hl⟩ : Int.fract s ∈ range e := by
        rw [show range e = (Z : Set ℝ) from Finset.range_orderEmbOfFin Z rfl]
        exact hmem
      refine ⟨l + ⌊s⌋ * N, ?_⟩
      have h1 : ((l : ℕ) : ℤ) < N := by exact_mod_cast l.2
      have h2 : ((l : ℤ) + ⌊s⌋ * N) % N = l := by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) h1]
      have h3 : ((l : ℤ) + ⌊s⌋ * N) / N = ⌊s⌋ := by
        rw [Int.add_mul_ediv_right _ _ hNZ.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) h1,
          zero_add]
      have h4 : res ((l : ℤ) + ⌊s⌋ * N) = l := Fin.ext (by simp only [res, h2, Int.toNat_natCast])
      show e (res _) + ((_ : ℤ) : ℝ) = s
      rw [h4, h3, hl, Int.fract_add_floor]
    · rintro ⟨i, rfl⟩
      show f (e (res i) + ((i / N : ℤ) : ℝ)) = 0
      rw [show ((i / N : ℤ) : ℝ) = (i / N : ℤ) * (1 : ℝ) by rw [mul_one], hper.int_mul]
      exact ((hZ _).1 (Z.orderEmbOfFin_mem rfl _)).1
  have hshift : ∀ i : ℤ, ζ (i + N) = ζ i + 1 := fun i => by
    have h1 : res (i + N) = res i := Fin.ext (by simp only [res, Int.add_emod_right])
    show e (res (i + N)) + ((_ : ℤ) : ℝ) = e (res i) + ((_ : ℤ) : ℝ) + 1
    rw [h1, Int.add_ediv_of_dvd_right (dvd_refl (N : ℤ)), Int.ediv_self hNZ.ne']
    push_cast
    ring
  -- consecutive crossings are opposite
  have halt : ∀ i, (0 < f' (ζ (i + 1)) ↔ ¬0 < f' (ζ i)) := fun i => by
    have h0 : ∀ i, f (ζ i) = 0 := fun i => (hzero _).2 ⟨i, rfl⟩
    have hno : ∀ x ∈ Ioo (ζ i) (ζ (i + 1)), f x ≠ 0 := fun x hx hx0 => by
      obtain ⟨l, rfl⟩ := (hzero x).1 hx0
      exact absurd (hmono.lt_iff_lt.1 hx.2) (by have := hmono.lt_iff_lt.1 hx.1; omega)
    have hlt := hmono (show i < i + 1 by omega)
    constructor
    · intro h1 h2
      obtain ⟨x, hx, hx0⟩ := exists_zero_of_deriv_pos hf hlt (h0 _) (h0 _) (hd _ (h0 _))
        (hd _ (h0 _)) h2 h1
      exact hno x hx hx0
    · intro h2
      by_contra h1
      obtain ⟨x, hx, hx0⟩ := exists_zero_of_deriv_pos (f := fun s => -f s) hf.neg hlt (by simp [h0])
        (by simp [h0]) (hd _ (h0 _)).neg (hd _ (h0 _)).neg
        (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h2) (hne _ (h0 _))))
        (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) (hne _ (h0 _))))
      exact hno x hx (neg_eq_zero.1 hx0)
  have hpar : ∀ i d, (0 < f' (ζ i) ↔ 0 < f' (ζ (i + d))) ↔ Even d := fun i d => by
    induction d using Int.induction_on with
    | zero => simp
    | succ d ih =>
      rw [Int.even_add_one, ← add_assoc, halt, ← ih]
      tauto
    | pred d ih =>
      have h := halt (i + (-(d : ℤ) - 1))
      rw [show i + (-(d : ℤ) - 1) + 1 = i + -(d : ℤ) by ring] at h
      rw [show -(d : ℤ) = -(d : ℤ) - 1 + 1 by ring, Int.even_add_one] at ih
      rw [show i + (-(d : ℤ) - 1 + 1) = i + -(d : ℤ) by ring, h] at ih
      tauto
  obtain ⟨m, hm⟩ : Even N := by
    have h : f' (ζ ((0 : ℤ) + N)) = f' (ζ 0) := by
      rw [hshift]
      have h0 := (hzero (ζ 0)).2 ⟨0, rfl⟩
      have h1 : f (ζ 0 + 1) = 0 := (hper _).trans h0
      refine ((hd _ h1).comp_add_const (ζ 0) 1).unique ?_
      rw [show (fun x => f (x + 1)) = f from funext hper]
      exact hd _ h0
    exact (Int.even_coe_nat N).1 ((hpar 0 N).1 (by rw [h]))
  refine ⟨m, ζ, by omega, hmono, hzero, fun i => ?_, fun i j => ?_⟩
  · rw [show ((2 * m : ℕ) : ℤ) = N by exact_mod_cast (by omega : 2 * m = N)]
    exact hshift i
  · have := hpar i (j - i)
    rwa [add_sub_cancel] at this

/-- **Paths that cross in a strip meet**: paths across the strip that start on the left in one
order and end on the right in the other. -/
theorem exists_meet_of_crossed {w w' : ℝ → ℝ × ℝ} (hw : ContinuousOn w (Icc (-1) 1))
    (hw' : ContinuousOn w' (Icc (-1) 1)) (hin : ∀ y ∈ Icc (-1 : ℝ) 1, |(w y).1| ≤ 1)
    (hin' : ∀ y ∈ Icc (-1 : ℝ) 1, |(w' y).1| ≤ 1) (h1 : (w (-1)).1 = -1) (h1' : (w' (-1)).1 = -1)
    (h2 : (w 1).1 = 1) (h2' : (w' 1).1 = 1) (hlt : (w (-1)).2 < (w' (-1)).2)
    (hgt : (w' 1).2 < (w 1).2) :
    ∃ y ∈ Icc (-1 : ℝ) 1, ∃ r ∈ Icc (-1 : ℝ) 1, w y = w' r := by
  by_contra! hne
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let ι : I → ℝ := fun s => 2 * (s : ℝ) - 1
  have hι : ∀ s : I, ι s ∈ Icc (-1 : ℝ) 1 := fun s =>
    ⟨by simp only [ι]; linarith [s.2.1], by simp only [ι]; linarith [s.2.2]⟩
  have hιc : Continuous ι := by fun_prop
  have hι0 : ι 0 = -1 := by simp [ι]
  have hι1 : ι 1 = 1 := by simp [ι]; norm_num
  -- the difference, as a complex number
  let H : I × I → ℂ := fun p =>
    ⟨(w' (ι p.2)).2 - (w (ι p.1)).2, (w' (ι p.2)).1 - (w (ι p.1)).1⟩
  have hHc : Continuous H := by
    have e1 := hw.comp_continuous (hιc.comp (continuous_fst (X := I) (Y := I))) fun p => hι p.1
    have e2 := hw'.comp_continuous (hιc.comp (continuous_snd (X := I) (Y := I))) fun p => hι p.2
    exact Complex.equivRealProdCLM.symm.continuous.comp ((e2.snd.sub e1.snd).prodMk (e2.fst.sub e1.fst))
  have hH0 : ∀ p, H p ≠ 0 := fun p h => hne _ (hι p.1) _ (hι p.2) (Prod.ext
    (by have := congrArg Complex.im h; simp [H] at this; linarith)
    (by have := congrArg Complex.re h; simp [H] at this; linarith))
  let D : I × I → Circle := fun p => ⟨H p / (‖H p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hH0 p))])⟩
  have hDc : Continuous D := (hHc.div (Complex.continuous_ofReal.comp hHc.norm) fun p =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hH0 p))).subtype_mk _
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (D (0, 0))
  obtain ⟨A, ⟨-, hA⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨D, hDc⟩ (0, 0)
    e₀ he₀
  have hH : ∀ p, (H p).re = ‖H p‖ * Real.cos (A p) ∧ (H p).im = ‖H p‖ * Real.sin (A p) := fun p => by
    have h : (Circle.exp (A p) : ℂ) = H p / (‖H p‖ : ℂ) := congrArg Subtype.val (congrFun hA p)
    rw [Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hH0 p)))] at h
    constructor
    · conv_lhs => rw [← h]
      simp only [mul_comm _ ((‖H p‖ : ℂ)), Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · conv_lhs => rw [← h]
      simp only [mul_comm _ ((‖H p‖ : ℂ)), Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hn : ∀ p, 0 < ‖H p‖ := fun p => norm_pos_iff.2 (hH0 p)
  have hAc : Continuous A := A.continuous
  -- along a path in a half plane the angle stays in a half turn
  have key : ∀ (γ : C(I, I × I)) (k : ℤ) (ε : ℝ), (ε = 1 ∨ ε = -1) →
      A (γ 0) = k * (2 * π) → (H (γ 1)).im = 0 → (H (γ 1)).re < 0 →
      (∀ s, 0 ≤ ε * (H (γ s)).im) → A (γ 1) = k * (2 * π) + ε * π := by
    intro γ k ε hε h0 hend hre hsign
    set a : I → ℝ := fun s => ε * (A (γ s) - k * (2 * π))
    have hac : Continuous a := continuous_const.mul ((hAc.comp γ.continuous).sub continuous_const)
    have hsin : ∀ s, 0 ≤ Real.sin (a s) := fun s => by
      have him := hsign s
      rw [(hH (γ s)).2] at him
      have hs : ε * Real.sin (A (γ s)) = Real.sin (a s) := by
        rcases hε with rfl | rfl
        · simp only [a, one_mul, Real.sin_sub_int_mul_two_pi]
        · simp only [a, neg_one_mul, Real.sin_neg, Real.sin_sub_int_mul_two_pi]
      rw [← hs]
      exact nonneg_of_mul_nonneg_right (by rwa [← mul_assoc, mul_comm _ ε, mul_assoc]) (hn _)
    have hrange : ∀ s, a s ∈ Icc 0 π := by
      have hoff : ∀ s, a s ∉ Ioo (-π) 0 ∧ a s ∉ Ioo π (2 * π) := fun s =>
        ⟨fun h => (hsin s).not_gt (Real.sin_neg_of_neg_of_neg_pi_lt h.2 h.1), fun h => by
          have := Real.sin_neg_of_neg_of_neg_pi_lt (x := a s - 2 * π) (by linarith [h.2])
            (by linarith [h.1])
          rw [Real.sin_sub_two_pi] at this
          exact (hsin s).not_gt this⟩
      have ha0 : a 0 = 0 := by simp [a, h0]
      intro s
      refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
      · have hm : max (a s) (-π / 2) ∈ range a := (isPreconnected_range hac).Icc_subset (mem_range_self s) (mem_range_self 0)
          ⟨le_max_left _ _, by rw [ha0]; exact max_le h.le (by linarith [Real.pi_pos])⟩
        obtain ⟨r, hr⟩ := hm
        exact (hoff r).1 ⟨by rw [hr]; exact lt_max_of_lt_right (by linarith [Real.pi_pos]),
          by rw [hr]; exact max_lt h (by linarith [Real.pi_pos])⟩
      · have hm : min (a s) (3 * π / 2) ∈ range a := (isPreconnected_range hac).Icc_subset (mem_range_self 0) (mem_range_self s)
          ⟨by rw [ha0]; exact le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
            min_le_left _ _⟩
        obtain ⟨r, hr⟩ := hm
        exact (hoff r).2 ⟨by rw [hr]; exact lt_min h (by linarith [Real.pi_pos]),
          by rw [hr]; exact min_lt_of_right_lt (by linarith [Real.pi_pos])⟩
    have hcos : Real.cos (a 1) < 0 := by
      rw [(hH (γ 1)).1] at hre
      have : Real.cos (a 1) = Real.cos (A (γ 1)) := by
        rcases hε with rfl | rfl
        · simp only [a, one_mul, Real.cos_sub_int_mul_two_pi]
        · simp only [a, neg_one_mul, Real.cos_neg, Real.cos_sub_int_mul_two_pi]
      rw [this]
      exact neg_of_mul_neg_right hre (hn _).le
    have hsin0 : Real.sin (a 1) = 0 := by
      rw [(hH (γ 1)).2, mul_eq_zero] at hend
      have h := hend.resolve_left (hn _).ne'
      rcases hε with rfl | rfl
      · simp only [a, one_mul, Real.sin_sub_int_mul_two_pi]; exact h
      · simp only [a, neg_one_mul, Real.sin_neg, Real.sin_sub_int_mul_two_pi, h, neg_zero]
    have haπ : a 1 = π := by
      rcases (hrange 1).2.eq_or_lt with h | h
      · exact h
      rcases (hrange 1).1.eq_or_lt with h' | h'
      · rw [← h', Real.cos_zero] at hcos
        linarith
      · exact absurd hsin0 (Real.sin_pos_of_mem_Ioo ⟨h', h⟩).ne'
    have : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    calc A (γ 1) = k * (2 * π) + ε * a 1 := by simp only [a, ← mul_assoc, this]; ring
      _ = _ := by rw [haπ]
  have him0 : (H (0, 0)).im = 0 := by simp [H, hι0, h1, h1']
  have hre0 : 0 < (H (0, 0)).re := by simp [H, hι0]; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, A (0, 0) = k * (2 * π) := by
    rw [(hH _).2, mul_eq_zero, Real.sin_eq_zero_iff] at him0
    obtain ⟨n, hn'⟩ := him0.resolve_left (hn _).ne'
    rw [(hH _).1, ← hn'] at hre0
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by rw [← hn']; push_cast; ring⟩
    · refine absurd hre0 (not_lt.2 ?_)
      rw [show ((2 * k + 1 : ℤ) : ℝ) * π = π + k * (2 * π) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi]
      linarith [hn (0, 0)]
  -- the two halves of the boundary of the square
  let lo : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ))
  let hi : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  have hlo : Continuous lo := continuous_projIcc.comp (by fun_prop)
  have hhi : Continuous hi := continuous_projIcc.comp (by fun_prop)
  have hlo0 : lo 0 = 0 := Subtype.ext (by simp [lo, projIcc])
  have hhi0 : hi 0 = 0 := Subtype.ext (by simp [hi, projIcc])
  have hlo1 : lo 1 = 1 := Subtype.ext (by simp [lo, projIcc])
  have hhi1 : hi 1 = 1 := Subtype.ext (by simp [hi, projIcc]; norm_num)
  have hcases : ∀ s : I, hi s = 0 ∨ lo s = 1 := fun s => by
    rcases le_total (2 * (s : ℝ)) 1 with h | h
    · exact Or.inl (projIcc_of_le_left _ (by linarith))
    · exact Or.inr (projIcc_of_right_le _ h)
  have hend : (H (1, 1)).im = 0 ∧ (H (1, 1)).re < 0 := by
    refine ⟨by simp [H, hι1, h2, h2'], ?_⟩
    simp [H, hι1]
    linarith
  have e1 := key ⟨fun s => (hi s, lo s), hhi.prodMk hlo⟩ k 1 (Or.inl rfl) (by simpa [hlo0, hhi0])
    (by simpa [hlo1, hhi1] using hend.1) (by simpa [hlo1, hhi1] using hend.2) fun s => by
      rw [one_mul]
      rcases hcases s with h | h
      · simp [H, h, hι0, h1]
        linarith [(abs_le.1 (hin' _ (hι (lo s)))).1]
      · simp [H, h, hι1, h2']
        linarith [(abs_le.1 (hin _ (hι (hi s)))).2]
  have e2 := key ⟨fun s => (lo s, hi s), hlo.prodMk hhi⟩ k (-1) (Or.inr rfl) (by simpa [hlo0, hhi0])
    (by simpa [hlo1, hhi1] using hend.1) (by simpa [hlo1, hhi1] using hend.2) fun s => by
      rw [neg_one_mul, neg_nonneg]
      rcases hcases s with h | h
      · simp [H, h, hι0, h1']
        linarith [(abs_le.1 (hin _ (hι (lo s)))).1]
      · simp [H, h, hι1, h2]
        linarith [(abs_le.1 (hin' _ (hι (hi s)))).2]
  simp only [ContinuousMap.coe_mk, hlo1, hhi1] at e1 e2
  linarith [Real.pi_pos]

end Manifold3.SeifertIsotopy

end

/-
The lower half of a round disc with holes centred on the real axis.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.CutHomeomorph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The lower half of a disc with holes on the axis

In the unit disc, disjoint smaller discs centred on the real axis are removed.  The part below the
axis is the inside of a Jordan curve, an isotopy which moves none of the removed points pushes
every point of the axis left over into it, and an injective map which commutes with complex
conjugation and keeps one point below the axis there keeps all of it there.

## Main definitions

* `ShortProofs.TuraevViroExtended.holedLowerHalf`: the part below the axis.
* `ShortProofs.TuraevViroExtended.holesTop`: the graph that bounds it from above.

## Main results

* `exists_isJordanCurve_lowerHalf`: the curve.
* `exists_isotopy_push_down`: the push off the axis.
* `mapsTo_im_neg`: halves are kept.
-/

open Set Function Metric Topology ComplexConjugate Jordan
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : ℕ} {c r : Fin k → ℝ}

/-- The points of the open unit disc below the axis and outside all holes. -/
def holedLowerHalf (c r : Fin k → ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ z.im < 0 ∧ ∀ i, r i < ‖z - c i‖}

/-- The height of the top of the lower half over a point of the axis. -/
def holesTop (c r : Fin k → ℝ) (x : ℝ) : ℝ :=
  -√(∑ i, max 0 (r i ^ 2 - (x - c i) ^ 2))

private theorem sq_norm_coord (z : ℂ) (a : ℝ) : ‖z - a‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private theorem norm_lt_one_iff {z : ℂ} : ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
  have h := sq_norm_coord z 0
  simp at h
  rw [← h]
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).symm

theorem continuous_holesTop (c r : Fin k → ℝ) : Continuous (holesTop c r) := by
  unfold holesTop
  fun_prop

theorem holesTop_nonpos (c r : Fin k → ℝ) (x : ℝ) : holesTop c r x ≤ 0 :=
  neg_nonpos.2 (Real.sqrt_nonneg _)

variable (hin : ∀ i, 0 < r i ∧ |c i| + r i < 1) (hdisj : ∀ i j, i ≠ j → r i + r j ≤ |c i - c j|)
include hin hdisj

/-- Below the graph of the top is outside the holes. -/
theorem lt_holesTop_iff {x y : ℝ} :
    y < holesTop c r x ↔ y < 0 ∧ ∀ i, r i < ‖(⟨x, y⟩ : ℂ) - c i‖ := by
  have hnorm : ∀ i, r i < ‖(⟨x, y⟩ : ℂ) - c i‖ ↔ r i ^ 2 - (x - c i) ^ 2 < y ^ 2 := fun i => by
    rw [← pow_lt_pow_iff_left₀ (hin i).1.le (norm_nonneg _) two_ne_zero, sq_norm_coord]
    constructor <;> intro h <;> linarith
  by_cases hex : ∃ i, 0 < r i ^ 2 - (x - c i) ^ 2
  · obtain ⟨i, hi⟩ := hex
    have hzero : ∀ j ≠ i, r j ^ 2 - (x - c j) ^ 2 ≤ 0 := fun j hj => by
      by_contra h
      have h1 : |x - c i| < r i := abs_lt_of_sq_lt_sq (by linarith) (hin i).1.le
      have h2 : |x - c j| < r j := abs_lt_of_sq_lt_sq (by linarith) (hin j).1.le
      have := abs_sub_le (c i) x (c j)
      rw [abs_sub_comm (c i) x] at this
      linarith [hdisj i j (Ne.symm hj)]
    have hsum : ∑ j, max 0 (r j ^ 2 - (x - c j) ^ 2) = r i ^ 2 - (x - c i) ^ 2 := by
      rw [Finset.sum_eq_single i (fun j _ hj => max_eq_left (hzero j hj)) (by simp)]
      exact max_eq_right hi.le
    simp only [holesTop, hsum, lt_neg]
    constructor
    · intro h
      have h0 : y < 0 := by linarith [Real.sqrt_nonneg (r i ^ 2 - (x - c i) ^ 2)]
      refine ⟨h0, fun j => (hnorm j).2 ?_⟩
      by_cases hj : j = i
      · subst hj
        have := (Real.sqrt_lt hi.le (by linarith)).1 h
        linarith [neg_sq y]
      · nlinarith [hzero j hj]
    · rintro ⟨h0, h⟩
      rw [Real.sqrt_lt hi.le (by linarith), neg_sq]
      exact (hnorm i).1 (h i)
  · push Not at hex
    have hsum : ∑ j, max 0 (r j ^ 2 - (x - c j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ => max_eq_left (hex j)
    simp only [holesTop, hsum, Real.sqrt_zero, neg_zero]
    exact ⟨fun h => ⟨h, fun j => (hnorm j).2 (by nlinarith [hex j])⟩, fun h => h.1⟩

omit hdisj in
/-- Over the ends of the axis the top is on the axis. -/
theorem holesTop_eq_zero {x : ℝ} (hx : x = 1 ∨ x = -1) : holesTop c r x = 0 := by
  have h : ∀ i, r i ^ 2 - (x - c i) ^ 2 ≤ 0 := fun i => by
    obtain ⟨h0, h1⟩ := hin i
    have := abs_le.1 (le_refl |c i|)
    rcases hx with rfl | rfl <;> nlinarith
  simp [holesTop, Finset.sum_eq_zero fun i _ => max_eq_left (h i)]

/-- Between the ends of the axis the top is inside the circle. -/
theorem sq_add_sq_holesTop {x : ℝ} (hx : |x| < 1) : x ^ 2 + holesTop c r x ^ 2 < 1 := by
  have hx2 : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [holesTop, neg_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => le_max_left _ _)]
  by_cases hex : ∃ i, 0 < r i ^ 2 - (x - c i) ^ 2
  · obtain ⟨i, hi⟩ := hex
    have hzero : ∀ j ≠ i, r j ^ 2 - (x - c j) ^ 2 ≤ 0 := fun j hj => by
      by_contra h
      have h1 : |x - c i| < r i := abs_lt_of_sq_lt_sq (by linarith) (hin i).1.le
      have h2 : |x - c j| < r j := abs_lt_of_sq_lt_sq (by linarith) (hin j).1.le
      have := abs_sub_le (c i) x (c j)
      rw [abs_sub_comm (c i) x] at this
      linarith [hdisj i j (Ne.symm hj)]
    rw [Finset.sum_eq_single i (fun j _ hj => max_eq_left (hzero j hj)) (by simp),
      max_eq_right hi.le]
    obtain ⟨h0, h1⟩ := hin i
    have h2 : |x - c i| < r i := abs_lt_of_sq_lt_sq (by linarith) h0.le
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    obtain ⟨h5, h6⟩ := abs_le.1 (le_refl |c i|)
    nlinarith [abs_nonneg (c i), sq_abs (c i)]
  · push Not at hex
    rw [Finset.sum_eq_zero fun j _ => max_eq_left (hex j)]
    linarith

omit hin hdisj in
/-- Over a point of the axis outside the holes the top is on the axis. -/
theorem holesTop_of_forall_le {x : ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i, r i ≤ |x - c i|) :
    holesTop c r x = 0 := by
  simp only [holesTop, neg_eq_zero]
  rw [Finset.sum_eq_zero fun i _ => max_eq_left ?_, Real.sqrt_zero]
  rw [sub_nonpos, ← sq_abs (x - c i)]
  exact pow_le_pow_left₀ (hr i) (h i) 2

/-- **The lower half is the inside of a Jordan curve**, the rest of its closure, which holds the
top over the axis. -/
theorem exists_isJordanCurve_lowerHalf :
    ∃ J, IsJordanCurve J ∧ inside J = holedLowerHalf c r ∧
      J = closure (holedLowerHalf c r) \ holedLowerHalf c r ∧
      ∀ x : ℝ, |x| ≤ 1 → (⟨x, holesTop c r x⟩ : ℂ) ∈ J := by
  set U := holedLowerHalf c r
  set l := holesTop c r
  let f : ℂ → ℂ := fun z => if 0 ≤ z.im then ⟨z.re, l z.re⟩ else z
  let γ : Circle → ℂ := fun w => f w
  have hcirc : ∀ w : Circle, (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := fun w => by
    have h := sq_norm_coord (w : ℂ) 0
    rw [Complex.ofReal_zero, sub_zero, sub_zero, Circle.norm_coe, one_pow] at h
    exact h.symm
  have hre : ∀ w : Circle, (w : ℂ).im = 0 → l (w : ℂ).re = 0 := fun w h => by
    have h2 := hcirc w
    rw [h] at h2
    exact holesTop_eq_zero hin (sq_eq_one_iff.1 (by linarith))
  have hγc : Continuous γ := by
    have hl := (continuous_holesTop c r).comp
      (Complex.continuous_re.comp (continuous_subtype_val : Continuous fun w : Circle => (w : ℂ)))
    refine Continuous.congr (f := fun w : Circle => if 0 ≤ (w : ℂ).im then
      Complex.equivRealProdCLM.symm ((w : ℂ).re, l (w : ℂ).re) else (w : ℂ)) ?_ fun w => ?_
    · refine continuous_if_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
        ?_ continuous_subtype_val.continuousOn fun w hw => ?_
      · exact (Complex.equivRealProdCLM.symm.continuous.comp
          ((Complex.continuous_re.comp continuous_subtype_val).prodMk hl)).continuousOn
      · apply Complex.ext <;> simp [← hw, hre w hw.symm]
    · simp only [γ, f]
      split_ifs
      · apply Complex.ext <;> simp
      · rfl
  have hγi : Injective γ := fun w w' e => by
    have h1 := hcirc w
    have h2 := hcirc w'
    apply Circle.ext
    by_cases hw : 0 ≤ (w : ℂ).im <;> by_cases hw' : 0 ≤ (w' : ℂ).im <;>
      simp only [γ, f, hw, hw', if_true, if_false, Complex.ext_iff] at e
    · exact Complex.ext e.1 (by rw [e.1] at h1; nlinarith)
    · exfalso
      obtain ⟨e1, e2⟩ := e
      have hlt : |(w : ℂ).re| < 1 := by
        rw [e1, abs_lt]
        constructor <;> nlinarith [sq_pos_of_neg (not_le.1 hw')]
      have h3 := sq_add_sq_holesTop hin hdisj hlt
      rw [show holesTop c r (w : ℂ).re = (w' : ℂ).im from e2, e1] at h3
      linarith
    · exfalso
      obtain ⟨e1, e2⟩ := e
      have hlt : |(w' : ℂ).re| < 1 := by
        rw [← e1, abs_lt]
        constructor <;> nlinarith [sq_pos_of_neg (not_le.1 hw)]
      have h3 := sq_add_sq_holesTop hin hdisj hlt
      rw [show holesTop c r (w' : ℂ).re = (w : ℂ).im from e2.symm, ← e1] at h3
      linarith
    · exact Complex.ext e.1 e.2
  have hJ : IsJordanCurve (range γ) := ⟨γ, hγc, hγi, rfl⟩
  have hmem : ∀ z : ℂ, z ∈ U ↔ z.re ^ 2 + z.im ^ 2 < 1 ∧ z.im < l z.re := fun z => by
    rw [lt_holesTop_iff hin hdisj, ← norm_lt_one_iff]
    exact Iff.rfl
  have hUo : IsOpen U := by
    rw [show U = {z : ℂ | z.re ^ 2 + z.im ^ 2 < 1 ∧ z.im < l z.re} from Set.ext hmem]
    exact (isOpen_lt ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2))
      continuous_const).inter
      (isOpen_lt Complex.continuous_im ((continuous_holesTop c r).comp Complex.continuous_re))
  have hlow : ∀ x : ℝ, |x| < 1 → -√(1 - x ^ 2) < l x := fun x hx => by
    have h := sq_add_sq_holesTop hin hdisj hx
    have := Real.lt_sqrt_of_sq_lt (x := -l x) (y := 1 - x ^ 2) (by rw [neg_sq]; linarith)
    linarith
  have hUc : IsConnected U := by
    let g : ℝ × ℝ → ℂ := fun p => Complex.equivRealProdCLM.symm
      (p.1, (1 - p.2) * -√(1 - p.1 ^ 2) + p.2 * l p.1)
    have hg : Continuous g := by
      have := continuous_holesTop c r
      fun_prop
    have himg : g '' (Ioo (-1) 1 ×ˢ Ioo 0 1) = U := by
      ext z
      rw [hmem]
      constructor
      · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
        have hx' : |x| < 1 := abs_lt.2 hx
        have hl := hlow x hx'
        have h0 : l x ≤ 0 := holesTop_nonpos c r x
        have hq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
          Real.sq_sqrt (by nlinarith [hx.1, hx.2])
        simp only [g, Complex.equivRealProdCLM_symm_apply_re,
          Complex.equivRealProdCLM_symm_apply_im]
        constructor
        · have ha : -√(1 - x ^ 2) < (1 - s) * -√(1 - x ^ 2) + s * l x := by nlinarith [hs.1]
          have hb : (1 - s) * -√(1 - x ^ 2) + s * l x ≤ 0 := by nlinarith [hs.1, hs.2]
          nlinarith
        · nlinarith [hs.2]
      · rintro ⟨h1, h2⟩
        have hx : z.re ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (by
          rw [← sq_lt_one_iff_abs_lt_one]
          nlinarith [sq_nonneg z.im])
        have h0 : l z.re ≤ 0 := holesTop_nonpos c r z.re
        have hl := hlow z.re (abs_lt.2 hx)
        have hz : -√(1 - z.re ^ 2) < z.im := by
          have := Real.lt_sqrt_of_sq_lt (x := -z.im) (y := 1 - z.re ^ 2) (by rw [neg_sq]; linarith)
          linarith
        have hd : 0 < l z.re + √(1 - z.re ^ 2) := by linarith
        refine ⟨(z.re, (z.im + √(1 - z.re ^ 2)) / (l z.re + √(1 - z.re ^ 2))),
          ⟨hx, div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩, ?_⟩
        apply Complex.ext <;> simp [g]
        field_simp
        ring
    rw [← himg]
    exact ((isConnected_Ioo (by norm_num)).prod (isConnected_Ioo one_pos)).image g hg.continuousOn
  have hsub : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 ≤ 1 → z.im ≤ l z.re → z ∉ U → z ∈ range γ := by
    intro z h1 h2 h3
    rw [hmem] at h3
    push Not at h3
    by_cases hz : z.re ^ 2 + z.im ^ 2 = 1
    · have hn : ‖z‖ = 1 := by
        have h := sq_norm_coord z 0
        rw [Complex.ofReal_zero, sub_zero, sub_zero, hz] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h
      refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
      rcases (h2.trans (holesTop_nonpos c r z.re)).eq_or_lt with h0 | h0
      · have hl : l z.re = 0 := holesTop_eq_zero hin (sq_eq_one_iff.1 (by rw [h0] at hz; linarith))
        simp only [γ, f]
        rw [if_pos h0.ge]
        exact Complex.ext rfl (hl.trans h0.symm)
      · simp only [γ, f]
        exact if_neg (not_le.2 h0)
    · have hlt : z.re ^ 2 + z.im ^ 2 < 1 := lt_of_le_of_ne h1 hz
      have him : z.im = l z.re := le_antisymm h2 (h3 hlt)
      have hq : 0 ≤ 1 - z.re ^ 2 := by nlinarith [sq_nonneg z.im]
      have hs : ‖(⟨z.re, √(1 - z.re ^ 2)⟩ : ℂ)‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
          Complex.normSq_mk, ← sq, ← sq, Real.sq_sqrt hq]
        ring
      refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hs⟩, ?_⟩
      simp only [γ, f]
      rw [if_pos (Real.sqrt_nonneg _)]
      exact Complex.ext rfl him.symm
  have hcl : closure U ⊆ {z : ℂ | z.re ^ 2 + z.im ^ 2 ≤ 1 ∧ z.im ≤ l z.re} :=
    closure_minimal (fun z hz => ⟨((hmem z).1 hz).1.le, ((hmem z).1 hz).2.le⟩)
      ((isClosed_le ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2))
        continuous_const).inter
        (isClosed_le Complex.continuous_im
          ((continuous_holesTop c r).comp Complex.continuous_re)))
  have hfr : frontier U ⊆ range γ := fun z hz => by
    rw [hUo.frontier_eq] at hz
    exact hsub z (hcl hz.1).1 (hcl hz.1).2 hz.2
  have hdisjJ : Disjoint U (range γ) := by
    refine Set.disjoint_left.2 ?_
    rintro _ hz ⟨w, rfl⟩
    rw [hmem] at hz
    have hw := hcirc w
    simp only [γ, f] at hz
    split_ifs at hz with h
    · exact lt_irrefl _ hz.2
    · linarith [hz.1]
  have hins := hJ.inside_eq_of_frontier_subset hUo hUc
    ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz =>
      mem_closedBall_zero_iff.2 hz.1.le) hfr hdisjJ
  refine ⟨range γ, hJ, hins, ?_, fun x hx => ?_⟩
  · rw [← hins, hJ.closure_inside, union_sdiff_left]
    exact (Set.disjoint_left.2 fun z hz hz' => hz'.1 hz).sdiff_eq_left.symm
  · refine hsub _ ?_ le_rfl fun h => lt_irrefl _ ((hmem _).1 h).2
    show x ^ 2 + l x ^ 2 ≤ 1
    rcases hx.eq_or_lt with h1 | h1
    · rw [show l x = 0 from holesTop_eq_zero hin ((abs_eq zero_le_one).1 h1), ← sq_abs, h1]
      norm_num
    · exact (sq_add_sq_holesTop hin hdisj h1).le

omit hin hdisj in
/-- **The push off the axis.**  An isotopy of the plane which moves no point of the closed set `K`
carries every other point of the closed lower half plane into the open one. -/
theorem exists_isotopy_push_down {K : Set ℂ} (hK : IsClosed K) (hne : K.Nonempty) :
    ∃ Ψ : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => Ψ p.1 p.2) ∧ Ψ 0 = Homeomorph.refl ℂ ∧
      (∀ t, ∀ z ∈ K, Ψ t z = z) ∧
      ∀ z ∉ K, z.im ≤ 0 → (Ψ 1 z).im < 0 ∧ Ψ 1 z ∉ K := by
  let g : I → ℂ → ℂ := fun t z => z - (((t : ℝ) / 2 * infDist z K : ℝ) : ℂ) * Complex.I
  have hg : Continuous fun p : I × ℂ => g p.1 p.2 := by
    have h1 : Continuous fun p : I × ℂ => infDist p.2 K :=
      (continuous_infDist_pt K).comp continuous_snd
    fun_prop
  have hre : ∀ t z, (g t z).re = z.re := fun t z => by simp [g]
  have him : ∀ t z, (g t z).im = z.im - (t : ℝ) / 2 * infDist z K := fun t z => by simp [g]
  have hdist : ∀ z w : ℂ, z.re = w.re → ‖z - w‖ = |z.im - w.im| := fun z w h => by
    rw [show z - w = ((z.im - w.im : ℝ) : ℂ) * Complex.I from Complex.ext (by simp [h]) (by simp),
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hlip : ∀ z w : ℂ, z.re = w.re → |infDist z K - infDist w K| ≤ |z.im - w.im| :=
    fun z w h => by
      have := (lipschitz_infDist_pt K).dist_le_mul z w
      rwa [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, hdist z w h] at this
  have hbij : ∀ t, Bijective (g t) := fun t => by
    refine ⟨fun z w e => ?_, fun w => ?_⟩
    · have h1 : z.re = w.re := by rw [← hre t z, e, hre]
      have h2 := congrArg Complex.im e
      rw [him, him] at h2
      have h3 := hlip z w h1
      have ht0 := t.2.1
      have ht1 := t.2.2
      refine Complex.ext h1 (by_contra fun hne' => ?_)
      have h4 : 0 < |z.im - w.im| := abs_pos.2 (sub_ne_zero.2 hne')
      have h5 : |z.im - w.im| = (t : ℝ) / 2 * |infDist z K - infDist w K| := by
        rw [← abs_of_nonneg (show 0 ≤ (t : ℝ) / 2 by linarith), ← abs_mul]
        exact congrArg abs (by linarith)
      nlinarith
    · let φ : ℝ → ℝ := fun y => y - (t : ℝ) / 2 * infDist (⟨w.re, y⟩ : ℂ) K
      have hφ : Continuous φ := by
        have h1 : Continuous fun y : ℝ => infDist (Complex.equivRealProdCLM.symm (w.re, y)) K :=
          (continuous_infDist_pt K).comp (by fun_prop)
        refine ((continuous_id.sub (continuous_const (y := (t : ℝ) / 2) |>.mul h1)) :
          Continuous fun y : ℝ => y - (t : ℝ) / 2 *
            infDist (Complex.equivRealProdCLM.symm (w.re, y)) K).congr fun y => ?_
        simp only [φ]
        congr 2
      have hd : ∀ y, infDist (⟨w.re, y⟩ : ℂ) K ≤ infDist w K + |y - w.im| := fun y => by
        have := hlip (⟨w.re, y⟩ : ℂ) w rfl
        rw [abs_le] at this
        linarith
      set A := infDist w K
      have hA : 0 ≤ A := infDist_nonneg
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc (a := w.im) (b := w.im + A + 1) (by linarith)
        hφ.continuousOn (show w.im ∈ Icc (φ w.im) (φ (w.im + A + 1)) by
          have ht0 := t.2.1
          have ht1 := t.2.2
          constructor
          · simp only [φ]
            nlinarith [infDist_nonneg (x := (⟨w.re, w.im⟩ : ℂ)) (s := K)]
          · have h1 := hd (w.im + A + 1)
            rw [show w.im + A + 1 - w.im = A + 1 by ring, abs_of_pos (by linarith)] at h1
            simp only [φ]
            nlinarith [infDist_nonneg (x := (⟨w.re, w.im + A + 1⟩ : ℂ)) (s := K)])
      exact ⟨⟨w.re, y⟩, Complex.ext (hre _ _) ((him _ _).trans hy)⟩
  choose G hG using fun t => exists_homeomorph_of_bijective
    (k := g t) (hg.comp (Continuous.prodMk_right t)) (hbij t)
  have hfix : ∀ t, ∀ z ∈ K, G t z = z := fun t z hz => by
    rw [hG]
    simp [g, infDist_zero_of_mem hz]
  refine ⟨G, hg.congr fun p => (hG p.1 p.2).symm, Homeomorph.ext fun z => ?_, hfix,
    fun z hz h0 => ⟨?_, fun h => hz ((G 1).injective (hfix 1 _ h) ▸ h)⟩⟩
  · rw [hG]
    simp [g]
  · rw [hG, him]
    have := (hK.notMem_iff_infDist_pos hne).1 hz
    simp
    linarith

omit hin hdisj in
/-- **Halves are kept.**  A map injective on a set stable under conjugation, commuting with it,
which keeps some point of the closure of a connected part below the axis below it, keeps that
part below it. -/
theorem mapsTo_im_neg {X S : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f X) (hi : InjOn f X)
    (hsymm : ∀ z ∈ X, conj z ∈ X ∧ f (conj z) = conj (f z)) (hSX : closure S ⊆ X)
    (hS : IsPreconnected S) (hS0 : ∀ z ∈ S, z.im ≠ 0) {p : ℂ} (hp : p ∈ closure S)
    (hfp : (f p).im < 0) : MapsTo (fun z => (f z).im) S (Iio 0) := by
  have hne : ∀ z ∈ S, (f z).im ≠ 0 := fun z hz h => by
    obtain ⟨hc, hfc⟩ := hsymm z (hSX (subset_closure hz))
    rw [Complex.conj_eq_iff_im.2 h] at hfc
    exact hS0 z hz (Complex.conj_eq_iff_im.1 (hi hc (hSX (subset_closure hz)) hfc))
  have hc : ContinuousOn (fun z => (f z).im) (closure S) :=
    Complex.continuous_im.comp_continuousOn (hf.mono hSX)
  intro z hz
  by_contra h
  have hpos : ∀ w ∈ S, 0 ≤ (f w).im := fun w hw => by
    by_contra hw'
    obtain ⟨v, hv, hv0⟩ := hS.intermediate_value hw hz (hc.mono subset_closure)
      ⟨(not_le.1 hw').le, not_lt.1 h⟩
    exact hne v hv hv0
  exact hfp.not_ge (le_on_closure hpos continuousOn_const hc hp)

end ShortProofs.TuraevViroExtended

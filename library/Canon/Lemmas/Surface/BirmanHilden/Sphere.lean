/-
The sphere with the standard marked points, its fundamental group and flat charts.
-/
import Canon.Lemmas.Braid.ClosedBraidMeridian
import Canon.Lemmas.Braid.PageRim
import Canon.Lemmas.Braid.SphereMotion.Generation
import Canon.Lemmas.MarkedSurface.SphereCharts
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The sphere with the standard marked points

On the sphere `OnePoint ℂ` mark `0, …, n - 1` and `∞`.  Squeezing the plane to a half-plane
identifies the complement with the page of `Braid.Straighten.page`, fixing the points of real part
at most `n - 1 / 4`.  The product with the line has flat charts along the product of the marked
points with the line, whose meridians are the circles of `Braid.Straighten.slotCircle` and the
reverse of `Braid.Straighten.rimCircle`.

## Main definitions

* `Surface.BirmanHilden.branchSet n`: the marked points.
* `Surface.BirmanHilden.planePage n`: the complement of the marked points as the page.
* `Surface.BirmanHilden.capMap`: the plane as a disc.

## Main results

* `Surface.BirmanHilden.exists_flatChart_slot`, `Surface.BirmanHilden.exists_flatChart_infty`.
-/

open OnePoint Set Topology unitInterval
open Braid.SphereMotion (natPoints)

noncomputable section

namespace Surface.BirmanHilden

/-- The points `0, …, n - 1` and `∞` of the sphere. -/
def branchSet (n : ℕ) : Set (OnePoint ℂ) := insert ∞ ((↑) '' natPoints n)

/-- A finite point is marked when it is one of `0, …, n - 1`. -/
theorem coe_mem_branchSet {n : ℕ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ branchSet n ↔ z ∈ natPoints n := by
  simp [branchSet]

/-- The marked points are finitely many. -/
theorem finite_branchSet (n : ℕ) : (branchSet n).Finite :=
  ((finite_range _).image _).insert _

/-! ### Squeezing the plane to a half-plane -/

/-- The squeeze of the line below `a + 1 / 4`, fixing the numbers up to `a`. -/
def squeeze (a x : ℝ) : ℝ := if x ≤ a then x else a + (x - a) / (1 + 4 * (x - a))

/-- The inverse of the squeeze. -/
def unsqueeze (a y : ℝ) : ℝ := if y ≤ a then y else a + (y - a) / (1 - 4 * (y - a))

/-- The squeeze stays below `a + 1 / 4`. -/
theorem squeeze_lt (a x : ℝ) : squeeze a x < a + 1 / 4 := by
  rw [squeeze]
  split_ifs with h
  · linarith
  · rw [add_lt_add_iff_left, div_lt_iff₀ (by linarith)]
    linarith

/-- The inverse undoes the squeeze. -/
theorem unsqueeze_squeeze (a x : ℝ) : unsqueeze a (squeeze a x) = x := by
  by_cases h : x ≤ a
  · simp [squeeze, unsqueeze, h]
  · have h1 : 0 < 1 + 4 * (x - a) := by linarith
    have h2 : 0 < (x - a) / (1 + 4 * (x - a)) := div_pos (by linarith) h1
    rw [squeeze, if_neg h, unsqueeze, if_neg (by linarith)]
    simp only [add_sub_cancel_left]
    have h3 : 1 - 4 * ((x - a) / (1 + 4 * (x - a))) = (1 + 4 * (x - a))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h1.ne']
      ring
    rw [h3, div_inv_eq_mul, div_mul_cancel₀ _ h1.ne']
    ring

/-- The squeeze undoes the inverse below `a + 1 / 4`. -/
theorem squeeze_unsqueeze {a y : ℝ} (hy : y < a + 1 / 4) : squeeze a (unsqueeze a y) = y := by
  by_cases h : y ≤ a
  · simp [squeeze, unsqueeze, h]
  · have h1 : 0 < 1 - 4 * (y - a) := by linarith
    have h2 : 0 < (y - a) / (1 - 4 * (y - a)) := div_pos (by linarith) h1
    rw [unsqueeze, if_neg h, squeeze, if_neg (by linarith)]
    simp only [add_sub_cancel_left]
    have h3 : 1 + 4 * ((y - a) / (1 - 4 * (y - a))) = (1 - 4 * (y - a))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h1.ne']
      ring
    rw [h3, div_inv_eq_mul, div_mul_cancel₀ _ h1.ne']
    ring

/-- The squeeze is continuous. -/
theorem continuous_squeeze (a : ℝ) : Continuous (squeeze a) := by
  have h : squeeze a = fun x => if x ≤ a then x else a + (x - a) / (1 + 4 * |x - a|) :=
    funext fun x => by
      by_cases hx : x ≤ a
      · simp [squeeze, hx]
      · simp [squeeze, hx, abs_of_pos (sub_pos.2 (not_le.1 hx))]
  rw [h]
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const fun x hx => ?_
  · exact continuous_const.add ((continuous_id.sub continuous_const).div (by fun_prop)
      fun x => (show 0 < 1 + 4 * |x - a| by positivity).ne')
  · simp [show x = a from hx]

/-- The inverse of the squeeze is continuous below `a + 1 / 4`. -/
theorem continuous_unsqueeze (a : ℝ) :
    Continuous fun y : {y : ℝ // y < a + 1 / 4} => unsqueeze a y := by
  have h : (fun y : {y : ℝ // y < a + 1 / 4} => unsqueeze a (y : ℝ)) =
      fun y : {y : ℝ // y < a + 1 / 4} =>
      if (y : ℝ) ≤ a then (y : ℝ) else a + ((y : ℝ) - a) / (1 - 4 * max ((y : ℝ) - a) 0) :=
    funext fun y => by
      by_cases hy : (y : ℝ) ≤ a
      · simp [unsqueeze, hy]
      · simp [unsqueeze, hy, max_eq_left (sub_pos.2 (not_le.1 hy)).le]
  rw [h]
  refine Continuous.if_le continuous_subtype_val ?_ continuous_subtype_val continuous_const
    fun y hy => ?_
  · refine continuous_const.add ((continuous_subtype_val.sub continuous_const).div (by fun_prop)
      fun y => (show 0 < 1 - 4 * max ((y : ℝ) - a) 0 from ?_).ne')
    have := y.2
    rcases le_total ((y : ℝ) - a) 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]; linarith
  · simp [show (y : ℝ) = a from hy]

variable {n : ℕ}

/-- The finite part of the complement of the marked points is not at infinity. -/
theorem exists_coe_of_mem_compl (x : ↥(branchSet n)ᶜ) :
    ∃ z : ℂ, (z : OnePoint ℂ) = x ∧ z ∉ natPoints n := by
  obtain ⟨x, hx⟩ := x
  induction x using OnePoint.rec with
  | infty => exact absurd (mem_insert _ _) hx
  | coe z => exact ⟨z, rfl, fun h => hx (coe_mem_branchSet.2 h)⟩

/-- A point of the page, with the half-plane widened to the plane. -/
def widen (n : ℕ) (p : Braid.Straighten.page n) : ↥(branchSet n)ᶜ :=
  ⟨((⟨unsqueeze (n - 1 / 4) p.1.re, p.1.im⟩ : ℂ) : OnePoint ℂ), fun h => by
    obtain ⟨k, hk⟩ := coe_mem_branchSet.1 h
    have hre : unsqueeze ((n : ℝ) - 1 / 4) p.1.re = k.val := by
      simpa using (congrArg Complex.re hk).symm
    have him : p.1.im = 0 := by simpa using (congrArg Complex.im hk).symm
    have hkn : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    refine p.2.2 k (Complex.ext ?_ (by simpa using him))
    have h2 := congrArg (squeeze ((n : ℝ) - 1 / 4)) hre
    rw [squeeze_unsqueeze (by linarith [p.2.1])] at h2
    rw [h2, squeeze, if_pos (by linarith), Complex.natCast_re]⟩

/-- Widening is continuous. -/
theorem continuous_widen (n : ℕ) : Continuous (widen n) := by
  refine Continuous.subtype_mk (OnePoint.continuous_coe.comp ?_) _
  have h1 : Continuous fun p : Braid.Straighten.page n =>
      ((unsqueeze ((n : ℝ) - 1 / 4) p.1.re, p.1.im) : ℝ × ℝ) :=
    ((continuous_unsqueeze _).comp ((Complex.continuous_re.comp continuous_subtype_val).subtype_mk
      fun p : Braid.Straighten.page n => by
        show p.1.re < _
        linarith [p.2.1])).prodMk
        (Complex.continuous_im.comp continuous_subtype_val)
  exact Complex.equivRealProdCLM.symm.continuous.comp h1

/-- A point of the complement of the marked points, squeezed into the page. -/
def narrow (n : ℕ) (x : ↥(branchSet n)ᶜ) : Braid.Straighten.page n :=
  ⟨⟨squeeze (n - 1 / 4) ((x : OnePoint ℂ).elim 0 id).re, ((x : OnePoint ℂ).elim 0 id).im⟩, by
    obtain ⟨z, hz, hzn⟩ := exists_coe_of_mem_compl x
    rw [← hz]
    refine ⟨(squeeze_lt _ _).trans_le (by linarith), fun k hk => hzn ⟨k, ?_⟩⟩
    have hre : squeeze ((n : ℝ) - 1 / 4) z.re = k.val := by
      simpa using congrArg Complex.re hk
    have hkn : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h2 := congrArg (unsqueeze ((n : ℝ) - 1 / 4)) hre
    rw [unsqueeze_squeeze, unsqueeze, if_pos (by linarith)] at h2
    refine Complex.ext ?_ ?_
    · simp [h2]
    · simpa using (congrArg Complex.im hk).symm⟩

/-- Squeezing is continuous. -/
theorem continuous_narrow (n : ℕ) : Continuous (narrow n) := by
  refine Continuous.subtype_mk ?_ _
  have hz : Continuous fun x : ↥(branchSet n)ᶜ => (x : OnePoint ℂ).elim (0 : ℂ) id := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨z, hz, -⟩ := exists_coe_of_mem_compl x
    refine ContinuousAt.comp (g := fun y : OnePoint ℂ => y.elim (0 : ℂ) id) ?_
      continuous_subtype_val.continuousAt
    rw [← hz]
    exact (isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
  have h1 : Continuous fun x : ↥(branchSet n)ᶜ =>
      ((squeeze ((n : ℝ) - 1 / 4) ((x : OnePoint ℂ).elim 0 id).re,
        ((x : OnePoint ℂ).elim 0 id).im) : ℝ × ℝ) :=
    ((continuous_squeeze _).comp (Complex.continuous_re.comp hz)).prodMk
      (Complex.continuous_im.comp hz)
  exact Complex.equivRealProdCLM.symm.continuous.comp h1

/-- The complement of the marked points of the sphere as the page. -/
def planePage (n : ℕ) : ↥(branchSet n)ᶜ ≃ₜ Braid.Straighten.page n where
  toFun := narrow n
  invFun := widen n
  left_inv x := by
    obtain ⟨z, hz, -⟩ := exists_coe_of_mem_compl x
    refine Subtype.ext ?_
    simp [narrow, widen, ← hz, unsqueeze_squeeze]
  right_inv p := by
    refine Subtype.ext ?_
    have := p.2.1
    show (⟨squeeze _ (unsqueeze _ p.1.re), p.1.im⟩ : ℂ) = p
    rw [squeeze_unsqueeze (by linarith)]
  continuous_toFun := continuous_narrow n
  continuous_invFun := continuous_widen n

/-- The points of real part at most `n - 1 / 4` are not moved by the squeeze. -/
theorem planePage_coe {z : ℂ} (hz : (z : OnePoint ℂ) ∈ (branchSet n)ᶜ)
    (h : z.re ≤ (n : ℝ) - 1 / 4) : (planePage n ⟨z, hz⟩ : ℂ) = z := by
  show (⟨squeeze _ z.re, z.im⟩ : ℂ) = z
  rw [squeeze, if_pos h]

/-! ### Flat charts -/

/-- The plane as the open disc of radius `‖a‖`, the unit circle going to the circle of radius
`‖a‖ / √(1 + ε)`. -/
def capMap (ε : ℝ) (a w : ℂ) : ℂ :=
  a * OpenPartialHomeomorph.univUnitBall ((√ε)⁻¹ • w)

/-- The plane is embedded as an open disc. -/
theorem isOpenEmbedding_capMap {ε : ℝ} (hε : 0 < ε) {a : ℂ} (ha : a ≠ 0) :
    IsOpenEmbedding (capMap ε a) :=
  (Homeomorph.mulLeft₀ a ha).isOpenEmbedding.comp
    ((OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).comp
      (Homeomorph.smulOfNeZero (√ε)⁻¹ (inv_ne_zero (Real.sqrt_pos.2 hε).ne')).isOpenEmbedding)

/-- The origin stays. -/
@[simp]
theorem capMap_zero (ε : ℝ) (a : ℂ) : capMap ε a 0 = 0 := by simp [capMap]

/-- The disc is the disc of radius `‖a‖`. -/
theorem norm_capMap_lt {ε : ℝ} {a : ℂ} (ha : a ≠ 0) (w : ℂ) : ‖capMap ε a w‖ < ‖a‖ := by
  rw [capMap, norm_mul]
  have h := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ ((√ε)⁻¹ • w))
  exact mul_lt_of_lt_one_right (norm_pos_iff.2 ha) (mem_ball_zero_iff.1 h)

/-- The image of the unit circle. -/
theorem capMap_exp {ε : ℝ} (hε : 0 < ε) (a : ℂ) (θ : ℝ) :
    capMap ε a (Complex.exp (θ * Complex.I)) =
      a / ((√(1 + ε) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
  have hs := Real.sqrt_pos.2 hε
  have hn : ‖(√ε)⁻¹ • Complex.exp (θ * Complex.I)‖ ^ 2 = ε⁻¹ := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Real.norm_of_nonneg hs.le,
      inv_pow, Real.sq_sqrt hε.le]
  have h1 : √(1 + ε⁻¹) * √ε = √(1 + ε) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [capMap, OpenPartialHomeomorph.univUnitBall_apply, hn, smul_smul, ← mul_inv, h1,
    Complex.real_smul, Complex.ofReal_inv]
  ring

/-- A flat chart of the product of the marked sphere with the line from a disc around a marked
point. -/
theorem exists_flatChart_of_disc {j : ℂ → OnePoint ℂ} (hj : IsOpenEmbedding j)
    (h : ∀ w, j w ∈ branchSet n ↔ w = 0) :
    ∃ c : BranchedCover.FlatChart (OnePoint ℂ × ℝ) (branchSet n ×ˢ (univ : Set ℝ)),
      c.source = range j ×ˢ univ ∧
        ∀ θ : ℝ, (c.circlePt θ : OnePoint ℂ × ℝ) = (j (Complex.exp (θ * Complex.I)), 0) := by
  obtain ⟨c, hc, hp⟩ := BranchedCover.FlatChart.exists_source_eq_range
    (B := branchSet n ×ˢ (univ : Set ℝ)) (Prod.map j id) (hj.prodMap IsOpenEmbedding.id)
    fun y => by simp [h]
  exact ⟨c, by rw [hc, Set.range_prodMap, range_id], hp⟩

/-- Two marked points are at distance at least `1`. -/
theorem one_le_norm_sub {i k : Fin n} (h : i ≠ k) : 1 ≤ ‖(i.val : ℂ) - k.val‖ := by
  have h1 : (1 : ℤ) ≤ |(i.val : ℤ) - k.val| := Int.one_le_abs fun h0 => h (Fin.ext (by omega))
  have h2 : (1 : ℝ) ≤ |(i.val : ℝ) - k.val| := by exact_mod_cast h1
  have h3 := Complex.abs_re_le_norm ((i.val : ℂ) - k.val)
  simp only [Complex.sub_re, Complex.natCast_re] at h3
  linarith

/-- **The chart at a finite marked point**, with the small circle about it as meridian. -/
theorem exists_flatChart_slot (k : Fin n) :
    ∃ c : BranchedCover.FlatChart (OnePoint ℂ × ℝ) (branchSet n ×ˢ (univ : Set ℝ)),
      (∀ s : ℝ, ((((k.val : ℂ) : OnePoint ℂ)), s) ∈ c.source) ∧
      (∀ y ∈ c.source, y.1 ≠ ∞) ∧
        ∀ t : I, (c.meridian t : OnePoint ℂ × ℝ) =
          ((Braid.Straighten.slotCircle k.val (1 / 8) t : OnePoint ℂ), 0) := by
  set a : ℂ := -Complex.I * ((1 / 8 * √2 : ℝ) : ℂ)
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.2 (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.2 two_pos)))
  have hna : ‖a‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨c, hc, hp⟩ := exists_flatChart_of_disc (n := n)
    (j := fun w => (((k.val : ℂ) + capMap 1 a w : ℂ) : OnePoint ℂ))
    (isOpenEmbedding_coe.comp ((Homeomorph.addLeft (k.val : ℂ)).isOpenEmbedding.comp
      (isOpenEmbedding_capMap one_pos ha))) fun w => by
      rw [coe_mem_branchSet]
      refine ⟨fun ⟨i, hi⟩ => ?_, fun hw => ⟨k, by simp [hw]⟩⟩
      have hi' : (i.val : ℂ) - k.val = capMap 1 a w := sub_eq_iff_eq_add'.2 hi
      by_cases hik : i = k
      · rw [hik, sub_self, ← capMap_zero 1 a] at hi'
        exact ((isOpenEmbedding_capMap one_pos ha).injective hi').symm
      · have h1 := one_le_norm_sub hik
        rw [hi'] at h1
        linarith [norm_capMap_lt (ε := 1) ha w]
  have hmem : ∀ s : ℝ, (((k.val : ℂ) : OnePoint ℂ), s) ∈ c.source := fun s => by
    rw [hc]
    exact ⟨⟨0, by simp⟩, mem_univ _⟩
  refine ⟨c, hmem, fun y hy => ?_, fun t => ?_⟩
  · rw [hc] at hy
    obtain ⟨⟨w, hw⟩, -⟩ := hy
    exact hw ▸ OnePoint.coe_ne_infty _
  rw [BranchedCover.FlatChart.meridian_apply, hp, capMap_exp one_pos,
    Braid.Straighten.slotCircle_apply]
  congr 2
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  simp only [a, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp
  ring

/-- The inversion of the disc around `0` about the centre of the rim, as a disc around `∞`. -/
def rimCap (n : ℕ) (a w : ℂ) : OnePoint ℂ :=
  OnePoint.map (fun z : ℂ => (Braid.Straighten.rimCentre n : ℂ) + z)
    (MarkedSurface.sphereInv (capMap (n : ℝ)⁻¹ a w : OnePoint ℂ))

/-- **The chart at infinity**, with the rim of the page, reversed, as meridian. -/
theorem exists_flatChart_infty (hn : 1 ≤ n) :
    ∃ c : BranchedCover.FlatChart (OnePoint ℂ × ℝ) (branchSet n ×ˢ (univ : Set ℝ)),
      (∀ s : ℝ, ((∞ : OnePoint ℂ), s) ∈ c.source) ∧
        ∀ t : I, (c.meridian t : OnePoint ℂ × ℝ) =
          (((Braid.Straighten.rimCircle n).symm t : OnePoint ℂ), 0) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : 0 < (n : ℝ)⁻¹ := by positivity
  set R : ℝ := (n : ℝ) / 2 with hR
  have hR0 : 0 < R := by positivity
  set a : ℂ := Complex.I * ((√(1 + (n : ℝ)⁻¹) / R : ℝ) : ℂ)
  have hs : 0 < √(1 + (n : ℝ)⁻¹) := Real.sqrt_pos.2 (by positivity)
  have ha : a ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.2 (div_pos hs hR0).ne')
  have hna : ‖a‖ * (((n : ℝ) - 1) / 2) ≤ 1 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hs hR0).le, hR]
    rw [show √(1 + (n : ℝ)⁻¹) / (n / 2) * (((n : ℝ) - 1) / 2) =
      √(1 + (n : ℝ)⁻¹) * ((n - 1) / n) by field_simp]
    rw [← Real.sqrt_sq (div_nonneg (by linarith : (0 : ℝ) ≤ n - 1) (by linarith : (0 : ℝ) ≤ n)),
      ← Real.sqrt_mul (by positivity), Real.sqrt_le_one,
      show (1 + (n : ℝ)⁻¹) * (((n : ℝ) - 1) / n) ^ 2 = ((n + 1) * ((n : ℝ) - 1) ^ 2) / n ^ 3 by
        field_simp, div_le_one (by positivity)]
    nlinarith
  have hemb : IsOpenEmbedding (rimCap n a) :=
    (Homeomorph.addLeft (Braid.Straighten.rimCentre n : ℂ)).onePointCongr.isOpenEmbedding.comp
      (MarkedSurface.sphereInv.isOpenEmbedding.comp
        (isOpenEmbedding_coe.comp (isOpenEmbedding_capMap hε ha)))
  have hcap : ∀ w, w ≠ 0 → rimCap n a w =
      (((Braid.Straighten.rimCentre n : ℂ) + (capMap (n : ℝ)⁻¹ a w)⁻¹ : ℂ) : OnePoint ℂ) := by
    intro w hw
    have h0 : capMap (n : ℝ)⁻¹ a w ≠ 0 := fun h =>
      hw ((isOpenEmbedding_capMap hε ha).injective (h.trans (capMap_zero _ _).symm))
    rw [rimCap, MarkedSurface.sphereInv_coe h0, OnePoint.map_some]
  have hzero : rimCap n a 0 = ∞ := by
    rw [rimCap, capMap_zero, MarkedSurface.sphereInv_zero, OnePoint.map_infty]
  obtain ⟨c, hc, hp⟩ := exists_flatChart_of_disc (n := n) hemb fun w => by
    refine ⟨fun hw => by_contra fun h0 => ?_, fun hw => by rw [hw, hzero]; exact mem_insert _ _⟩
    rw [hcap w h0, coe_mem_branchSet] at hw
    obtain ⟨i, hi⟩ := hw
    have h2 : (i.val : ℂ) - (Braid.Straighten.rimCentre n : ℂ) = (capMap (n : ℝ)⁻¹ a w)⁻¹ :=
      sub_eq_iff_eq_add'.2 hi
    have h3 := congrArg norm h2
    rw [norm_inv] at h3
    have hik : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hi0 := (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)
    have h4 : ‖(i.val : ℂ) - (Braid.Straighten.rimCentre n : ℂ)‖ ≤ ((n : ℝ) - 1) / 2 := by
      rw [← Complex.ofReal_natCast i.val, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le, Braid.Straighten.rimCentre]
      constructor <;> linarith
    have h5 := norm_capMap_lt (ε := (n : ℝ)⁻¹) ha w
    have h6 : 0 < ‖capMap (n : ℝ)⁻¹ a w‖ := norm_pos_iff.2 fun h =>
      h0 ((isOpenEmbedding_capMap hε ha).injective (h.trans (capMap_zero _ _).symm))
    have h7 : ‖a‖⁻¹ < ((n : ℝ) - 1) / 2 :=
      lt_of_lt_of_le ((inv_lt_inv₀ (norm_pos_iff.2 ha) h6).2 h5) (h3 ▸ h4)
    rw [inv_lt_iff_one_lt_mul₀' (norm_pos_iff.2 ha)] at h7
    linarith
  refine ⟨c, fun s => by rw [hc]; exact ⟨⟨0, hzero⟩, mem_univ _⟩, fun t => ?_⟩
  rw [BranchedCover.FlatChart.meridian_apply, hp]
  congr 2
  rw [hcap _ (Complex.exp_ne_zero _), capMap_exp hε, Path.symm_apply]
  congr 1
  show _ = (Braid.Straighten.rimCentre n : ℂ) - ((n : ℝ) / 2 : ℝ) * Complex.I *
    Complex.exp (((2 * Real.pi * (σ t : ℝ) : ℝ) : ℂ) * Complex.I)
  rw [show (((2 * Real.pi * (σ t : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I - (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) by
    rw [coe_symm_eq]; push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, ← hR]
  have hsc : ((√(1 + (n : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hRc : ((R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR0.ne'
  simp only [a, Complex.ofReal_div]
  generalize ((√(1 + (n : ℝ)⁻¹) : ℝ) : ℂ) = S at hsc ⊢
  generalize ((R : ℝ) : ℂ) = Q at hRc ⊢
  have hE := Complex.exp_ne_zero ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I)
  generalize Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I) = E at hE ⊢
  field_simp
  linear_combination (Q : ℂ) * Complex.I_sq

end Surface.BirmanHilden

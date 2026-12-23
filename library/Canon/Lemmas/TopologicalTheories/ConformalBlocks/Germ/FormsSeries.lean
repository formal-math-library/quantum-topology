/-
Series of meromorphic forms on a curve and their sums off small discs.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FormsAnnulus
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Speeds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions

/-!
# Series of forms

Forms `u k` on a curve, without residues, with poles only at the marked points, of orders constant
in `k` or growing like `k`, and with geometrically bounded coefficients, sum at a small parameter
to a form off the points and, where the orders grow, off small discs.  On each disc the sum has the
sum of the primitives for a primitive.

## Main definitions

* `FarTopology.ConformalBlocks.discPrimitive`: the primitive of a Laurent series without residue.
* `FarTopology.ConformalBlocks.IsFormSeries`: the series, with `seriesDomain` and `formSeriesSum`.

## Main results

* `FarTopology.ConformalBlocks.IsFormSeries.isHolomorphicFormOn_formSeriesSum`: the sum is a form.
* `FarTopology.ConformalBlocks.IsFormSeries.hasDerivAt_primitiveSum`: its primitive on a disc.
* `FarTopology.ConformalBlocks.IsFormSeries.isFormExpansion_formSeriesSum`: its expansion.
* `FarTopology.ConformalBlocks.IsFormSeries.coefficientSum_eq`: the double series at a branch.
-/

noncomputable section

open Filter Metric Set CFT
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The value of a Laurent series at a point. -/
def discCoefficient (d : LaurentSeries ℂ) (w : ℂ) : ℂ :=
  ∑' n : ℤ, d.coeff n * w ^ n

/-- The primitive without constant term of a Laurent series without residue. -/
def discPrimitive (d : LaurentSeries ℂ) (w : ℂ) : ℂ :=
  ∑' n : ℤ, d.coeff (n - 1) / n * w ^ n

/-- Dividing by an integer does not increase the absolute value. -/
theorem norm_div_intCast_le (x : ℂ) (n : ℤ) : ‖x / n‖ ≤ ‖x‖ := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  · rw [norm_div]
    refine div_le_self (norm_nonneg x) ?_
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h

/-- The powers between two radii are below the sum of those of the radii. -/
theorem zpow_le_add_zpow {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (n : ℤ) :
    x ^ n ≤ a ^ n + b ^ n := by
  have hx : 0 < x := ha.trans_le hax
  have hb : 0 < b := hx.trans_le hxb
  rcases le_or_gt 0 n with hn | hn
  · exact (zpow_le_zpow_left₀ hn hx.le hxb).trans (le_add_of_nonneg_left (zpow_nonneg ha.le n))
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨n.natAbs, by omega⟩
    refine le_trans ?_ (le_add_of_nonneg_right (zpow_nonneg hb.le _))
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos ha k) (pow_le_pow_left₀ ha.le hax k)

/-- **The primitive on a punctured disc** of a series without residue converging there. -/
theorem hasDerivAt_discPrimitive {d : LaurentSeries ℂ} {ρ : ℝ} (hres : d.coeff (-1) = 0)
    (hsum : ∀ v ∈ ball (0 : ℂ) ρ, v ≠ 0 → Summable fun n : ℤ => d.coeff n * v ^ n)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) (hw0 : w ≠ 0) :
    HasDerivAt (discPrimitive d) (discCoefficient d w) w ∧
      Summable fun n : ℤ => d.coeff (n - 1) / n * w ^ n := by
  obtain ⟨b, hwb, hbρ⟩ := exists_between (mem_ball_zero_iff.1 hw)
  obtain ⟨a, ha, haw⟩ := exists_between (norm_pos_iff.2 hw0)
  set U : Set ℂ := {v | a < ‖v‖} ∩ {v | ‖v‖ < b}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  set F : ℤ → ℂ → ℂ := fun n v => d.coeff (n - 1) / n * v ^ n
  have hb : 0 < b := (norm_nonneg w).trans_lt hwb
  have hat : ∀ {x : ℝ}, 0 < x → x < ρ →
      Summable fun n : ℤ => ‖d.coeff (n - 1)‖ * x ^ (n - 1) := fun {x} hx hxρ => by
    have hn : ‖((x : ℝ) : ℂ)‖ = x := Complex.norm_of_nonneg hx.le
    have h1 := (Equiv.subRight (1 : ℤ)).summable_iff.2
      (hsum (x : ℂ) (mem_ball_zero_iff.2 (hn.trans_lt hxρ))
        (Complex.ofReal_ne_zero.2 hx.ne')).norm
    exact h1.congr fun n => by simp [norm_zpow, abs_of_pos hx]
  set u : ℤ → ℝ := fun n =>
    (‖d.coeff (n - 1)‖ * a ^ (n - 1) + ‖d.coeff (n - 1)‖ * b ^ (n - 1)) * b
  have hu : Summable u := ((hat ha ((haw.trans hwb).trans hbρ)).add (hat hb hbρ)).mul_right b
  have hFle : ∀ (n : ℤ) (v : ℂ), v ∈ U → ‖F n v‖ ≤ u n := fun n v hv => by
    have hv0 : ‖v‖ ≠ 0 := (ha.trans hv.1).ne'
    simp only [F, u, norm_mul, norm_zpow]
    rw [← mul_add, mul_assoc]
    refine mul_le_mul (norm_div_intCast_le _ n) ?_ (zpow_nonneg (norm_nonneg v) n) (norm_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul (zpow_le_add_zpow ha hv.1.le hv.2.le (n - 1)) hv.2.le
      (norm_nonneg v) (by positivity))
    rw [← zpow_add_one₀ hv0, sub_add_cancel]
  have hF : ∀ n, DifferentiableOn ℂ (F n) U := fun n v hv =>
    ((differentiableAt_zpow.2 (Or.inl fun h => by
      have h1 := ha.trans hv.1
      simp [h] at h1)).const_mul _).differentiableWithinAt
  have hwU : w ∈ U := ⟨haw, hwb⟩
  have hd : DifferentiableAt ℂ (fun v => ∑' n, F n v) w :=
    (Complex.differentiableOn_tsum_of_summable_norm hu hF hU hFle).differentiableAt
      (hU.mem_nhds hwU)
  refine ⟨hd.hasDerivAt.congr_deriv ?_, (hu.of_norm_bounded fun n => hFle n w hwU)⟩
  rw [← (Complex.hasSum_deriv_of_summable_norm hu hF hU hFle hwU).tsum_eq, discCoefficient,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  show deriv (fun v => d.coeff (n + 1 - 1) / ((n + 1 : ℤ) : ℂ) * v ^ (n + 1)) w = _
  rw [((hasDerivAt_zpow (n + 1) w (Or.inl hw0)).const_mul _).deriv, add_sub_cancel_right]
  rcases eq_or_ne (n + 1) 0 with hn | hn
  · rw [show n = -1 by omega, hres]
    simp
  · field_simp

/-- A convergent series of numbers times one covector converges. -/
theorem hasSum_smul_covector {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : Type*} {f : ι → ℂ} {a : ℂ} (hf : HasSum f a)
    {y : X} (δ : TangentSpace (𝓡 2) y →L[ℝ] ℂ) : HasSum (fun k => f k • δ) (a • δ) :=
  hf.smul_const (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ from δ)

section Defs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The sum of a series of forms at a value of the parameter. -/
def formSeriesSum (u : ℕ → CovectorField X) (t : ℂ) : CovectorField X := fun y =>
  ∑' k, t ^ k • u k y

/-- The sum on a disc of the coefficients. -/
def coefficientSum (d : ℕ → LaurentSeries ℂ) (t w : ℂ) : ℂ :=
  ∑' k, t ^ k * discCoefficient (d k) w

/-- The sum on a disc of the primitives. -/
def primitiveSum (d : ℕ → LaurentSeries ℂ) (t w : ℂ) : ℂ :=
  ∑' k, t ^ k * discPrimitive (d k) w

/-- The coefficients of the double series at a branch, in `w` and `t / w`. -/
def branchCoeff (d : ℕ → LaurentSeries ℂ) (i K : ℕ) : ℂ :=
  (d K).coeff ((i : ℤ) - K - 1)

variable [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}

/-- The forms `u k` have the expansions `d k` at the marked points, without residues, with poles
of order at most `e j * k + s j + 1` for `e j ≤ 1`, with growth `M`, `T`, and are bounded
geometrically off the discs of radius `r`, at the rate `T ^ 4`, as near those discs. -/
structure IsFormSeries (P : InsertionData X κ) (r : ℝ) (e s : κ → ℕ) (M T : ℝ)
    (u : ℕ → CovectorField X) (d : ℕ → κ → LaurentSeries ℂ) : Prop where
  /-- The radius is a disc radius. -/
  disc : IsDiscRadius P r
  /-- The rate is at least one. -/
  one_le : 1 ≤ T
  /-- The discs are small against the rate. -/
  small : 2 * r * T ^ 2 ≤ 1
  /-- The forms are holomorphic off the points. -/
  holomorphic : ∀ k, IsHolomorphicFormOn (u k) (range P.point)ᶜ
  /-- They have the expansions. -/
  expansion : ∀ (k : ℕ) j, IsFormExpansion (u k) (P.coord j) (d k j)
  /-- There are no residues. -/
  residue : ∀ (k : ℕ) j, (d k j).coeff (-1) = 0
  /-- The orders grow at most by one. -/
  order_le_one : ∀ j, e j ≤ 1
  /-- The orders of the poles. -/
  below : ∀ (k : ℕ) j (n : ℤ), n < -((e j * k + s j + 1 : ℕ) : ℤ) → (d k j).coeff n = 0
  /-- The growth of the coefficients. -/
  growth : ∀ (k : ℕ) j (n : ℤ), ‖(d k j).coeff n‖ ≤ M * T ^ (k + n.natAbs)
  /-- The growth of the forms off the discs. -/
  bound : ∀ y ∈ discExterior P r, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∃ U ∈ 𝓝 y,
    U ⊆ φ.source ∧ ∃ A : ℝ, ∀ k, ∀ z ∈ U, ∀ v : TangentSpace (𝓡 2) z,
      ‖u k z v‖ ≤ A * (T ^ 4) ^ k * ‖coordinateDifferential φ z v‖

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The points off the marked ones where the series converge: off the discs on which the rate
outweighs the parameter. -/
def seriesDomain (P : InsertionData X κ) (r : ℝ) (e : κ → ℕ) (T : ℝ) (t : ℂ) : Set X :=
  {y | y ∉ range P.point ∧
    ∀ j, ∀ w ∈ ball (0 : ℂ) r, (P.coord j).symm w = y → T * ‖t‖ * (T / ‖w‖) ^ e j < 1}

end Defs

namespace IsFormSeries

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*} [Finite κ] {P : InsertionData X κ}
  {r : ℝ} {e s : κ → ℕ} {M T : ℝ} {u : ℕ → CovectorField X} {d : ℕ → κ → LaurentSeries ℂ}
  (h : IsFormSeries P r e s M T u d) (hC : HasRegularCharts X)

omit h in
include hC in
/-- **A form on a disc**: a form holomorphic off the points is there the sum of its expansion. -/
theorem _root_.FarTopology.ConformalBlocks.disc_spec_of_isFormExpansion (hdisc : IsDiscRadius P r) {η : CovectorField X}
    (hη : IsHolomorphicFormOn η (range P.point)ᶜ) {j : κ} {d : LaurentSeries ℂ}
    (hde : IsFormExpansion η (P.coord j) d) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) (hw0 : w ≠ 0) :
    Summable (fun n : ℤ => d.coeff n * w ^ n) ∧
      DifferentiableAt ℂ (discCoefficient d) w ∧
      ∀ v, η ((P.coord j).symm w) v = discCoefficient d w *
        coordinateDifferential (P.coord j) ((P.coord j).symm w) v := by
  set φ := P.coord j
  obtain ⟨f, hf, hfu⟩ := hη φ (P.2 j).1
  have hsub : ∀ v ∈ ball (0 : ℂ) (2 * r), v ≠ 0 →
      v ∈ φ.target ∧ φ.symm v ∈ φ.source ∩ (range P.point)ᶜ := fun v hv hv0 =>
    have hvc := ball_subset_closedBall hv
    ⟨hdisc.subset_target j hvc, φ.map_target (hdisc.subset_target j hvc),
      coord_symm_notMem_range hdisc hvc hv0⟩
  have hval : ∀ v ∈ ball (0 : ℂ) (2 * r), v ≠ 0 → ∀ x,
      η (φ.symm v) x = f v * coordinateDifferential φ (φ.symm v) x := fun v hv hv0 x => by
    rw [hfu _ (hsub v hv hv0).2 x, φ.right_inv (hsub v hv hv0).1]
  have hd : ∀ v ∈ ball (0 : ℂ) (2 * r), v ≠ 0 → DifferentiableAt ℂ f v := fun v hv hv0 =>
    hf.differentiableAt ((φ.isOpen_image_of_subset_source
      (φ.open_source.inter (finite_range P.point).isClosed.isOpen_compl)
        inter_subset_left).mem_nhds ⟨_, (hsub v hv hv0).2, φ.right_inv (hsub v hv hv0).1⟩)
  have hexp : d.IsExpansionAtZero f := by
    obtain ⟨g, hg, hgu⟩ := hde
    refine hg.of_eventuallyEq ?_
    filter_upwards [(tendsto_symm_nhdsNE φ (zero_mem_coord_target P j)).eventually hgu,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) (mul_pos two_pos hdisc.pos)),
      self_mem_nhdsWithin] with v hv hvb (hv0 : v ≠ 0)
    refine hC.eq_of_mul_eq (P.2 j).1 (hsub v hvb hv0).2.1 fun x => ?_
    rw [← hval v hvb hv0 x, hv x, φ.right_inv (hsub v hvb hv0).1]
  have hsum : ∀ v ∈ ball (0 : ℂ) (2 * r), v ≠ 0 →
      HasSum (fun n : ℤ => d.coeff n * v ^ n) (f v) := fun v hv hv0 =>
    hasSum_expansion_of_differentiableAt hexp hd hv hv0
  refine ⟨(hsum w hw hw0).summable, (hd w hw hw0).congr_of_eventuallyEq ?_, fun v => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hw, isOpen_ne.mem_nhds hw0] with v hv hv0
    exact (hsum v hv hv0).tsum_eq
  · rw [hval w hw hw0 v, discCoefficient, (hsum w hw hw0).tsum_eq]

include h hC in
/-- **One order on a disc**: the form is the sum of its expansion. -/
theorem disc_spec (j : κ) (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) (hw0 : w ≠ 0) :
    Summable (fun n : ℤ => (d k j).coeff n * w ^ n) ∧
      DifferentiableAt ℂ (discCoefficient (d k j)) w ∧
      ∀ v, u k ((P.coord j).symm w) v = discCoefficient (d k j) w *
        coordinateDifferential (P.coord j) ((P.coord j).symm w) v :=
  disc_spec_of_isFormExpansion hC h.disc (h.holomorphic k) (h.expansion k j) hw hw0

include h hC in
/-- The primitive of one order on a disc. -/
theorem hasDerivAt_primitive (j : κ) (k : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r))
    (hw0 : w ≠ 0) :
    HasDerivAt (discPrimitive (d k j)) (discCoefficient (d k j) w) w ∧
      Summable fun n : ℤ => (d k j).coeff (n - 1) / n * w ^ n :=
  hasDerivAt_discPrimitive (h.residue k j) (fun _ hv hv0 => (h.disc_spec hC j k hv hv0).1) hw hw0

include h hC in
/-- **The orders are small near a point of a disc where the rate does not outweigh the
parameter.** -/
theorem exists_disc_bound (j : κ) {t w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) (hw0 : w ≠ 0)
    (ht : T * ‖t‖ * (T / ‖w‖) ^ e j < 1) :
    ∃ U, IsOpen U ∧ w ∈ U ∧ (∀ v ∈ U, v ∈ ball (0 : ℂ) (2 * r) ∧ v ≠ 0) ∧ ∃ A θ : ℝ,
      0 ≤ θ ∧ θ < 1 ∧ ∀ k, ∀ v ∈ U, ‖t ^ k * discCoefficient (d k j) v‖ ≤ A * θ ^ k ∧
        ‖t ^ k * discPrimitive (d k j) v‖ ≤ A * θ ^ k := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (h.growth 0 j 0)
  have hT : 0 < T := lt_of_lt_of_le one_pos h.one_le
  set a : ℝ := 2 * r with hadef
  have ha : 0 < a := mul_pos two_pos h.disc.pos
  have haT : a * T ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ h.one_le two_ne_zero) ha.le) h.small
  have ha1 : a ≤ 1 := le_trans (le_mul_of_one_le_right ha.le h.one_le) haT
  have hTa : 1 ≤ T / a := (one_le_div ha).2 (ha1.trans h.one_le)
  set S : ℝ := T * (T / a) ^ e j with hSdef
  set A : ℝ := M * (T / a) ^ (s j + 1) with hAdef
  have hA : 0 ≤ A := by positivity
  have hco : ∀ k (n : ℤ), ‖(d k j).coeff n‖ ≤ A * S ^ k * a ^ (-n) := fun k n => by
    rcases lt_or_ge n (-((e j * k + s j + 1 : ℕ) : ℤ)) with hn | hn
    · rw [h.below k j n hn, norm_zero]
      positivity
    refine (h.growth k j n).trans ?_
    rw [hAdef, hSdef, mul_pow, ← pow_mul, mul_assoc M, mul_assoc M]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [pow_add, show (T / a) ^ (s j + 1) * (T ^ k * (T / a) ^ (e j * k)) * a ^ (-n) =
      T ^ k * ((T / a) ^ (e j * k + s j + 1) * a ^ (-n)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt 0 n with hn0 | hn0
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
      rw [Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hTa))
      exact pow_le_pow_left₀ hT.le (by rwa [← one_div, le_div_iff₀ ha, mul_comm]) i
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨n.natAbs, by omega⟩
      rw [Int.natAbs_neg, Int.natAbs_natCast, neg_neg, zpow_natCast]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hTa (show i ≤ e j * k + s j + 1 by omega)) (by positivity))
      rw [← mul_pow, div_mul_cancel₀ _ ha.ne']
  have hco' : ∀ k (n : ℤ), ‖(d k j).coeff (n - 1) / n‖ ≤ A * S ^ k * a ^ (-n) := fun k n => by
    refine ((norm_div_intCast_le _ n).trans (hco k (n - 1))).trans ?_
    rw [neg_sub, show (1 : ℤ) - n = -n + 1 by ring, zpow_add_one₀ ha.ne', ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ha1
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwa : ‖w‖ / a < 1 := (div_lt_one ha).2 (mem_ball_zero_iff.1 hw)
  obtain ⟨q, hwq, hq⟩ := exists_between hwa
  have hcont : ContinuousAt (fun l : ℝ => ‖t‖ * S * l⁻¹ ^ e j) (‖w‖ / a) :=
    ((continuousAt_id.inv₀ (div_pos hwn ha).ne').pow _).const_mul _
  have hlim : ‖t‖ * S * (‖w‖ / a)⁻¹ ^ e j < 1 := by
    rw [hSdef, mul_assoc, mul_assoc, ← mul_pow, inv_div, div_mul_div_cancel₀ ha.ne']
    rwa [← mul_assoc, mul_comm ‖t‖]
  obtain ⟨l, ⟨hlt, hl0⟩, hlw⟩ :=
    ((((hcont.eventually_lt_const hlim).and (lt_mem_nhds (div_pos hwn ha))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (‖w‖ / a)))).exists
  refine ⟨{v | l < ‖v‖ / a} ∩ {v | ‖v‖ / a < q},
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const),
    ⟨hlw, hwq⟩, fun v hv => ?_, A / (1 - q) * l⁻¹ ^ (s j + 1), ‖t‖ * S * l⁻¹ ^ e j,
    by positivity, hlt, fun k v hv => ?_⟩
  · refine ⟨mem_ball_zero_iff.2 ((div_lt_one ha).1 (hv.2.trans hq)), fun h0 => ?_⟩
    have h1 : l < ‖v‖ / a := hv.1
    rw [h0, norm_zero, zero_div] at h1
    linarith
  · have hva : v ∈ ball (0 : ℂ) a := mem_ball_zero_iff.2 ((div_lt_one ha).1 (hv.2.trans hq))
    have hv0 : v ≠ 0 := fun h0 => by
      have h1 : l < ‖v‖ / a := hv.1
      rw [h0, norm_zero, zero_div] at h1
      linarith
    have key : ∀ (c : ℤ → ℂ), (∀ n < -((e j * k + s j + 1 : ℕ) : ℤ), c n = 0) →
        (∀ n, ‖c n‖ ≤ A * S ^ k * a ^ (-n)) → Summable (fun n : ℤ => c n * v ^ n) →
        ‖t ^ k * ∑' n : ℤ, c n * v ^ n‖ ≤
          A / (1 - q) * l⁻¹ ^ (s j + 1) * (‖t‖ * S * l⁻¹ ^ e j) ^ k := fun c h0 hc hs => by
      have h1 := norm_le_of_hasSum ha h0 hc hs.hasSum hl0 hv.1.le hv.2.le hq
      rw [norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      ring
    exact ⟨key _ (h.below k j) (hco k) (h.disc_spec hC j k hva hv0).1,
      key _ (fun n hn => by rw [h.below k j (n - 1) (by omega), zero_div]) (hco' k)
        (h.hasDerivAt_primitive hC j k hva hv0).2⟩

include h hC in
/-- The sum of the primitives on a disc. -/
theorem hasDerivAt_primitiveSum (j : κ) {t w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) (hw0 : w ≠ 0)
    (ht : T * ‖t‖ * (T / ‖w‖) ^ e j < 1) :
    HasDerivAt (primitiveSum (fun k => d k j) t) (coefficientSum (fun k => d k j) t w) w := by
  obtain ⟨U, hU, hwU, hUb, A, θ, hθ, hθ1, hle⟩ := h.exists_disc_bound hC j hw hw0 ht
  set F : ℕ → ℂ → ℂ := fun k v => t ^ k * discPrimitive (d k j) v
  have hu : Summable fun k => A * θ ^ k := (summable_geometric_of_lt_one hθ hθ1).mul_left A
  have hF : ∀ k, DifferentiableOn ℂ (F k) U := fun k v hv =>
    ((h.hasDerivAt_primitive hC j k (hUb v hv).1 (hUb v hv).2).1.differentiableAt.const_mul
      _).differentiableWithinAt
  have hFle : ∀ k v, v ∈ U → ‖F k v‖ ≤ A * θ ^ k := fun k v hv => (hle k v hv).2
  refine (((Complex.differentiableOn_tsum_of_summable_norm hu hF hU hFle).differentiableAt
    (hU.mem_nhds hwU)).hasDerivAt.congr_deriv ?_)
  rw [← (Complex.hasSum_deriv_of_summable_norm hu hF hU hFle hwU).tsum_eq, coefficientSum]
  exact tsum_congr fun k => ((h.hasDerivAt_primitive hC j k hw hw0).1.const_mul (t ^ k)).deriv

include h hC in
/-- **Local coefficients of the orders**, geometrically small. -/
theorem exists_local_coefficients {t : ℂ} (ht : T ^ 4 * ‖t‖ < 1) {y : X}
    (hy : y ∈ seriesDomain P r e T t) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ φ.source ∧
      ∃ f : ℕ → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (f k) (φ '' V)) ∧
        (∀ k, ∀ z ∈ V, ∀ v, u k z v = f k (φ z) * coordinateDifferential φ z v) ∧
        ∃ A θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ k, ∀ z ∈ V, ‖t ^ k * f k (φ z)‖ ≤ A * θ ^ k := by
  by_cases hd : y ∈ discExterior P r
  · obtain ⟨φ, hφ, U, hU, hUs, A, hA⟩ := h.bound y hd
    choose f hf hfu using fun k => h.holomorphic k φ hφ
    obtain ⟨W, hWU, hW, hyW⟩ := mem_nhds_iff.1
      (inter_mem hU ((finite_range P.point).isClosed.isOpen_compl.mem_nhds hy.1))
    have hWs : W ⊆ φ.source ∩ (range P.point)ᶜ := fun z hz => ⟨hUs (hWU hz).1, (hWU hz).2⟩
    refine ⟨φ, hφ, W, hW, hyW, fun z hz => (hWs hz).1, f,
      fun k => (hf k).mono (image_mono hWs), fun k z hz => hfu k z (hWs hz), A, T ^ 4 * ‖t‖,
      mul_nonneg (pow_nonneg (zero_le_one.trans h.one_le) 4) (norm_nonneg t), ht,
      fun k z hz => ?_⟩
    obtain ⟨v, hv⟩ := hC.exists_eq_one hφ (hWs hz).1
    have h1 := hA k z (hWU hz).1 v
    rw [hfu k z (hWs hz), hv, norm_one, mul_one, mul_one] at h1
    rw [norm_mul, norm_pow, mul_pow]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    ring
  · obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hd)
    set φ := P.coord j
    have hw0 : w ≠ 0 := fun h0 => hy.1 ⟨j, by rw [h0, coord_symm_zero]⟩
    have hw2 : w ∈ ball (0 : ℂ) (2 * r) := ball_subset_ball (by linarith [h.disc.pos]) hw
    obtain ⟨U, hU, hwU, hUb, A, θ, hθ, hθ1, hle⟩ :=
      h.exists_disc_bound hC j hw2 hw0 (hy.2 j w hw rfl)
    have hUt : U ⊆ φ.target := fun v hv =>
      h.disc.subset_target j (ball_subset_closedBall (hUb v hv).1)
    refine ⟨φ, (P.2 j).1, φ.symm '' U, φ.symm.isOpen_image_of_subset_source hU hUt,
      mem_image_of_mem _ hwU, ?_, fun k => discCoefficient (d k j), fun k => ?_,
      fun k z hz v => ?_, A, θ, hθ, hθ1, fun k z hz => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact φ.map_target (hUt hv)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [φ.right_inv (hUt hv)]
      exact (h.disc_spec hC j k (hUb v hv).1 (hUb v hv).2).2.1.differentiableWithinAt
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [φ.right_inv (hUt hx)]
      exact (h.disc_spec hC j k (hUb x hx).1 (hUb x hx).2).2.2 v
    · obtain ⟨x, hx, rfl⟩ := hz
      rw [φ.right_inv (hUt hx)]
      exact (hle k x hx).1

include h hC in
/-- The sum on a disc. -/
theorem formSeriesSum_coord_symm (j : κ) {t w : ℂ} (hw : w ∈ ball (0 : ℂ) (2 * r)) (hw0 : w ≠ 0)
    (ht : T * ‖t‖ * (T / ‖w‖) ^ e j < 1) (v : TangentSpace (𝓡 2) ((P.coord j).symm w)) :
    formSeriesSum u t ((P.coord j).symm w) v = coefficientSum (fun k => d k j) t w *
      coordinateDifferential (P.coord j) ((P.coord j).symm w) v := by
  obtain ⟨U, -, hwU, -, A, θ, hθ, hθ1, hle⟩ := h.exists_disc_bound hC j hw hw0 ht
  set δ := coordinateDifferential (P.coord j) ((P.coord j).symm w)
  have hs : Summable fun k => t ^ k * discCoefficient (d k j) w :=
    ((summable_geometric_of_lt_one hθ hθ1).mul_left A).of_norm_bounded fun k => (hle k w hwU).1
  have h1 : formSeriesSum u t ((P.coord j).symm w) = coefficientSum (fun k => d k j) t w • δ := by
    refine ((hasSum_smul_covector hs.hasSum δ).congr_fun fun k => ?_).tsum_eq
    refine ContinuousLinearMap.ext fun x => ?_
    show t ^ k * u k ((P.coord j).symm w) x = t ^ k * _ * δ x
    rw [(h.disc_spec hC j k hw hw0).2.2 x, mul_assoc]
  rw [h1]
  rfl

include h hC in
/-- **The sum is a holomorphic form where it converges.** -/
theorem isHolomorphicFormOn_formSeriesSum {t : ℂ} (ht : T ^ 4 * ‖t‖ < 1) {U : Set X}
    (hU : U ⊆ seriesDomain P r e T t) : IsHolomorphicFormOn (formSeriesSum u t) U := by
  refine isHolomorphicFormOn_of_locally hC fun y hy => ?_
  obtain ⟨φ, hφ, V, hV, hyV, hVs, f, hf, hfu, A, θ, hθ, hθ1, hle⟩ :=
    h.exists_local_coefficients hC ht (hU hy)
  have hu : Summable fun k => A * θ ^ k := (summable_geometric_of_lt_one hθ hθ1).mul_left A
  have hO : IsOpen (φ '' V) := φ.isOpen_image_of_subset_source hV hVs
  refine ⟨φ, hφ, hVs hyV, fun w => ∑' k, t ^ k * f k w,
    (Complex.differentiableOn_tsum_of_summable_norm hu (fun k => (hf k).const_mul _) hO
      fun k w hw => by obtain ⟨z, hz, rfl⟩ := hw; exact hle k z hz).analyticAt
        (hO.mem_nhds (mem_image_of_mem _ hyV)), ?_⟩
  filter_upwards [hV.mem_nhds hyV] with z hz v
  have h1 : formSeriesSum u t z = (∑' k, t ^ k * f k (φ z)) • coordinateDifferential φ z := by
    refine ((hasSum_smul_covector (hu.of_norm_bounded fun k => hle k z hz).hasSum
      (coordinateDifferential φ z)).congr_fun fun k => ?_).tsum_eq
    refine ContinuousLinearMap.ext fun x => ?_
    show t ^ k * u k z x = t ^ k * f k (φ z) * _
    rw [hfu k z hz x, mul_assoc]
    rfl
  rw [h1]
  rfl

include h hC in
/-- **The expansion of the sum** at a point where the orders of the poles are constant. -/
theorem isFormExpansion_formSeriesSum {t : ℂ} (ht : T * ‖t‖ < 1) {j : κ} (hj : e j = 0)
    {D : LaurentSeries ℂ} (hD : ∀ n, D.coeff n = ∑' k, t ^ k * (d k j).coeff n) :
    IsFormExpansion (formSeriesSum u t) (P.coord j) D := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (h.growth 0 j 0)
  have hT : 0 < T := lt_of_lt_of_le one_pos h.one_le
  have hr : 0 < 2 * r := mul_pos two_pos h.disc.pos
  have hrT : 2 * r * T ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ h.one_le two_ne_zero) hr.le) h.small
  have hrT' : T ≤ (2 * r)⁻¹ := by rwa [← one_div, le_div_iff₀ hr, mul_comm]
  set N : ℕ := s j + 1
  refine ⟨coefficientSum (fun k => d k j) t, ?_, ?_⟩
  · refine eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))
      self_mem_nhdsWithin) fun w hw => ?_
    have hN : ∀ k, ∀ n < -(N : ℤ), (d k j).coeff n = 0 := fun k n hn =>
      h.below k j n (by simpa [hj, N] using hn)
    refine ((hasSum_tsum_expansion hr hT.le hN (A := M * (T / (2 * r)) ^ N) (fun k n => ?_)
      (fun k v hv hv0 => (h.disc_spec hC j k hv hv0).1.hasSum)
      (by rwa [mul_comm]) hw.1 hw.2).2).congr_fun fun n => by rw [hD]
    rcases lt_or_ge n (-(N : ℤ)) with hn | hn
    · rw [hN k n hn, norm_zero]
      positivity
    refine (h.growth k j n).trans ?_
    rw [pow_add, mul_assoc M, mul_assoc M]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [mul_comm ((T / (2 * r)) ^ N) (T ^ k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hTr : 1 ≤ T / (2 * r) := (one_le_div hr).2 ((le_mul_of_one_le_right hr.le h.one_le).trans
      (hrT.trans h.one_le))
    rcases le_or_gt 0 n with hn0 | hn0
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
      rw [Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      exact (pow_le_pow_left₀ hT.le hrT' i).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hTr))
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨n.natAbs, by omega⟩
      rw [Int.natAbs_neg, Int.natAbs_natCast, neg_neg, zpow_natCast]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hTr (show i ≤ N by omega)) (by positivity))
      rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
  · have h0 := zero_mem_coord_target P j
    have hO : IsOpen ((P.coord j).symm '' ball 0 (2 * r)) :=
      (P.coord j).symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans (h.disc.subset_target j))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (mem_image_of_mem _
        (mem_ball_self hr))),
      self_mem_nhdsWithin] with y hy (hy0 : y ≠ (P.coord j).symm 0) v
    obtain ⟨w, hw, rfl⟩ := hy
    rw [h.formSeriesSum_coord_symm hC j hw (fun h' => hy0 (by rw [h'])) (by simpa [hj] using ht) v,
      (P.coord j).right_inv (h.disc.subset_target j (ball_subset_closedBall hw))]

include h in
omit [Finite κ] in
/-- The growth of the double series at a branch, below and above the diagonal. -/
theorem norm_branchCoeff_le (j : κ) :
    (∀ i K : ℕ, K ≤ i → ‖branchCoeff (fun k => d k j) i K‖ ≤
      M * T * (T ^ 2) ^ (i - K) * T ^ K) ∧
    ∀ i K : ℕ, i ≤ K → ‖branchCoeff (fun k => d k j) i K‖ ≤
      M * T * (T ^ 2) ^ (K - i) * T ^ i := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (h.growth 0 j 0)
  constructor <;>
  · intro i K hK
    refine (h.growth K j _).trans ?_
    rw [mul_assoc, mul_assoc, ← pow_mul, ← pow_add, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one_le (by omega)) hM

include h in
omit [Finite κ] in
/-- **At a branch the sums are double series.** -/
theorem coefficientSum_eq {j : κ} (hj : e j = 1) (hs : s j = 0) {t w : ℂ} (ht : T * ‖t‖ < 1)
    (hw : w ∈ ball (0 : ℂ) (2 * r)) (hw0 : w ≠ 0) (hw2 : T ^ 2 * ‖t / w‖ < 1) :
    coefficientSum (fun k => d k j) t w =
        annulusSeries (branchCoeff fun k => d k j) t w / w ∧
      primitiveSum (fun k => d k j) t w =
        annulusSeries (annulusPrimitive (branchCoeff fun k => d k j)) t w := by
  obtain ⟨h₁, h₂⟩ := h.norm_branchCoeff_le j
  have hT : 0 ≤ T := zero_le_one.trans h.one_le
  have hw1 : T ^ 2 * ‖w‖ < 1 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw)
      (pow_pos (lt_of_lt_of_le one_pos h.one_le) 2)) ((mul_comm _ _).trans_le h.small)
  have hb : ∀ (k : ℕ) (n : ℤ), n < -((k : ℤ) + 1) → (d k j).coeff n = 0 := fun k n hn =>
    h.below k j n (by simpa [hj, hs] using hn)
  constructor
  · rw [← (hasSum_columnSeries h₁ h₂ (sq_nonneg T) hT hw0 ht hw1 hw2).tsum_eq,
      ← tsum_div_const, coefficientSum]
    refine tsum_congr fun k => ?_
    have hinj : Function.Injective fun i : ℕ => (i : ℤ) - k - 1 := fun a b hab => by simpa using hab
    rw [discCoefficient, ← hinj.tsum_eq fun n hn => ?_, columnSeries, mul_div_assoc,
      ← tsum_div_const]
    · congr 1
      refine tsum_congr fun i => ?_
      rw [branchCoeff, zpow_sub₀ hw0, zpow_sub₀ hw0, zpow_one, zpow_natCast, zpow_natCast]
      ring
    · by_contra hne
      refine hn ?_
      show (d k j).coeff n * w ^ n = 0
      rw [hb k n (lt_of_not_ge fun hle => hne ⟨(n + k + 1).toNat, by simp only; omega⟩), zero_mul]
  · rw [← (hasSum_columnSeries (fun i K hK => (norm_annulusPrimitive_le _ i K).trans (h₁ i K hK))
      (fun i K hK => (norm_annulusPrimitive_le _ i K).trans (h₂ i K hK)) (sq_nonneg T) hT hw0 ht
      hw1 hw2).tsum_eq, primitiveSum]
    refine tsum_congr fun k => ?_
    have hinj : Function.Injective fun i : ℕ => (i : ℤ) - k := fun a b hab => by simpa using hab
    rw [discPrimitive, ← hinj.tsum_eq fun n hn => ?_, columnSeries]
    · congr 1
      refine tsum_congr fun i => ?_
      rw [annulusPrimitive, branchCoeff, zpow_sub₀ hw0, zpow_natCast, zpow_natCast,
        show (((i : ℤ) - k : ℤ) : ℂ) = (i : ℂ) - k by push_cast; rfl]
      ring
    · by_contra hne
      refine hn ?_
      show (d k j).coeff (n - 1) / n * w ^ n = 0
      rw [hb k (n - 1) (lt_of_not_ge fun hle => hne ⟨(n + k).toNat, by simp only; omega⟩),
        zero_div, zero_mul]

include h in
omit [Finite κ] in
/-- **The band**: the primitive of the double series on its whole annulus. -/
theorem hasDerivAt_bandPrimitive (j : κ) {t w : ℂ} (ht : T * ‖t‖ < 1)
    (hw0 : w ≠ 0) (hw1 : T ^ 2 * ‖w‖ < 1) (hw2 : T ^ 2 * ‖t / w‖ < 1) :
    HasDerivAt (annulusSeries (annulusPrimitive (branchCoeff fun k => d k j)) t)
      (annulusSeries (branchCoeff fun k => d k j) t w / w) w := by
  obtain ⟨h₁, h₂⟩ := h.norm_branchCoeff_le j
  refine hasDerivAt_annulusSeries_primitive h₁ h₂ (sq_nonneg T) (zero_le_one.trans h.one_le)
    (fun i => ?_) hw0 ht hw1 hw2
  rw [branchCoeff, show (i : ℤ) - i - 1 = -1 by ring]
  exact h.residue i j

end IsFormSeries

end FarTopology.ConformalBlocks

end

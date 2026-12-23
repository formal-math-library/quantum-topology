/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.BorelTwist
import Canon.Lemmas.OblomkovRozansky.CrossingChartSpaces

/-!
# The higher cohomology of the middle copy on the fibre of a convolution vanishes

Let a closed subset `F` of the points with `u'` in the parabolic of the strands `j, j + 1` and
`Y₂ = 0` be stable, and twist by a character of `B` with exponents `c` with `c (j + 1) - c j ≥ -1`. Its two
charts and their overlap have no higher cohomology, and a semi-invariant function on the overlap is
a sum of one on each chart, as a Laurent polynomial is in degree at least `-1`. So twisted cocycles
of positive degree on `F` are boundaries.

## Main definitions

* `OblomkovRozansky.twistDegree`, `OblomkovRozansky.chartSection`.

## Main results

* `OblomkovRozansky.exists_semiInvariant_split`: Laurent splitting on the overlap.
* `OblomkovRozansky.exists_ce_eq_fibre`: twisted cocycles of positive degree are boundaries.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ} {j : Fin (n - 1)}
  {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}
  (hF : F ≤ fibreAmbient j) {S S' : Finset (Fin 2)}

theorem chartPoints_mem_of_subset (h : S ⊆ S') (z : ChartPoints j F S') :
    z.1 ∈ F ∧ chartProduct j S z.1 ≠ 0 ∧ ConfigPoint.g z.1 0 = 1 :=
  ⟨z.2.1, Finset.prod_ne_zero_iff.2 fun _ ha hz => z.2.2.1 (Finset.prod_eq_zero (h ha) hz), z.2.2.2⟩

variable [Fact ((configurationSpace n 3).IsClosedLocus F)]

/-- The inclusion of a smaller chart. -/
def chartInclusion (h : S ⊆ S') (z : (chartSpace hF S').Point) : (chartSpace hF S).Point :=
  ⟨z.1, chartPoints_mem_of_subset h z⟩

/-- Restriction to a smaller chart is regular. -/
theorem comp_chartInclusion_mem (h : S ⊆ S') {f : (chartSpace hF S).Point → ℂ}
    (hf : f ∈ (chartSpace hF S).ring) :
    (fun z => f (chartInclusion hF h z)) ∈ (chartSpace hF S').ring := by
  obtain ⟨N, G, hG⟩ := hf
  refine ⟨N, G * ⟨_, chartProduct_mem (j := j) (S' \ S)⟩ ^ N, fun z => ?_⟩
  have hprod : chartProduct j S' z.1 = chartProduct j (S' \ S) z.1 * chartProduct j S z.1 :=
    (Finset.prod_sdiff h).symm
  show f (chartInclusion hF h z) * chartProduct j S' z.1 ^ N =
    G.1 z.1 * chartProduct j (S' \ S) z.1 ^ N
  have hz := hG ⟨z.1, chartPoints_mem_of_subset h z⟩
  calc f (chartInclusion hF h z) * chartProduct j S' z.1 ^ N
      = f (chartInclusion hF h z) * chartProduct j S z.1 ^ N *
          chartProduct j (S' \ S) z.1 ^ N := by rw [hprod, mul_pow]; ring
    _ = _ := congrArg (· * _) hz

/-- The determinant of the block of `u'` has an invariant inverse. -/
theorem exists_partition :
    ∃ α β : (configurationSpace n 3).leftInvariants, ∀ z ∈ fibreAmbient j,
      α.1 z * chartScalar j 0 z + β.1 z * chartScalar j 1 z = 1 := by
  classical
  set lo := leftStrand j with hlo
  set hi := rightStrand j with hhi
  have hne : lo ≠ hi := (leftStrand_lt_rightStrand j).ne
  have hdet : (fun z => ((rightTransition z).det)⁻¹) ∈
      (configurationSpace n 3).leftInvariants := detInv_rightTransition_mem
  let E : (configurationSpace n 3).leftInvariants := ⟨_, hdet⟩ *
    ∏ k ∈ (Finset.univ.erase hi).erase lo, ⟨_, rightTransition_mem k k⟩
  refine ⟨E * ⟨_, rightTransition_mem lo lo⟩, -(E * ⟨_, rightTransition_mem lo hi⟩), fun z hz => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, chartScalar j e z ≠ 0 :=
    (exists_chartScalar_ne_zero hz).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hE : E.1 z = ((rightTransition z).det)⁻¹ *
      ∏ k ∈ (Finset.univ.erase hi).erase lo, rightTransition z k k := by
    simp [E, Finset.prod_apply]
  have hD : (rightTransition z).det =
      (∏ k ∈ (Finset.univ.erase hi).erase lo, rightTransition z k k) *
        (rightTransition z lo lo * chartScalar j 0 z -
          rightTransition z lo hi * chartScalar j 1 z) := by
    have h1 : (chartFrame j e z).val.det = (rightTransition z).det := det_chartFrame e z
    rw [← h1, det_of_isUpperTriangular (chartFrame_mem_borel hz he),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ hi),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ lo⟩),
      chartFrame_apply_self e z he hi, chartFrame_apply_self e z he lo, if_pos rfl,
      if_neg hne, if_pos rfl, ← mul_assoc, mul_div_cancel₀ _ he, mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k hk => ?_) rfl
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rw [chartFrame_apply_self e z he k, if_neg hk.2.1, if_neg hk.1]
  have hu := ((Matrix.isUnit_iff_isUnit_det _).1 ((z.g 1)⁻¹ * z.g 2).isUnit).ne_zero
  show E.1 z * rightTransition z lo lo * _ + -(E.1 z * rightTransition z lo hi) * _ = 1
  rw [hE]
  field_simp [show (rightTransition z).det ≠ 0 from hu]
  rw [hD]
  ring

theorem single_subset_univ (e : Fin 2) : ({e} : Finset (Fin 2)) ⊆ Finset.univ :=
  Finset.subset_univ _

/-- Functions on the two charts that agree on the overlap come from one on the union. -/
theorem exists_chart_glue {f : ∀ e : Fin 2, (chartSpace hF {e}).Point → ℂ}
    (hf : ∀ e, f e ∈ (chartSpace hF {e}).ring)
    (hagree : ∀ z : (chartSpace hF Finset.univ).Point,
      f 0 (chartInclusion hF (single_subset_univ 0) z) =
        f 1 (chartInclusion hF (single_subset_univ 1) z)) :
    ∃ y ∈ (chartSpace hF ∅).ring, ∀ e (z : (chartSpace hF {e}).Point),
      y (chartInclusion hF (Finset.empty_subset _) z) = f e z := by
  obtain ⟨N₀, G₀, h₀⟩ := hf 0
  obtain ⟨N₁, G₁, h₁⟩ := hf 1
  -- multiply up to one exponent `M`, above both, so that the numerators vanish off the chart
  set M := max N₀ N₁ + 1
  let s : Fin 2 → (configurationSpace n 3).leftInvariants := fun e => ⟨_, chartScalar_mem j e⟩
  obtain ⟨α, β, hαβ⟩ := exists_partition (j := j)
  let P : (configurationSpace n 3).leftInvariants :=
    ∑ i ∈ Finset.range (2 * M + 1), ((2 * M).choose i : ℂ) • (α ^ i * β ^ (2 * M - i) *
      if M ≤ i then G₀ * s 0 ^ (M - N₀) * s 0 ^ (i - M) * s 1 ^ (2 * M - i)
      else G₁ * s 1 ^ (M - N₁) * s 1 ^ (M - i) * s 0 ^ i)
  refine ⟨fun z => P.1 z.1, ⟨0, P, fun z => by simp⟩, fun e z => ?_⟩
  have key : ∀ e (z : (chartSpace hF {e}).Point),
      G₀.1 z.1 * chartScalar j 0 z.1 ^ (M - N₀) = f e z * chartScalar j 0 z.1 ^ M ∧
        G₁.1 z.1 * chartScalar j 1 z.1 ^ (M - N₁) = f e z * chartScalar j 1 z.1 ^ M := fun e z => by
    have hM₀ : M = N₀ + (M - N₀) := by omega
    have hM₁ : M = N₁ + (M - N₁) := by omega
    have main : ∀ (e' : Fin 2) (N : ℕ) (G : (configurationSpace n 3).leftInvariants),
        N + 1 ≤ M → (∀ w : (chartSpace hF {e'}).Point,
          f e' w * chartProduct j {e'} w.1 ^ N = G.1 w.1) →
        G.1 z.1 * chartScalar j e' z.1 ^ (M - N) = f e z * chartScalar j e' z.1 ^ M := by
      intro e' N G hN hG
      by_cases hs : chartScalar j e' z.1 = 0
      · rw [hs, zero_pow (by omega), zero_pow (by omega), mul_zero, mul_zero]
      · let w : (chartSpace hF {e'}).Point :=
          ⟨z.1, z.2.1, by simpa [chartProduct] using hs, z.2.2.2⟩
        have hfe : f e' w = f e z := by
          rcases eq_or_ne e' e with rfl | hne
          · rfl
          · let u : (chartSpace hF Finset.univ).Point := ⟨z.1, z.2.1,
              Finset.prod_ne_zero_iff.2 fun i _ => by
                rcases eq_or_ne i e' with rfl | hi
                · exact hs
                · rw [show i = e by omega]
                  exact chartScalar_ne_zero hF _ (Finset.mem_singleton_self e) z, z.2.2.2⟩
            have h := hagree u
            fin_cases e' <;> fin_cases e <;> first
              | exact absurd rfl hne
              | exact h
              | exact h.symm
        have h := hG w
        rw [hfe, show chartProduct j {e'} w.1 = chartScalar j e' z.1 from
          Finset.prod_singleton _ _] at h
        rw [← h, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
    exact ⟨main 0 N₀ G₀ (by omega) h₀, main 1 N₁ G₁ (by omega) h₁⟩
  obtain ⟨k₀, k₁⟩ := key e z
  have hone : α.1 z.1 * chartScalar j 0 z.1 + β.1 z.1 * chartScalar j 1 z.1 = 1 :=
    hαβ z.1 (hF z.2.1)
  show P.1 z.1 = f e z
  conv_rhs => rw [← mul_one (f e z), ← one_pow (2 * M), ← hone, add_pow, Finset.mul_sum]
  simp only [P, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 2 * M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  split_ifs with hiM
  · show ((2 * M).choose i : ℂ) * (α.1 z.1 ^ i * β.1 z.1 ^ (2 * M - i) *
      (G₀.1 z.1 * chartScalar j 0 z.1 ^ (M - N₀) * chartScalar j 0 z.1 ^ (i - M) *
        chartScalar j 1 z.1 ^ (2 * M - i))) = _
    rw [k₀, mul_pow, mul_pow, show chartScalar j 0 z.1 ^ i =
      chartScalar j 0 z.1 ^ M * chartScalar j 0 z.1 ^ (i - M) by
        rw [← pow_add, Nat.add_sub_cancel' hiM]]
    ring
  · show ((2 * M).choose i : ℂ) * (α.1 z.1 ^ i * β.1 z.1 ^ (2 * M - i) *
      (G₁.1 z.1 * chartScalar j 1 z.1 ^ (M - N₁) * chartScalar j 1 z.1 ^ (M - i) *
        chartScalar j 0 z.1 ^ i)) = _
    rw [k₁, mul_pow, mul_pow, show chartScalar j 1 z.1 ^ (2 * M - i) =
      chartScalar j 1 z.1 ^ M * chartScalar j 1 z.1 ^ (M - i) by
        rw [← pow_add]; congr 1; omega]
    ring

/-- A function on the overlap is a sum of functions on the two charts. -/
theorem exists_chart_split {f : (chartSpace hF Finset.univ).Point → ℂ}
    (hf : f ∈ (chartSpace hF Finset.univ).ring) :
    ∃ f₀ ∈ (chartSpace hF {0}).ring, ∃ f₁ ∈ (chartSpace hF {1}).ring, ∀ z,
      f z = f₀ (chartInclusion hF (single_subset_univ 0) z) +
        f₁ (chartInclusion hF (single_subset_univ 1) z) := by
  obtain ⟨N, G, hG⟩ := hf
  obtain ⟨α, β, hαβ⟩ := exists_partition (j := j)
  let s : Fin 2 → (configurationSpace n 3).leftInvariants := fun e => ⟨_, chartScalar_mem j e⟩
  let term : ℕ → (configurationSpace n 3).leftInvariants := fun i =>
    G * α ^ i * β ^ (2 * N - i) * ((2 * N).choose i : ℂ) • 1
  let P₀ : (configurationSpace n 3).leftInvariants :=
    ∑ i ∈ Finset.range N, term i * s 0 ^ i * s 1 ^ (N - i)
  let P₁ : (configurationSpace n 3).leftInvariants :=
    ∑ i ∈ Finset.Ico N (2 * N + 1), term i * s 0 ^ (i - N) * s 1 ^ (2 * N - i)
  refine ⟨fun z => P₀.1 z.1 / chartScalar j 0 z.1 ^ N, ⟨N, P₀, fun z => ?_⟩,
    fun z => P₁.1 z.1 / chartScalar j 1 z.1 ^ N, ⟨N, P₁, fun z => ?_⟩, fun z => ?_⟩
  · rw [show chartProduct j {0} z.1 = chartScalar j 0 z.1 from Finset.prod_singleton _ _]
    exact div_mul_cancel₀ _
      (pow_ne_zero _ (chartScalar_ne_zero hF _ (Finset.mem_singleton_self 0) z))
  · rw [show chartProduct j {1} z.1 = chartScalar j 1 z.1 from Finset.prod_singleton _ _]
    exact div_mul_cancel₀ _
      (pow_ne_zero _ (chartScalar_ne_zero hF _ (Finset.mem_singleton_self 1) z))
  show f z = P₀.1 z.1 / chartScalar j 0 z.1 ^ N + P₁.1 z.1 / chartScalar j 1 z.1 ^ N
  set a := chartScalar j 0 z.1 with ha
  set b := chartScalar j 1 z.1 with hb
  have ha0 : a ≠ 0 := chartScalar_ne_zero hF _ (Finset.mem_univ 0) z
  have hb0 : b ≠ 0 := chartScalar_ne_zero hF _ (Finset.mem_univ 1) z
  have hz : f z * (a * b) ^ N = G.1 z.1 := by
    rw [← hG z]
    simp [chartProduct, Fin.prod_univ_two, ha, hb]
  have hone : (α.1 z.1 * a + β.1 z.1 * b) ^ (2 * N) = 1 := by
    rw [hαβ z.1 (hF z.2.1), one_pow]
  have hsum : f z * a ^ N * b ^ N = P₀.1 z.1 * b ^ N + P₁.1 z.1 * a ^ N := by
    rw [mul_assoc, ← mul_pow, hz, ← mul_one (G.1 z.1), ← hone, add_pow, Finset.mul_sum,
      ← Finset.sum_range_add_sum_Ico _ (show N ≤ 2 * N + 1 by omega)]
    simp only [P₀, P₁, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
      (Finset.sum_congr rfl fun i hi => ?_)
    · have hi' := Finset.mem_range.1 hi
      show _ = G.1 z.1 * α.1 z.1 ^ i * β.1 z.1 ^ (2 * N - i) * (((2 * N).choose i : ℂ) • (1 : ℂ)) *
        a ^ i * b ^ (N - i) * b ^ N
      rw [mul_pow, mul_pow, smul_eq_mul, mul_one, mul_assoc _ (b ^ (N - i)), ← pow_add,
        show N - i + N = 2 * N - i by omega]
      ring
    · have hi' := Finset.mem_Ico.1 hi
      show _ = G.1 z.1 * α.1 z.1 ^ i * β.1 z.1 ^ (2 * N - i) * (((2 * N).choose i : ℂ) • (1 : ℂ)) *
        a ^ (i - N) * b ^ (2 * N - i) * a ^ N
      rw [mul_pow, mul_pow, smul_eq_mul, mul_one, mul_right_comm _ (b ^ (2 * N - i)),
        mul_assoc _ (a ^ (i - N)), ← pow_add, Nat.sub_add_cancel hi'.1]
      ring
  field_simp
  linear_combination hsum

/-! ### Sections with a twist -/

variable (j) in
/-- The degree on the projective line of the twist with exponents `c`. -/
def twistDegree (c : Fin n → ℤ) : ℤ :=
  c (rightStrand j) - c (leftStrand j)

/-- The frame as a unit of the functions on a chart, on the diagonal. -/
theorem isUnit_frameMatrix_diag {e : Fin 2} (he : e ∈ S) (i : Fin n) :
    IsUnit (frameMatrix hF S he i i) := by
  have h := isUnit_det_frameMatrix hF S he
  rw [det_of_isUpperTriangular] at h
  · exact isUnit_of_dvd_unit
      (Finset.dvd_prod_of_mem (fun i => frameMatrix hF S he i i) (Finset.mem_univ i)) h
  · exact fun k l hlk => Subtype.ext <| funext fun z => by
      rw [coe_frameMatrix]
      exact chartFrame_mem_borel (hF z.2.1) (chartScalar_ne_zero hF S he z) hlk

/-- The element of the middle copy over a point of a chart. -/
def chartPointElement {e : Fin 2} (he : e ∈ S) (z : (chartSpace hF S).Point) : borelSubgroup n :=
  chartElement e z.1 (hF z.2.1) (chartScalar_ne_zero hF S he z)

/-- The character of the frame is a function on the chart. -/
theorem borelCharacter_chartPointElement_mem (c : Fin n → ℤ) {e : Fin 2} (he : e ∈ S) :
    (fun z => (borelCharacter c (chartPointElement hF he z) : ℂ)) ∈ (chartSpace hF S).ring := by
  let u : (chartSpace hF S).ringˣ := ∏ i, (isUnit_frameMatrix_diag hF he i).unit ^ c i
  convert (u : (chartSpace hF S).ring).2 using 1
  funext z
  let ev : (chartSpace hF S).ring →+* ℂ := (Pi.evalRingHom (fun _ : (chartSpace hF S).Point => ℂ)
    z).comp (chartSpace hF S).ring.val.toRingHom
  rw [borelCharacter_apply]
  show _ = ev (u : (chartSpace hF S).ring)
  have hu : ((Units.map ev.toMonoidHom u : ℂˣ) : ℂ) = ev (u : (chartSpace hF S).ring) := rfl
  rw [← hu, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact congrArg (· ^ c i) (coe_frameMatrix hF S he i i z).symm

/-- The middle copy multiplies the character of the frame. -/
theorem borelCharacter_chartPointElement_smul (c : Fin n → ℤ) {e : Fin 2} (he : e ∈ S)
    (b : borelSubgroup n) (z : (chartSpace hF S).Point) :
    borelCharacter c (chartPointElement hF he (singleBorel b • z)) =
      borelCharacter c b * borelCharacter c (chartPointElement hF he z) := by
  rw [← map_mul]
  exact congrArg _ (Subtype.ext (chartFrame_middle_smul (hF z.2.1) b e))

/-- The twisted function on a chart with a given power of the coordinate. -/
def chartSection (c : Fin n → ℤ) {e : Fin 2} (he : e ∈ S)
    (r : (configurationSpace n 2).leftInvariants) (m : ℕ) : (chartSpace hF S).ring :=
  ⟨_, borelCharacter_chartPointElement_mem hF c he⟩ *
    chartRestrict hF S ⟨fun z => r.1 ((proj13 n).toMorphism.toFun z),
      (proj13 n).toMorphism.comp_mem_leftInvariants r.2⟩ * chartRatioFraction hF S he ^ m

theorem coe_chartSection (c : Fin n → ℤ) {e : Fin 2} (he : e ∈ S)
    (r : (configurationSpace n 2).leftInvariants) (m : ℕ) (z : (chartSpace hF S).Point) :
    (chartSection hF c he r m).1 z = (borelCharacter c (chartPointElement hF he z) : ℂ) *
      r.1 ((proj13 n).toMorphism.toFun z.1) * chartRatio j e z.1 ^ m := by
  rw [← coe_chartRatioFraction hF S he z]
  rfl

/-- The twisted functions are semi-invariant. -/
theorem chartSection_smul (c : Fin n → ℤ) {e : Fin 2} (he : e ∈ S)
    (r : (configurationSpace n 2).leftInvariants) (m : ℕ) (b : borelSubgroup n)
    (z : (chartSpace hF S).Point) :
    (chartSection hF c he r m).1 (singleBorel b • z) =
      (borelCharacter c b : ℂ) * (chartSection hF c he r m).1 z := by
  rw [coe_chartSection, coe_chartSection, borelCharacter_chartPointElement_smul,
    coe_singleBorel_smul, proj13_middle_smul, chartRatio_middle_smul (hF z.2.1), Units.val_mul]
  ring

/-- The characters of the two frames differ on the overlap by a power of the coordinate. -/
theorem borelCharacter_chartPointElement_one (c : Fin n → ℤ)
    (z : (chartSpace hF Finset.univ).Point) :
    (borelCharacter c (chartPointElement hF (Finset.mem_univ 1) z) : ℂ) =
      (borelCharacter c (chartPointElement hF (Finset.mem_univ 0) z) : ℂ) *
        chartRatio j 0 z.1 ^ twistDegree j c := by
  have h0 := chartScalar_ne_zero hF Finset.univ (Finset.mem_univ 0) z
  have h1 := chartScalar_ne_zero hF Finset.univ (Finset.mem_univ 1) z
  have hx : chartRatio j 0 z.1 ≠ 0 := div_ne_zero h1 h0
  set b₀ := chartPointElement hF (Finset.mem_univ 0) z with hb₀
  set w := (proj13 n).toMorphism.toFun z.1
  set y := chartPoint j 0 w (chartRatio j 0 z.1) with hy
  have hdec : z.1 = middleBorel b₀ • y := eq_smul_chartPoint (hF z.2.1) h0
  have hamb : y ∈ fibreAmbient j := chartPoint_mem_fibreAmbient 0 w _
  have hs : chartScalar j 1 y ≠ 0 := by
    rw [show (1 : Fin 2) = (0 : Fin 2).rev from rfl, hy, (chartScalar_chartPoint 0 w _).2]
    exact hx
  have hel : chartPointElement hF (Finset.mem_univ 1) z = b₀ * chartElement 1 y hamb hs :=
    Subtype.ext <| by
      show chartFrame j 1 z.1 = (b₀ : GL (Fin n) ℂ) * chartFrame j 1 y
      rw [hdec, chartFrame_middle_smul hamb]
  rw [hel, map_mul, Units.val_mul]
  congr 1
  rw [borelCharacter_apply]
  have hne := (leftStrand_lt_rightStrand j).ne
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (rightStrand j)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ (leftStrand j)⟩)]
  have hd := chartFrame_chartPoint_apply_self (j := j) w hx
  show (chartFrame j 1 y).val _ _ ^ _ * ((chartFrame j 1 y).val _ _ ^ _ *
    ∏ k ∈ _, (chartFrame j 1 y).val k k ^ _) = _
  rw [hd, hd, if_pos rfl, if_neg hne, if_pos rfl, Finset.prod_eq_one, mul_one, _root_.inv_zpow,
    twistDegree, zpow_sub₀ hx, div_eq_mul_inv]
  intro k hk
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  rw [hd, if_neg hk.2.1, if_neg hk.1, _root_.one_zpow]

/-- **A semi-invariant function on the overlap is a sum of one on each chart** when the twist has
degree at least `-1`. -/
theorem exists_semiInvariant_split (c : Fin n → ℤ) (hc : -1 ≤ twistDegree j c)
    {f : (chartSpace hF Finset.univ).Point → ℂ} (hf : f ∈ (chartSpace hF Finset.univ).ring)
    (hsemi : ∀ b z, f (singleBorel b • z) = (borelCharacter c b : ℂ) * f z) :
    ∃ f₀ ∈ (chartSpace hF {0}).ring, ∃ f₁ ∈ (chartSpace hF {1}).ring,
      (∀ b z, f₀ (singleBorel b • z) = (borelCharacter c b : ℂ) * f₀ z) ∧
      (∀ b z, f₁ (singleBorel b • z) = (borelCharacter c b : ℂ) * f₁ z) ∧
      ∀ z, f z = f₀ (chartInclusion hF (single_subset_univ 0) z) +
        f₁ (chartInclusion hF (single_subset_univ 1) z) := by
  obtain ⟨N, G, hG⟩ := hf
  obtain ⟨P, hP⟩ := exists_evalChart_eq (j := j) 0 G.2
  let D := P.support
  let F₀ : (chartSpace hF {0}).ring := ∑ d ∈ D.filter (N ≤ ·),
    chartSection hF c (Finset.mem_singleton_self 0) (P.coeff d) (d - N)
  let F₁ : (chartSpace hF {1}).ring := ∑ d ∈ D.filter (¬N ≤ ·),
    chartSection hF c (Finset.mem_singleton_self 1) (P.coeff d)
      (twistDegree j c + (N - d : ℕ)).toNat
  have hsum : ∀ {S : Finset (Fin 2)} (t : Finset ℕ) (g : ℕ → (chartSpace hF S).ring) b z,
      (∀ d ∈ t, (g d).1 (singleBorel b • z) = (borelCharacter c b : ℂ) * (g d).1 z) →
      (∑ d ∈ t, g d).1 (singleBorel b • z) =
        (borelCharacter c b : ℂ) * (∑ d ∈ t, g d).1 z := fun t g b z h => by
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl h
  refine ⟨F₀.1, F₀.2, F₁.1, F₁.2,
    fun b z => hsum _ _ b z fun d _ => chartSection_smul hF c _ _ _ b z,
    fun b z => hsum _ _ b z fun d _ => chartSection_smul hF c _ _ _ b z, fun z => ?_⟩
  have h0 := chartScalar_ne_zero hF Finset.univ (Finset.mem_univ 0) z
  have h1 := chartScalar_ne_zero hF Finset.univ (Finset.mem_univ 1) z
  set b₀ := chartPointElement hF (Finset.mem_univ 0) z with hb₀
  set x := chartRatio j 0 z.1 with hxdef
  have hx : x ≠ 0 := div_ne_zero h1 h0
  have hy1 : chartRatio j 1 z.1 = x⁻¹ := by
    rw [hxdef, chartRatio, chartRatio, inv_div]
    rfl
  set w := (proj13 n).toMorphism.toFun z.1
  set y : (chartSpace hF Finset.univ).Point := singleBorel b₀⁻¹ • z with hy
  have hdec : z.1 = middleBorel b₀ • chartPoint j 0 w x := eq_smul_chartPoint (hF z.2.1) h0
  have hyval : y.1 = chartPoint j 0 w x := by
    rw [hy, coe_singleBorel_smul, hdec, ← SemigroupAction.mul_smul]
    rw [show middleBorel b₀⁻¹ * middleBorel b₀ = (1 : EquivGroup (GL (Fin n) ℂ) n 3) by
      simp [middleBorel, ← Pi.mulSingle_mul], one_smul]
  have hfy : f y * x ^ N = evalChart P w x := by
    rw [← hP, ← hyval, ← hG y]
    congr 2
    rw [hyval]
    show x = ∏ e, chartScalar j e (chartPoint j 0 w x)
    rw [Fin.prod_univ_two, (chartScalar_chartPoint 0 w x).1,
      show chartScalar j 1 (chartPoint j 0 w x) = x from (chartScalar_chartPoint 0 w x).2, one_mul]
  have hfz : f z = (borelCharacter c b₀ : ℂ) * f y := by
    rw [hy, hsemi, map_inv, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ (Units.ne_zero _)]
  have hF₀ : F₀.1 (chartInclusion hF (single_subset_univ 0) z) =
      ∑ d ∈ D.filter (N ≤ ·),
        (borelCharacter c b₀ : ℂ) * ((P.coeff d).1 w * x ^ ((d : ℤ) - N)) := by
    simp only [F₀, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [coe_chartSection, ← Nat.cast_sub (Finset.mem_filter.1 hd).2, zpow_natCast, ← mul_assoc]
    rfl
  have hF₁ : F₁.1 (chartInclusion hF (single_subset_univ 1) z) =
      ∑ d ∈ D.filter (¬N ≤ ·),
        (borelCharacter c b₀ : ℂ) * ((P.coeff d).1 w * x ^ ((d : ℤ) - N)) := by
    simp only [F₁, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < N := not_le.1 (Finset.mem_filter.1 hd).2
    rw [coe_chartSection]
    show (borelCharacter c (chartPointElement hF (Finset.mem_univ 1) z) : ℂ) * (P.coeff d).1 w *
      chartRatio j 1 z.1 ^ (twistDegree j c + (N - d : ℕ)).toNat = _
    rw [borelCharacter_chartPointElement_one, hy1, ← hxdef, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega), Nat.cast_sub hd'.le, _root_.inv_zpow, ← _root_.zpow_neg,
      show ((d : ℤ) - N) = twistDegree j c + -(twistDegree j c + ((N : ℤ) - d)) by ring,
      zpow_add₀ hx (twistDegree j c) (-(twistDegree j c + ((N : ℤ) - d)))]
    ring
  rw [hF₀, hF₁, Finset.sum_filter_add_sum_filter_not, hfz, ← Finset.mul_sum]
  congr 1
  rw [evalChart, Polynomial.eval₂_eq_sum, Polynomial.sum] at hfy
  have hpow : x ^ N ≠ 0 := pow_ne_zero _ hx
  refine mul_right_cancel₀ hpow (hfy.trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast, mul_assoc, div_mul_cancel₀ _ hpow]
  rfl

/-- A semi-invariant function is a twisted cocycle of degree zero. -/
theorem ce_single_of_semiInvariant (c : Fin n → ℤ) {f : (chartSpace hF S).Point → ℂ}
    (hsemi : ∀ b z, f (singleBorel b • z) = (borelCharacter c b : ℂ) * f z) :
    (chartSpace hF S).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) (Forms.single ∅ f) = 0 := by
  have hlie : ∀ a, (chartSpace hF S).lie (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) a f = 0 :=
    fun a => by
    refine curveDeriv_quadratic f 0 0 fun t => funext fun z => ?_
    have hroot : (rootSubgroup (G := Unit) a t)⁻¹ =
        singleBorel (borelTransvection a.row a.col a.row_lt_col (-t)) := by
      rw [rootSubgroup_inv]
      refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
      rw [Subsingleton.elim k a.copy]
      simp [rootSubgroup]
    show f ((rootSubgroup (G := Unit) a t)⁻¹ • z) = _
    rw [hroot, hsemi, borelCharacter_borelTransvection]
    simp
  funext T z
  simp only [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, Forms.int_single,
    Finset.notMem_empty, if_false, Finset.sum_apply, Pi.sub_apply, Forms.ext_apply,
    BorelSpace.lieForm, Pi.zero_apply, smul_zero, ite_self, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with h
  · by_cases hT : T.erase a = ∅
    · rw [hT, Forms.single_apply_self, hlie]
      simp
    · rw [Forms.single_apply_ne hT, BorelSpace.lie_zero]
      simp
  · rfl

/-- **Twisted cocycles of positive degree on the fibre are boundaries** when the twist has degree
at least `-1` on the projective line. -/
theorem exists_ce_eq_fibre (c : Fin n → ℤ) (hc : -1 ≤ twistDegree j c)
    {x : Finset (Root n 1) → (chartSpace hF ∅).Point → ℂ}
    (hxmem : ∀ T, x T ∈ (chartSpace hF ∅).ring) (hx₀ : x ∅ = 0) (hxc : IsTwisted c x)
    (hx : (chartSpace hF ∅).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) x = 0) :
    ∃ y : Finset (Root n 1) → (chartSpace hF ∅).Point → ℂ,
      (∀ T, y T ∈ (chartSpace hF ∅).ring) ∧ IsTwisted c y ∧
      (chartSpace hF ∅).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) y = x := by
  classical
  let ι : ∀ e : Fin 2, (chartSpace hF {e}).Point → (chartSpace hF ∅).Point := fun e =>
    chartInclusion hF (Finset.empty_subset _)
  let π : ∀ e : Fin 2, (chartSpace hF Finset.univ).Point → (chartSpace hF {e}).Point := fun e =>
    chartInclusion hF (single_subset_univ e)
  have hπ : ∀ e, ∀ (h : EquivGroup Unit n 1) z, π e (h • z) = h • π e z := fun _ _ _ => rfl
  have hι : ∀ e, ∀ (h : EquivGroup Unit n 1) z, ι e (h • z) = h • ι e z := fun _ _ _ => rfl
  -- twisted primitives on the two charts
  have hprim : ∀ e, ∃ w : Finset (Root n 1) → (chartSpace hF {e}).Point → ℂ,
      (∀ T, w T ∈ (chartSpace hF {e}).ring) ∧ IsTwisted c w ∧
        (chartSpace hF {e}).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) w =
          fun T z => x T (ι e z) := fun e => by
    obtain ⟨w, hw, hw'⟩ := exists_ce_eq_chartSpace hF {e} (Finset.mem_singleton_self e)
      (x := fun T z => x T (ι e z)) (fun T => comp_chartInclusion_mem hF _ (hxmem T))
      (funext fun z => congrFun hx₀ _) (by rw [ce_comp (ι e) (hι e) hxmem, hx]; rfl)
    exact exists_isTwisted_ce_eq (IsTwisted.comp (ι e) (hι e) hxc) hw hw'
  choose w hwmem hwc hwx using hprim
  let δ : Finset (Root n 1) → (chartSpace hF Finset.univ).Point → ℂ :=
    (fun T z => w 0 T (π 0 z)) - fun T z => w 1 T (π 1 z)
  have hδmem : ∀ T, δ T ∈ (chartSpace hF Finset.univ).ring := fun T =>
    Subalgebra.sub_mem _ (comp_chartInclusion_mem hF _ (hwmem 0 T))
      (comp_chartInclusion_mem hF _ (hwmem 1 T))
  have hδc : IsTwisted c δ := ((hwc 0).comp (π 0) (hπ 0)).sub ((hwc 1).comp (π 1) (hπ 1))
  have hcoch : ∀ {S : Finset (Fin 2)} {m : Finset (Root n 1) → (chartSpace hF S).Point → ℂ},
      (∀ T, m T ∈ (chartSpace hF S).ring) → m ∈ (chartSpace hF S).cochains ℂ := fun hm T =>
    regularMaps_complex.2 (hm T)
  have hδ :
      (chartSpace hF Finset.univ).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) δ = 0 := by
    show (chartSpace hF Finset.univ).ce _ ((fun T z => w 0 T (π 0 z)) - _) = 0
    rw [BorelSpace.ce, BorelSpace.ceOn_sub isRationalRep_trivial
      (hcoch fun T => comp_chartInclusion_mem hF _ (hwmem 0 T))
      (hcoch fun T => comp_chartInclusion_mem hF _ (hwmem 1 T)), ← BorelSpace.ce, ← BorelSpace.ce,
      ce_comp (π 0) (hπ 0) (hwmem 0), ce_comp (π 1) (hπ 1) (hwmem 1), hwx, hwx]
    exact sub_self _
  have hδ₀ := ce_single_empty hδmem hδ
  have hsingle : ∀ {S : Finset (Fin 2)} {f : (chartSpace hF S).Point → ℂ},
      f ∈ (chartSpace hF S).ring → ∀ T : Finset (Root n 1),
      Forms.single ∅ f T ∈ (chartSpace hF S).ring := fun {S f} hf T => by
    by_cases hT : T = ∅
    · subst hT
      rwa [Forms.single_apply_self]
    · rw [Forms.single_apply_ne hT]
      exact Subalgebra.zero_mem _
  obtain ⟨v, hvmem, hv⟩ := exists_ce_eq_chartSpace hF Finset.univ (Finset.mem_univ 0)
    (x := δ - Forms.single ∅ (δ ∅))
    (fun T => Subalgebra.sub_mem _ (hδmem T) (hsingle (hδmem ∅) T))
    (by simp [Forms.single_apply_self])
    (by rw [BorelSpace.ce, BorelSpace.ceOn_sub isRationalRep_trivial (hcoch hδmem)
      (hcoch (hsingle (hδmem ∅))), ← BorelSpace.ce, ← BorelSpace.ce, hδ, hδ₀, sub_self])
  choose v₀ hv₀ v₁ hv₁ hvsum using fun T => exists_chart_split hF (hvmem T)
  obtain ⟨h₀, hh₀, h₁, hh₁, hsemi₀, hsemi₁, hhsum⟩ := exists_semiInvariant_split hF c hc (hδmem ∅)
    fun b z => apply_borel_smul_of_lie_eq_zero (borelCharacter c)
      (borelCharacter_borelTransvection c) (hδmem ∅) (lie_eq_zero_of_ce_single_empty hδ₀)
      (fun t z => hδc.apply_empty t z) b z
  -- the corrected primitives agree on the overlap
  let d : ∀ {S : Finset (Fin 2)}, (Finset (Root n 1) → (chartSpace hF S).Point → ℂ) →
      Finset (Root n 1) → (chartSpace hF S).Point → ℂ := fun {S} m =>
    (chartSpace hF S).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) m
  let W₀ : Finset (Root n 1) → (chartSpace hF {0}).Point → ℂ := w 0 - d v₀ - Forms.single ∅ h₀
  let W₁ : Finset (Root n 1) → (chartSpace hF {1}).Point → ℂ := w 1 + (d v₁ + Forms.single ∅ h₁)
  have hdmem : ∀ {S : Finset (Fin 2)} {m : Finset (Root n 1) → (chartSpace hF S).Point → ℂ},
      (∀ T, m T ∈ (chartSpace hF S).ring) → ∀ T, d m T ∈ (chartSpace hF S).ring := fun hm T =>
    regularMaps_complex.1 (BorelSpace.ceOn_mem_cochains isRationalRep_trivial (hcoch hm) T)
  have hW₀mem : ∀ T, W₀ T ∈ (chartSpace hF {0}).ring := fun T => Subalgebra.sub_mem _
    (Subalgebra.sub_mem _ (hwmem 0 T) (hdmem hv₀ T)) (hsingle hh₀ T)
  have hW₁mem : ∀ T, W₁ T ∈ (chartSpace hF {1}).ring := fun T => Subalgebra.add_mem _
    (hwmem 1 T) (Subalgebra.add_mem _ (hdmem hv₁ T) (hsingle hh₁ T))
  have hagree : ∀ T z, W₀ T (π 0 z) = W₁ T (π 1 z) := fun T z => by
    have hv' : v = (fun T z => v₀ T (π 0 z)) + fun T z => v₁ T (π 1 z) :=
      funext fun T => funext (hvsum T)
    have h := congrFun (congrFun hv T) z
    rw [hv', BorelSpace.ce, BorelSpace.ceOn_add isRationalRep_trivial
      (hcoch fun T => comp_chartInclusion_mem hF _ (hv₀ T))
      (hcoch fun T => comp_chartInclusion_mem hF _ (hv₁ T)), ← BorelSpace.ce, ← BorelSpace.ce,
      ce_comp (π 0) (hπ 0) hv₀, ce_comp (π 1) (hπ 1) hv₁] at h
    simp only [Pi.add_apply, Pi.sub_apply] at h
    have hs : Forms.single ∅ (δ ∅) T z =
        Forms.single ∅ h₀ T (π 0 z) + Forms.single ∅ h₁ T (π 1 z) := by
      by_cases hT : T = ∅
      · subst hT
        simp only [Forms.single_apply_self]
        exact hhsum z
      · simp [Forms.single_apply_ne hT]
    rw [hs] at h
    simp only [W₀, W₁, d, δ, Pi.sub_apply, Pi.add_apply] at h ⊢
    linear_combination -h
  choose y hymem hy using fun T => exists_chart_glue hF
    (f := fun e => match e with | 0 => W₀ T | 1 => W₁ T)
    (Fin.forall_fin_two.2 ⟨hW₀mem T, hW₁mem T⟩) (hagree T)
  refine exists_isTwisted_ce_eq hxc hymem (funext fun T => funext fun p => ?_)
  obtain ⟨e, he⟩ : ∃ e, chartScalar j e p.1 ≠ 0 :=
    (exists_chartScalar_ne_zero (hF p.2.1)).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  let u : (chartSpace hF {e}).Point := ⟨p.1, p.2.1, by simpa [chartProduct] using he, p.2.2.2⟩
  rw [show p = ι e u from rfl, ← congrFun (congrFun (ce_comp (ι e) (hι e) hymem) T) u]
  have hWx : ∀ e : Fin 2, (chartSpace hF {e}).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ)
      (fun U z => y U (ι e z)) = fun U z => x U (ι e z) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [show (fun U z => y U (ι 0 z)) = W₀ from funext fun U => funext fun z => hy U 0 z]
      show (chartSpace hF {0}).ce _ (w 0 - d v₀ - Forms.single ∅ h₀) = _
      rw [BorelSpace.ce, BorelSpace.ceOn_sub isRationalRep_trivial
        (hcoch (m := w 0 - d v₀) fun T => Subalgebra.sub_mem _ (hwmem 0 T) (hdmem hv₀ T))
        (hcoch (hsingle hh₀)),
        BorelSpace.ceOn_sub isRationalRep_trivial (hcoch (hwmem 0)) (hcoch (hdmem hv₀)),
        ← BorelSpace.ce, ← BorelSpace.ce, ← BorelSpace.ce, ce_single_of_semiInvariant hF c hsemi₀,
        show (chartSpace hF {0}).ce _ (d v₀) = 0 from
          BorelSpace.ceOn_ceOn isRationalRep_trivial (hcoch hv₀), hwx, sub_zero, sub_zero]
    · rw [show (fun U z => y U (ι 1 z)) = W₁ from funext fun U => funext fun z => hy U 1 z]
      show (chartSpace hF {1}).ce _ (w 1 + (d v₁ + Forms.single ∅ h₁)) = _
      rw [BorelSpace.ce, BorelSpace.ceOn_add isRationalRep_trivial (hcoch (hwmem 1))
        (hcoch (m := d v₁ + Forms.single ∅ h₁) fun T =>
          Subalgebra.add_mem _ (hdmem hv₁ T) (hsingle hh₁ T)),
        BorelSpace.ceOn_add isRationalRep_trivial (hcoch (hdmem hv₁)) (hcoch (hsingle hh₁)),
        ← BorelSpace.ce, ← BorelSpace.ce, ← BorelSpace.ce, ce_single_of_semiInvariant hF c hsemi₁,
        show (chartSpace hF {1}).ce _ (d v₁) = 0 from
          BorelSpace.ceOn_ceOn isRationalRep_trivial (hcoch hv₁), hwx, add_zero, add_zero]
  exact congrFun (congrFun (hWx e) T) u

end OblomkovRozansky

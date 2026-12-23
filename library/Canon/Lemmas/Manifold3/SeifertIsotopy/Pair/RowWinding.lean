/-
The marked points of a row inside a closed curve on the cylinder.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.RowLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The marked points of a row on the cylinder

The map `z ↦ exp (π i z)` rolls the plane up to the punctured plane, the period being `2`. The
centres of a row go to two points, and the function of the row is a positive multiple of the
quotient of the differences with them. So it has a continuous logarithm on a closed curve just
when the two points lie on one side of the image.

## Main definitions

* `Manifold3.SeifertIsotopy.cylMap`, `rowCentre`, `rowPoint`, `rowRatio`

## Main results

* `Manifold3.SeifertIsotopy.mem_inside_iff_of_hasLogOn`
* `Manifold3.SeifertIsotopy.hasLogOn_rowRatio`
* `Manifold3.SeifertIsotopy.hasLogOn_image`: a logarithm constant on fibres descends.
* `Manifold3.SeifertIsotopy.exists_log_rowFun`: between the two functions.
-/

open Complex Set Filter Topology Jordan ContinuousLog
open scoped Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The plane rolled up. -/
def cylMap (z : ℂ) : ℂ := Complex.exp (π * I * z)

theorem continuous_cylMap : Continuous cylMap := by unfold cylMap; fun_prop

theorem isOpenMap_cylMap : IsOpenMap cylMap := by
  refine Complex.isOpenMap_exp.comp (f := fun z : ℂ => (π : ℂ) * I * z)
    (Homeomorph.mulLeft₀ ((π : ℂ) * I) (by simp [Real.pi_ne_zero])).isOpenMap

theorem cylMap_ne_zero (z : ℂ) : cylMap z ≠ 0 := Complex.exp_ne_zero _

theorem cylMap_eq_iff {z w : ℂ} : cylMap z = cylMap w ↔ ∃ j : ℤ, z = w + 2 * j := by
  rw [cylMap, cylMap, Complex.exp_eq_exp_iff_exists_int]
  have hne : ((π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  exact exists_congr fun j => ⟨fun h => mul_left_cancel₀ hne (by linear_combination h),
    fun h => by rw [h]; ring⟩

theorem norm_cylMap (z : ℂ) : ‖cylMap z‖ = Real.exp (-(π * z.im)) := by
  simp [cylMap, Complex.norm_exp]

/-- A centre of the row `r`: the first for `false`, the second for `true`. -/
def rowCentre (r : ℤ) (c : Bool) (j : ℤ) : ℂ :=
  ⟨2 * j + (if c then 3 / 2 else 1 / 2), r + 1 / 2⟩

/-- The two points of the row `r` on the cylinder. -/
def rowPoint (r : ℤ) (c : Bool) : ℂ :=
  (if c then -I else I) * (Real.exp (-(π * (r + 1 / 2))) : ℝ)

theorem cylMap_rowCentre (r : ℤ) (c : Bool) (j : ℤ) : cylMap (rowCentre r c j) = rowPoint r c := by
  have h : (π : ℂ) * I * rowCentre r c j =
      ((-(π * (r + 1 / 2)) : ℝ) : ℂ) + ((π * (if c then 3 / 2 else 1 / 2) : ℝ) : ℂ) * I +
        j * (2 * π * I) := by
    cases c <;> apply Complex.ext <;> simp [rowCentre] <;> ring
  rw [cylMap, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add,
    rowPoint, Complex.ofReal_exp, mul_comm]
  congr 1
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  cases c
  · simp only [Bool.false_eq_true, if_false, show π * (1 / 2) = π / 2 by ring]
    simp
  · simp only [if_true, show π * (3 / 2) = π / 2 + π by ring, Real.cos_add_pi, Real.sin_add_pi]
    simp

theorem isCentre_rowCentre (r : ℤ) (c : Bool) (j : ℤ) : IsCentre (rowCentre r c j) := by
  refine ⟨?_, r, rfl⟩
  have h : π * (rowCentre r c j).re = π * (if c then 3 / 2 else 1 / 2) + j * (2 * π) := by
    simp only [rowCentre]; ring
  rw [h, Real.cos_add_int_mul_two_pi]
  cases c
  · simp only [Bool.false_eq_true, if_false, show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]
  · simp only [if_true, show π * (3 / 2) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]

/-- Every centre is one of these. -/
theorem exists_eq_rowCentre {z : ℂ} (hz : IsCentre z) : ∃ r c j, z = rowCentre r c j := by
  obtain ⟨hc, r, hr⟩ := hz
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
  have hre : z.re = k + 1 / 2 := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    rw [hk]; ring
  refine ⟨r, decide (k % 2 = 1), k / 2, Complex.ext ?_ hr⟩
  simp only [rowCentre, decide_eq_true_eq]
  have h2 : (k : ℝ) = 2 * (k / 2 : ℤ) + (k % 2 : ℤ) := by
    exact_mod_cast (Int.mul_ediv_add_emod k 2).symm
  rcases Int.emod_two_eq_zero_or_one k with e | e
  · rw [if_neg (by omega), hre, h2, e]; simp
  · rw [if_pos e, hre, h2, e]; push_cast; ring

theorem rowPoint_ne_cylMap {r : ℤ} {c : Bool} {z : ℂ} (hz : ¬ IsCentre z) :
    cylMap z ≠ rowPoint r c := fun h => by
  rw [← cylMap_rowCentre r c 0, cylMap_eq_iff] at h
  obtain ⟨j, rfl⟩ := h
  refine hz ?_
  have e : rowCentre r c 0 + 2 * j = rowCentre r c j := by
    apply Complex.ext <;> simp [rowCentre]; ring
  rw [e]
  exact isCentre_rowCentre r c j

/-- The quotient of the differences with the two points of a row. -/
def rowRatio (r : ℤ) (w : ℂ) : ℂ := (w - rowPoint r false) / (w - rowPoint r true)

/-- The function of a row against the quotient. -/
theorem rowFun_mul_rowRatio {r : ℤ} {z : ℂ} (hz : ¬ IsCentre z) :
    rowFun r z * rowRatio r (cylMap z) = -I * ((Complex.normSq (cylMap z - rowPoint r false) /
      (2 * Real.exp (-(π * (r + 1 / 2))) * ‖cylMap z‖) : ℝ) : ℂ) := by
  have hne : cylMap z - rowPoint r true ≠ 0 := sub_ne_zero.2 (rowPoint_ne_cylMap hz)
  set a := Real.exp (-(π * (r + 1 / 2))) with ha
  set ρ := ‖cylMap z‖ with hρ
  have ha0 : 0 < a := Real.exp_pos _
  have hρ0 : 0 < ρ := norm_pos_iff.2 (cylMap_ne_zero z)
  have hre : (cylMap z).re = ρ * Real.cos (π * z.re) := by
    rw [hρ, norm_cylMap, cylMap, Complex.exp_re]; simp
  have him : (cylMap z).im = ρ * Real.sin (π * z.re) := by
    rw [hρ, norm_cylMap, cylMap, Complex.exp_im]; simp
  have hsh : Real.sinh (π * (z.im - (r + 1 / 2))) = (a / ρ - ρ / a) / 2 := by
    rw [Real.sinh_eq, hρ, norm_cylMap, ha, ← Real.exp_sub, ← Real.exp_sub]
    ring_nf
  have key : rowFun r z * (2 * a * ρ : ℝ) =
      -I * (cylMap z - rowPoint r true) * conj (cylMap z - rowPoint r false) := by
    have hp0 : rowPoint r false = I * (a : ℂ) := by simp only [rowPoint, ha]; rfl
    have hp1 : rowPoint r true = -I * (a : ℂ) := by simp only [rowPoint, ha]; rfl
    rw [rowFun, hsh, hp0, hp1]
    clear_value a ρ
    apply Complex.ext
    · simp [hre, him]; ring
    · simp [hre, him]
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq (π * z.re)]
  rw [rowRatio, mul_div_assoc', div_eq_iff hne]
  have h2 : ((2 * a * ρ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  refine mul_right_cancel₀ h2 ?_
  rw [show rowFun r z * (cylMap z - rowPoint r false) * ((2 * a * ρ : ℝ) : ℂ) =
    rowFun r z * ((2 * a * ρ : ℝ) : ℂ) * (cylMap z - rowPoint r false) by ring, key,
    Complex.ofReal_div, ← Complex.mul_conj]
  field_simp

/-- A logarithm that is constant on the fibres of a map of a compact set descends to the image. -/
theorem hasLogOn_image {X : Type*} [TopologicalSpace X] {γ : X → ℂ} {S : Set X} (hS : IsCompact S)
    (hγ : ContinuousOn γ S) {f : ℂ → ℂ} {L : X → ℂ} (hL : ContinuousOn L S)
    (hexp : ∀ x ∈ S, Complex.exp (L x) = f (γ x))
    (hfib : ∀ x ∈ S, ∀ y ∈ S, γ x = γ y → L x = L y) : HasLogOn f (γ '' S) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, continuousOn_const, by rintro _ ⟨x, -, -⟩; exact isEmptyElim x⟩
  have heq : ∀ x ∈ S, L (Function.invFunOn γ S (γ x)) = L x := fun x hx =>
    hfib _ (Function.invFunOn_mem ⟨x, hx, rfl⟩) x hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  refine ⟨fun w => L (Function.invFunOn γ S w), ?_, ?_⟩
  · refine continuousOn_iff_isClosed.2 fun t ht => ?_
    refine ⟨γ '' (S ∩ L ⁻¹' t), ?_, ?_⟩
    · have hP := (((hS.image_of_continuousOn (hγ.prodMk hL)).inter_right
        (ht.preimage continuous_snd)).image continuous_fst).isClosed
      convert hP using 1
      ext w
      simp [and_assoc, and_left_comm]
    ext w
    constructor
    · rintro ⟨hw, x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx, by rw [mem_preimage, ← heq x hx]; exact hw⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hw⟩
      exact ⟨by rw [mem_preimage, heq x hx]; exact hxt, hw⟩
  · rintro _ ⟨x, hx, rfl⟩
    show f (γ x) = Complex.exp (L (Function.invFunOn γ S (γ x)))
    rw [heq x hx, hexp x hx]

theorem hasLogOn_sub_of_mem_outside {K : Set ℂ} (hK : IsCompact K) {a : ℂ}
    (ha : a ∈ outside K) : HasLogOn (fun z => z - a) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨w, hw⟩ := nonempty_compl_closedBall 0 R
  have hwout : w ∈ outside K := compl_closedBall_subset_outside hR hw
  rw [outside_eq_connectedComponentIn hK ha] at hwout
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, z - w ≠ 0 := fun z hz h =>
    hw (by rwa [sub_eq_zero.1 h] at hz)
  refine ((hasLogOn_div_of_mem_connectedComponentIn hK.isClosed hwout).mul
    ((hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) R) (convex_closedBall 0 R)
      (f := fun z : ℂ => z - w) (by fun_prop) hne).mono hR)).congr fun z hz => ?_
  rw [div_mul_cancel₀ _ (hne z (hR hz))]

/-- Two points with a logarithm of the quotient lie on one side. -/
theorem mem_inside_iff_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {r : ℤ}
    (h0 : ∀ c, rowPoint r c ∉ K) (h : HasLogOn (rowRatio r) K) :
    rowPoint r false ∈ inside K ↔ rowPoint r true ∈ inside K := by
  have hc := mem_connectedComponentIn_of_hasLogOn hK (h0 false) (h0 true) h
  constructor
  · exact fun hi => connectedComponentIn_subset_inside hi hc
  · intro hi
    rw [connectedComponentIn_eq hc] at hc
    have hm := mem_connectedComponentIn (F := Kᶜ) (h0 false)
    rw [connectedComponentIn_eq (mem_connectedComponentIn_of_hasLogOn hK (h0 false) (h0 true) h)]
      at hm
    exact connectedComponentIn_subset_inside hi hm

/-- Two points on one side of a Jordan curve have a logarithm of the quotient. -/
theorem hasLogOn_rowRatio {J : Set ℂ} (hJ : IsJordanCurve J) {r : ℤ}
    (h0 : ∀ c, rowPoint r c ∉ J)
    (h : rowPoint r false ∈ inside J ↔ rowPoint r true ∈ inside J) : HasLogOn (rowRatio r) J := by
  refine hasLogOn_div_of_mem_connectedComponentIn hJ.isCompact.isClosed ?_
  rcases mem_inside_or_mem_outside (h0 false) with hi | ho
  · exact hJ.isConnected_inside.isPreconnected.subset_connectedComponentIn hi inside_subset_compl
      (h.1 hi)
  · have ho' : rowPoint r true ∈ outside J := (mem_inside_or_mem_outside (h0 true)).resolve_left
      fun hi => (disjoint_inside_outside J).le_bot ⟨h.2 hi, ho⟩
    rwa [outside_eq_connectedComponentIn hJ.isCompact ho] at ho'

/-- A logarithm of the quotient gives one of the function of the row, up to a function of the
point, and back. -/
theorem exists_log_rowFun {X : Type*} [TopologicalSpace X] {γ : X → ℂ} {S : Set X}
    (hγ : ContinuousOn γ S) {r : ℤ} (hoff : ∀ x ∈ S, ¬ IsCentre (γ x)) :
    ∃ μ : X → ℂ, ContinuousOn μ S ∧ (∀ x ∈ S, ∀ y ∈ S, cylMap (γ x) = cylMap (γ y) → μ x = μ y) ∧
      ∀ x ∈ S, rowFun r (γ x) * rowRatio r (cylMap (γ x)) = Complex.exp (μ x) := by
  set lam : ℂ → ℝ := fun w => Complex.normSq (w - rowPoint r false) /
    (2 * Real.exp (-(π * (r + 1 / 2))) * ‖w‖) with hlam
  have hpos : ∀ x ∈ S, 0 < lam (cylMap (γ x)) := fun x hx => div_pos
    (Complex.normSq_pos.2 (sub_ne_zero.2 (rowPoint_ne_cylMap (hoff x hx))))
    (by have := norm_pos_iff.2 (cylMap_ne_zero (γ x)); positivity)
  refine ⟨fun x => Complex.log (-I) + (Real.log (lam (cylMap (γ x))) : ℂ), ?_,
    fun x _ y _ h => by simp only [h], fun x hx => ?_⟩
  · have hc : ContinuousOn (fun x => cylMap (γ x)) S := continuous_cylMap.comp_continuousOn hγ
    refine continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.log ?_ fun x hx => (hpos x hx).ne'))
    refine ContinuousOn.div (Complex.continuous_normSq.comp_continuousOn (hc.sub continuousOn_const))
      (continuousOn_const.mul hc.norm) fun x hx => ?_
    have := norm_pos_iff.2 (cylMap_ne_zero (γ x)); positivity
  · rw [rowFun_mul_rowRatio (hoff x hx), Complex.exp_add, Complex.exp_log (by simp),
      ← Complex.ofReal_exp, Real.exp_log (hpos x hx)]

end Manifold3.SeifertIsotopy

end

/-
The boundary of the standard triangle is a circle: radial projection from the barycentre is a
homeomorphism from its set of coordinate vectors in `ℝ³` onto the unit circle of `ℂ`.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

open Set

noncomputable section

namespace Geometry.SimplicialComplex

/-- The polyhedron of the boundary of the standard `n`-simplex in coordinates: nonnegative
coordinates with sum `1`, at least one of them zero. -/
theorem mem_space_stdSimplexBoundary_iff (n : ℕ) (y : Fin (n + 1) →₀ ℝ) :
    y ∈ (stdSimplexBoundary n).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∃ k, y k = 0 := by
  unfold stdSimplexBoundary
  rw [mem_space_onFinsupp]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, h0, h1, hzero⟩
    refine ⟨h0, ?_, ?_⟩
    · rw [← h1]
      exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hzero i hi).symm
    · by_contra hne
      push Not at hne
      exact hs (Finset.eq_univ_iff_forall.2 fun k => by_contra fun hk => hne k (hzero k hk))
  · rintro ⟨h0, h1, k, hk⟩
    have hsum : ∑ i ∈ Finset.univ.erase k, y i = 1 := by
      rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, zero_add]
    refine ⟨Finset.univ.erase k, ⟨?_, fun h => Finset.notMem_erase k _ (h ▸ Finset.mem_univ k)⟩,
      h0, hsum, fun i hi => ?_⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    · have hik : i = k := by
        by_contra h
        exact hi (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩)
      rw [hik, hk]

/-- The coordinate vectors of the boundary of the standard triangle. -/
def triangleBoundaryCoords : Set (Fin 3 → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 = 1 ∧ ∃ k, y k = 0}

/-- The coordinate vectors of the points of the boundary of the standard triangle form the set
`triangleBoundaryCoords`. -/
theorem range_coe_space_stdSimplexBoundary_two :
    range (fun x : (stdSimplexBoundary 2).space => ((x : Fin (2 + 1) →₀ ℝ) : Fin (2 + 1) → ℝ)) =
      triangleBoundaryCoords := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h0, h1, hk⟩ := (mem_space_stdSimplexBoundary_iff 2 x).1 x.2
    exact ⟨h0, by rw [← h1, Fin.sum_univ_three], hk⟩
  · rintro ⟨h0, h1, hk⟩
    refine ⟨⟨Finsupp.equivFunOnFinite.symm y, (mem_space_stdSimplexBoundary_iff 2 _).2 ⟨h0, ?_, hk⟩⟩,
      rfl⟩
    rw [Fin.sum_univ_three]
    exact h1

namespace TriangleBoundary

/-- The linear projection of `ℝ³` onto `ℂ` that sends the three basis vectors to the cube roots
of unity, hence the barycentre of the triangle to `0`. -/
def toComplex (y : Fin 3 → ℝ) : ℂ :=
  ((y 0 - (y 1 + y 2) / 2 : ℝ) : ℂ) + ((√3 / 2 * (y 1 - y 2) : ℝ) : ℂ) * Complex.I

/-- The projection `toComplex` is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  unfold toComplex
  fun_prop

/-- The real part of `toComplex y` is `y 0 - (y 1 + y 2) / 2`. -/
theorem toComplex_re (y : Fin 3 → ℝ) : (toComplex y).re = y 0 - (y 1 + y 2) / 2 := by
  simp [toComplex]

/-- The imaginary part of `toComplex y` is `√3 / 2 * (y 1 - y 2)`. -/
theorem toComplex_im (y : Fin 3 → ℝ) : (toComplex y).im = √3 / 2 * (y 1 - y 2) := by
  simp [toComplex]

/-- The projection vanishes only on the multiples of `(1, 1, 1)`. -/
theorem toComplex_eq_zero_iff (y : Fin 3 → ℝ) : toComplex y = 0 ↔ y 0 = y 1 ∧ y 1 = y 2 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [Complex.ext_iff, toComplex_re, toComplex_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have h12 : y 1 - y 2 = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · linarith
      · exact h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    constructor <;> ring

/-- The projection `toComplex` does not vanish on the boundary of the standard triangle. -/
theorem toComplex_ne_zero {y : Fin 3 → ℝ} (hy : y ∈ triangleBoundaryCoords) : toComplex y ≠ 0 := by
  obtain ⟨h0, h1, k, hk⟩ := hy
  intro h
  obtain ⟨h01, h12⟩ := (toComplex_eq_zero_iff y).1 h
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk <;> linarith

/-- The set of the coordinate vectors of the boundary of the standard triangle is compact. -/
theorem isCompact_triangleBoundaryCoords : IsCompact triangleBoundaryCoords := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · have h1 : IsClosed {y : Fin 3 → ℝ | ∀ i, 0 ≤ y i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {y : Fin 3 → ℝ | y 0 + y 1 + y 2 = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {y : Fin 3 → ℝ | ∃ k, y k = 0} := by
      simp only [ofPred_exists]
      exact isClosed_iUnion_of_finite fun k => isClosed_eq (continuous_apply k) continuous_const
    exact h1.inter (h2.inter h3)
  · rintro y ⟨h0, h1, -⟩ i -
    refine ⟨h0 i, ?_⟩
    have := h0 0
    have := h0 1
    have := h0 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- Radial projection from the barycentre onto the unit circle. -/
def toCircle (y : triangleBoundaryCoords) : Circle :=
  ⟨toComplex y / ‖toComplex y‖, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm, norm_div,
      Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (toComplex_ne_zero y.2))]⟩

/-- The point `toCircle y` of the unit circle is `toComplex y` divided by its norm. -/
theorem coe_toCircle (y : triangleBoundaryCoords) :
    (toCircle y : ℂ) = toComplex y / ‖toComplex y‖ := rfl

/-- The radial projection `toCircle` is continuous. -/
theorem continuous_toCircle : Continuous toCircle := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun y : triangleBoundaryCoords => toComplex y :=
    continuous_toComplex.comp continuous_subtype_val
  exact hc.div (Complex.continuous_ofReal.comp hc.norm) fun y => by
    simpa using toComplex_ne_zero y.2

/-- The radial projection `toCircle` is injective. -/
theorem toCircle_injective : Function.Injective toCircle := by
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
  have hz : toComplex y ≠ 0 := toComplex_ne_zero hy
  have hz' : toComplex y' ≠ 0 := toComplex_ne_zero hy'
  have hn : ‖toComplex y‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hn' : ‖toComplex y'‖ ≠ 0 := norm_ne_zero_iff.2 hz'
  set c : ℝ := ‖toComplex y'‖ / ‖toComplex y‖ with hcdef
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 hz') (norm_pos_iff.2 hz)
  have hc : toComplex y' = (c : ℂ) * toComplex y := by
    have h' : toComplex y / (‖toComplex y‖ : ℂ) = toComplex y' / (‖toComplex y'‖ : ℂ) :=
      congrArg (fun w : Circle => (w : ℂ)) h
    have hn1 : (‖toComplex y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
    have hn2 : (‖toComplex y'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn'
    rw [hcdef, Complex.ofReal_div]
    field_simp at h' ⊢
    rw [h']
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  rw [Complex.re_ofReal_mul, toComplex_re, toComplex_re] at hre
  rw [Complex.im_ofReal_mul, toComplex_im, toComplex_im] at him
  have him' : y' 1 - y' 2 = c * (y 1 - y 2) := by
    have h4 : √3 / 2 * (y' 1 - y' 2 - c * (y 1 - y 2)) = 0 := by linear_combination him
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · linarith
  obtain ⟨h0, h1, k, hk⟩ := hy
  obtain ⟨h0', h1', k', hk'⟩ := hy'
  have e0 : y' 0 = c * y 0 + (1 - c) / 3 := by
    linear_combination (2 / 3) * hre + (1 / 3) * h1' - (c / 3) * h1
  have e1 : y' 1 = c * y 1 + (1 - c) / 3 := by
    linear_combination (1 / 2) * him' + (1 / 2) * h1' - (1 / 2) * e0 - (c / 2) * h1
  have e2 : y' 2 = c * y 2 + (1 - c) / 3 := by
    linear_combination (-1 / 2) * him' + (1 / 2) * h1' - (1 / 2) * e0 - (c / 2) * h1
  have e : ∀ i, y' i = c * y i + (1 - c) / 3 := by
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hl1 : 0 ≤ (1 - c) / 3 := by
    have h6 := h0' k
    rw [e k, hk] at h6
    linarith
  have hl2 : (1 - c) / 3 ≤ 0 := by
    have h6 := e k'
    rw [hk'] at h6
    have h7 := mul_nonneg hcpos.le (h0 k')
    linarith
  have hc1 : c = 1 := by linarith
  refine Subtype.ext (funext fun i => ?_)
  show y i = y' i
  rw [e i, hc1]
  ring

/-- The projection `toComplex` commutes with the division of a vector by a real number. -/
theorem toComplex_div_const (q : Fin 3 → ℝ) (s : ℝ) :
    toComplex (fun i => q i / s) = toComplex q / (s : ℂ) := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, toComplex_re, toComplex_re]
    ring
  · rw [Complex.im_ofReal_mul, toComplex_im, toComplex_im]
    ring

/-- The radial projection `toCircle` is surjective. -/
theorem toCircle_surjective : Function.Surjective toCircle := by
  intro w
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3' : √3 ≠ 0 := h3.ne'
  set p₀ : ℝ := (w : ℂ).re + (w : ℂ).im / √3 with hp₀
  set p₁ : ℝ := 2 * (w : ℂ).im / √3 with hp₁
  set m : ℝ := min p₀ (min p₁ 0) with hm
  set q : Fin 3 → ℝ := ![p₀ - m, p₁ - m, 0 - m] with hq
  have q0 : q 0 = p₀ - m := rfl
  have q1 : q 1 = p₁ - m := rfl
  have q2 : q 2 = 0 - m := rfl
  have hgq : toComplex q = w := by
    apply Complex.ext
    · rw [toComplex_re, q0, q1, q2, hp₀, hp₁]
      field_simp
      ring
    · rw [toComplex_im, q1, q2, hp₁]
      field_simp
      ring
  have hm0 : m ≤ p₀ := min_le_left _ _
  have hm1 : m ≤ p₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ 0 := (min_le_right _ _).trans (min_le_right _ _)
  have hq0 : ∀ i, 0 ≤ q i := by
    intro i
    fin_cases i
    · show 0 ≤ q 0
      rw [q0]
      linarith
    · show 0 ≤ q 1
      rw [q1]
      linarith
    · show 0 ≤ q 2
      rw [q2]
      linarith
  have hqk : ∃ k, q k = 0 := by
    rcases min_choice p₀ (min p₁ 0) with h | h
    · exact ⟨0, by rw [q0, hm, h, sub_self]⟩
    · rcases min_choice p₁ 0 with h' | h'
      · exact ⟨1, by rw [q1, hm, h, h', sub_self]⟩
      · exact ⟨2, by rw [q2, hm, h, h', sub_self]⟩
  set s : ℝ := q 0 + q 1 + q 2 with hs
  have hspos : 0 < s := by
    have hs0 : 0 ≤ s := add_nonneg (add_nonneg (hq0 0) (hq0 1)) (hq0 2)
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso
      have e0 : q 0 = 0 := by linarith [hq0 0, hq0 1, hq0 2]
      have e1 : q 1 = 0 := by linarith [hq0 0, hq0 1, hq0 2]
      have e2 : q 2 = 0 := by linarith [hq0 0, hq0 1, hq0 2]
      have : toComplex q = 0 := (toComplex_eq_zero_iff q).2 ⟨by rw [e0, e1], by rw [e1, e2]⟩
      exact w.coe_ne_zero (hgq ▸ this)
  have hmem : (fun i => q i / s) ∈ triangleBoundaryCoords := by
    refine ⟨fun i => div_nonneg (hq0 i) hspos.le, ?_, ?_⟩
    · show q 0 / s + q 1 / s + q 2 / s = 1
      rw [← add_div, ← add_div, ← hs, div_self hspos.ne']
    · obtain ⟨k, hk⟩ := hqk
      exact ⟨k, show q k / s = 0 by rw [hk, zero_div]⟩
  refine ⟨⟨_, hmem⟩, Circle.coe_injective ?_⟩
  rw [coe_toCircle]
  show toComplex (fun i => q i / s) / (‖toComplex (fun i => q i / s)‖ : ℂ) = w
  rw [toComplex_div_const, hgq, norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hspos, Complex.ofReal_div, Complex.ofReal_one]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hspos.ne'
  field_simp

/-- The boundary of the standard triangle, as a subspace of `ℝ³`, is homeomorphic to the unit
circle of `ℂ`. -/
def homeomorphCircle : triangleBoundaryCoords ≃ₜ Circle :=
  haveI : CompactSpace triangleBoundaryCoords :=
    isCompact_iff_compactSpace.1 isCompact_triangleBoundaryCoords
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toCircle ⟨toCircle_injective, toCircle_surjective⟩) continuous_toCircle

end TriangleBoundary

/-- The set of coordinate vectors of the boundary of the standard triangle, with the topology of
`ℝ³`, is homeomorphic to the unit circle. -/
theorem nonempty_homeomorph_circle_range_coe_space_stdSimplexBoundary_two :
    Nonempty (↥(range fun x : (stdSimplexBoundary 2).space =>
      ((x : Fin (2 + 1) →₀ ℝ) : Fin (2 + 1) → ℝ)) ≃ₜ Circle) := by
  rw [range_coe_space_stdSimplexBoundary_two]
  exact ⟨TriangleBoundary.homeomorphCircle⟩



end Geometry.SimplicialComplex

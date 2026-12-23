import Canon.Other.Proofs.Lemmas.Knot.FigureEight.InscribedPolygon
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.SpherePoints
import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The sphere triangulated with the twelve-sided knot

The boundary of a 4-simplex is the sphere: one facet is a tetrahedron in space and the others
are coned to infinity from its centre. Carried to space, the starred triangulation has the
twelve-sided figure eight as a cycle of edges.
-/

noncomputable section

open Set Finset

namespace Canon.UpperHalfSpace3.FigureEight

open FacetComplex Certificate KnotExample

/-- The corners of the tetrahedron in space. -/
def cornerPoint : Fin 4 → Fin 3 → ℝ :=
  ![![10, 10, 71 / 7], ![31 / 3, -10, -10], ![-10, 51 / 5, -10], ![-21 / 2, -10, 10]]

/-- The barycentric coordinates in the tetrahedron. -/
def cornerWeight (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(84840 * p 0 + 85400 * p 1 + 88375 * p 2 + 861070) / 3459845,
    (84606 * p 0 - 86115 * p 1 - 84861 * p 2 + 875823) / 3459845,
    (-84000 * p 0 + 86725 * p 1 - 87500 * p 2 + 860250) / 3459845,
    (-85446 * p 0 - 86010 * p 1 + 83986 * p 2 + 862702) / 3459845]

/-- Barycentric coordinates have total one and recover the point. -/
theorem sum_cornerWeight (p : Fin 3 → ℝ) :
    ∑ i, cornerWeight p i = 1 ∧ ∀ k, ∑ i, cornerWeight p i * cornerPoint i k = p k := by
  refine ⟨by simp [cornerWeight, Fin.sum_univ_four]; ring, fun k => ?_⟩
  fin_cases k <;> simp [cornerWeight, cornerPoint, Fin.sum_univ_four] <;> ring

/-- Barycentric coordinates of a combination of the corners. -/
theorem cornerWeight_sum {c : Fin 4 → ℝ} (hc : ∑ i, c i = 1) :
    cornerWeight (fun k => ∑ i, c i * cornerPoint i k) = c := by
  simp only [Fin.sum_univ_four] at hc
  funext j
  fin_cases j <;> simp [cornerWeight, cornerPoint, Fin.sum_univ_four] <;>
    field_simp <;> nlinarith [hc]

/-- The points of the boundary of the 4-simplex other than the vertex `0`. -/
abbrev OffPole : Type := {x : realization 192 simplexBoundary // (x : ℕ → ℝ) 0 ≠ 1}

/-- A point of the boundary of the simplex has five weights of total one, one of them zero. -/
theorem simplexBoundary_spec {x : ℕ → ℝ} (hx : x ∈ realization 192 simplexBoundary) :
    (∀ i, 0 ≤ x i) ∧ (∀ i, 5 ≤ i → x i = 0) ∧ x 0 + ∑ i : Fin 4, x (i + 1) = 1 ∧
      (x 0 = 0 ∨ ∃ i : Fin 4, x (i + 1) = 0) := by
  obtain ⟨t, ht, hx⟩ := hx
  have hlt : t < 2 ^ 5 := by
    simp [simplexBoundary] at ht
    omega
  have h5 : ∀ i, 5 ≤ i → x i = 0 := fun i hi => hx.2.1 i fun hh => by
    have := Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right two_pos hi))
    simp [this] at hh
  refine ⟨hx.1, h5, ?_, ?_⟩
  · rw [← hx.2.2, ← sum_subset (s₁ := range 5) (range_mono (by norm_num)) fun i _ hi =>
      h5 i (not_lt.1 fun h => hi (Finset.mem_range.2 h))]
    simp [Fin.sum_univ_four, Finset.sum_range_succ]
    ring
  · obtain ⟨i, hi, hb⟩ : ∃ i < 5, t.testBit i = false := by
      simp [simplexBoundary] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
    have h0 : x i = 0 := hx.2.1 i fun hh => by simp [hb] at hh
    rcases i with _ | j
    · exact Or.inl h0
    · exact Or.inr ⟨⟨j, by omega⟩, h0⟩

/-- The share of the vertices of the tetrahedron in a point. -/
theorem offPole_share (x : OffPole) :
    0 < 1 - (x.1 : ℕ → ℝ) 0 ∧ ∑ i : Fin 4, (x.1 : ℕ → ℝ) (i + 1) = 1 - (x.1 : ℕ → ℝ) 0 := by
  obtain ⟨hnn, -, hs, -⟩ := simplexBoundary_spec x.1.2
  have : 0 ≤ ∑ i : Fin 4, (x.1 : ℕ → ℝ) (i + 1) := Finset.sum_nonneg fun i _ => hnn _
  exact ⟨sub_pos.2 (lt_of_le_of_ne (by linarith) x.2), by linarith⟩

/-- The centre of the tetrahedron. -/
def centre (k : Fin 3) : ℝ := (∑ i, cornerPoint i k) / 4

/-- The point in space: outside the tetrahedron, pushed out from the centre. -/
def toSpace (x : OffPole) (k : Fin 3) : ℝ :=
  centre k + (∑ i : Fin 4, (x.1 : ℕ → ℝ) (i + 1) * (cornerPoint i k - centre k)) /
    (1 - (x.1 : ℕ → ℝ) 0) ^ 2

/-- The factor by which a point outside the tetrahedron exceeds it, seen from the centre. -/
def excess (p : Fin 3 → ℝ) : ℝ :=
  max 1 (1 - 4 * min (min (cornerWeight p 0) (cornerWeight p 1))
    (min (cornerWeight p 2) (cornerWeight p 3)))

/-- The least barycentric coordinate is below every other. -/
theorem excess_spec (p : Fin 3 → ℝ) :
    1 ≤ excess p ∧ (∀ i, 1 - 4 * cornerWeight p i ≤ excess p) ∧
      (excess p = 1 ∨ ∃ i, excess p = 1 - 4 * cornerWeight p i) := by
  refine ⟨le_max_left _ _, fun i => le_max_of_le_right ?_, ?_⟩
  · have : min (min (cornerWeight p 0) (cornerWeight p 1))
        (min (cornerWeight p 2) (cornerWeight p 3)) ≤ cornerWeight p i := by
      fin_cases i <;> simp
    linarith
  · unfold excess
    rcases max_choice 1 (1 - 4 * min (min (cornerWeight p 0) (cornerWeight p 1))
      (min (cornerWeight p 2) (cornerWeight p 3))) with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [h]
      rcases min_choice (min (cornerWeight p 0) (cornerWeight p 1))
        (min (cornerWeight p 2) (cornerWeight p 3)) with h' | h' <;> rw [h']
      · rcases min_choice (cornerWeight p 0) (cornerWeight p 1) with h'' | h'' <;>
          exact ⟨_, by rw [h'']⟩
      · rcases min_choice (cornerWeight p 2) (cornerWeight p 3) with h'' | h'' <;>
          exact ⟨_, by rw [h'']⟩

/-- The weights of a point of space in the boundary of the simplex. -/
def ofSpace (p : Fin 3 → ℝ) : ℕ → ℝ
  | 0 => 1 - (excess p)⁻¹
  | i + 1 =>
      if h : i < 4 then (1 / 4 + (cornerWeight p ⟨i, h⟩ - 1 / 4) / excess p) / excess p else 0

/-- The weights lie in the boundary of the simplex. -/
theorem ofSpace_mem (p : Fin 3 → ℝ) : ofSpace p ∈ realization 192 simplexBoundary := by
  obtain ⟨h1, hle, hcase⟩ := excess_spec p
  have hpos : 0 < excess p := one_pos.trans_le h1
  have hnn : ∀ i, 0 ≤ ofSpace p i := by
    rintro (_ | i)
    · simp only [ofSpace, sub_nonneg]
      exact inv_le_one_of_one_le₀ h1
    · simp only [ofSpace]
      split_ifs with h
      · refine div_nonneg ?_ hpos.le
        rw [div_add_div _ _ (by norm_num) hpos.ne']
        exact div_nonneg (by linarith [hle ⟨i, h⟩]) (by positivity)
      · exact le_rfl
  obtain ⟨i₀, hi₀, hz⟩ : ∃ i < 5, ofSpace p i = 0 := by
    rcases hcase with h | ⟨j, hj⟩
    · exact ⟨0, by norm_num, by simp [ofSpace, h]⟩
    · refine ⟨j + 1, by omega, ?_⟩
      simp only [ofSpace, dif_pos j.isLt, Fin.eta]
      rw [div_eq_zero_iff]
      left
      field_simp
      linarith
  refine ⟨31 - 2 ^ i₀, ?_, hnn, fun i hi => ?_, ?_⟩
  · interval_cases i₀ <;> simp [simplexBoundary]
  · by_cases h5 : i < 5
    · have : i = i₀ := by
        by_contra hne
        refine hi ⟨by omega, ?_⟩
        interval_cases i <;> interval_cases i₀ <;> first | omega | decide
      exact this ▸ hz
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [ofSpace, dif_neg (show ¬j < 4 by omega)]
  · rw [← sum_subset (s₁ := range 5) (range_mono (by norm_num)) fun i _ hi => by
      have hi5 : 5 ≤ i := not_lt.1 fun h => hi (Finset.mem_range.2 h)
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [ofSpace, dif_neg (show ¬j < 4 by omega)]]
    have hsum := (sum_cornerWeight p).1
    simp only [Fin.sum_univ_four] at hsum
    simp [Finset.sum_range_succ, ofSpace]
    field_simp
    linear_combination 4 * hsum

/-- No point of space goes to the vertex `0`. -/
theorem ofSpace_zero_ne (p : Fin 3 → ℝ) : ofSpace p 0 ≠ 1 := by
  have := (excess_spec p).1
  simp only [ofSpace, ne_eq, sub_eq_self, inv_eq_zero]
  linarith

/-- The weights of the corners of the point of space given by weights. -/
theorem cornerWeight_toSpace (x : OffPole) (i : Fin 4) :
    cornerWeight (toSpace x) i = 1 / 4 + (x.1 : ℕ → ℝ) (i + 1) / (1 - (x.1 : ℕ → ℝ) 0) ^ 2 -
      1 / (4 * (1 - (x.1 : ℕ → ℝ) 0)) := by
  obtain ⟨hs, hsum⟩ := offPole_share x
  set s := 1 - (x.1 : ℕ → ℝ) 0 with hs'
  set c : Fin 4 → ℝ := fun i => 1 / 4 + (x.1 : ℕ → ℝ) (i + 1) / s ^ 2 - 1 / (4 * s) with hc
  have hc1 : ∑ i, c i = 1 := by
    simp only [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hsum]
    simp
    field_simp
    ring
  have hp : toSpace x = fun k => ∑ i, c i * cornerPoint i k := funext fun k => by
    simp only [toSpace, hc, centre, ← hs']
    simp only [Fin.sum_univ_four] at hsum ⊢
    field_simp
    linear_combination -(cornerPoint 0 k + cornerPoint 1 k + cornerPoint 2 k + cornerPoint 3 k) *
      hsum
  rw [hp, cornerWeight_sum hc1]

/-- The excess of the point of space given by weights. -/
theorem excess_toSpace (x : OffPole) : excess (toSpace x) = (1 - (x.1 : ℕ → ℝ) 0)⁻¹ := by
  obtain ⟨hnn, -, -, hzero⟩ := simplexBoundary_spec x.1.2
  obtain ⟨hs, hsum⟩ := offPole_share x
  obtain ⟨h1, hle, hcase⟩ := excess_spec (toSpace x)
  set s := 1 - (x.1 : ℕ → ℝ) 0 with hs'
  have hx1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 (by linarith [hnn 0])
  have key : ∀ i : Fin 4, 1 - 4 * cornerWeight (toSpace x) i =
      s⁻¹ - 4 * ((x.1 : ℕ → ℝ) (i + 1) / s ^ 2) := fun i => by
    rw [cornerWeight_toSpace, ← hs']
    field_simp
    ring
  refine le_antisymm ?_ ?_
  · rcases hcase with h | ⟨i, h⟩ <;> rw [h]
    · exact hx1
    · rw [key]
      exact sub_le_self _ (mul_nonneg (by norm_num) (div_nonneg (hnn _) (sq_nonneg _)))
  · rcases hzero with h | ⟨i, h⟩
    · simpa [hs', h] using h1
    · simpa [key, h] using hle i

/-- The boundary of the simplex without the vertex `0` is space. -/
def offPoleHomeomorph : OffPole ≃ₜ (Fin 3 → ℝ) where
  toFun := toSpace
  invFun p := ⟨⟨ofSpace p, ofSpace_mem p⟩, ofSpace_zero_ne p⟩
  left_inv x := by
    obtain ⟨-, h5, -, -⟩ := simplexBoundary_spec x.1.2
    obtain ⟨hs, -⟩ := offPole_share x
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    rcases i with _ | j
    · simp [ofSpace, excess_toSpace]
    · simp only [ofSpace, excess_toSpace]
      split_ifs with h
      · rw [cornerWeight_toSpace]
        field_simp
        ring
      · exact (h5 _ (by omega)).symm
  right_inv p := funext fun k => by
    obtain ⟨hsum, hp⟩ := sum_cornerWeight p
    have hpos : 0 < excess p := one_pos.trans_le (excess_spec p).1
    specialize hp k
    simp only [toSpace, centre, Fin.sum_univ_four] at *
    simp [ofSpace]
    field_simp
    linear_combination 16 * hp - 4 * (cornerPoint 0 k + cornerPoint 1 k + cornerPoint 2 k +
      cornerPoint 3 k) * hsum
  continuous_toFun := by
    have hc : ∀ i : ℕ, Continuous fun x : OffPole => (x.1 : ℕ → ℝ) i := fun i =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
    refine continuous_pi fun k => continuous_const.add (Continuous.div
      (continuous_finsetSum _ fun i _ => (hc _).mul continuous_const)
      ((continuous_const.sub (hc 0)).pow 2) fun x => pow_ne_zero 2 (offPole_share x).1.ne')
  continuous_invFun := by
    have hw : ∀ i, Continuous fun p => cornerWeight p i := fun i => by
      fin_cases i <;> simp [cornerWeight] <;> fun_prop
    have he : Continuous excess :=
      continuous_const.max (continuous_const.sub (continuous_const.mul
        (((hw 0).min (hw 1)).min ((hw 2).min (hw 3)))))
    have hne : ∀ p, excess p ≠ 0 := fun p => (one_pos.trans_le (excess_spec p).1).ne'
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).subtype_mk _
    rcases i with _ | j
    · exact continuous_const.sub (he.inv₀ hne)
    · by_cases h : j < 4
      · simp only [ofSpace, dif_pos h]
        exact (continuous_const.add (((hw _).sub continuous_const).div he hne)).div he hne
      · simp only [ofSpace, dif_neg h]
        exact continuous_const

/-- The vertex `0` as a point of the boundary. -/
def pole : realization 192 simplexBoundary :=
  ⟨fun i => if i = 0 then 1 else 0, 15, by simp [simplexBoundary],
    fun i => by dsimp only; split_ifs <;> norm_num,
    fun i hi => if_neg fun h => hi (by subst h; exact ⟨by norm_num, by decide⟩), by simp⟩

/-- A point of full weight at the vertex `0` is the pole. -/
theorem eq_pole {x : realization 192 simplexBoundary} (h : (x : ℕ → ℝ) 0 = 1) : x = pole := by
  obtain ⟨hnn, h5, hs, -⟩ := simplexBoundary_spec x.2
  refine Subtype.ext (funext fun i => ?_)
  rcases i with _ | j
  · simp [pole, h]
  · by_cases hj : j < 4
    · have := Finset.single_le_sum (f := fun i : Fin 4 => (x : ℕ → ℝ) (i + 1))
        (fun i _ => hnn _) (Finset.mem_univ ⟨j, hj⟩)
      simp only at this
      simp only [pole, Nat.add_one_ne_zero, if_false]
      linarith [hnn (j + 1)]
    · simpa [pole] using h5 (j + 1) (by omega)

/-- The boundary of the simplex is the sphere, linearly on the facet without the vertex `0`. -/
theorem exists_simplexBoundaryHomeomorph :
    ∃ g : realization 192 simplexBoundary ≃ₜ SphereThree,
      ∀ x : realization 192 simplexBoundary, (x : ℕ → ℝ) 0 = 0 →
      g x = toSphereThree (WithLp.toLp 2 fun k =>
        ∑ i : Fin 4, (x : ℕ → ℝ) (i + 1) * cornerPoint i k) := by
  let ι : (Fin 3 → ℝ) → realization 192 simplexBoundary := fun p => (offPoleHomeomorph.symm p).1
  have hemb : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.subtypeVal.comp offPoleHomeomorph.symm.isEmbedding
  have hrange : Set.range ι = {pole}ᶜ := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, rfl⟩ (h : ι p = pole)
      exact ofSpace_zero_ne p (by rw [show ofSpace p = (ι p : ℕ → ℝ) from rfl, h]; simp [pole])
    · exact ⟨offPoleHomeomorph ⟨x, fun h => hx (eq_pole h)⟩,
        congrArg Subtype.val (offPoleHomeomorph.symm_apply_apply _)⟩
  let A := OnePoint.equivOfIsEmbeddingOfRangeEq pole ι hemb hrange
  let C := (PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).symm
  let B := OnePoint.equivOfIsEmbeddingOfRangeEq SphereThree.northPole toSphereThree
    isOpenEmbedding_toSphereThree.isEmbedding range_toSphereThree
  refine ⟨A.symm.trans (C.onePointCongr.trans B), fun x hx => ?_⟩
  have hA : A.symm x = ((offPoleHomeomorph ⟨x, by simp [hx]⟩ : Fin 3 → ℝ) :
      OnePoint (Fin 3 → ℝ)) := by
    rw [Homeomorph.symm_apply_eq]
    exact (congrArg Subtype.val
      (offPoleHomeomorph.symm_apply_apply ⟨x, by simp [hx]⟩)).symm
  simp only [Homeomorph.trans_apply, hA]
  change toSphereThree (WithLp.toLp 2 (toSpace ⟨x, _⟩)) = _
  congr 2
  funext k
  obtain ⟨-, -, hs, -⟩ := simplexBoundary_spec x.2
  simp only [toSpace, hx, Fin.sum_univ_four] at hs ⊢
  norm_num at hs ⊢
  linear_combination -centre k * hs

/-! ### The knot in the triangulation -/

/-- The rational position of a vertex. -/
def spherePoint (v : ℕ) (k : Fin 3) : ℚ :=
  match spherePointTable[v]? with
  | some (a, b, c, d) => (![a, b, c] k : ℤ) / (d : ℚ)
  | none => 0

/-- A quarter turn, repeated. -/
def turn : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | m + 1 => (-(turn m).2, (turn m).1)

/-- The rational vertices of the twelve-sided knot. -/
def sideEnd (m : ℕ) : Fin 3 → ℚ :=
  ![(turn m).1 * [3, 5 / 2, 3 / 2, 1, 3 / 2, 5 / 2].getD (m % 6) 1,
    (turn m).2 * [3, 5 / 2, 3 / 2, 1, 3 / 2, 5 / 2].getD (m % 6) 1,
    [0, 1, -1].getD (m % 3) 0]

/-- The rational vertices are those of the polygon. -/
theorem sideEnd_eq {m : ℕ} (hm : m ≤ 12) (k : Fin 3) :
    (sideEnd m k : ℝ) = polygonVertex m k := by
  have htrig : ∀ j : ℕ, Real.cos (j * (Real.pi / 2)) = ((turn j).1 : ℝ) ∧
      Real.sin (j * (Real.pi / 2)) = ((turn j).2 : ℝ) := by
    intro j
    induction j with
    | zero => simp [turn]
    | succ j ih =>
      push_cast
      rw [add_mul, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, ih.1, ih.2]
      simp [turn]
  obtain ⟨hc, hs⟩ := htrig m
  interval_cases m <;> fin_cases k <;>
    simp [sideEnd, polygonVertex, polygonRadius, polygonHeight, turn] at hc hs ⊢ <;>
    norm_num [hc, hs]

/-- Sorted intervals cover everything from `a` to one. -/
def coversUnit : ℚ → List (ℚ × ℚ) → Bool
  | a, [] => decide (1 ≤ a)
  | a, (b, c) :: l => decide (b ≤ a) && coversUnit c l

/-- Covered numbers lie in one of the intervals. -/
theorem exists_of_coversUnit : ∀ {l : List (ℚ × ℚ)} {a : ℚ}, coversUnit a l = true →
    ∀ {s : ℝ}, (a : ℝ) ≤ s → s ≤ 1 → s = a ∨ ∃ e ∈ l, (e.1 : ℝ) ≤ s ∧ s ≤ e.2
  | [], a, h, s, ha, hs => by
    simp only [coversUnit, decide_eq_true_iff] at h
    exact Or.inl (le_antisymm (hs.trans (by exact_mod_cast h)) ha)
  | (b, c) :: l, a, h, s, ha, hs => by
    simp only [coversUnit, Bool.and_eq_true, decide_eq_true_iff] at h
    by_cases hc : s ≤ c
    · exact Or.inr ⟨_, List.mem_cons_self, (by exact_mod_cast h.1 : (b : ℝ) ≤ a).trans ha, hc⟩
    · rcases exists_of_coversUnit h.2 (le_of_not_ge hc) hs with e | ⟨e, he, hh⟩
      · exact absurd e.le hc
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hh⟩

/-- The place of a knot edge: its ends, its side and their positions on it. -/
def knotPlaces : List (ℕ × ℕ × ℕ × ℚ × ℚ) :=
  knotPlaceTable.map fun e =>
    (e.1, e.2.1, e.2.2.1, (e.2.2.2.1 : ℚ) / e.2.2.2.2.2, (e.2.2.2.2.1 : ℚ) / e.2.2.2.2.2)

/-- The computable facts on the positions. -/
def checkPlaces : Bool :=
  (sphereStars.all fun o => o.1 != 0 && o.2.all (fun e => e.1 != 0) &&
    decide (∀ k, spherePoint o.1 k = (o.2.map fun e => e.2 * spherePoint e.1 k).sum)) &&
  decide (∀ i : Fin 4, ∀ k, spherePoint (i + 1) k =
    ![![10, 10, 71 / 7], ![31 / 3, -10, -10], ![-10, 51 / 5, -10], ![-21 / 2, -10, 10]] i k) &&
  decide (knotPlaces.map (fun e => maskOf [e.1, e.2.1]) = knotEdges) &&
  (knotPlaces.all fun e =>
    decide (0 < e.1 ∧ e.1 < 192 ∧ 0 < e.2.1 ∧ e.2.1 < 192 ∧ e.1 ≠ e.2.1 ∧ e.2.2.1 < 12) &&
    decide (0 ≤ e.2.2.2.1 ∧ e.2.2.2.1 < e.2.2.2.2 ∧ e.2.2.2.2 ≤ 1) &&
    decide (∀ k, spherePoint e.1 k =
        (1 - e.2.2.2.1) * sideEnd e.2.2.1 k + e.2.2.2.1 * sideEnd (e.2.2.1 + 1) k ∧
      spherePoint e.2.1 k =
        (1 - e.2.2.2.2) * sideEnd e.2.2.1 k + e.2.2.2.2 * sideEnd (e.2.2.1 + 1) k)) &&
  (List.range 12).all fun m =>
    coversUnit 0 ((knotPlaces.filter fun e => e.2.2.1 == m).map fun e => (e.2.2.2.1, e.2.2.2.2))

/-- The positions pass the check. -/
theorem checkPlaces_eq : checkPlaces = true := by decide +kernel

/-- What the check on the positions provides. -/
structure PlacesValid : Prop where
  star_ne : ∀ o ∈ sphereStars, o.1 ≠ 0 ∧ ∀ e ∈ o.2, e.1 ≠ 0
  interpolates : ∀ k, Interpolates sphereStars fun v => (spherePoint v k : ℝ)
  corner : ∀ (i : Fin 4) (k : Fin 3), (spherePoint (i + 1) k : ℝ) = cornerPoint i k
  edges_eq : knotPlaces.map (fun e => maskOf [e.1, e.2.1]) = knotEdges
  ends : ∀ e ∈ knotPlaces, (0 < e.1 ∧ e.1 < 192) ∧ (0 < e.2.1 ∧ e.2.1 < 192) ∧ e.1 ≠ e.2.1 ∧
    e.2.2.1 < 12
  share : ∀ e ∈ knotPlaces, (0 : ℝ) ≤ e.2.2.2.1 ∧ (e.2.2.2.1 : ℝ) < e.2.2.2.2 ∧
    (e.2.2.2.2 : ℝ) ≤ 1
  position : ∀ e ∈ knotPlaces, ∀ k,
    (spherePoint e.1 k : ℝ) = (1 - e.2.2.2.1) * polygonVertex e.2.2.1 k +
      e.2.2.2.1 * polygonVertex (e.2.2.1 + 1 : ℕ) k ∧
    (spherePoint e.2.1 k : ℝ) = (1 - e.2.2.2.2) * polygonVertex e.2.2.1 k +
      e.2.2.2.2 * polygonVertex (e.2.2.1 + 1 : ℕ) k
  covers : ∀ m < 12, coversUnit 0
    ((knotPlaces.filter fun e => e.2.2.1 == m).map fun e => (e.2.2.2.1, e.2.2.2.2)) = true

/-- The positions are valid. -/
theorem placesValid : PlacesValid := by
  have h := checkPlaces_eq
  simp only [checkPlaces, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff, List.mem_range,
    bne_iff_ne] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun o ho => ⟨(h1 o ho).1.1, (h1 o ho).1.2⟩, fun k o ho => ?_, fun i k => ?_, h3,
    fun e he => ?_, fun e he => ?_, fun e he k => ?_, h5⟩
  · have := congrArg (Rat.castHom ℝ) ((h1 o ho).2 k)
    rw [map_list_sum, List.map_map] at this
    simpa [Function.comp_def] using this
  · rw [h2 i k]
    fin_cases i <;> fin_cases k <;> norm_num [cornerPoint]
  · obtain ⟨a, b, c, d, e', f⟩ := (h4 e he).1.1
    exact ⟨⟨a, b⟩, ⟨c, d⟩, e', f⟩
  · obtain ⟨a, b, c⟩ := (h4 e he).1.2
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩
  · obtain ⟨a, b⟩ := (h4 e he).2 k
    have hm := (h4 e he).1.1.2.2.2.2.2
    constructor
    · rw [a, ← sideEnd_eq (m := e.2.2.1) (by omega), ← sideEnd_eq (m := e.2.2.1 + 1) (by omega)]
      push_cast
      rfl
    · rw [b, ← sideEnd_eq (m := e.2.2.1) (by omega), ← sideEnd_eq (m := e.2.2.1 + 1) (by omega)]
      push_cast
      rfl

/-- A weighted pair of vertices. -/
def edgePoint (a b : ℕ) (s : ℝ) : ℕ → ℝ := Pi.single a (1 - s) + Pi.single b s

/-- A point of an edge is given by the weight of its second end. -/
theorem mem_cell_edge {a b : ℕ} (ha : a < 192) (hb : b < 192) (hab : a ≠ b) {x : ℕ → ℝ} :
    x ∈ cell 192 (maskOf [a, b]) ↔ ∃ s ∈ Icc (0 : ℝ) 1, x = edgePoint a b s := by
  constructor
  · intro hx
    have hz : ∀ i, i ≠ a → i ≠ b → x i = 0 := fun i hia hib => hx.2.1 i fun hh => by
      simpa [hia, hib] using testBit_maskOf.1 hh.2
    have hs := hx.2.2
    rw [← sum_subset (s₁ := {a, b}) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;>
      simpa) (fun i _ hi => by simp at hi; exact hz i hi.1 hi.2), sum_pair hab] at hs
    refine ⟨x b, ⟨hx.1 b, by linarith [hx.1 a]⟩, funext fun i => ?_⟩
    by_cases hia : i = a
    · subst hia; simp [edgePoint, hab]; linarith
    by_cases hib : i = b
    · subst hib; simp [edgePoint, Ne.symm hab]
    · simp [edgePoint, hia, hib, hz i hia hib]
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
    · simp only [edgePoint, Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · have hia : i ≠ a := fun h => hi ⟨h ▸ ha, testBit_maskOf.2 (by simp [h])⟩
      have hib : i ≠ b := fun h => hi ⟨h ▸ hb, testBit_maskOf.2 (by simp [h])⟩
      simp [edgePoint, hia, hib]
    · simp [edgePoint, sum_add_distrib, Pi.single_apply, ha, hb]

/-- The starred triangulation less the knot is the complement of the figure eight. -/
theorem nonempty_homeomorph_eightKnot_compl :
    Nonempty ((realization 192 sphereFacets \ realization 192 knotEdges : Set (ℕ → ℝ)) ≃ₜ
      ↥(eightKnot.sphereImage)ᶜ) := by
  have hV := placesValid
  obtain ⟨g, hg⟩ := exists_simplexBoundaryHomeomorph
  obtain ⟨e, he⟩ := exists_homeomorph_of_applyStars applyStars_sphereStars
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_polygonPoints
  let B := OnePoint.equivOfIsEmbeddingOfRangeEq SphereThree.northPole toSphereThree
    isOpenEmbedding_toSphereThree.isEmbedding range_toSphereThree
  let Ω : SphereThree ≃ₜ SphereThree := B.symm.trans (Θ.onePointCongr.trans B)
  have hΩ : ∀ p, Ω (toSphereThree p) = toSphereThree (Θ p) := fun p => by
    have : B.symm (toSphereThree p) = (p : OnePoint _) := by
      rw [Homeomorph.symm_apply_eq]; rfl
    simp only [Ω, Homeomorph.trans_apply, this]
    rfl
  set P : Set SphereThree := toSphereThree '' (WithLp.toLp 2 '' polygonPoints) with hPdef
  have hP : Ω '' eightKnot.sphereImage = P := by
    rw [hPdef, ← hΘ, Link.sphereImage, Set.image_image, Set.image_image]
    simp only [hΩ]
  let Φ := e.trans g
  -- the image of a point of an edge
  have hedge : ∀ d ∈ knotPlaces, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : realization 192 sphereFacets,
      (x : ℕ → ℝ) = edgePoint d.1 d.2.1 s → Φ x = toSphereThree (WithLp.toLp 2 fun k =>
        (1 - s) * (spherePoint d.1 k : ℝ) + s * (spherePoint d.2.1 k : ℝ)) := by
    intro d hd s _ x hx
    obtain ⟨⟨ha0, ha⟩, ⟨hb0, hb⟩, -, -⟩ := hV.ends d hd
    have hpair : ∀ p : ℕ → ℝ, pairing 192 p (x : ℕ → ℝ) = (1 - s) * p d.1 + s * p d.2.1 := by
      intro p
      simp [hx, pairing, edgePoint, mul_add, sum_add_distrib, Pi.single_apply, ha, hb]
      ring
    have hzero : (e x : ℕ → ℝ) 0 = 0 := by
      have h := he (fun v => if v = 0 then 1 else 0) (fun o ho => ?_) x
      · rw [hpair] at h
        simp [pairing, ha0.ne', hb0.ne'] at h
        exact h
      · obtain ⟨h1, h2⟩ := hV.star_ne o ho
        rw [List.sum_eq_zero]
        · simp [h1]
        · simp only [List.mem_map]
          rintro _ ⟨q, hq, rfl⟩
          simp [h2 q hq]
    rw [Homeomorph.trans_apply, hg _ hzero]
    congr 2
    funext k
    have h := he _ (hV.interpolates k) x
    rw [hpair] at h
    obtain ⟨-, h5, -, -⟩ := simplexBoundary_spec (e x).2
    rw [← h, pairing, ← sum_subset (s₁ := range 5) (range_mono (by norm_num))
      fun i _ hi => by rw [h5 i (not_lt.1 fun hh => hi (Finset.mem_range.2 hh)), mul_zero]]
    have hc := hV.corner
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hzero, Fin.sum_univ_four,
      ← hc, mul_comm]
    norm_num
  have himage : ∀ x : realization 192 sphereFacets,
      Φ x ∈ P ↔ (x : ℕ → ℝ) ∈ realization 192 knotEdges := by
    intro x
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩
      simp only [polygonPoints, mem_iUnion] at hq
      obtain ⟨m, hm, u, v, hu, hv, huv, rfl⟩ := hq
      rw [Finset.mem_range] at hm
      obtain ⟨d, hd, hlo, hhi⟩ : ∃ d ∈ knotPlaces.filter (fun d => d.2.2.1 == m),
          (d.2.2.2.1 : ℝ) ≤ v ∧ v ≤ d.2.2.2.2 := by
        have hcov := hV.covers m hm
        rcases exists_of_coversUnit hcov (s := v) (by simpa using hv) (by linarith) with h | h
        · cases hl : (knotPlaces.filter fun d => d.2.2.1 == m) with
          | nil => simp [hl, coversUnit] at hcov; norm_num at hcov
          | cons d l =>
            simp only [hl, List.map_cons, coversUnit, Bool.and_eq_true, decide_eq_true_iff] at hcov
            have hd : d ∈ knotPlaces :=
              (List.mem_filter.1 (hl ▸ List.mem_cons_self : d ∈ knotPlaces.filter _)).1
            have h1 : (d.2.2.2.1 : ℝ) ≤ 0 := by exact_mod_cast hcov.1
            obtain ⟨h2, h3, -⟩ := hV.share d hd
            simp only [Rat.cast_zero] at h
            exact ⟨d, List.mem_cons_self, by linarith, by linarith⟩
        · obtain ⟨_, he', h1, h2⟩ := h
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he'
          exact ⟨d, hd, h1, h2⟩
      obtain ⟨hd, hdm⟩ := List.mem_filter.1 hd
      rw [beq_iff_eq] at hdm
      obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, hab, -⟩ := hV.ends d hd
      obtain ⟨-, hlt, -⟩ := hV.share d hd
      set s : ℝ := (v - d.2.2.2.1) / (d.2.2.2.2 - d.2.2.2.1)
      have hs : s ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      have hmem : edgePoint d.1 d.2.1 s ∈ realization 192 knotEdges :=
        ⟨_, hV.edges_eq ▸ List.mem_map.2 ⟨d, hd, rfl⟩, (mem_cell_edge ha hb hab).2 ⟨s, hs, rfl⟩⟩
      have hsub : edgePoint d.1 d.2.1 s ∈ realization 192 sphereFacets :=
        realization_subset_of_coversFaces coversFaces_knotEdges hmem
      suffices (⟨_, hsub⟩ : realization 192 sphereFacets) = x from this ▸ hmem
      refine Φ.injective ((hedge d hd s hs _ rfl).trans ?_)
      rw [← hx]
      congr 2
      funext k
      obtain ⟨e1, e2⟩ := hV.position d hd k
      rw [e1, e2, hdm]
      have hv' : s * (d.2.2.2.2 - d.2.2.2.1) = v - d.2.2.2.1 :=
        div_mul_cancel₀ _ (by linarith)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show u = 1 - v by linarith]
      push_cast
      linear_combination (polygonVertex ((m : ℤ) + 1) k - polygonVertex m k) * hv'
    · rintro ⟨t, ht, hx⟩
      rw [← hV.edges_eq] at ht
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
      obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, hab, hm⟩ := hV.ends d hd
      obtain ⟨s, ⟨hs0, hs1⟩, hxs⟩ := (mem_cell_edge ha hb hab).1 hx
      obtain ⟨h0, h1, h2⟩ := hV.share d hd
      rw [hedge d hd s ⟨hs0, hs1⟩ x hxs]
      refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
      simp only [polygonPoints, mem_iUnion]
      refine ⟨d.2.2.1, Finset.mem_range.2 hm,
        1 - ((1 - s) * d.2.2.2.1 + s * d.2.2.2.2), (1 - s) * d.2.2.2.1 + s * d.2.2.2.2,
        by nlinarith, by nlinarith, by ring, ?_⟩
      funext k
      obtain ⟨e1, e2⟩ := hV.position d hd k
      rw [e1, e2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  let A : (realization 192 sphereFacets \ realization 192 knotEdges : Set (ℕ → ℝ)) ≃ₜ ↥Pᶜ := {
    toFun := fun x => ⟨Φ ⟨x.1, x.2.1⟩, fun h => x.2.2 ((himage _).1 h)⟩
    invFun := fun y => ⟨Φ.symm y.1, (Φ.symm y.1).2, fun h => y.2 <| by
      simpa using (himage (Φ.symm y.1)).2 h⟩
    left_inv := fun x => Subtype.ext (congrArg Subtype.val (Φ.symm_apply_apply ⟨x.1, x.2.1⟩) :)
    right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1)
    continuous_toFun := (Φ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp
      (Φ.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }
  have C : ↥(eightKnot.sphereImage)ᶜ ≃ₜ ↥Pᶜ := Ω.subtype fun x => by
    rw [← hP, mem_compl_iff, mem_compl_iff, Ω.injective.mem_set_image]
  exact ⟨A.trans C.symm⟩

end Canon.UpperHalfSpace3.FigureEight

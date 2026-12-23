import Canon.Models.AnnulusTwist.Raw
import Canon.Models.AnnulusTwist.Pieces

noncomputable section

namespace AnnulusTwist.Triangle

open AnnulusTwist Set unitInterval

/-- The coordinates of a point of the standard triangle are nonnegative and sum to one. -/
theorem simplex_coord (y : stdSimplex ℝ (Fin 3)) :
    0 ≤ y.1 0 ∧ 0 ≤ y.1 1 ∧ 0 ≤ y.1 2 ∧ y.1 0 + y.1 1 + y.1 2 = 1 := by
  obtain ⟨hnn, hsum⟩ := y.2
  rw [Fin.sum_univ_three] at hsum
  exact ⟨hnn 0, hnn 1, hnn 2, hsum⟩

/-- Two points of the standard triangle with the same first two coordinates are equal. -/
theorem simplex_ext {y y' : stdSimplex ℝ (Fin 3)} (h0 : y.1 0 = y'.1 0)
    (h1 : y.1 1 = y'.1 1) : y = y' := by
  obtain ⟨-, -, -, s⟩ := simplex_coord y
  obtain ⟨-, -, -, s'⟩ := simplex_coord y'
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · show y.1 2 = y'.1 2
    linarith

/-- The point `(a, b, 1 - a - b)` of the standard triangle, for `a, b ≥ 0`, `a + b ≤ 1`. -/
def mkPt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) : stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, 1 - a - b], fun i => by fin_cases i <;> simp <;> linarith,
    by simp [Fin.sum_univ_three]⟩

/-- The angle of the triangle map: `(x₀ - x₁) / 2`. -/
def triAng (y : stdSimplex ℝ (Fin 3)) : ℝ := (y.1 0 - y.1 1) / 2

/-- The height of the triangle map: `1 - min x₀ x₁ / 2`. -/
def triHgt (y : stdSimplex ℝ (Fin 3)) : ℝ := 1 - min (y.1 0) (y.1 1) / 2

/-- The angle of the point `(a, b, 1 - a - b)`. -/
theorem triAng_mkPt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    triAng (mkPt a b ha hb hab) = (a - b) / 2 := rfl

/-- The height of the point `(a, b, 1 - a - b)`. -/
theorem triHgt_mkPt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    triHgt (mkPt a b ha hb hab) = 1 - min a b / 2 := rfl

/-- The triangle map in closed form: both halves are the point with angle `(x₀ - x₁) / 2` and
height `1 - min x₀ x₁ / 2`. -/
theorem tri_eq (y : stdSimplex ℝ (Fin 3)) : tri y = pt (triAng y) (triHgt y) := by
  obtain ⟨_, _, _, s⟩ := simplex_coord y
  unfold tri triAng triHgt c
  split_ifs with h
  · exact pt_congr (by ring) (by rw [min_eq_right h]; linarith)
  · exact pt_congr (by ring) (by rw [min_eq_left (not_le.1 h).le]; linarith)

/-- The triangle's angle lies in `[-1/2, 1/2]`, and its height lies between `1 - μ θ` and `1`. -/
theorem tri_bounds (y : stdSimplex ℝ (Fin 3)) :
    |triAng y| ≤ 1 / 2 ∧ 1 - tent (triAng y) ≤ triHgt y ∧ triHgt y ≤ 1 := by
  obtain ⟨a0, a1, a2, s⟩ := simplex_coord y
  have hd : |triAng y| ≤ 1 / 2 := by
    rw [triAng, abs_le]
    constructor <;> linarith
  refine ⟨hd, ?_, ?_⟩
  · rw [tent, c, max_eq_right (by linarith), triHgt, triAng]
    rcases le_total (y.1 0) (y.1 1) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      linarith
  · rw [triHgt]
    linarith [le_min a0 a1]

/-- The triangle's height lies in `[-1, 1]`. -/
theorem triHgt_mem (y : stdSimplex ℝ (Fin 3)) : -1 ≤ triHgt y ∧ triHgt y ≤ 1 := by
  obtain ⟨-, h1, h2⟩ := tri_bounds y
  obtain ⟨-, t1⟩ := tent_mem (triAng y)
  exact ⟨by linarith, h2⟩

/-- A point of the annulus is the point with its own angle and height. -/
theorem pt_ang (x : F) : pt (ang x) x.2 = x :=
  Prod.ext (Circle.exp_arg x.1) (hgt_coe x.2)

/-- The angle and the height of `pt θ h` recover `θ` and `h` for `|θ| ≤ 1`, `h ∈ [-1, 1]`. -/
theorem pt_inj {θ θ' h h' : ℝ} (hθ : |θ| ≤ 1) (hθ' : |θ'| ≤ 1) (hh : -1 ≤ h ∧ h ≤ 1)
    (hh' : -1 ≤ h' ∧ h' ≤ 1) (e : pt θ h = pt θ' h') : θ = θ' ∧ h = h' := by
  have hpi := Real.pi_gt_three
  obtain ⟨a1, a2⟩ := abs_le.1 hθ
  obtain ⟨b1, b2⟩ := abs_le.1 hθ'
  have e1 := congrArg ang e
  rw [ang_pt (by linarith) (by linarith), ang_pt (by linarith) (by linarith)] at e1
  have e2 := congrArg (fun p : F => (p.2 : ℝ)) e
  simp only [pt] at e2
  rw [coe_hgt hh.1 hh.2, coe_hgt hh'.1 hh'.2] at e2
  exact ⟨e1, e2⟩

/-- The triangle map is continuous: it is a point with continuous angle and height. -/
theorem tri_continuous : Continuous tri := by
  have e : tri = fun y => pt (triAng y) (triHgt y) := funext tri_eq
  have c0 : Continuous fun y : stdSimplex ℝ (Fin 3) => y.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have c1 : Continuous fun y : stdSimplex ℝ (Fin 3) => y.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have h1 : Continuous triAng := (c0.sub c1).div_const 2
  have h2 : Continuous triHgt := continuous_const.sub ((c0.min c1).div_const 2)
  rw [e]
  exact (Circle.exp.continuous.comp h1).prodMk (continuous_projIcc.comp h2)

/-- The triangle map is injective: its angle and height give back `x₀ - x₁` and `min x₀ x₁`. -/
theorem tri_injective : Function.Injective tri := by
  intro y y' e
  rw [tri_eq, tri_eq] at e
  obtain ⟨d, -, -⟩ := tri_bounds y
  obtain ⟨d', -, -⟩ := tri_bounds y'
  obtain ⟨ea, eh⟩ := pt_inj (by linarith) (by linarith) (triHgt_mem y) (triHgt_mem y') e
  simp only [triAng, triHgt] at ea eh
  apply simplex_ext
  · simp only [min_def] at eh
    split_ifs at eh <;> linarith
  · simp only [min_def] at eh
    split_ifs at eh <;> linarith

theorem tri_holds : AnnulusTwist.owed_tri :=
  ⟨tri_continuous, tri_injective⟩

/-- Every point whose height is at most `1 - μ θ` is a value of the squeeze `g`. -/
theorem mem_range_g {z : F} (hc : (z.2 : ℝ) ≤ 1 - tent (ang z)) : z ∈ range g := by
  obtain ⟨t0, t1⟩ := tent_mem (ang z)
  rcases lt_or_ge (z.2 : ℝ) 0 with h0 | h0
  · refine ⟨z, ?_⟩
    have hm : max (z.2 : ℝ) 0 = 0 := max_eq_right h0.le
    simp [g, V, hm, hgt_coe]
  · have hpos : 0 < 1 - tent (ang z) := by linarith
    have q0 : 0 ≤ (z.2 : ℝ) / (1 - tent (ang z)) := div_nonneg h0 hpos.le
    have q1 : (z.2 : ℝ) / (1 - tent (ang z)) ≤ 1 := (div_le_one hpos).2 hc
    have hq : (z.2 : ℝ) / (1 - tent (ang z)) * (1 - tent (ang z)) = z.2 :=
      div_mul_cancel₀ _ hpos.ne'
    refine ⟨(z.1, hgt ((z.2 : ℝ) / (1 - tent (ang z)))), Prod.ext rfl ?_⟩
    have hx : ((hgt ((z.2 : ℝ) / (1 - tent (ang z))) : Icc (-1 : ℝ) 1) : ℝ) =
        (z.2 : ℝ) / (1 - tent (ang z)) := coe_hgt (by linarith) q1
    have ha : ang ((z.1, hgt ((z.2 : ℝ) / (1 - tent (ang z)))) : F) = ang z := rfl
    simp only [g, V, ha, hx, max_eq_left q0, one_mul]
    refine (congrArg hgt ?_).trans (hgt_coe z.2)
    linarith

/-- Every point whose height exceeds `1 - μ θ` is a value of the triangle map. -/
theorem mem_range_tri {z : F} (hc : 1 - tent (ang z) < (z.2 : ℝ)) : z ∈ range tri := by
  have hz1 := z.2.2.2
  have hθ : |ang z| < 1 / 2 := by
    by_contra hn
    have : tent (ang z) = 0 := by
      rw [tent, max_eq_left (by linarith [not_lt.1 hn]), mul_zero]
    linarith
  have ht : tent (ang z) = (1 / 2 - |ang z|) / 2 := by
    rw [tent, c, max_eq_right (by linarith)]
    ring
  rcases le_total 0 (ang z) with h | h
  · rw [abs_of_nonneg h] at ht
    refine ⟨mkPt (2 * (1 - z.2) + 2 * ang z) (2 * (1 - z.2)) (by linarith) (by linarith)
      (by linarith), ?_⟩
    rw [tri_eq, triAng_mkPt, triHgt_mkPt, min_eq_right (by linarith)]
    exact (pt_congr (by ring) (by ring)).trans (pt_ang z)
  · rw [abs_of_nonpos h] at ht
    refine ⟨mkPt (2 * (1 - z.2)) (2 * (1 - z.2) - 2 * ang z) (by linarith) (by linarith)
      (by linarith), ?_⟩
    rw [tri_eq, triAng_mkPt, triHgt_mkPt, min_eq_left (by linarith)]
    exact (pt_congr (by ring) (by ring)).trans (pt_ang z)

theorem cover : AnnulusTwist.owed_cover := by
  refine eq_univ_of_forall fun z => ?_
  by_cases hc : (z.2 : ℝ) ≤ 1 - tent (ang z)
  · exact Or.inl (mem_range_g hc)
  · exact Or.inr (mem_range_tri (not_le.1 hc))

theorem meet : AnnulusTwist.owed_meet := by
  intro x y
  constructor
  · intro e
    obtain ⟨a0, a1, a2, s⟩ := simplex_coord y
    obtain ⟨d, hlo, hhi⟩ := tri_bounds y
    rw [tri_eq] at e
    have hpi := Real.pi_gt_three
    obtain ⟨d1, d2⟩ := abs_le.1 d
    have hθ : ang x = triAng y := by
      have e0 : ang (g x) = ang (pt (triAng y) (triHgt y)) := congrArg ang e
      have e1 : ang x = ang (pt (triAng y) (triHgt y)) := e0
      rwa [ang_pt (by linarith) (by linarith)] at e1
    obtain ⟨k0, k1⟩ := tent_mem (ang x)
    obtain ⟨q0, q1⟩ := squeeze_mem (k := 1 * tent (ang x)) (by linarith) (by linarith)
      x.2.2.1 x.2.2.2
    have hgx : (((g x).2 : Icc (-1 : ℝ) 1) : ℝ) =
        x.2 - 1 * tent (ang x) * max (x.2 : ℝ) 0 := coe_hgt q0 q1
    have hty : (((pt (triAng y) (triHgt y)).2 : Icc (-1 : ℝ) 1) : ℝ) = triHgt y :=
      coe_hgt (triHgt_mem y).1 hhi
    have eh := congrArg (fun p : F => (p.2 : ℝ)) e
    rw [hgx, hty] at eh
    rw [hθ] at eh k0 k1
    have hx1 : (x.2 : ℝ) = 1 := by
      rcases lt_or_ge (x.2 : ℝ) 0 with h0 | h0
      · rw [max_eq_right h0.le] at eh
        linarith
      · rw [max_eq_left h0] at eh
        by_contra hne
        have hlt : (x.2 : ℝ) < 1 := lt_of_le_of_ne x.2.2.2 hne
        nlinarith [mul_pos (sub_pos.2 hlt) (show 0 < 1 - tent (triAng y) by linarith)]
    rw [hx1, max_eq_left zero_le_one] at eh
    have hT : tent (triAng y) = (1 / 2 - |triAng y|) / 2 := by
      rw [tent, c, max_eq_right (by linarith)]
      ring
    have h2 : y.1 2 = 0 := by
      rw [hT, triHgt, triAng] at eh
      rcases le_total (y.1 0) (y.1 1) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)] at eh
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)] at eh
        linarith
    refine ⟨⟨y.1 1, a1, by linarith⟩, ?_, ?_⟩
    · refine (pt_ang x).symm.trans (pt_congr ?_ hx1)
      show ang x = ((1 : ℝ) - y.1 1) - 1 / 2
      rw [hθ, triAng]
      linarith
    · obtain ⟨e0, e1, -⟩ := triangleEdge_zero_coord ⟨y.1 1, a1, by linarith⟩
      exact simplex_ext (by rw [e0]; linarith) (by rw [e1])
  · rintro ⟨t, rfl, rfl⟩
    exact pin_edge_glue t

end AnnulusTwist.Triangle

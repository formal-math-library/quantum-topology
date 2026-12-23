/-
An innermost returning arc.
-/
import Canon.Lemmas.Skein.Punctured.PlanarSide
import Canon.Lemmas.Skein.Punctured.ReturnArc

/-!
# Innermost returning arcs

Among the returning arcs of a lifted simple closed curve to the right of vertical walls, one
whose end points are closest to each other is innermost: no point of the curve or of its lattice
translates lies on the wall strictly between its end points.
-/

open Set

noncomputable section

namespace Skein.Punctured

variable {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- The difference of two points of a lifted curve does not change when both parameters are
translated by the same integer. -/
theorem IsPLoop.apply_add_intCast_sub (hc : IsPLoop c w) (s s' : ℝ) (k : ℤ) :
    c (s + k) - c (s' + k) = c s - c s' := by
  rw [hc.apply_add_intCast, hc.apply_add_intCast, add_sub_add_right_eq_sub]

/-- Every returning arc of a lifted curve has a translate by an integer, with end points equally
far from each other, whose first parameter lies in the period `[0, 1)`. -/
theorem IsRightReturn.exists_mem_Ico (hc : IsPLoop c w) {a b : ℝ} {m : ℤ}
    (hr : IsRightReturn c a b m) :
    ∃ a' b' m', a' ∈ Ico (0 : ℝ) 1 ∧ IsRightReturn c a' b' m' ∧
      |(c b').2 - (c a').2| = |(c b).2 - (c a).2| := by
  refine ⟨a + ((-⌊a⌋ : ℤ) : ℝ), b + ((-⌊a⌋ : ℤ) : ℝ), _, ⟨?_, ?_⟩, hr.add_intCast hc (-⌊a⌋), ?_⟩
  · push_cast
    linarith [Int.floor_le a]
  · push_cast
    linarith [Int.lt_floor_add_one a]
  · rw [← Prod.snd_sub, hc.apply_add_intCast_sub, Prod.snd_sub]

/-- Two closed intervals with a common point, neither of which has an end point of the other in
its interior, are equal or meet in a common end point. -/
theorem eq_or_eq_or_eq_of_notMem_Ioo {a b u u' x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    (hxu : u ≤ x) (hxu' : x ≤ u') (hu : u ∉ Ioo a b) (hu' : u' ∉ Ioo a b) (ha : a ∉ Ioo u u')
    (hb : b ∉ Ioo u u') : u = b ∨ u' = a ∨ (u = a ∧ u' = b) := by
  have h1 : u ≤ a ∨ b ≤ u := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hu h
  have h2 : u' ≤ a ∨ b ≤ u' := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hu' h
  have h3 : a ≤ u ∨ u' ≤ a := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact ha h
  have h4 : b ≤ u ∨ u' ≤ b := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hb h
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact Or.inr (Or.inl (le_antisymm h2 (hxa.trans hxu')))
    · rcases h3 with h3 | h3
      · rcases h4 with h4 | h4
        · exact absurd (h4.trans h1) (not_le.2 hab)
        · exact Or.inr (Or.inr ⟨le_antisymm h1 h3, le_antisymm h4 h2⟩)
      · exact Or.inr (Or.inl (le_antisymm h3 (hxa.trans hxu')))
  · exact Or.inl (le_antisymm (hxu.trans hxb) h1)

/-- **A shortest returning arc.**  A lifted simple closed curve transverse to the walls which
has a returning arc to the right of a vertical wall has one whose end points are closest to each
other. -/
theorem exists_isRightReturn_forall_le (hc : IsPLoop c w) (ht : IsTransverse c)
    (h : ∃ a b m, IsRightReturn c a b m) :
    ∃ a b m, IsRightReturn c a b m ∧ ∀ a' b' m', IsRightReturn c a' b' m' →
      |(c b).2 - (c a).2| ≤ |(c b').2 - (c a').2| := by
  classical
  -- the distance of the end points of the returning arc with a given first parameter
  let f : ℝ → ℝ := fun a =>
    if h : ∃ b m, IsRightReturn c a b m then |(c h.choose).2 - (c a).2| else 0
  have hf : ∀ {a b : ℝ} {m : ℤ}, IsRightReturn c a b m → f a = |(c b).2 - (c a).2| := by
    intro a b m hr
    have h : ∃ b m, IsRightReturn c a b m := ⟨b, m, hr⟩
    obtain ⟨m', hr'⟩ := h.choose_spec
    simp only [f, dif_pos h]
    rw [hr.right_unique hr']
  -- the first parameters in one period form a finite set
  let S : Set ℝ := {a | (a ∈ Ico (0 : ℝ) 1 ∧ IsWall c a) ∧ ∃ b m, IsRightReturn c a b m}
  have hS : S.Finite := (hc.finite_isWall_Ico ht).subset fun a ha => ha.1
  have hne : S.Nonempty := by
    obtain ⟨a, b, m, hr⟩ := h
    obtain ⟨a', b', m', ha', hr', -⟩ := hr.exists_mem_Ico hc
    exact ⟨a', ⟨ha', hr'.isWall_left⟩, b', m', hr'⟩
  obtain ⟨a₀, ⟨-, b₀, m₀, hr₀⟩, hmin⟩ := Set.exists_min_image S f hS hne
  refine ⟨a₀, b₀, m₀, hr₀, fun a' b' m' hr' => ?_⟩
  obtain ⟨a'', b'', m'', ha'', hr'', hw⟩ := hr'.exists_mem_Ico hc
  rw [← hw, ← hf hr₀, ← hf hr'']
  exact hmin a'' ⟨⟨ha'', hr''.isWall_left⟩, b'', m'', hr''⟩

/-- **A shortest returning arc is innermost.**  Let the arc of the lifted curve `c` between `a`
and `b` be a returning arc to the right of a vertical wall whose end points are closest to each
other among such arcs.  Then no point of the curve or of its lattice translates lies on the wall
strictly between the end points of the arc: an arc which starts there, to the right of the wall,
cannot leave the region which the returning arc cuts off from its unit square, so it would
return to the wall between the end points. -/
theorem IsRightReturn.notMem_openSegment_of_forall_le (hc : IsPLoop c w) (ht : IsTransverse c)
    {a b : ℝ} {m : ℤ} (hr : IsRightReturn c a b m)
    (hmin : ∀ a' b' m', IsRightReturn c a' b' m' →
      |(c b).2 - (c a).2| ≤ |(c b').2 - (c a').2|)
    (s : ℝ) {v : ℝ × ℝ} (hv : v ∈ lattice) : c s + v ∉ openSegment ℝ (c a) (c b) := by
  intro hmem
  have hcont : Continuous c := hc.1.continuous
  obtain ⟨n, hcell, -, hpq, -⟩ := hr.exists_cell hc ht
  have hab : a < b := hr.1
  have ha1 : (c a).1 = m := hr.2.1
  have hb1 : (c b).1 = m := hr.2.2.1
  have hpa := (hcell a ⟨le_rfl, hab.le⟩).2
  have hpb := (hcell b ⟨hab.le, le_rfl⟩).2
  obtain ⟨⟨v₁, v₂⟩, hv'⟩ := id hv
  have hv1 : v.1 = v₁ := by
    rw [← hv']
    rfl
  have hv2 : v.2 = v₂ := by
    rw [← hv']
    rfl
  -- the point `c s + v` of the wall: its height lies strictly between those of the end points
  obtain ⟨α, β, hα, hβ, hαβ, hz⟩ := id hmem
  obtain rfl : β = 1 - α := by linarith
  have hz1 : (c s).1 + v₁ = m := by
    have h := congrArg Prod.fst hz
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha1, hb1, hv1] at h
    linarith
  have hz2 : (c s).2 + v₂ = α * (c a).2 + (1 - α) * (c b).2 := by
    have h := congrArg Prod.snd hz
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hv2] at h
    linarith
  have hξ1 : (n : ℝ) < (c s).2 + v₂ := by
    rw [hz2]
    nlinarith [mul_pos hα (sub_pos.2 hpa.1), mul_pos hβ (sub_pos.2 hpb.1)]
  have hξ2 : (c s).2 + v₂ < n + 1 := by
    rw [hz2]
    nlinarith [mul_pos hα (sub_pos.2 hpa.2), mul_pos hβ (sub_pos.2 hpb.2)]
  -- the arc of the curve to the right of the wall at `s`, between wall parameters `u < u'`
  have hs1 : (c s).1 = ((m - v₁ : ℤ) : ℝ) := by
    push_cast
    linarith
  obtain ⟨u, u', huu', hsu, hwu, hwu', harc⟩ := hc.exists_arc_right ht hs1
  have hfl : ⌊(c s).2⌋ = n - v₂ := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  -- translated by `v`, this arc lies in the closed unit square of the returning arc
  have hsq : ∀ x ∈ Icc u u', ((m : ℝ) ≤ (c x).1 + v₁ ∧ (c x).1 + v₁ ≤ m + 1) ∧
      (n : ℝ) ≤ (c x).2 + v₂ ∧ (c x).2 + v₂ ≤ n + 1 := by
    have h1 : Continuous fun x => (c x).1 + (v₁ : ℝ) :=
      (continuous_fst.comp hcont).add continuous_const
    have h2 : Continuous fun x => (c x).2 + (v₂ : ℝ) :=
      (continuous_snd.comp hcont).add continuous_const
    have hclosed : IsClosed {x : ℝ | ((m : ℝ) ≤ (c x).1 + v₁ ∧ (c x).1 + v₁ ≤ m + 1) ∧
        (n : ℝ) ≤ (c x).2 + v₂ ∧ (c x).2 + v₂ ≤ n + 1} :=
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)).inter
        ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))
    have hsub : Ioo u u' ⊆ {x : ℝ | ((m : ℝ) ≤ (c x).1 + v₁ ∧ (c x).1 + v₁ ≤ m + 1) ∧
        (n : ℝ) ≤ (c x).2 + v₂ ∧ (c x).2 + v₂ ≤ n + 1} := by
      intro x hx
      obtain ⟨-, h3, h4, h5⟩ := harc x hx
      have h6 := Int.floor_le (c x).2
      have h7 := Int.lt_floor_add_one (c x).2
      rw [h5, hfl] at h6 h7
      push_cast at h3 h4 h6 h7
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have h3 := hclosed.closure_subset_iff.2 hsub
    rw [closure_Ioo huu'.ne] at h3
    exact h3
  -- the other end `o` of the arc
  obtain ⟨o, hso⟩ : ∃ o, (s = u ∧ o = u') ∨ (s = u' ∧ o = u) := by
    rcases hsu with h | h
    · exact ⟨u', Or.inl ⟨h, rfl⟩⟩
    · exact ⟨u, Or.inr ⟨h, rfl⟩⟩
  have hsI : s ∈ Icc u u' := by
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, huu'.le⟩
    · exact ⟨huu'.le, le_rfl⟩
  have hoI : o ∈ Icc u u' := by
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨huu'.le, le_rfl⟩
    · exact ⟨le_rfl, huu'.le⟩
  have hwo : IsWall c o := by
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwu'
    · exact hwu
  have hends : ∀ x, x = u ∨ x = u' → x = s ∨ x = o := by
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun x hx => hx
    · exact fun x hx => hx.symm
  have hwidth : |(c u').2 - (c u).2| = |(c o).2 - (c s).2| := by
    rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact abs_sub_comm _ _
  have hret : (c o).1 = ((m - v₁ : ℤ) : ℝ) → IsRightReturn c u u' (m - v₁) := by
    intro ho
    refine ⟨huu', ?_, ?_, fun x hx => ⟨(harc x hx).2.1, (harc x hx).1⟩⟩
    · rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs1
      · exact ho
    · rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ho
      · exact hs1
  by_cases hE : c o + v ∈ segment ℝ (c a) (c b)
  · -- the arc returns to the wall between the end points: it is a shorter returning arc
    obtain ⟨α', β', hα', hβ', hαβ', hE'⟩ := hE
    obtain rfl : β' = 1 - α' := by linarith
    have hE1 : (c o).1 + v₁ = m := by
      have h := congrArg Prod.fst hE'
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, ha1, hb1, hv1] at h
      linarith
    have hE2 : (c o).2 + v₂ = α' * (c a).2 + (1 - α') * (c b).2 := by
      have h := congrArg Prod.snd hE'
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hv2] at h
      linarith
    have h1 := hmin u u' (m - v₁) (hret (by push_cast; linarith))
    have h2 : (c o).2 - (c s).2 = (α' - α) * ((c a).2 - (c b).2) := by
      linear_combination hE2 - hz2
    rw [hwidth, h2, abs_mul, abs_sub_comm (c b).2 (c a).2] at h1
    have h3 : |α' - α| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h4 : 0 < |(c a).2 - (c b).2| := abs_pos.2 (sub_ne_zero.2 hpq)
    nlinarith
  · -- otherwise the translated arc crosses the returning arc
    have hbd : ((c o).1 + v₁ = m ∨ (c o).1 + v₁ = m + 1) ∨
        ((c o).2 + v₂ = n ∨ (c o).2 + v₂ = n + 1) := by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsq o hoI
      rcases hwo with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj] at h1 h2 ⊢
        have h5 : m ≤ j + v₁ := by exact_mod_cast h1
        have h6 : j + v₁ ≤ m + 1 := by exact_mod_cast h2
        rcases (by omega : j + v₁ = m ∨ j + v₁ = m + 1) with h7 | h7
        · exact Or.inl (Or.inl (by exact_mod_cast h7))
        · exact Or.inl (Or.inr (by exact_mod_cast h7))
      · rw [hj] at h3 h4 ⊢
        have h5 : n ≤ j + v₂ := by exact_mod_cast h3
        have h6 : j + v₂ ≤ n + 1 := by exact_mod_cast h4
        rcases (by omega : j + v₂ = n ∨ j + v₂ = n + 1) with h7 | h7
        · exact Or.inr (Or.inl (by exact_mod_cast h7))
        · exact Or.inr (Or.inr (by exact_mod_cast h7))
    let d : ℝ × ℝ := (-(m : ℝ), -(n : ℝ))
    have hP : ∀ t ∈ Icc (0 : ℝ) 1, d + c (a + t * (b - a)) ∈ Icc (0 : ℝ × ℝ) 1 := by
      intro t ht'
      have hx : a + t * (b - a) ∈ Icc a b :=
        ⟨by nlinarith [ht'.1], by nlinarith [ht'.2]⟩
      have h1 := hr.le hx
      obtain ⟨h2, h3, h4⟩ := hcell _ hx
      refine ⟨Prod.le_def.2 ⟨?_, ?_⟩, Prod.le_def.2 ⟨?_, ?_⟩⟩
      · show (0 : ℝ) ≤ -(m : ℝ) + (c (a + t * (b - a))).1
        linarith
      · show (0 : ℝ) ≤ -(n : ℝ) + (c (a + t * (b - a))).2
        linarith
      · show -(m : ℝ) + (c (a + t * (b - a))).1 ≤ 1
        linarith
      · show -(n : ℝ) + (c (a + t * (b - a))).2 ≤ 1
        linarith
    have hQ : ∀ t ∈ Icc (0 : ℝ) 1, d + (c (s + t * (o - s)) + v) ∈ Icc (0 : ℝ × ℝ) 1 := by
      intro t ht'
      have hx : s + t * (o - s) ∈ Icc u u' := by
        have e : s + t * (o - s) = (1 - t) * s + t * o := by ring
        rw [e]
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left hsI.1 (sub_nonneg.2 ht'.2),
            mul_le_mul_of_nonneg_left hoI.1 ht'.1]
        · nlinarith [mul_le_mul_of_nonneg_left hsI.2 (sub_nonneg.2 ht'.2),
            mul_le_mul_of_nonneg_left hoI.2 ht'.1]
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsq _ hx
      refine ⟨Prod.le_def.2 ⟨?_, ?_⟩, Prod.le_def.2 ⟨?_, ?_⟩⟩
      · show (0 : ℝ) ≤ -(m : ℝ) + ((c (s + t * (o - s))).1 + v.1)
        rw [hv1]
        linarith
      · show (0 : ℝ) ≤ -(n : ℝ) + ((c (s + t * (o - s))).2 + v.2)
        rw [hv2]
        linarith
      · show -(m : ℝ) + ((c (s + t * (o - s))).1 + v.1) ≤ 1
        rw [hv1]
        linarith
      · show -(n : ℝ) + ((c (s + t * (o - s))).2 + v.2) ≤ 1
        rw [hv2]
        linarith
    obtain ⟨t, ht', t', ht'', hPQ⟩ := exists_eq_of_mem_openSegment
      (P := fun t => d + c (a + t * (b - a))) (Q := fun t => d + (c (s + t * (o - s)) + v))
      (continuous_const.add (hcont.comp (by fun_prop))).continuousOn
      ((continuous_const.add ((hcont.comp (by fun_prop)).add continuous_const))).continuousOn
      hP hQ
      (Or.inl ⟨by
        show -(m : ℝ) + (c (a + 0 * (b - a))).1 = -(m : ℝ) + (c (a + 1 * (b - a))).1
        rw [zero_mul, add_zero, one_mul, add_sub_cancel, ha1, hb1], Or.inl (by
        show -(m : ℝ) + (c (a + 0 * (b - a))).1 = 0
        rw [zero_mul, add_zero, ha1, neg_add_cancel])⟩)
      (by
        show d + (c (s + 0 * (o - s)) + v) ∈
          openSegment ℝ (d + c (a + 0 * (b - a))) (d + c (a + 1 * (b - a)))
        rw [zero_mul, add_zero, zero_mul, add_zero, one_mul, add_sub_cancel]
        exact (mem_openSegment_translate ℝ d).2 hmem)
      (by
        show -(m : ℝ) + ((c (s + 1 * (o - s))).1 + v.1) = 0 ∨
          -(m : ℝ) + ((c (s + 1 * (o - s))).1 + v.1) = 1 ∨
          -(n : ℝ) + ((c (s + 1 * (o - s))).2 + v.2) = 0 ∨
          -(n : ℝ) + ((c (s + 1 * (o - s))).2 + v.2) = 1
        rw [one_mul, add_sub_cancel, hv1, hv2]
        rcases hbd with (h | h) | (h | h)
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith))))
      (by
        show d + (c (s + 1 * (o - s)) + v) ∉
          segment ℝ (d + c (a + 0 * (b - a))) (d + c (a + 1 * (b - a)))
        rw [one_mul, add_sub_cancel, zero_mul, add_zero, one_mul, add_sub_cancel]
        exact fun h => hE ((mem_segment_translate ℝ d).1 h))
    have hPQ' : c (a + t * (b - a)) = c (s + t' * (o - s)) + v := add_left_cancel hPQ
    -- the two arcs are translates of arcs of the curve between consecutive wall parameters
    obtain ⟨k, hk⟩ := hc.2.2.2.2 (a + t * (b - a)) (s + t' * (o - s)) (by
      rw [hPQ', add_sub_cancel_left]
      exact hv)
    have hvk : v = -((k : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))) := by
      have h := hc.apply_add_intCast (a + t * (b - a)) k
      rw [← hk, hPQ', add_assoc] at h
      exact eq_neg_of_add_eq_zero_left (add_left_cancel (h.symm.trans (add_zero _).symm))
    have hshift : ∀ x, c (x + ((-k : ℤ) : ℝ)) = c x + v := fun x => by
      rw [hc.apply_add_intCast, hvk, Int.cast_neg, neg_smul]
    have hx2 : a + t * (b - a) ∈ Icc a b := ⟨by nlinarith [ht'.1], by nlinarith [ht'.2]⟩
    have hx1 : s + t' * (o - s) ∈ Icc u u' := by
      have e : s + t' * (o - s) = (1 - t') * s + t' * o := by ring
      rw [e]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hsI.1 (sub_nonneg.2 ht''.2),
          mul_le_mul_of_nonneg_left hoI.1 ht''.1]
      · nlinarith [mul_le_mul_of_nonneg_left hsI.2 (sub_nonneg.2 ht''.2),
          mul_le_mul_of_nonneg_left hoI.2 ht''.1]
    have hnw : ∀ x ∈ Ioo (u + ((-k : ℤ) : ℝ)) (u' + ((-k : ℤ) : ℝ)), ¬ IsWall c x := by
      intro x hx hwx
      have h1 : x - ((-k : ℤ) : ℝ) ∈ Ioo u u' := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine (harc _ h1).1 ((hc.isWall_add_intCast _ (-k)).1 ?_)
      rwa [sub_add_cancel]
    have hcases := eq_or_eq_or_eq_of_notMem_Ioo (x := a + t * (b - a)) hab hx2.1 hx2.2
      (u := u + ((-k : ℤ) : ℝ)) (u' := u' + ((-k : ℤ) : ℝ))
      (by push_cast; linarith [hx1.1, hk]) (by push_cast; linarith [hx1.2, hk])
      (fun h => (hr.2.2.2 _ h).2 ((hc.isWall_add_intCast u (-k)).2 hwu))
      (fun h => (hr.2.2.2 _ h).2 ((hc.isWall_add_intCast u' (-k)).2 hwu'))
      (fun h => hnw a h hr.isWall_left) (fun h => hnw b h hr.isWall_right)
    -- an end point of the returning arc would be `c s + v` or `c o + v`
    have key : ∀ x, x = s ∨ x = o → a = x + ((-k : ℤ) : ℝ) ∨ b = x + ((-k : ℤ) : ℝ) → False := by
      rintro x (rfl | rfl) (h | h)
      · rw [← hshift, ← h, left_mem_openSegment_iff] at hmem
        exact hpq (congrArg Prod.snd hmem)
      · rw [← hshift, ← h, right_mem_openSegment_iff] at hmem
        exact hpq (congrArg Prod.snd hmem)
      · rw [← hshift, ← h] at hE
        exact hE (left_mem_segment ℝ _ _)
      · rw [← hshift, ← h] at hE
        exact hE (right_mem_segment ℝ _ _)
    rcases hcases with h | h | ⟨h, h'⟩
    · exact key u (hends u (Or.inl rfl)) (Or.inr h.symm)
    · exact key u' (hends u' (Or.inr rfl)) (Or.inl h.symm)
    · exact key u (hends u (Or.inl rfl)) (Or.inl h.symm)

/-- **An innermost returning arc.**  A lifted simple closed curve transverse to the walls which
has a returning arc to the right of a vertical wall has one such that no point of the curve or
of its lattice translates lies on the wall strictly between its end points. -/
theorem exists_innermost_isRightReturn (hc : IsPLoop c w) (ht : IsTransverse c)
    (h : ∃ a b m, IsRightReturn c a b m) :
    ∃ a b m, IsRightReturn c a b m ∧
      ∀ s, ∀ v ∈ lattice, c s + v ∉ openSegment ℝ (c a) (c b) := by
  obtain ⟨a, b, m, hr, hmin⟩ := exists_isRightReturn_forall_le hc ht h
  exact ⟨a, b, m, hr, fun s v hv => hr.notMem_openSegment_of_forall_le hc ht hmin s hv⟩

end Skein.Punctured

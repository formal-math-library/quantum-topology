/-
Double and triple points of the bent curve.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Basic
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Curve

/-!
# Double and triple points of the bent curve

* `LowDimensionalTopology.GridPicture.IsPassing.bentX_meet`: the double points.
* `LowDimensionalTopology.GridPicture.IsPairMeet.end_or_middle`: where the second point of a meeting is.
* `LowDimensionalTopology.GridPicture.IsPassing.triple_cases`: three points with one image lie on the two
  passing parts and on a horizontal part crossing both, and the displacement is zero there.
-/

open Real Set Grid.RoundStair

open scoped Real ContDiff

noncomputable section

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c T τ σ : ℝ} {a b : ℤ → ℝ} {g : ℝ → ℝ} {q₀ q₁ q p i j : ℤ}

/-- The displacement of a point of the bent curve is at most two. -/
theorem abs_disp_le (hT : |T| ≤ 3 / 2) (hg : ∀ τ, |g (stair b τ)| ≤ 1 / 2)
    (τ : ℝ) : |T + g (stair b (shift c (τ + 1)))| ≤ 2 :=
  (abs_add_le _ _).trans (by linarith [hg (shift c (τ + 1))])

/-- **The double points of the bent curve.** -/
theorem IsPassing.bentX_meet (h : IsPassing n K a b q₀ q₁) (hT : |T| ≤ 3 / 2)
    (hg : ∀ τ, |g (stair b τ)| ≤ 1 / 2) (hc : IsSmall K c) (hc' : 0 < c) {s t : ℝ}
    (hx : bentX n c a b q₀ g T s = bentX n c a b q₀ g T t)
    (hy : stair b (shift c (s + 1)) = stair b (shift c (t + 1))) :
    (∃ k : ℤ, s - t = 2 * ((n * k : ℤ) : ℝ)) ∨ ∃ τ σ : ℝ, (s = τ ∧ t = σ ∨ t = τ ∧ s = σ) ∧
      (IsPlainMeet c (pass n a q₀ (T + g (stair b (shift c (s + 1))))) b τ σ ∨
        IsPairMeet n c b q₀ q₁ τ σ ∨ IsPairMeet n c b q₁ q₀ τ σ) := by
  rw [bentX_eq, bentX_eq, ← hy] at hx
  exact h.meet_cases (abs_disp_le hT hg s) hc hc' hx hy

/-- A point of a vertical part far from both of its ends is inside it. -/
theorem mem_Ioo_of_far (hb : ∀ r, |b (r + 1) - b r| ≤ K) (hc : IsSmall K c)
    (hτ : τ ∈ Icc (2 * (q : ℝ)) (2 * q + 1)) (h₁ : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b q|)
    (h₂ : 3 / 4 ≤ |stair b (shift c (τ + 1)) - b (q + 1)|) :
    τ ∈ Ioo (2 * (q : ℝ)) (2 * q + 1) :=
  (eq_of_moving_near (a := fun _ => (0 : ℝ)) hb hc hτ h₁ h₂).2.2

/-- The second point of a meeting of the parts rests as well, or an end of its part lies between
the ends of the part of the first. -/
theorem IsPairMeet.end_or_middle (hb : ∀ r, |b (r + 1) - b r| ≤ K) (hc : IsSmall K c)
    (hm : IsPairMeet n c b i j τ σ)
    (hy : stair b (shift c (τ + 1)) = stair b (shift c (σ + 1))) :
    ∃ q p, (n : ℤ) ∣ q - i ∧ (n : ℤ) ∣ p - j ∧
      τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) ∧ σ ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2) ∧
      ((Strictly (b p) (b q) (b (q + 1)) ∨ Strictly (b (p + 1)) (b q) (b (q + 1))) ∨
        σ ∈ Icc (2 * (p : ℝ) + c) (2 * p + 1 - c)) := by
  obtain ⟨q, p, hq, hp, hτ, hσ, f₁, f₂, hor⟩ := hm
  refine ⟨q, p, hq, hp, mem_of_moving_far hb hc hτ f₁ f₂, hσ, ?_⟩
  by_cases h₀ : |stair b (shift c (τ + 1)) - b p| < 3 / 4
  · exact Or.inl (Or.inl (strictly_of_far hb hc hτ f₁ f₂ h₀))
  by_cases h₁ : |stair b (shift c (τ + 1)) - b (p + 1)| < 3 / 4
  · exact Or.inl (Or.inr (strictly_of_far hb hc hτ f₁ f₂ h₁))
  rcases hor with hσ' | hn | hn
  · rw [hy] at h₀ h₁
    exact Or.inr (mem_of_moving_far hb hc hσ' (not_lt.1 h₀) (not_lt.1 h₁))
  · exact absurd (hn.trans_lt (by norm_num)) h₀
  · exact absurd (hn.trans_lt (by norm_num)) h₁

/-- A point is not on the two passing parts or their neighbours at once. -/
theorem IsPassing.windows_disjoint (h : IsPassing n K a b q₀ q₁) (hp : (n : ℤ) ∣ p - q₀)
    (hq : (n : ℤ) ∣ q - q₁) (hσ : σ ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2))
    (hσ' : σ ∈ Icc (2 * (q : ℝ) - 1) (2 * q + 2)) : False := by
  have l₁ : 2 * p ≤ 2 * q + 3 := by
    exact_mod_cast (by linarith [hσ.1, hσ'.2] : 2 * (p : ℝ) ≤ 2 * q + 3)
  have l₂ : 2 * q ≤ 2 * p + 3 := by
    exact_mod_cast (by linarith [hσ.2, hσ'.1] : 2 * (q : ℝ) ≤ 2 * p + 3)
  have e := dvd_sub hq hp
  rcases (by omega : q = p ∨ q = p + 1 ∨ p = q + 1) with r | r | r <;> rw [r] at e
  · exact h.not_dvd (by rw [show q₁ - q₀ = -(p - q₁ - (p - q₀)) by ring, dvd_neg]; exact e)
  · exact h.not_dvd_succ
      (by rw [show q₁ - (q₀ + 1) = -(p + 1 - q₁ - (p - q₀)) by ring, dvd_neg]; exact e)
  · exact h.swap.not_dvd_succ
      (by rw [show q₀ - (q₁ + 1) = q - q₁ - (q + 1 - q₀) by ring]; exact e)

/-- A meeting of the parts puts one point next to either part. -/
theorem IsPairMeet.windows (hm : IsPairMeet n c b q₀ q₁ τ σ ∨ IsPairMeet n c b q₁ q₀ τ σ) :
    ∃ p q, (n : ℤ) ∣ p - q₀ ∧ (n : ℤ) ∣ q - q₁ ∧
      (τ ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2) ∧ σ ∈ Icc (2 * (q : ℝ) - 1) (2 * q + 2) ∨
        σ ∈ Icc (2 * (p : ℝ) - 1) (2 * p + 2) ∧ τ ∈ Icc (2 * (q : ℝ) - 1) (2 * q + 2)) := by
  rcases hm with ⟨q, p, hq, hp, hτ, hσ, -⟩ | ⟨q, p, hq, hp, hτ, hσ, -⟩
  · exact ⟨q, p, hq, hp, Or.inl ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hσ⟩⟩
  · exact ⟨p, q, hp, hq, Or.inr ⟨hσ, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩⟩

/-- An inner parameter of a vertical part is on no horizontal part. -/
theorem eq_of_mem_vertical {x : ℝ} (hx : x ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) :
    (∀ r : ℤ, x ∈ Icc (2 * (r : ℝ)) (2 * r + 1) → r = q) ∧
      ∀ r : ℤ, x ∉ Icc (2 * (r : ℝ) + 1) (2 * r + 2) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases lt_trichotomy r q with g | g | g
    · have : (r : ℝ) + 1 ≤ q := by exact_mod_cast g
      linarith [hr.2, hx.1]
    · exact g
    · have : (q : ℝ) + 1 ≤ r := by exact_mod_cast g
      linarith [hr.1, hx.2]
  · rcases le_or_gt q r with g | g
    · have : (q : ℝ) ≤ r := by exact_mod_cast g
      linarith [hr.1, hx.2]
    · have : (r : ℝ) + 1 ≤ q := by exact_mod_cast g
      linarith [hr.2, hx.1]

/-- An inner parameter of a horizontal part is on no vertical part. -/
theorem eq_of_mem_horizontal {x : ℝ} (hx : x ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2)) :
    (∀ r : ℤ, x ∈ Icc (2 * (r : ℝ) + 1) (2 * r + 2) → r = p) ∧
      ∀ r : ℤ, x ∉ Icc (2 * (r : ℝ)) (2 * r + 1) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases lt_trichotomy r p with g | g | g
    · have : (r : ℝ) + 1 ≤ p := by exact_mod_cast g
      linarith [hr.2, hx.1]
    · exact g
    · have : (p : ℝ) + 1 ≤ r := by exact_mod_cast g
      linarith [hr.1, hx.2]
  · rcases le_or_gt r p with g | g
    · have : (r : ℝ) ≤ p := by exact_mod_cast g
      linarith [hr.2, hx.1]
    · have : (p : ℝ) + 1 ≤ r := by exact_mod_cast g
      linarith [hr.1, hx.2]

/-- A crossing is at no end of the horizontal segment. -/
theorem ne_of_crosses {f : ℤ → ℝ} (hx : Crosses f b q p) : f q ≠ f p ∧ f q ≠ f (p + 1) := by
  rcases hx.1 with ⟨l, r⟩ | ⟨l, r⟩ <;> constructor <;> intro e <;> linarith

/-- The pattern of a triple point `(x, y)`: its inner parameters on the parts, no displacement,
the place of the passing parts, and a horizontal segment at its height crossing both of them. -/
def IsTriplePattern (a b : ℤ → ℝ) (q₀ q₁ : ℤ) (d x y : ℝ) (V W H : ℝ) : Prop :=
  (∃ q : ℤ, V ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧ (∃ q : ℤ, W ∈ Ioo (2 * (q : ℝ)) (2 * q + 1)) ∧
    (∃ p : ℤ, H ∈ Ioo (2 * (p : ℝ) + 1) (2 * p + 2)) ∧ d = 0 ∧ x = a q₀ ∧
    ∃ p, y = b (p + 1) ∧ Crosses a b q₀ p ∧ Crosses a b q₁ p

/-- Three parameters of which one pair crosses. -/
theorem IsPassing.triple_of_plain (h : IsPassing n K a b q₀ q₁) {d : ℝ} (hd : |d| ≤ 2)
    (hc : IsSmall K c) (hc' : 0 < c) {y A B C : ℝ}
    (hAB : IsPlainMeet c (pass n a q₀ d) b A B) (hA : stair b (shift c (A + 1)) = y)
    (hB : stair b (shift c (B + 1)) = y) (hC : stair b (shift c (C + 1)) = y)
    (xAC : stair (pass n a q₀ d) (shift c A) = stair (pass n a q₀ d) (shift c C))
    (xBC : stair (pass n a q₀ d) (shift c B) = stair (pass n a q₀ d) (shift c C))
    (nAC : ¬ ∃ k : ℤ, A - C = 2 * ((n * k : ℤ) : ℝ))
    (nBC : ¬ ∃ k : ℤ, B - C = 2 * ((n * k : ℤ) : ℝ)) :
    IsTriplePattern a b q₀ q₁ d (stair (pass n a q₀ d) (shift c A)) y A C B := by
  set F := pass n a q₀ d with hF
  have hb := fun r => (h.step_snd r).2
  obtain ⟨q, p, hX, hAq, hBp, eA, eyA, -⟩ := hAB
  have nV := (eq_of_mem_horizontal hBp).2
  -- the third parameter rests on a vertical part
  obtain ⟨q', hC', hF', hBC⟩ : ∃ q' : ℤ, C ∈ Ioo (2 * (q' : ℝ)) (2 * q' + 1) ∧
      stair F (shift c C) = F q' ∧ (IsPlainMeet c F b C B ∨
        IsPairMeet n c b q₀ q₁ C B ∨ IsPairMeet n c b q₁ q₀ C B) := by
    rcases h.meet_cases hd hc hc' xBC (hB.trans hC.symm) with e | ⟨τ, σ, ho, hm⟩
    · exact absurd e nBC
    have key : τ = C ∧ σ = B := by
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso
        rcases hm with ⟨q', -, -, hτ, -⟩ | ⟨q', -, -, -, hτ, -⟩ | ⟨q', -, -, -, hτ, -⟩
        · exact nV q' ⟨hτ.1.le, hτ.2.le⟩
        · exact nV q' hτ
        · exact nV q' hτ
      · exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := key
    rcases id hm with ⟨q', -, -, hτ, -, eC, -⟩ | hm' | hm'
    · exact ⟨q', hτ, eC, hm⟩
    all_goals
      obtain ⟨q', -, -, -, hτ, -, f₁, f₂, -⟩ := hm'
      exact ⟨q', mem_Ioo_of_far hb hc hτ f₁ f₂, (eq_of_moving_near hb hc hτ f₁ f₂).1, hm⟩
  -- so the first and the third are on the two parts
  have hpair : (n : ℤ) ∣ q - q₀ ∧ (n : ℤ) ∣ q' - q₁ ∨ (n : ℤ) ∣ q - q₁ ∧ (n : ℤ) ∣ q' - q₀ := by
    rcases h.meet_cases hd hc hc' xAC (hA.trans hC.symm) with e | ⟨τ, σ, ho, hm⟩
    · exact absurd e nAC
    rcases hm with ⟨-, p', -, -, hσ, -⟩ | hm | hm
    · rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd ⟨hσ.1.le, hσ.2.le⟩ ((eq_of_mem_vertical hC').2 p')
      · exact absurd ⟨hσ.1.le, hσ.2.le⟩ ((eq_of_mem_vertical hAq).2 p')
    all_goals
      obtain ⟨r, u, hr, hu, hτ, hσ, -⟩ := hm
      have hclass : ∀ {x : ℝ} {v : ℤ}, x ∈ Ioo (2 * (v : ℝ)) (2 * v + 1) →
          x ∈ Icc (2 * (u : ℝ) - 1) (2 * u + 2) → v = u := by
        intro x v hv hx'
        rcases lt_trichotomy v u with g | g | g
        · have : (v : ℝ) + 1 ≤ u := by exact_mod_cast g
          linarith [hv.2, hx'.1]
        · exact g
        · have : (u : ℝ) + 1 ≤ v := by exact_mod_cast g
          linarith [hv.1, hx'.2]
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← (eq_of_mem_vertical hAq).1 r hτ, hclass hC' hσ]
        first
        | exact Or.inl ⟨hr, hu⟩
        | exact Or.inr ⟨hr, hu⟩
      · rw [← (eq_of_mem_vertical hC').1 r hτ, hclass hAq hσ]
        first
        | exact Or.inr ⟨hu, hr⟩
        | exact Or.inl ⟨hu, hr⟩
  have hper := h.periodic_fst
  have hFcongr : ∀ {u v : ℤ}, (n : ℤ) ∣ u - v → F u = F v := fun e =>
    IsPassing.congr_of_dvd (fun r => by simp only [hF, pass, hper, classBump_add]) e
  have e₀ : F q₀ = a q₀ + d := by
    rw [hF, pass, classBump_of_dvd (by simp), mul_one]
  have e₁ : F q₁ = a q₀ := by
    rw [hF, pass, classBump_of_not_dvd h.not_dvd, mul_zero, add_zero, h.eq_fst]
  -- no displacement
  have hqq : F q = F q' := by rw [← eA, xAC, hF']
  have hd0 : d = 0 := by
    rcases hpair with ⟨u, v⟩ | ⟨u, v⟩ <;> rw [hFcongr u, hFcongr v, e₀, e₁] at hqq <;> linarith
  have hFa : F = a := funext fun r => by rw [hF, pass, hd0, zero_mul, add_zero]
  -- the second crosses the third as well
  have hXC : Crosses F b q' p := by
    rcases hBC with ⟨q'', p'', hX', hτ, hσ, -⟩ | hm | hm
    · rwa [← (eq_of_mem_vertical hC').1 q'' ⟨hτ.1.le, hτ.2.le⟩,
        ← (eq_of_mem_horizontal hBp).1 p'' ⟨hσ.1.le, hσ.2.le⟩]
    all_goals
      exfalso
      obtain ⟨r, u, hr, hu, hτ, hσ, -⟩ := hm
      have hu' : F u = F q := by
        rw [hFcongr hu]
        rcases hpair with ⟨w, -⟩ | ⟨w, -⟩ <;> simp only [hFcongr w, e₀, e₁, hd0, add_zero]
      obtain ⟨n₁, n₂⟩ := ne_of_crosses hX
      rcases (by
        have l₁ : 2 * p + 1 < 2 * u + 2 := by
          exact_mod_cast (by linarith [hBp.1, hσ.2] : 2 * (p : ℝ) + 1 < 2 * u + 2)
        have l₂ : 2 * u - 1 < 2 * p + 2 := by
          exact_mod_cast (by linarith [hBp.2, hσ.1] : 2 * (u : ℝ) - 1 < 2 * p + 2)
        omega : u = p ∨ u = p + 1) with rfl | rfl
      · exact n₁ hu'.symm
      · exact n₂ hu'.symm
  have hx : stair F (shift c A) = a q₀ := by
    rw [eA]
    rcases hpair with ⟨u, -⟩ | ⟨u, -⟩ <;> simp only [hFcongr u, e₀, e₁, hd0, add_zero]
  refine ⟨⟨q, hAq⟩, ⟨q', hC'⟩, ⟨p, hBp⟩, hd0, hx, p, by rw [← eyA, hA], ?_⟩
  rw [hFa] at hX hXC
  have tr : ∀ {u v : ℤ}, (n : ℤ) ∣ u - v → Crosses a b u p → Crosses a b v p := by
    intro u v e hx
    have e' : (n : ℤ) ∣ u + 1 - (v + 1) := by simpa using e
    rw [Crosses, ← IsPassing.congr_of_dvd hper e, ← IsPassing.congr_of_dvd h.periodic_snd e,
      ← IsPassing.congr_of_dvd h.periodic_snd e']
    exact hx
  rcases hpair with ⟨u, v⟩ | ⟨u, v⟩
  · exact ⟨tr u hX, tr v hXC⟩
  · exact ⟨tr v hXC, tr u hX⟩

/-- **The triple points.**  Three different parameters with one image. -/
theorem IsPassing.triple_cases (h : IsPassing n K a b q₀ q₁) (hT : |T| ≤ 3 / 2)
    (hg : ∀ τ, |g (stair b τ)| ≤ 1 / 2) (hc : IsSmall K c) (hc' : 0 < c)
    {s t u : ℝ} (hst : bentX n c a b q₀ g T s = bentX n c a b q₀ g T t)
    (htu : bentX n c a b q₀ g T t = bentX n c a b q₀ g T u)
    (yst : stair b (shift c (s + 1)) = stair b (shift c (t + 1)))
    (ytu : stair b (shift c (t + 1)) = stair b (shift c (u + 1)))
    (nst : ¬ ∃ k : ℤ, s - t = 2 * ((n * k : ℤ) : ℝ))
    (ntu : ¬ ∃ k : ℤ, t - u = 2 * ((n * k : ℤ) : ℝ))
    (nsu : ¬ ∃ k : ℤ, s - u = 2 * ((n * k : ℤ) : ℝ)) :
    ∃ V W H, (({V, W, H} : Set ℝ) = {s, t, u}) ∧ IsTriplePattern a b q₀ q₁
      (T + g (stair b (shift c (s + 1)))) (bentX n c a b q₀ g T s) (stair b (shift c (s + 1)))
      V W H := by
  set y := stair b (shift c (s + 1)) with hy
  set F := pass n a q₀ (T + g y) with hF
  have ey : stair b (shift c (t + 1)) = y ∧ stair b (shift c (u + 1)) = y :=
    ⟨yst.symm, (yst.trans ytu).symm⟩
  rw [bentX_eq, bentX_eq, ey.1] at hst
  rw [bentX_eq, bentX_eq, ey.1, ey.2] at htu
  rw [← hF] at hst htu
  have hd : |T + g y| ≤ 2 := abs_disp_le hT hg s
  have hsym : ∀ {x z : ℝ}, (¬ ∃ k : ℤ, x - z = 2 * ((n * k : ℤ) : ℝ)) →
      ¬ ∃ k : ℤ, z - x = 2 * ((n * k : ℤ) : ℝ) := fun hxz ⟨k, hk⟩ =>
    hxz ⟨-k, by push_cast at hk ⊢; linarith⟩
  -- a crossing among the three gives the pattern
  have base : ∀ {A B C : ℝ}, (A = s ∨ A = t ∨ A = u) → (B = s ∨ B = t ∨ B = u) →
      (C = s ∨ C = t ∨ C = u) → (({A, C, B} : Set ℝ) = {s, t, u}) → IsPlainMeet c F b A B →
      (¬ ∃ k : ℤ, A - C = 2 * ((n * k : ℤ) : ℝ)) → (¬ ∃ k : ℤ, B - C = 2 * ((n * k : ℤ) : ℝ)) →
      ∃ V W H, (({V, W, H} : Set ℝ) = {s, t, u}) ∧ IsTriplePattern a b q₀ q₁
        (T + g y) (bentX n c a b q₀ g T s) y V W H := by
    intro A B C hA hB hC hset hp nAC nBC
    have val : ∀ x, x = s ∨ x = t ∨ x = u →
        stair b (shift c (x + 1)) = y ∧ stair F (shift c x) = stair F (shift c s) := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨rfl, rfl⟩
      · exact ⟨ey.1, hst.symm⟩
      · exact ⟨ey.2, (hst.trans htu).symm⟩
    refine ⟨A, C, B, hset, ?_⟩
    rw [bentX_eq, ← hy, ← hF, ← (val A hA).2]
    exact h.triple_of_plain hd hc hc' hp (val A hA).1 (val B hB).1 (val C hC).1
      ((val A hA).2.trans (val C hC).2.symm) ((val B hB).2.trans (val C hC).2.symm) nAC nBC
  have e1 : ({t, u, s} : Set ℝ) = {s, t, u} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have e2 : ({u, t, s} : Set ℝ) = {s, t, u} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have e3 : ({s, u, t} : Set ℝ) = {s, t, u} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have e4 : ({t, s, u} : Set ℝ) = {s, t, u} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  have e5 : ({u, s, t} : Set ℝ) = {s, t, u} := by
    ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  obtain ⟨τ₁, σ₁, o₁, m₁⟩ :=
    (h.meet_cases hd hc hc' hst yst).resolve_left nst
  rcases m₁ with m₁ | m₁
  · rcases o₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) e3 m₁ nsu ntu
    · exact base (.inr (.inl rfl)) (.inl rfl) (.inr (.inr rfl)) e1 m₁ ntu nsu
  obtain ⟨τ₂, σ₂, o₂, m₂⟩ :=
    (h.meet_cases hd hc hc' htu ytu).resolve_left ntu
  rcases m₂ with m₂ | m₂
  · rcases o₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base (.inr (.inl rfl)) (.inr (.inr rfl)) (.inl rfl) e4 m₂ (hsym nst) (hsym nsu)
    · exact base (.inr (.inr rfl)) (.inr (.inl rfl)) (.inl rfl) e5 m₂ (hsym nsu) (hsym nst)
  obtain ⟨τ₃, σ₃, o₃, m₃⟩ :=
    (h.meet_cases hd hc hc' (hst.trans htu) (yst.trans ytu)).resolve_left nsu
  rcases m₃ with m₃ | m₃
  · rcases o₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base (.inl rfl) (.inr (.inr rfl)) (.inr (.inl rfl)) rfl m₃ nst (hsym ntu)
    · exact base (.inr (.inr rfl)) (.inl rfl) (.inr (.inl rfl)) e2 m₃ (hsym ntu) nst
  -- otherwise the three parameters would alternate between the two parts
  exfalso
  obtain ⟨p₁, q₁', a₁, b₁, w₁⟩ := IsPairMeet.windows m₁
  obtain ⟨p₂, q₂', a₂, b₂, w₂⟩ := IsPairMeet.windows m₂
  obtain ⟨p₃, q₃', a₃, b₃, w₃⟩ := IsPairMeet.windows m₃
  have D₁₂ := h.windows_disjoint a₁ b₂ (σ := t)
  have D₂₁ := h.windows_disjoint a₂ b₁ (σ := t)
  have D₁₃ := h.windows_disjoint a₁ b₃ (σ := s)
  have D₃₁ := h.windows_disjoint a₃ b₁ (σ := s)
  have D₂₃ := h.windows_disjoint a₂ b₃ (σ := u)
  have D₃₂ := h.windows_disjoint a₃ b₂ (σ := u)
  rcases o₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases o₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases w₁ with ⟨x₁, y₁⟩ | ⟨x₁, y₁⟩ <;>
    rcases w₂ with ⟨x₂, y₂⟩ | ⟨x₂, y₂⟩ <;> rcases w₃ with ⟨x₃, y₃⟩ | ⟨x₃, y₃⟩ <;>
    first
    | exact D₁₂ ‹_› ‹_›
    | exact D₂₁ ‹_› ‹_›
    | exact D₁₃ ‹_› ‹_›
    | exact D₃₁ ‹_› ‹_›
    | exact D₂₃ ‹_› ‹_›
    | exact D₃₂ ‹_› ‹_›

end LowDimensionalTopology.GridPicture

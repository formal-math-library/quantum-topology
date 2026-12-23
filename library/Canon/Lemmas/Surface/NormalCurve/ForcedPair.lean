/-
Normal multicurves of an ideal triangulation: a non-crossing matching of points on the sides of
a triangle is the forced pairing of the numbers of points on the three sides.
-/
import Canon.Lemmas.Surface.NormalCurve.SideRank

/-!
# Non-crossing matchings on the boundary of a triangle

Pairwise disjoint arcs in a triangle, each joining two different sides, match their end
points; by the crossing lemma for the triangle the matching is non-crossing: the two ends of an
arc do not lie strictly on different sides of the line through the two ends of another arc.
This file proves the combinatorial half of the uniqueness of normal position (Bonahon–Wong,
*Quantum traces*, Proposition 29): such a matching is determined by the numbers of points on
the three sides.

An arc from the side `k` to the side `k + 1` cuts off the vertex `k + 1`, so the points of the
side `k` beyond its first end are matched with the points of the side `k + 1` before its second
end (`Surface.IsTriangleMatching.ncard_inter_Ioi_eq`). The points of the side `k` joined to
the side `k + 1` therefore form an upper set `upper M k`, whose size is determined by the three
numbers (`Surface.IsTriangleMatching.ncard_upper_add`).

## Main statements

* `Surface.isForcedPair_of_matching`: a non-crossing matching of finite sets of points on the
  sides of the triangle is the forced pairing `Surface.IsForcedPair`.
-/

open Set

namespace Surface

/-! ### Determinants of three points on the sides -/

/-- Exchanging the first two rows changes the sign of a determinant of size three. -/
theorem det_of_swap (a b c : Fin 3 → ℝ) :
    (Matrix.of ![b, a, c]).det = -(Matrix.of ![a, b, c]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- The determinant of a point of the side `k`, a point of the side `k + 1` and a second point
of the side `k`. -/
theorem det_sideAt_self (k : Fin 3) (τ τ' σ : ℝ) :
    (Matrix.of ![sideAt k τ, sideAt (k + 1) τ', sideAt k σ]).det = τ' * (τ - σ) := by
  fin_cases k
  all_goals simp [Matrix.det_fin_three, sideAt]
  all_goals ring

/-- The determinant of a point of the side `k`, a point of the side `k + 1` and a second point
of the side `k + 1`. -/
theorem det_sideAt_add_one (k : Fin 3) (τ τ' σ : ℝ) :
    (Matrix.of ![sideAt k τ, sideAt (k + 1) τ', sideAt (k + 1) σ]).det =
      (1 - τ) * (σ - τ') := by
  fin_cases k
  all_goals simp [Matrix.det_fin_three, sideAt]
  all_goals ring

/-- The determinant of a point of the side `k`, a point of the side `k + 1` and a point of the
side `k + 2`. -/
theorem det_sideAt_add_two (k : Fin 3) (τ τ' ρ : ℝ) :
    (Matrix.of ![sideAt k τ, sideAt (k + 1) τ', sideAt (k + 2) ρ]).det =
      (1 - τ) * (1 - τ') * (1 - ρ) + τ * τ' * ρ := by
  fin_cases k
  all_goals simp [Matrix.det_fin_three, sideAt]
  all_goals ring

/-! ### Non-crossing matchings -/

/-- A *non-crossing matching* of finite sets `A k` of parameters in `(0, 1)` on the three sides
`k` of the triangle: a symmetric relation `M` on the points `(k, τ)`, `τ ∈ A k`, in which every
point has exactly one partner, on another side, and the two ends of a pair do not lie strictly
on different sides of the line through the two ends of another pair. -/
structure IsTriangleMatching (A : Fin 3 → Set ℝ) (M : Fin 3 × ℝ → Fin 3 × ℝ → Prop) : Prop where
  /-- There are finitely many points on every side. -/
  finite : ∀ k, (A k).Finite
  /-- The points lie in the interior of the sides. -/
  subset : ∀ k, A k ⊆ Ioo 0 1
  /-- The matching is symmetric. -/
  symm : ∀ p q, M p q → M q p
  /-- Only the given points are matched. -/
  mem : ∀ p q, M p q → p.2 ∈ A p.1
  /-- Partners lie on different sides. -/
  ne : ∀ p q, M p q → p.1 ≠ q.1
  /-- Every point has a partner. -/
  total : ∀ k, ∀ τ ∈ A k, ∃ q, M (k, τ) q
  /-- A point has at most one partner. -/
  unique : ∀ p q q', M p q → M p q' → q = q'
  /-- The matching is non-crossing. -/
  cross : ∀ p q p' q', M p q → M p' q' → p' ≠ p → p' ≠ q →
    ¬ ((Matrix.of ![sideAt p.1 p.2, sideAt q.1 q.2, sideAt p'.1 p'.2]).det < 0 ∧
      0 < (Matrix.of ![sideAt p.1 p.2, sideAt q.1 q.2, sideAt q'.1 q'.2]).det)

namespace IsTriangleMatching

variable {A : Fin 3 → Set ℝ} {M : Fin 3 × ℝ → Fin 3 × ℝ → Prop}

/-- The second point of a pair is one of the given points. -/
theorem mem_right (h : IsTriangleMatching A M) {p q : Fin 3 × ℝ} (hpq : M p q) :
    q.2 ∈ A q.1 :=
  h.mem q p (h.symm p q hpq)

/-- The partner of a point of the side `k` lies on the side `k + 1` or on the side `k + 2`. -/
theorem fst_eq_or (h : IsTriangleMatching A M) {k : Fin 3} {τ : ℝ} {x : Fin 3 × ℝ}
    (hx : M (k, τ) x) : x.1 = k + 1 ∨ x.1 = k + 2 := by
  have hne : k ≠ x.1 := h.ne _ _ hx
  generalize x.1 = l at hne
  fin_cases k <;> fin_cases l <;> simp at hne ⊢

/-- Two points with the same partner are equal. -/
theorem eq_of_right (h : IsTriangleMatching A M) {p p' q : Fin 3 × ℝ} (hp : M p q)
    (hp' : M p' q) : p = p' :=
  h.unique q p p' (h.symm p q hp) (h.symm p' q hp')

/-- If the point `τ` of the side `k` is matched with the point `τ'` of the side `k + 1`, a point
of the side `k` beyond `τ` is matched with a point of the side `k + 1` before `τ'`. -/
theorem lt_of_lt (h : IsTriangleMatching A M) {k : Fin 3} {τ τ' σ : ℝ}
    (hpq : M (k, τ) (k + 1, τ')) (hσ : τ < σ) {x : Fin 3 × ℝ} (hx : M (k, σ) x) :
    x.1 = k + 1 ∧ x.2 < τ' := by
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := h.subset k (h.mem _ _ hpq)
  have hτ' : τ' ∈ Ioo (0 : ℝ) 1 := h.subset (k + 1) (h.mem_right hpq)
  have hρ : x.2 ∈ Ioo (0 : ℝ) 1 := h.subset x.1 (h.mem_right hx)
  have hk : k ≠ k + 1 := by fin_cases k <;> simp
  have hc := h.cross (k, τ) (k + 1, τ') (k, σ) x hpq hx
    (fun e => hσ.ne' (congrArg Prod.snd e)) (fun e => hk (congrArg Prod.fst e))
  have hd : (Matrix.of ![sideAt k τ, sideAt (k + 1) τ', sideAt k σ]).det < 0 := by
    rw [det_sideAt_self]
    exact mul_neg_of_pos_of_neg hτ'.1 (sub_neg.2 hσ)
  have hx0 : ¬ 0 < (Matrix.of ![sideAt k τ, sideAt (k + 1) τ', sideAt x.1 x.2]).det :=
    fun h0 => hc ⟨hd, h0⟩
  obtain ⟨l, ρ⟩ := x
  rcases h.fst_eq_or hx with h1 | h2
  · have h1' : l = k + 1 := h1
    subst h1'
    refine ⟨rfl, ?_⟩
    rw [det_sideAt_add_one] at hx0
    have hle : ρ ≤ τ' := by
      by_contra hlt
      exact hx0 (mul_pos (sub_pos.2 hτ.2) (sub_pos.2 (not_le.1 hlt)))
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · have heq' : ρ = τ' := heq
      subst heq'
      exact absurd (congrArg Prod.snd (h.eq_of_right hx hpq)) hσ.ne'
  · have h2' : l = k + 2 := h2
    subst h2'
    rw [det_sideAt_add_two] at hx0
    have h1 := mul_pos (mul_pos (sub_pos.2 hτ.2) (sub_pos.2 hτ'.2)) (sub_pos.2 hρ.2)
    have h2 := mul_pos (mul_pos hτ.1 hτ'.1) hρ.1
    exact absurd (add_pos h1 h2) hx0

/-- If the point `τ` of the side `k` is matched with the point `τ'` of the side `k + 1`, a point
of the side `k + 1` before `τ'` is matched with a point of the side `k` beyond `τ`. -/
theorem lt_of_lt' (h : IsTriangleMatching A M) {k : Fin 3} {τ τ' σ' : ℝ}
    (hpq : M (k, τ) (k + 1, τ')) (hσ : σ' < τ') {x : Fin 3 × ℝ} (hx : M (k + 1, σ') x) :
    x.1 = k ∧ τ < x.2 := by
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := h.subset k (h.mem _ _ hpq)
  have hτ' : τ' ∈ Ioo (0 : ℝ) 1 := h.subset (k + 1) (h.mem_right hpq)
  have hρ : x.2 ∈ Ioo (0 : ℝ) 1 := h.subset x.1 (h.mem_right hx)
  have hxq : x ≠ (k + 1, τ') := fun e => h.ne _ _ hx (congrArg Prod.fst e).symm
  have hxp : x ≠ (k, τ) := fun e => by
    rw [e] at hx
    exact hσ.ne (congrArg Prod.snd (h.unique _ _ _ (h.symm _ _ hx) hpq))
  have hc := h.cross (k + 1, τ') (k, τ) x (k + 1, σ') (h.symm _ _ hpq) (h.symm _ _ hx) hxq hxp
  have hd : 0 < (Matrix.of ![sideAt (k + 1) τ', sideAt k τ, sideAt (k + 1) σ']).det := by
    rw [det_of_swap, det_sideAt_add_one, neg_pos]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hτ.2) (sub_neg.2 hσ)
  have hx0 : ¬ (Matrix.of ![sideAt (k + 1) τ', sideAt k τ, sideAt x.1 x.2]).det < 0 :=
    fun h0 => hc ⟨h0, hd⟩
  have e1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  obtain ⟨l, ρ⟩ := x
  rcases h.fst_eq_or hx with h1 | h2
  · have h1' : l = k + 2 := h1.trans e1
    subst h1'
    rw [det_of_swap, det_sideAt_add_two, neg_lt_zero] at hx0
    have h1 := mul_pos (mul_pos (sub_pos.2 hτ.2) (sub_pos.2 hτ'.2)) (sub_pos.2 hρ.2)
    have h2 := mul_pos (mul_pos hτ.1 hτ'.1) hρ.1
    exact absurd (add_pos h1 h2) hx0
  · have h2' : l = k := h2.trans e2
    subst h2'
    refine ⟨rfl, ?_⟩
    rw [det_of_swap, det_sideAt_self, neg_lt_zero] at hx0
    have hle : τ ≤ ρ := by
      by_contra hlt
      exact hx0 (mul_pos hτ'.1 (sub_pos.2 (not_le.1 hlt)))
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · have heq' : τ = ρ := heq
      subst heq'
      exact absurd rfl hxp

/-- If the point `τ` of the side `k` is matched with the point `τ'` of the side `k + 1`, there
are as many points beyond `τ` on the side `k` as there are points before `τ'` on the side
`k + 1`. -/
theorem ncard_inter_Ioi_eq (h : IsTriangleMatching A M) {k l : Fin 3} (hl : l = k + 1)
    {τ τ' : ℝ} (hpq : M (k, τ) (l, τ')) : (A k ∩ Ioi τ).ncard = (A l ∩ Iio τ').ncard := by
  subst hl
  refine ncard_congr (fun σ hσ => (h.total k σ hσ.1).choose.2) ?_ ?_ ?_
  · intro σ hσ
    have hx := (h.total k σ hσ.1).choose_spec
    have h1 := h.lt_of_lt hpq hσ.2 hx
    have h2 := h.mem_right hx
    rw [h1.1] at h2
    exact ⟨h2, h1.2⟩
  · intro σ₁ σ₂ hσ₁ hσ₂ heq
    have hx₁ := (h.total k σ₁ hσ₁.1).choose_spec
    have hx₂ := (h.total k σ₂ hσ₂.1).choose_spec
    have h1 := h.lt_of_lt hpq hσ₁.2 hx₁
    have h2 := h.lt_of_lt hpq hσ₂.2 hx₂
    have hxx : (h.total k σ₁ hσ₁.1).choose = (h.total k σ₂ hσ₂.1).choose :=
      Prod.ext (h1.1.trans h2.1.symm) heq
    rw [hxx] at hx₁
    exact congrArg Prod.snd (h.eq_of_right hx₁ hx₂)
  · intro σ' hσ'
    obtain ⟨y, hy⟩ := h.total (k + 1) σ' hσ'.1
    have h1 := h.lt_of_lt' hpq hσ'.2 hy
    have hym := h.mem_right hy
    obtain ⟨l, σ⟩ := y
    have hl : l = k := h1.1
    subst hl
    have hσ : σ ∈ A l ∩ Ioi τ := ⟨hym, h1.2⟩
    refine ⟨σ, hσ, ?_⟩
    have hx := (h.total l σ hσ.1).choose_spec
    exact congrArg Prod.snd (h.unique _ _ _ hx (h.symm _ _ hy))

/-- The points of the side `k` that are matched with a point of the side `k + 1`. -/
def upper (M : Fin 3 × ℝ → Fin 3 × ℝ → Prop) (k : Fin 3) : Set ℝ :=
  {σ | ∃ σ', M (k, σ) (k + 1, σ')}

/-- The points of the side `k` matched with the side `k + 1` are among the given points. -/
theorem upper_subset (h : IsTriangleMatching A M) (k : Fin 3) : upper M k ⊆ A k :=
  fun _ ⟨_, hσ⟩ => h.mem _ _ hσ

/-- The points of the side `k` matched with the side `k + 1` form an upper set. -/
theorem mem_upper_of_lt (h : IsTriangleMatching A M) {k : Fin 3} {τ σ : ℝ}
    (hτ : τ ∈ upper M k) (hσ : σ ∈ A k) (hlt : τ < σ) : σ ∈ upper M k := by
  obtain ⟨τ', hpq⟩ := hτ
  obtain ⟨⟨l, ρ⟩, hx⟩ := h.total k σ hσ
  have h1 : l = k + 1 := (h.lt_of_lt hpq hlt hx).1
  subst h1
  exact ⟨ρ, hx⟩

/-- The points of the side `k` matched with the side `k + 1` and the points of the side `k + 1`
matched with the side `k + 2` are as many as the points of the side `k + 1`. -/
theorem ncard_upper_add (h : IsTriangleMatching A M) (k : Fin 3) :
    (upper M k).ncard + (upper M (k + 1)).ncard = (A (k + 1)).ncard := by
  have e2 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have hk : k + 1 + 1 ≠ k := by fin_cases k <;> simp
  have hU : (upper M k).ncard = (A (k + 1) \ upper M (k + 1)).ncard := by
    refine ncard_congr (fun σ hσ => hσ.choose) ?_ ?_ ?_
    · intro σ hσ
      have hx := hσ.choose_spec
      refine ⟨h.mem_right hx, ?_⟩
      rintro ⟨σ'', hy⟩
      exact hk (congrArg Prod.fst (h.unique _ _ _ hy (h.symm _ _ hx)))
    · intro σ₁ σ₂ hσ₁ hσ₂ heq
      have hx₁ := hσ₁.choose_spec
      have hx₂ := hσ₂.choose_spec
      rw [heq] at hx₁
      exact congrArg Prod.snd (h.eq_of_right hx₁ hx₂)
    · rintro σ' ⟨hσ', hnot⟩
      obtain ⟨⟨l, σ⟩, hy⟩ := h.total (k + 1) σ' hσ'
      have hl : l = k := by
        rcases h.fst_eq_or hy with h1 | h2
        · have h1' : l = k + 1 + 1 := h1
          subst h1'
          exact absurd ⟨σ, hy⟩ hnot
        · exact h2.trans e2
      subst hl
      have hσ : σ ∈ upper M l := ⟨σ', h.symm _ _ hy⟩
      exact ⟨σ, hσ, congrArg Prod.snd (h.unique _ _ _ hσ.choose_spec (h.symm _ _ hy))⟩
  rw [hU]
  exact ncard_sdiff_add_ncard_of_subset (h.upper_subset (k + 1)) (h.finite (k + 1))

end IsTriangleMatching

/-- **A non-crossing matching on the boundary of the triangle is forced.** On the sides `k` of
the triangle let finite sets `A k` of parameters in `(0, 1)` be given, and a matching `M` of
the points `(k, τ)`, `τ ∈ A k`: symmetric, total, single valued, joining different sides, and
non-crossing (the two ends of a pair are not strictly on different sides of the line through
the two ends of another pair; the points are `Surface.sideAt k τ`). Then the matching is the
forced pairing of the three numbers of points: the side and the rank of the partner of a point
are given by the side and the rank of the point. -/
theorem isForcedPair_of_matching {A : Fin 3 → Set ℝ} (hfin : ∀ k, (A k).Finite)
    (h01 : ∀ k, A k ⊆ Ioo 0 1) {M : Fin 3 × ℝ → Fin 3 × ℝ → Prop}
    (hsymm : ∀ p q, M p q → M q p) (hmem : ∀ p q, M p q → p.2 ∈ A p.1)
    (hne : ∀ p q, M p q → p.1 ≠ q.1) (htot : ∀ k, ∀ τ ∈ A k, ∃ q, M (k, τ) q)
    (hfun : ∀ p q q', M p q → M p q' → q = q')
    (hcross : ∀ p q p' q', M p q → M p' q' → p' ≠ p → p' ≠ q →
      ¬ ((Matrix.of ![sideAt p.1 p.2, sideAt q.1 q.2, sideAt p'.1 p'.2]).det < 0 ∧
        0 < (Matrix.of ![sideAt p.1 p.2, sideAt q.1 q.2, sideAt q'.1 q'.2]).det))
    {p q : Fin 3 × ℝ} (h : M p q) :
    IsForcedPair (fun k => (A k).ncard) p.1 (A p.1 ∩ Iio p.2).ncard q.1
      (A q.1 ∩ Iio q.2).ncard := by
  have hM : IsTriangleMatching A M := ⟨hfin, h01, hsymm, hmem, hne, htot, hfun, hcross⟩
  obtain ⟨k, τ⟩ := p
  obtain ⟨l, τ'⟩ := q
  have e1 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have e2 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have hτ : τ ∈ A k := hM.mem _ _ h
  have hτ' : τ' ∈ A l := hM.mem_right h
  have u0 := hM.ncard_upper_add k
  have u1 := hM.ncard_upper_add (k + 1)
  have u2 := hM.ncard_upper_add (k + 2)
  rw [e1] at u1
  rw [e2] at u2
  have hr := ncard_inter_Ioi_add (hfin k) hτ
  rcases hM.fst_eq_or h with h1 | h2
  · have h1' : l = k + 1 := h1
    subst h1'
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · have hc := hM.ncard_inter_Ioi_eq rfl h
      change (A (k + 1) ∩ Iio τ').ncard + (A k ∩ Iio τ).ncard + 1 = (A k).ncard
      omega
    · have hsub : insert τ (A k ∩ Ioi τ) ⊆ IsTriangleMatching.upper M k := by
        rintro σ (rfl | ⟨hσ, hlt⟩)
        · exact ⟨τ', h⟩
        · exact hM.mem_upper_of_lt ⟨τ', h⟩ hσ hlt
      have hle := ncard_le_ncard hsub ((hfin k).subset (hM.upper_subset k))
      have hnot : τ ∉ A k ∩ Ioi τ := fun hmem => lt_irrefl τ hmem.2
      rw [ncard_insert_of_notMem hnot ((hfin k).subset inter_subset_left)] at hle
      change (A k).ncard + (A (k + 2)).ncard ≤ 2 * (A k ∩ Iio τ).ncard + (A (k + 1)).ncard
      omega
  · have h2' : l = k + 2 := h2
    subst h2'
    refine Or.inr ⟨rfl, ?_, ?_⟩
    · have hc := hM.ncard_inter_Ioi_eq e2.symm (hM.symm _ _ h)
      have hr' := ncard_inter_Ioi_add (hfin (k + 2)) hτ'
      change (A (k + 2) ∩ Iio τ').ncard + (A k ∩ Iio τ).ncard + 1 = (A (k + 2)).ncard
      omega
    · have hk : k + 1 ≠ k + 2 := by fin_cases k <;> simp
      have hnot : τ ∉ IsTriangleMatching.upper M k := by
        rintro ⟨σ', hσ'⟩
        exact hk (congrArg Prod.fst (hM.unique _ _ _ hσ' h))
      have hsub : IsTriangleMatching.upper M k ⊆ A k ∩ Ioi τ := by
        intro σ hσ
        refine ⟨hM.upper_subset k hσ, ?_⟩
        by_contra hle
        have hle' : σ ≤ τ := not_lt.1 hle
        rcases hle'.lt_or_eq with hlt | heq
        · exact hnot (hM.mem_upper_of_lt hσ hτ hlt)
        · exact hnot (heq ▸ hσ)
      have hle := ncard_le_ncard hsub ((hfin k).subset inter_subset_left)
      change 2 * (A k ∩ Iio τ).ncard + (A (k + 1)).ncard < (A k).ncard + (A (k + 2)).ncard
      omega

end Surface

/-
Functions given sector by sector around the vertices of a glued space of closed triangles.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# Walls through the vertices of a glued space of closed triangles

In a glued space of closed triangles (`Surface.ClosedRealization`) a closed set made of halves of
edges through some vertices, together with a function which vanishes exactly on it near these
vertices, can be given corner by corner.  The *sector* of the corner `j` of the triangle `f` is
the set of the points of `f` whose barycentric coordinate at `j` is greater than `1 / 2`.  On the
sector of an active corner the function is the linear function with the value `0` at the corner
`j`, the value `u f j` at the corner `j + 1` and the value `w f j` at the corner `j + 2`, two
numbers which are not of opposite signs: when `u f j = 0` the function vanishes on the side `j`
of `f`, which starts at the corner, when `w f j = 0` on the side `j + 2`, which ends there, and
otherwise only at the corner.  The functions of two sectors on the two sides of a glued side
agree when the values at the far end of that side agree.  A side all of which belongs to the set
is a *full* side: the function is then defined on the part of the triangle where the coordinate
opposite to the side is less than `1 / 2`, as this coordinate times a constant.

## Main result

* `Surface.ClosedRealization.exists_sectorFunction`: the closed set, the open neighbourhood and
  the function given by such data.
-/

open Set Topology

noncomputable section

namespace Surface

namespace ClosedRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- Two steps and one step around the triangle return to the start. -/
private theorem add_two_add_one (j : Fin 3) : j + 2 + 1 = j := by
  fin_cases j <;> rfl

/-- One step and two steps around the triangle return to the start. -/
private theorem add_one_add_two (j : Fin 3) : j + 1 + 2 = j := by
  fin_cases j <;> rfl

/-- Two steps twice around the triangle are one step. -/
private theorem add_two_add_two (j : Fin 3) : j + 2 + 2 = j + 1 := by
  fin_cases j <;> rfl

/-- One step twice around the triangle are two steps. -/
private theorem add_one_add_one (j : Fin 3) : j + 1 + 1 = j + 2 := by
  fin_cases j <;> rfl

/-- An index of the triangle is `j`, the next one or the one after. -/
private theorem eq_or_eq_or_eq (j k : Fin 3) : k = j ∨ k = j + 1 ∨ k = j + 2 := by
  fin_cases j <;> fin_cases k <;> simp

/-- The three barycentric coordinates of a point of the triangle, read from any corner, add up
to `1`. -/
private theorem sum_eq (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    (x : Fin 3 → ℝ) k + (x : Fin 3 → ℝ) (k + 1) + (x : Fin 3 → ℝ) (k + 2) = 1 := by
  have h : ∑ i, (x : Fin 3 → ℝ) i = 1 := x.2.2
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> linarith

/-- Two barycentric coordinates of a point of the triangle are not both greater than `1 / 2`. -/
private theorem eq_of_half_lt (x : stdSimplex ℝ (Fin 3)) {j k : Fin 3}
    (hj : 1 / 2 ≤ (x : Fin 3 → ℝ) j) (hk : 1 / 2 < (x : Fin 3 → ℝ) k) : k = j := by
  have h := sum_eq x j
  have h0 : ∀ i, 0 ≤ (x : Fin 3 → ℝ) i := x.2.1
  rcases eq_or_eq_or_eq j k with rfl | rfl | rfl
  · rfl
  · linarith [h0 (j + 2)]
  · linarith [h0 (j + 1)]

variable (act full : F → Fin 3 → Prop) (u w : F → Fin 3 → ℝ)

/-- The points of the triangles which lie in the closed set. -/
private def SectorZero (p : (_ : F) × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ j, act p.1 j ∧ 1 / 2 ≤ (p.2 : Fin 3 → ℝ) j ∧
    (u p.1 j = 0 ∨ (p.2 : Fin 3 → ℝ) (j + 1) = 0) ∧ (w p.1 j = 0 ∨ (p.2 : Fin 3 → ℝ) (j + 2) = 0)

/-- The points of the triangles which lie in the neighbourhood. -/
private def SectorNhd (p : (_ : F) × stdSimplex ℝ (Fin 3)) : Prop :=
  (∃ j, act p.1 j ∧ 1 / 2 < (p.2 : Fin 3 → ℝ) j) ∨
    ∃ s, full p.1 s ∧ (p.2 : Fin 3 → ℝ) (s + 2) < 1 / 2

open Classical in
/-- The function on the triangles. -/
private def sectorFun (p : (_ : F) × stdSimplex ℝ (Fin 3)) : ℝ :=
  if h : ∃ s, full p.1 s ∧ (p.2 : Fin 3 → ℝ) (s + 2) < 1 / 2 then
    w p.1 h.choose * (p.2 : Fin 3 → ℝ) (h.choose + 2)
  else if h : ∃ j, act p.1 j ∧ 1 / 2 < (p.2 : Fin 3 → ℝ) j then
    u p.1 h.choose * (p.2 : Fin 3 → ℝ) (h.choose + 1) +
      w p.1 h.choose * (p.2 : Fin 3 → ℝ) (h.choose + 2)
  else 0

variable {act full u w}

/-- The function vanishes outside the neighbourhood of the sectors. -/
private theorem sectorFun_of_notMem {p : (_ : F) × stdSimplex ℝ (Fin 3)}
    (h : ¬ SectorNhd act full p) : sectorFun act full u w p = 0 := by
  rw [sectorFun, dif_neg fun h' => h (Or.inr h'), dif_neg fun h' => h (Or.inl h')]

variable (hfull : ∀ f s, full f s → act f s ∧ act f (s + 1) ∧ u f s = 0 ∧ w f (s + 1) = 0 ∧
    w f s = u f (s + 1) ∧ w f s ≠ 0)
  (hfull' : ∀ f s s', full f s → full f s' → s = s')

include hfull' in
/-- Near a full side the function is the coefficient of the side times the coordinate of the
opposite corner. -/
private theorem sectorFun_of_full {p : (_ : F) × stdSimplex ℝ (Fin 3)} {s : Fin 3}
    (hs : full p.1 s) (hx : (p.2 : Fin 3 → ℝ) (s + 2) < 1 / 2) :
    sectorFun act full u w p = w p.1 s * (p.2 : Fin 3 → ℝ) (s + 2) := by
  have h : ∃ s, full p.1 s ∧ (p.2 : Fin 3 → ℝ) (s + 2) < 1 / 2 := ⟨s, hs, hx⟩
  rw [sectorFun, dif_pos h, hfull' _ _ _ h.choose_spec.1 hs]

include hfull hfull' in
/-- Near an active corner the function is the combination of the other two coordinates with
the coefficients of the corner. -/
private theorem sectorFun_of_act {p : (_ : F) × stdSimplex ℝ (Fin 3)} {j : Fin 3}
    (hj : act p.1 j) (hx : 1 / 2 < (p.2 : Fin 3 → ℝ) j) :
    sectorFun act full u w p =
      u p.1 j * (p.2 : Fin 3 → ℝ) (j + 1) + w p.1 j * (p.2 : Fin 3 → ℝ) (j + 2) := by
  by_cases h : ∃ s, full p.1 s ∧ (p.2 : Fin 3 → ℝ) (s + 2) < 1 / 2
  · obtain ⟨s, hs, hxs⟩ := h
    rw [sectorFun_of_full hfull' hs hxs]
    obtain ⟨-, -, h1, h2, h3, -⟩ := hfull _ _ hs
    rcases eq_or_eq_or_eq j s with rfl | rfl | rfl
    · rw [h1, zero_mul, zero_add]
    · rw [add_one_add_two] at hxs
      linarith
    · rw [add_two_add_one] at h2 h3
      rw [add_two_add_two, h2, h3, zero_mul, add_zero]
  · have h' : ∃ j, act p.1 j ∧ 1 / 2 < (p.2 : Fin 3 → ℝ) j := ⟨j, hj, hx⟩
    rw [sectorFun, dif_neg h, dif_pos h', eq_of_half_lt p.2 hx.le h'.choose_spec.2]

/-- A point of the neighbourhood on the side `k` of its triangle lies in the sector of one of
the two ends of the side, or the side is full. -/
private theorem sectorNhd_side (hfull : ∀ f s, full f s → act f s ∧ act f (s + 1) ∧ u f s = 0 ∧
    w f (s + 1) = 0 ∧ w f s = u f (s + 1) ∧ w f s ≠ 0)
    {p : (_ : F) × stdSimplex ℝ (Fin 3)} {k : Fin 3}
    (hk : (p.2 : Fin 3 → ℝ) (k + 2) = 0) (h : SectorNhd act full p) :
    (act p.1 k ∧ 1 / 2 < (p.2 : Fin 3 → ℝ) k) ∨
      (act p.1 (k + 1) ∧ 1 / 2 < (p.2 : Fin 3 → ℝ) (k + 1)) ∨ full p.1 k := by
  have hsum := sum_eq p.2 k
  rcases h with ⟨j, hj, hx⟩ | ⟨s, hs, hx⟩
  · rcases eq_or_eq_or_eq k j with rfl | rfl | rfl
    · exact Or.inl ⟨hj, hx⟩
    · exact Or.inr (Or.inl ⟨hj, hx⟩)
    · linarith
  · obtain ⟨h1, h2, -⟩ := hfull _ _ hs
    rcases eq_or_eq_or_eq k s with rfl | rfl | rfl
    · exact Or.inr (Or.inr hs)
    · rw [add_one_add_two] at hx
      exact Or.inr (Or.inl ⟨h1, by linarith⟩)
    · rw [add_two_add_one] at h2
      rw [add_two_add_two] at hx
      exact Or.inl ⟨h2, by linarith⟩

variable (hglue : ∀ f k g l, (f, k) ≠ (g, l) → side f k = side g l →
    (act f k ↔ act g (l + 1)) ∧ u f k = w g (l + 1) ∧ (full f k ↔ full g l))

include hglue in
/-- The zero set of the sectors is stable under the gluing of the sides. -/
private theorem SectorZero.of_glued {p q : (_ : F) × stdSimplex ℝ (Fin 3)}
    (hpq : ClosedSideGlued side p q) (h : SectorZero act u w p) : SectorZero act u w q := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := hpq
  obtain ⟨hA, hU, -⟩ := hglue _ _ _ _ hne hs
  obtain ⟨hA', hU', -⟩ := hglue _ _ _ _ (Ne.symm hne) hs.symm
  obtain ⟨j, hj, hx, hu, hw⟩ := h
  rcases eq_or_eq_or_eq k j with rfl | rfl | rfl
  · refine ⟨l + 1, hA.1 hj, by rw [h2]; exact hx, Or.inr (by rw [add_one_add_one]; exact hq), ?_⟩
    rw [add_one_add_two, ← hU, h1]
    exact hu
  · refine ⟨l, hA'.2 hj, by rw [h1]; exact hx, ?_, Or.inr hq⟩
    rw [hU', h2]
    rw [add_one_add_two] at hw
    exact hw
  · rw [hp] at hx
    norm_num at hx

include hglue in
/-- The neighbourhood of the sectors is stable under the gluing of the sides. -/
private theorem SectorNhd.of_glued (hfull : ∀ f s, full f s → act f s ∧ act f (s + 1) ∧
    u f s = 0 ∧ w f (s + 1) = 0 ∧ w f s = u f (s + 1) ∧ w f s ≠ 0)
    {p q : (_ : F) × stdSimplex ℝ (Fin 3)}
    (hpq : ClosedSideGlued side p q) (h : SectorNhd act full p) : SectorNhd act full q := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := hpq
  obtain ⟨hA, -, hF⟩ := hglue _ _ _ _ hne hs
  obtain ⟨hA', -, -⟩ := hglue _ _ _ _ (Ne.symm hne) hs.symm
  rcases sectorNhd_side hfull hp h with ⟨hj, hx⟩ | ⟨hj, hx⟩ | hf
  · exact Or.inl ⟨l + 1, hA.1 hj, by rw [h2]; exact hx⟩
  · exact Or.inl ⟨l, hA'.2 hj, by rw [h1]; exact hx⟩
  · exact Or.inr ⟨l, hF.1 hf, by rw [hq]; norm_num⟩

include hglue hfull hfull' in
/-- On the neighbourhood of the sectors the function takes the same value at glued points. -/
private theorem sectorFun_of_glued {p q : (_ : F) × stdSimplex ℝ (Fin 3)}
    (hpq : ClosedSideGlued side p q) (h : SectorNhd act full p) :
    sectorFun act full u w p = sectorFun act full u w q := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := hpq
  obtain ⟨hA, hU, hF⟩ := hglue _ _ _ _ hne hs
  obtain ⟨hA', hU', -⟩ := hglue _ _ _ _ (Ne.symm hne) hs.symm
  rcases sectorNhd_side hfull hp h with ⟨hj, hx⟩ | ⟨hj, hx⟩ | hf
  · rw [sectorFun_of_act hfull hfull' hj hx,
      sectorFun_of_act hfull hfull' (hA.1 hj) (by rw [h2]; exact hx), add_one_add_one,
      add_one_add_two, hp, hq, h1, hU]
    ring
  · rw [sectorFun_of_act hfull hfull' hj hx,
      sectorFun_of_act hfull hfull' (hA'.2 hj) (by rw [h1]; exact hx), add_one_add_one,
      add_one_add_two, hp, hq, h2, hU']
    ring
  · rw [sectorFun_of_full hfull' hf (by rw [hp]; norm_num),
      sectorFun_of_full hfull' (hF.1 hf) (by rw [hq]; norm_num), hp, hq, mul_zero, mul_zero]

/-- The gluing of the sides is symmetric. -/
private theorem closedSideGlued_symm {p q : (_ : F) × stdSimplex ℝ (Fin 3)}
    (h : ClosedSideGlued side p q) : ClosedSideGlued side q p := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  exact ⟨l, k, Ne.symm hne, hs.symm, hq, hp, h2.symm, h1.symm⟩

include hfull hfull' in
/-- On the neighbourhood the function vanishes exactly on the closed set. -/
private theorem sectorFun_eq_zero_iff (hsign : ∀ f j, 0 ≤ u f j * w f j)
    {p : (_ : F) × stdSimplex ℝ (Fin 3)} (h : SectorNhd act full p) :
    sectorFun act full u w p = 0 ↔ SectorZero act u w p := by
  have h0 : ∀ i, 0 ≤ (p.2 : Fin 3 → ℝ) i := p.2.2.1
  rcases h with ⟨j, hj, hx⟩ | ⟨s, hs, hx⟩
  · rw [sectorFun_of_act hfull hfull' hj hx]
    have key : u p.1 j * (p.2 : Fin 3 → ℝ) (j + 1) + w p.1 j * (p.2 : Fin 3 → ℝ) (j + 2) = 0 ↔
        (u p.1 j = 0 ∨ (p.2 : Fin 3 → ℝ) (j + 1) = 0) ∧
          (w p.1 j = 0 ∨ (p.2 : Fin 3 → ℝ) (j + 2) = 0) := by
      rw [← mul_eq_zero, ← mul_eq_zero]
      constructor
      · intro h
        have hprod : 0 ≤ (u p.1 j * (p.2 : Fin 3 → ℝ) (j + 1)) *
            (w p.1 j * (p.2 : Fin 3 → ℝ) (j + 2)) := by
          have : (u p.1 j * (p.2 : Fin 3 → ℝ) (j + 1)) * (w p.1 j * (p.2 : Fin 3 → ℝ) (j + 2)) =
              (u p.1 j * w p.1 j) * ((p.2 : Fin 3 → ℝ) (j + 1) * (p.2 : Fin 3 → ℝ) (j + 2)) := by
            ring
          rw [this]
          exact mul_nonneg (hsign _ _) (mul_nonneg (h0 _) (h0 _))
        have h2 : u p.1 j * (p.2 : Fin 3 → ℝ) (j + 1) = -(w p.1 j * (p.2 : Fin 3 → ℝ) (j + 2)) := by
          linarith
        rw [h2] at hprod
        have h3 : w p.1 j * (p.2 : Fin 3 → ℝ) (j + 2) = 0 := by
          nlinarith [mul_self_nonneg (w p.1 j * (p.2 : Fin 3 → ℝ) (j + 2))]
        exact ⟨by rw [h2, h3, neg_zero], h3⟩
      · rintro ⟨h1, h2⟩
        rw [h1, h2, add_zero]
    rw [key]
    constructor
    · exact fun h => ⟨j, hj, hx.le, h⟩
    · rintro ⟨j', -, hx', h⟩
      rwa [← eq_of_half_lt p.2 hx' hx] at h
  · rw [sectorFun_of_full hfull' hs hx]
    obtain ⟨hs0, hs1, h1, h2, h3, h4⟩ := hfull _ _ hs
    rw [mul_eq_zero, or_iff_right h4]
    have hsum := sum_eq p.2 s
    constructor
    · intro hz
      by_cases hc : 1 / 2 ≤ (p.2 : Fin 3 → ℝ) s
      · exact ⟨s, hs0, hc, Or.inl h1, Or.inr hz⟩
      · refine ⟨s + 1, hs1, by linarith, Or.inr (by rw [add_one_add_one]; exact hz), Or.inl h2⟩
    · rintro ⟨j, -, hxj, hu, hw⟩
      rcases eq_or_eq_or_eq s j with rfl | rfl | rfl
      · exact hw.resolve_left h4
      · rw [add_one_add_one] at hu
        exact hu.resolve_left (h3 ▸ h4)
      · linarith

/-- **Walls through the vertices, sector by sector.**  Let closed triangles be glued along their
sides.  Let some corners of the triangles be *active*, each with two numbers `u f j` and `w f j`
not of opposite signs, and let some sides be *full*, such that: across a glued side the two
corners at the same end are both active or both not, with the same number towards the other end
of the side; the two ends of a full side are active, with the number `0` along the side and the
same non-zero number away from it; and a triangle has at most one full side.  Then the glued
space carries a closed set `L`, an open set `N` and a function `σ`, continuous on `N`, which
vanishes on `N` exactly at the points of `L`, given in the triangles as follows.  The sector of
an active corner `j` of `f`, where the coordinate at `j` is greater than `1 / 2`, lies in `N`,
and `σ` is there `u f j` times the coordinate at `j + 1` plus `w f j` times the coordinate at
`j + 2`.  The part of a triangle where the coordinate opposite to a full side is less than
`1 / 2` lies in `N`, and `σ` is there this coordinate times the non-zero number of the side.
The set `L` consists, in every closed sector of an active corner, of the corner, of the side
which starts there if `u f j = 0`, and of the side which ends there if `w f j = 0`. -/
theorem exists_sectorFunction (act full : F → Fin 3 → Prop) (u w : F → Fin 3 → ℝ)
    (hglue : ∀ f k g l, (f, k) ≠ (g, l) → side f k = side g l →
      (act f k ↔ act g (l + 1)) ∧ u f k = w g (l + 1) ∧ (full f k ↔ full g l))
    (hsign : ∀ f j, 0 ≤ u f j * w f j)
    (hfull : ∀ f s, full f s → act f s ∧ act f (s + 1) ∧ u f s = 0 ∧ w f (s + 1) = 0 ∧
      w f s = u f (s + 1) ∧ w f s ≠ 0)
    (hfull' : ∀ f s s', full f s → full f s' → s = s') :
    ∃ (L N : Set (ClosedRealization side)) (σ : ClosedRealization side → ℝ),
      IsClosed L ∧ IsOpen N ∧ ContinuousOn σ N ∧ (∀ z ∈ N, σ z = 0 ↔ z ∈ L) ∧
      (∀ f (x : stdSimplex ℝ (Fin 3)), mk side f x ∈ L ↔
        ∃ j, act f j ∧ 1 / 2 ≤ (x : Fin 3 → ℝ) j ∧ (u f j = 0 ∨ (x : Fin 3 → ℝ) (j + 1) = 0) ∧
          (w f j = 0 ∨ (x : Fin 3 → ℝ) (j + 2) = 0)) ∧
      (∀ f (x : stdSimplex ℝ (Fin 3)), mk side f x ∈ N ↔
        (∃ j, act f j ∧ 1 / 2 < (x : Fin 3 → ℝ) j) ∨
          ∃ s, full f s ∧ (x : Fin 3 → ℝ) (s + 2) < 1 / 2) ∧
      (∀ f j (x : stdSimplex ℝ (Fin 3)), act f j → 1 / 2 < (x : Fin 3 → ℝ) j →
        σ (mk side f x) =
          u f j * (x : Fin 3 → ℝ) (j + 1) + w f j * (x : Fin 3 → ℝ) (j + 2)) ∧
      ∀ f s (x : stdSimplex ℝ (Fin 3)), full f s → (x : Fin 3 → ℝ) (s + 2) < 1 / 2 →
        σ (mk side f x) = w f s * (x : Fin 3 → ℝ) (s + 2) := by
  -- the three objects on the glued space
  have hL : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), ClosedSideGlued side p q →
      SectorZero act u w p = SectorZero act u w q := fun p q h =>
    propext ⟨SectorZero.of_glued hglue h, SectorZero.of_glued hglue (closedSideGlued_symm h)⟩
  have hN : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), ClosedSideGlued side p q →
      SectorNhd act full p = SectorNhd act full q := fun p q h =>
    propext ⟨SectorNhd.of_glued hglue hfull h,
      SectorNhd.of_glued hglue hfull (closedSideGlued_symm h)⟩
  have hσ : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), ClosedSideGlued side p q →
      sectorFun act full u w p = sectorFun act full u w q := fun p q h => by
    by_cases hp : SectorNhd act full p
    · exact sectorFun_of_glued hfull hfull' hglue h hp
    · rw [sectorFun_of_notMem hp, sectorFun_of_notMem fun hq => hp ((hN p q h).symm ▸ hq)]
  let π : (_ : F) × stdSimplex ℝ (Fin 3) → ClosedRealization side := fun p => mk side p.1 p.2
  have hπ : IsQuotientMap π := isQuotientMap_mk
  have hcoord : ∀ (f : F) (i : Fin 3),
      Continuous fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) i := fun f i =>
    (continuous_apply i).comp continuous_subtype_val
  have hNopen : IsOpen {p : (_ : F) × stdSimplex ℝ (Fin 3) | SectorNhd act full p} := by
    refine isOpen_sigma_iff.2 fun f => ?_
    have : Sigma.mk f ⁻¹' {p : (_ : F) × stdSimplex ℝ (Fin 3) | SectorNhd act full p} =
        (⋃ j, {x : stdSimplex ℝ (Fin 3) | act f j ∧ 1 / 2 < (x : Fin 3 → ℝ) j}) ∪
          ⋃ s, {x : stdSimplex ℝ (Fin 3) | full f s ∧ (x : Fin 3 → ℝ) (s + 2) < 1 / 2} := by
      ext x
      rw [mem_union, mem_iUnion, mem_iUnion]
      exact Iff.rfl
    rw [this]
    exact IsOpen.union
      (isOpen_iUnion fun j => isOpen_const.inter (isOpen_lt continuous_const (hcoord f j)))
      (isOpen_iUnion fun s => isOpen_const.inter (isOpen_lt (hcoord f _) continuous_const))
  refine ⟨{z | Quot.lift (SectorZero act u w) hL z}, {z | Quot.lift (SectorNhd act full) hN z},
    Quot.lift (sectorFun act full u w) hσ, ?_, ?_, ?_, ?_, fun f x => Iff.rfl, fun f x => Iff.rfl,
    fun f j x hj hx => sectorFun_of_act hfull hfull' (p := ⟨f, x⟩) hj hx,
    fun f s x hs hx => sectorFun_of_full hfull' (p := ⟨f, x⟩) hs hx⟩
  · -- the set is closed
    refine hπ.isClosed_preimage.1 (isClosed_sigma_iff.2 fun f => ?_)
    have : Sigma.mk f ⁻¹' (π ⁻¹' {z | Quot.lift (SectorZero act u w) hL z}) =
        ⋃ j, {x : stdSimplex ℝ (Fin 3) | act f j ∧ 1 / 2 ≤ (x : Fin 3 → ℝ) j ∧
          (u f j = 0 ∨ (x : Fin 3 → ℝ) (j + 1) = 0) ∧
          (w f j = 0 ∨ (x : Fin 3 → ℝ) (j + 2) = 0)} := by
      ext x
      rw [mem_iUnion]
      exact Iff.rfl
    rw [this]
    exact isClosed_iUnion_of_finite fun j => isClosed_const.inter
      ((isClosed_le continuous_const (hcoord f j)).inter
        ((isClosed_const.union (isClosed_eq (hcoord f _) continuous_const)).inter
          (isClosed_const.union (isClosed_eq (hcoord f _) continuous_const))))
  · -- the neighbourhood is open
    exact hπ.isOpen_preimage.1 hNopen
  · -- the function is continuous on the neighbourhood
    have hNo : IsOpen {z : ClosedRealization side | Quot.lift (SectorNhd act full) hN z} :=
      hπ.isOpen_preimage.1 hNopen
    refine (hπ.continuousOn_isOpen_iff hNo).2 fun p hp => ?_
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt (sectorFun act full u w) p
    rcases (hp : SectorNhd act full p) with ⟨j, hj, hx⟩ | ⟨s, hs, hx⟩
    · have hc : Continuous fun q : (_ : F) × stdSimplex ℝ (Fin 3) =>
          u q.1 j * (q.2 : Fin 3 → ℝ) (j + 1) + w q.1 j * (q.2 : Fin 3 → ℝ) (j + 2) :=
        continuous_sigma fun f =>
          show Continuous fun a : stdSimplex ℝ (Fin 3) =>
            u f j * (a : Fin 3 → ℝ) (j + 1) + w f j * (a : Fin 3 → ℝ) (j + 2) from
          (continuous_const.mul (hcoord f (j + 1))).add (continuous_const.mul (hcoord f (j + 2)))
      have ho : IsOpen {q : (_ : F) × stdSimplex ℝ (Fin 3) |
          act q.1 j ∧ 1 / 2 < (q.2 : Fin 3 → ℝ) j} :=
        isOpen_sigma_iff.2 fun f =>
          show IsOpen ({_x : stdSimplex ℝ (Fin 3) | act f j} ∩
            {x : stdSimplex ℝ (Fin 3) | 1 / 2 < (x : Fin 3 → ℝ) j}) from
          isOpen_const.inter (isOpen_lt continuous_const (hcoord f j))
      refine hc.continuousAt.congr ?_
      filter_upwards [ho.mem_nhds (show p ∈ {q : (_ : F) × stdSimplex ℝ (Fin 3) |
        act q.1 j ∧ 1 / 2 < (q.2 : Fin 3 → ℝ) j} from ⟨hj, hx⟩)] with q hq
      exact (sectorFun_of_act hfull hfull' hq.1 hq.2).symm
    · have hc : Continuous fun q : (_ : F) × stdSimplex ℝ (Fin 3) =>
          w q.1 s * (q.2 : Fin 3 → ℝ) (s + 2) :=
        continuous_sigma fun f =>
          show Continuous fun a : stdSimplex ℝ (Fin 3) => w f s * (a : Fin 3 → ℝ) (s + 2) from
          continuous_const.mul (hcoord f (s + 2))
      have ho : IsOpen {q : (_ : F) × stdSimplex ℝ (Fin 3) |
          full q.1 s ∧ (q.2 : Fin 3 → ℝ) (s + 2) < 1 / 2} :=
        isOpen_sigma_iff.2 fun f =>
          show IsOpen ({_x : stdSimplex ℝ (Fin 3) | full f s} ∩
            {x : stdSimplex ℝ (Fin 3) | (x : Fin 3 → ℝ) (s + 2) < 1 / 2}) from
          isOpen_const.inter (isOpen_lt (hcoord f (s + 2)) continuous_const)
      refine hc.continuousAt.congr ?_
      filter_upwards [ho.mem_nhds (show p ∈ {q : (_ : F) × stdSimplex ℝ (Fin 3) |
        full q.1 s ∧ (q.2 : Fin 3 → ℝ) (s + 2) < 1 / 2} from ⟨hs, hx⟩)] with q hq
      exact (sectorFun_of_full hfull' hq.1 hq.2).symm
  · -- the zero set
    intro z hz
    induction z using Quot.ind with
    | mk p => exact sectorFun_eq_zero_iff hfull hfull' hsign hz

end ClosedRealization

end Surface

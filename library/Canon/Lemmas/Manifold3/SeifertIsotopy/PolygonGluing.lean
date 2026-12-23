/-
Polygons with paired sides, their sides and their corners in polar coordinates.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.PlaneCharts
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Polygons with paired sides

A map of the plane presents a space as a polygon with paired sides when, on the closed unit disc,
it is onto, injective inside, glues the sides in pairs and the vertices by classes, and the
corners of each class come in a cyclic order in which glued half sides are neighbours.

## Main definitions

* `Manifold3.SeifertIsotopy.PolygonGluing`: the presentations.
* `Manifold3.SeifertIsotopy.PolygonGluing.slot`: the double strip over a pair of sides.
* `Manifold3.SeifertIsotopy.PolygonGluing.cellPoint`: the coordinates at a corner.
-/

open Set Function Topology Metric Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The direction with parameter `t` on the rim of a polygon with `n` sides. -/
def rim (n : ℕ) (t : ℝ) : Circle := Circle.exp (2 * π * t / n)

/-- The parameter on the partner side. -/
def flipParam (b : Bool) (s : ℝ) : ℝ := if b then 1 - s else s

/-- The side that has the given end at a corner. -/
def cornerSide (n k : ℕ) (e : Bool) : ℕ := if e then (k + n - 1) % n else k

/-- The corner at the given end of a side. -/
def sideCorner (n k : ℕ) (e : Bool) : ℕ := (k + e.toNat) % n

variable {n : ℕ}

/-- The rim is continuous. -/
theorem continuous_rim (n : ℕ) : Continuous (rim n) := by
  unfold rim
  fun_prop

/-- Directions are equal when the parameters differ by turns. -/
theorem rim_eq_rim_iff (hn : 0 < n) {t t' : ℝ} :
    rim n t = rim n t' ↔ ∃ m : ℤ, t = t' + n * m := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpi := pi_ne_zero
  rw [rim, rim, Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · field_simp at h
    linarith
  · subst h
    field_simp

/-- A side and a parameter on it are determined by the direction. -/
theorem eq_of_rim_eq {k l : ℕ} (hk : k < n) (hl : l < n) {s u : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) (h : rim n (k + s) = rim n (l + u)) : k = l ∧ s = u := by
  obtain ⟨m, hm⟩ := (rim_eq_rim_iff (Nat.zero_lt_of_lt hk)).1 h
  have e1 : ((k : ℤ) - l - n * m : ℝ) = u - s := by push_cast; linarith
  have h1 : ((k : ℤ) - l - n * m) < 1 := by
    have : (((k : ℤ) - l - n * m : ℤ) : ℝ) < (1 : ℤ) := by
      push_cast at e1 ⊢
      linarith [hu.2, hs.1]
    exact_mod_cast this
  have h2 : -1 < ((k : ℤ) - l - n * m) := by
    have : ((-1 : ℤ) : ℝ) < (((k : ℤ) - l - n * m : ℤ) : ℝ) := by
      push_cast at e1 ⊢
      linarith [hs.2, hu.1]
    exact_mod_cast this
  have h0 : (k : ℤ) - l = n * m := by omega
  have hm0 : m = 0 := by
    have a1 : (n : ℤ) * m < n * 1 := by omega
    have a2 : (n : ℤ) * (-1) < n * m := by omega
    have b1 := lt_of_mul_lt_mul_left a1 (Int.natCast_nonneg n)
    have b2 := lt_of_mul_lt_mul_left a2 (Int.natCast_nonneg n)
    omega
  subst hm0
  obtain rfl : k = l := by omega
  exact ⟨rfl, by push_cast at hm; linarith⟩

/-- Every direction lies on a side. -/
theorem exists_rim_eq (hn : 0 < n) (z : Circle) :
    ∃ k < n, ∃ s ∈ Ico (0 : ℝ) 1, rim n (k + s) = z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := θ * n / (2 * π) with ht
  set i : ℤ := ⌊t⌋ with hi
  have h0 : 0 ≤ i % (n : ℤ) := Int.emod_nonneg _ (by omega)
  refine ⟨(i % (n : ℤ)).toNat, by have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n); omega,
    Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
  have hθ : Circle.exp θ = rim n t := by
    rw [rim, ht]
    congr 1
    field_simp
  rw [hθ, rim_eq_rim_iff hn]
  refine ⟨-(i / (n : ℤ)), ?_⟩
  have hd : ((i % (n : ℤ) : ℤ) : ℝ) + n * ((i / (n : ℤ) : ℤ) : ℝ) = (i : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv i n
  have hc : (((i % (n : ℤ)).toNat : ℕ) : ℝ) = ((i % (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [hc, Int.fract, ← hi]
  push_cast
  linarith

/-- A corner has a side. -/
theorem cornerSide_lt {k : ℕ} (hk : k < n) (e : Bool) : cornerSide n k e < n := by
  unfold cornerSide
  split_ifs
  exacts [Nat.mod_lt _ (by omega), hk]

/-- A side has a corner. -/
theorem sideCorner_lt {k : ℕ} (hk : k < n) (e : Bool) : sideCorner n k e < n :=
  Nat.mod_lt _ (by omega)

/-- The corner of the side of a corner. -/
theorem sideCorner_cornerSide {k : ℕ} (hk : k < n) (e : Bool) :
    sideCorner n (cornerSide n k e) e = k := by
  cases e
  · simp [sideCorner, cornerSide, Nat.mod_eq_of_lt hk]
  · simp only [sideCorner, cornerSide, Bool.toNat_true, if_true]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.sub_add_cancel (by omega),
        Nat.mod_self]
    · rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k - 1 < n), Nat.sub_add_cancel hk0, Nat.mod_eq_of_lt hk]

/-- The side of the corner of a side. -/
theorem cornerSide_sideCorner {k : ℕ} (hk : k < n) (e : Bool) :
    cornerSide n (sideCorner n k e) e = k := by
  cases e
  · simp [sideCorner, cornerSide, Nat.mod_eq_of_lt hk]
  · simp only [sideCorner, cornerSide, Bool.toNat_true, if_true]
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h, show k + 1 + n - 1 = k + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
    · obtain rfl : k + 1 = n := by omega
      rw [Nat.mod_self, Nat.zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt (by omega : k < k + 1)]

/-- Near a corner the parameter is read on the side at that end. -/
theorem rim_corner {k : ℕ} (hk : k < n) (e : Bool) (a : ℝ) :
    rim n ((k : ℝ) + if e then -a else a) = rim n (cornerSide n k e + flipParam e a) := by
  cases e
  · simp [cornerSide, flipParam]
  · simp only [if_true, flipParam, cornerSide]
    rw [rim_eq_rim_iff (Nat.zero_lt_of_lt hk)]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨-1, ?_⟩
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      rw [show k + n - 1 = (k - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k - 1 < n), Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      ring

/-- The flipped parameter stays inside the side. -/
theorem flipParam_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    flipParam b s ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · exact hs
  · exact ⟨by simp [flipParam, hs.2], by simp [flipParam, hs.1]⟩

variable {B : Type*} [TopologicalSpace B]

/-- **A presentation by a polygon with paired sides.** -/
structure PolygonGluing (n : ℕ) (F : ℂ → B) where
  /-- There are sides. -/
  pos : 0 < n
  /-- The map is continuous. -/
  continuous : Continuous F
  /-- The disc maps onto. -/
  exists_apply_eq : ∀ x, ∃ v : ℂ, ‖v‖ ≤ 1 ∧ F v = x
  /-- Interior points are glued to none. -/
  apply_eq_of_norm_lt : ∀ v w : ℂ, ‖v‖ < 1 → ‖w‖ ≤ 1 → F v = F w → v = w
  /-- The partner of a side. -/
  partner : ℕ → ℕ
  /-- Whether a side is glued to its partner backwards. -/
  rev : ℕ → Bool
  /-- The partner is a side. -/
  partner_lt : ∀ k < n, partner k < n
  /-- No side is its own partner. -/
  partner_ne : ∀ k < n, partner k ≠ k
  /-- The pairing is symmetric. -/
  partner_partner : ∀ k < n, partner (partner k) = k
  /-- Partners are glued in the same sense. -/
  rev_partner : ∀ k < n, rev (partner k) = rev k
  /-- Inner points of sides are glued to those of the partner alone. -/
  side_eq_iff : ∀ k < n, ∀ l < n, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1,
    F (rim n (k + s)) = F (rim n (l + u)) ↔
      (l = k ∧ u = s) ∨ (l = partner k ∧ u = flipParam (rev k) s)
  /-- They are glued to no vertex. -/
  side_ne_vertex : ∀ k < n, ∀ l < n, ∀ s ∈ Ioo (0 : ℝ) 1, F (rim n (k + s)) ≠ F (rim n l)
  /-- The class of a vertex. -/
  cls : ℕ → ℕ
  /-- The number of corners in a class. -/
  deg : ℕ → ℕ
  /-- The place of a corner in the cyclic order of its class. -/
  place : ℕ → ℕ
  /-- Whether a corner is traversed against the rim. -/
  mirror : ℕ → Bool
  /-- Vertices are glued by classes. -/
  vertex_eq_iff : ∀ k < n, ∀ l < n, F (rim n k) = F (rim n l) ↔ cls k = cls l
  /-- The places are in range. -/
  place_lt : ∀ k < n, place k < deg (cls k)
  /-- The corners of a class have different places. -/
  place_injective : ∀ k < n, ∀ l < n, cls k = cls l → place k = place l → k = l
  /-- All places are taken. -/
  exists_place : ∀ k < n, ∀ j < deg (cls k), ∃ l < n, cls l = cls k ∧ place l = j
  /-- Glued half sides lie at one class and on one ray of its cyclic order. -/
  ray_eq : ∀ k < n, ∀ e : Bool,
    cls (sideCorner n k e) = cls (sideCorner n (partner k) (e ^^ rev k)) ∧
      (place (sideCorner n k e) + ((!e) ^^ mirror (sideCorner n k e)).toNat) %
          deg (cls (sideCorner n k e)) =
        (place (sideCorner n (partner k) (e ^^ rev k)) +
            ((!(e ^^ rev k)) ^^ mirror (sideCorner n (partner k) (e ^^ rev k))).toNat) %
          deg (cls (sideCorner n (partner k) (e ^^ rev k)))

namespace PolygonGluing

variable {F : ℂ → B} (P : PolygonGluing n F)

/-- The radius of the double strip over a pair of sides. -/
def slotRadius (x : ℝ) : ℝ := 2 / 3 * (1 + min x (1 - x))

/-- The double strip over a side and its partner. -/
def slot (k : ℕ) (p : ℝ × ℝ) : B :=
  if p.1 ≤ 1 / 2 then F ((slotRadius p.1 : ℂ) * rim n (k + p.2))
  else F ((slotRadius p.1 : ℂ) * rim n (P.partner k + flipParam (P.rev k) p.2))

/-- The point with coordinates `(u, d)` at a corner. -/
def cellPoint (_P : PolygonGluing n F) (k : ℕ) (u d : ℝ) : B :=
  F (((1 - d / 3 : ℝ) : ℂ) * rim n (k + u / 4))

/-- Points in polar coordinates are glued only on the rim, to the partner side. -/
theorem apply_polar_eq_iff {k l : ℕ} (hk : k < n) (hl : l < n) {s u : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) {r r' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (hr' : r' ∈ Ioc (0 : ℝ) 1) :
    F ((r : ℂ) * rim n (k + s)) = F ((r' : ℂ) * rim n (l + u)) ↔
      r = r' ∧ ((l = k ∧ u = s) ∨ (r = 1 ∧ l = P.partner k ∧ u = flipParam (P.rev k) s)) := by
  have hn : ∀ {t : ℝ} (z : Circle), 0 ≤ t → ‖(t : ℂ) * z‖ = t := fun z ht => by
    simp [abs_of_nonneg ht, Circle.norm_coe]
  have main : ∀ {k l : ℕ}, k < n → l < n → ∀ {s u : ℝ}, s ∈ Ioo (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 →
      ∀ {r r' : ℝ}, r ∈ Ioo (0 : ℝ) 1 → r' ∈ Ioc (0 : ℝ) 1 →
      F ((r : ℂ) * rim n (k + s)) = F ((r' : ℂ) * rim n (l + u)) → r = r' ∧ k = l ∧ s = u := by
    intro k l hk hl s u hs hu r r' hr hr' h
    have he := P.apply_eq_of_norm_lt _ _ ((hn _ hr.1.le).trans_lt hr.2)
      ((hn _ hr'.1.le).trans_le hr'.2) h
    obtain rfl : r = r' := by rw [← hn (rim n (k + s)) hr.1.le, he, hn _ hr'.1.le]
    exact ⟨rfl, eq_of_rim_eq hk hl ⟨hs.1.le, hs.2⟩ ⟨hu.1.le, hu.2⟩
      (Subtype.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') he))⟩
  constructor
  · intro h
    rcases hr.2.lt_or_eq with hlt | rfl
    · obtain ⟨rfl, rfl, rfl⟩ := main hk hl hs hu ⟨hr.1, hlt⟩ hr' h
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    rcases hr'.2.lt_or_eq with hlt | rfl
    · obtain ⟨rfl, -, -⟩ := main hl hk hu hs ⟨hr'.1, hlt⟩ hr h.symm
      exact absurd hlt (lt_irrefl _)
    simp only [Complex.ofReal_one, one_mul] at h
    exact ⟨rfl, ((P.side_eq_iff k hk l hl s hs u hu).1 h).imp_right fun h' => ⟨rfl, h'⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, h⟩⟩
    · rfl
    · simpa using (P.side_eq_iff k hk l hl s hs u hu).2 (Or.inr h)

include P in
/-- Points off the spokes are not glued to points on spokes. -/
theorem apply_polar_ne_spoke {k l : ℕ} (hk : k < n) (hl : l < n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {r r' : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Ioc (0 : ℝ) 1) :
    F ((r : ℂ) * rim n (k + s)) ≠ F ((r' : ℂ) * rim n l) := by
  intro h
  have hn : ∀ {t : ℝ} (z : Circle), 0 ≤ t → ‖(t : ℂ) * z‖ = t := fun z ht => by
    simp [abs_of_nonneg ht, Circle.norm_coe]
  have main : ∀ {v w : ℂ}, ‖v‖ < 1 → ‖w‖ ≤ 1 → F v = F w → v = w :=
    fun hv hw => P.apply_eq_of_norm_lt _ _ hv hw
  by_cases h1 : r = 1 ∧ r' = 1
  · simp [h1.1, h1.2] at h
    exact P.side_ne_vertex k hk l hl s hs h
  have he : (r : ℂ) * rim n (k + s) = (r' : ℂ) * rim n l := by
    rcases hr.2.lt_or_eq with hlt | h2
    · exact main ((hn _ hr.1.le).trans_lt hlt) ((hn _ hr'.1.le).trans_le hr'.2) h
    · exact (main ((hn _ hr'.1.le).trans_lt (lt_of_le_of_ne hr'.2 fun h3 => h1 ⟨h2, h3⟩))
        ((hn _ hr.1.le).trans_le hr.2) h.symm).symm
  obtain rfl : r = r' := by rw [← hn (rim n (k + s)) hr.1.le, he, hn _ hr'.1.le]
  have := eq_of_rim_eq hk hl ⟨hs.1.le, hs.2⟩ ⟨le_rfl, zero_lt_one⟩
    (by
      rw [add_zero]
      exact Subtype.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') he))
  exact hs.1.ne' this.2

/-- The radius of a point of a double strip. -/
theorem slotRadius_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 2) : slotRadius x ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hx
  constructor
  · have : -1 < min x (1 - x) := lt_min h1 (by linarith)
    unfold slotRadius
    linarith
  · have : min x (1 - x) ≤ 1 / 2 := by
      rcases le_total x (1 / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    unfold slotRadius
    linarith

/-- The radius is one exactly in the middle. -/
theorem slotRadius_eq_one_iff {x : ℝ} : slotRadius x = 1 ↔ x = 1 / 2 := by
  rcases le_total x (1 - x) with h | h
  · rw [slotRadius, min_eq_left h]; constructor <;> intro h' <;> linarith
  · rw [slotRadius, min_eq_right h]; constructor <;> intro h' <;> linarith

/-- The first half of a double strip. -/
theorem slot_of_le (k : ℕ) {x s : ℝ} (hx : x ≤ 1 / 2) :
    P.slot k (x, s) = F ((slotRadius x : ℂ) * rim n (k + s)) := if_pos hx

/-- The second half of a double strip. -/
theorem slot_of_ge {k : ℕ} (hk : k < n) {x s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hx : 1 / 2 ≤ x) :
    P.slot k (x, s) = F ((slotRadius x : ℂ) * rim n (P.partner k + flipParam (P.rev k) s)) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [P.slot_of_le k le_rfl, slotRadius_eq_one_iff.2 rfl, Complex.ofReal_one, one_mul, one_mul]
    exact (P.side_eq_iff k hk _ (P.partner_lt k hk) s hs _ (flipParam_mem hs _)).2
      (Or.inr ⟨rfl, rfl⟩)
  · exact if_neg h.not_ge

/-- A point of a double strip in polar coordinates. -/
theorem slot_eq_polar {k : ℕ} (hk : k < n) {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ l < n, ∃ u ∈ Ioo (0 : ℝ) 1,
      P.slot k p = F ((slotRadius p.1 : ℂ) * rim n (l + u)) ∧
      ((p.1 ≤ 1 / 2 ∧ l = k ∧ u = p.2) ∨
        (1 / 2 < p.1 ∧ l = P.partner k ∧ u = flipParam (P.rev k) p.2)) := by
  rcases le_or_gt p.1 (1 / 2) with h | h
  · exact ⟨k, hk, p.2, hp, P.slot_of_le k h, Or.inl ⟨h, rfl, rfl⟩⟩
  · exact ⟨_, P.partner_lt k hk, _, flipParam_mem hp _, if_neg h.not_ge, Or.inr ⟨h, rfl, rfl⟩⟩

/-- The double strips over pairs of sides, each named by its smaller side, are disjoint and
injective. -/
theorem eq_of_slot_eq {k l : ℕ} (hk : k < n) (hl : l < n) (hkπ : k < P.partner k)
    (hlπ : l < P.partner l) {p q : ℝ × ℝ} (hp : p ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) (h : P.slot k p = P.slot l q) :
    k = l ∧ p = q := by
  obtain ⟨k', hk', s, hs, e, hc⟩ := P.slot_eq_polar hk hp.2
  obtain ⟨l', hl', u, hu, e', hc'⟩ := P.slot_eq_polar hl hq.2
  rw [e, e', P.apply_polar_eq_iff hk' hl' hs hu (slotRadius_mem hp.1) (slotRadius_mem hq.1)] at h
  obtain ⟨hr, hcase⟩ := h
  have hπk := P.partner_partner k hk
  have hπl := P.partner_partner l hl
  have hflip : ∀ {b : Bool} {a c : ℝ}, flipParam b a = flipParam b c → a = c := by
    intro b a c h
    cases b <;> simp [flipParam] at h <;> linarith
  unfold slotRadius at hr
  rcases hcase with ⟨rfl, rfl⟩ | ⟨h1, hl2, hu2⟩
  · rcases hc with ⟨hx, e1, e2⟩ | ⟨hx, e1, e2⟩ <;> rcases hc' with ⟨hy, e3, e4⟩ | ⟨hy, e3, e4⟩
    · obtain rfl : k = l := e1.symm.trans e3
      rw [min_eq_left (by linarith), min_eq_left (by linarith)] at hr
      exact ⟨rfl, Prod.ext (by linarith) (e2.symm.trans e4)⟩
    · exfalso
      rw [show P.partner l = k from e3.symm.trans e1] at hπl hlπ
      omega
    · exfalso
      rw [show P.partner k = l from e1.symm.trans e3] at hπk hkπ
      omega
    · obtain rfl : k = l := by rw [← hπk, ← e1, e3, hπl]
      rw [min_eq_right (by linarith), min_eq_right (by linarith)] at hr
      exact ⟨rfl, Prod.ext (by linarith) (hflip (e2.symm.trans e4))⟩
  · have hx1 := slotRadius_eq_one_iff.1 h1
    have hy1 : q.1 = 1 / 2 := slotRadius_eq_one_iff.1 (by unfold slotRadius; rw [← hr]; exact h1)
    rcases hc' with ⟨-, e3, e4⟩ | ⟨hy, -, -⟩
    · rcases hc with ⟨-, e1, e2⟩ | ⟨hx, -, -⟩
      · exfalso
        rw [e1, e3] at hl2
        rw [← hl2] at hπk hkπ
        omega
      · linarith
    · linarith

/-- The double strips are continuous. -/
theorem continuousOn_slot {k : ℕ} (hk : k < n) :
    ContinuousOn (P.slot k) (Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) := by
  have hr : Continuous fun p : ℝ × ℝ => (slotRadius p.1 : ℂ) := by
    unfold slotRadius
    fun_prop
  have hf : ∀ (j : ℕ) {g : ℝ → ℝ}, Continuous g → Continuous fun p : ℝ × ℝ =>
      F ((slotRadius p.1 : ℂ) * rim n (j + g p.2)) := fun j g hg =>
    P.continuous.comp (hr.mul (continuous_subtype_val.comp
      ((continuous_rim n).comp (continuous_const.add (hg.comp continuous_snd)))))
  have hfl : Continuous (flipParam (P.rev k)) := by
    cases P.rev k
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  refine ContinuousOn.if (fun p hp => ?_) ((hf k continuous_id).continuousOn)
    ((hf _ hfl).continuousOn)
  obtain ⟨x, s⟩ := p
  obtain rfl | h := eq_or_ne x (1 / 2)
  · exact (P.slot_of_le k le_rfl).symm.trans (P.slot_of_ge hk hp.1.2 le_rfl)
  · exact absurd (frontier_le_subset_eq continuous_fst continuous_const hp.2) h

/-- A plane mapped injectively into a double strip is open in the space. -/
theorem isOpenEmbedding_slot_comp (hB : ∀ x : B, Surface.IsPlanarAt x) {k : ℕ} (hk : k < n)
    (hkπ : k < P.partner k) {φ : ℂ → ℝ × ℝ} (hc : Continuous φ) (hinj : Injective φ)
    (hmem : ∀ v, φ v ∈ Ioo (-1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) : IsOpenEmbedding (P.slot k ∘ φ) :=
  Surface.isOpenEmbedding_of_injective_of_isPlanarAt hB
    ((P.continuousOn_slot hk).comp_continuous hc hmem)
    fun v w h => hinj (P.eq_of_slot_eq hk hk hkπ hkπ (hmem v) (hmem w) h).2

/-- Where a double strip meets the disc of radius `2/3`. -/
theorem slot_mem_disc_iff {k : ℕ} (hk : k < n) {x s : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 2)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    (P.slot k (x, s) ∈ F '' ball 0 (2 / 3) ↔ x ∉ Icc (0 : ℝ) 1) ∧
      (P.slot k (x, s) ∈ F '' closedBall 0 (2 / 3) ↔ x ∉ Ioo (0 : ℝ) 1) := by
  obtain ⟨l, hl, u, -, e, -⟩ := P.slot_eq_polar hk (p := (x, s)) hs
  have hr := slotRadius_mem hx
  have hn : ‖(slotRadius x : ℂ) * rim n (l + u)‖ = slotRadius x := by
    simp [abs_of_pos hr.1, Circle.norm_coe]
  have key : ∀ v : ℂ, ‖v‖ < 1 → F v = P.slot k (x, s) → slotRadius x = ‖v‖ := fun v hv h => by
    rw [P.apply_eq_of_norm_lt v _ hv (hn.trans_le hr.2) (h.trans e), hn]
  have hx' : slotRadius x < 2 / 3 ↔ x ∉ Icc (0 : ℝ) 1 := by
    rw [slotRadius, mem_Icc, not_and_or, not_le, not_le]
    rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h]; constructor <;> intro h' <;> [left; skip]
      · linarith
      · rcases h' with h' | h' <;> linarith
    · rw [min_eq_right h]; constructor <;> intro h' <;> [right; skip]
      · linarith
      · rcases h' with h' | h' <;> linarith
  have hx'' : slotRadius x ≤ 2 / 3 ↔ x ∉ Ioo (0 : ℝ) 1 := by
    rw [slotRadius, mem_Ioo, not_and_or, not_lt, not_lt]
    rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h]; constructor <;> intro h' <;> [left; skip]
      · linarith
      · rcases h' with h' | h' <;> linarith
    · rw [min_eq_right h]; constructor <;> intro h' <;> [right; skip]
      · linarith
      · rcases h' with h' | h' <;> linarith
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨v, hv, h⟩
    rw [mem_ball_zero_iff] at hv
    exact hx'.1 (by rw [key v (by linarith) h]; exact hv)
  · exact ⟨_, mem_ball_zero_iff.2 (hn.trans_lt (hx'.2 h)), e.symm⟩
  · rintro ⟨v, hv, h⟩
    rw [mem_closedBall_zero_iff] at hv
    exact hx''.1 (by rw [key v (by linarith) h]; exact hv)
  · exact ⟨_, mem_closedBall_zero_iff.2 (hn.trans_le (hx''.2 h)), e.symm⟩

end PolygonGluing

end Manifold3.SeifertIsotopy

end

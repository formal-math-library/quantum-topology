import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Order.Circular
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The Farey tessellation

A cusp is a rational number or infinity, written as a primitive integral vector. Cusps are
circularly ordered by the signs of determinants, and the Farey edges are the pairs of determinant
`±1`. No two edges cross, every chord that is no edge crosses one, and a chord crosses finitely
many. The tessellation serves as the universal cover of every ideal triangulation.
-/

namespace Canon

/-- A cusp: a rational number `num / den` in lowest terms, or infinity as `1 / 0`. -/
@[ext]
structure FareyCusp where
  /-- The numerator. -/
  num : ℤ
  /-- The denominator, zero at infinity. -/
  den : ℤ
  coprime : IsCoprime num den
  normal : 0 < den ∨ den = 0 ∧ num = 1
deriving DecidableEq

namespace FareyCusp

open Matrix
open scoped MatrixGroups

variable {a b c d : FareyCusp}

/-- The cusp at infinity. -/
def infty : FareyCusp := ⟨1, 0, isCoprime_one_left, Or.inr ⟨rfl, rfl⟩⟩

/-- The cusp at an integer. -/
def ofInt (n : ℤ) : FareyCusp := ⟨n, 1, isCoprime_one_right, Or.inl one_pos⟩

/-- The determinant of the vectors of two cusps. -/
def det (a b : FareyCusp) : ℤ := a.num * b.den - a.den * b.num

lemma det_swap (a b : FareyCusp) : det b a = -det a b := by simp only [det]; ring

@[simp] lemma det_self (a : FareyCusp) : det a a = 0 := by simp [det, mul_comm]

/-- The three-term Plücker relation. -/
lemma det_plucker (a b c d : FareyCusp) :
    det a b * det c d - det a c * det b d + det a d * det b c = 0 := by
  simp only [det]; ring

/-- Proportional vectors give the same cusp. -/
lemma eq_of_det_eq_zero (h : det a b = 0) : a = b := by
  obtain ⟨x, y, hxy⟩ := a.coprime
  obtain ⟨u, v, huv⟩ := b.coprime
  rw [det, sub_eq_zero] at h
  have hn : b.num = a.num * (x * b.num + y * b.den) := by
    linear_combination -b.num * hxy - y * h
  have hd : b.den = a.den * (x * b.num + y * b.den) := by
    linear_combination -b.den * hxy + x * h
  generalize x * b.num + y * b.den = k at hn hd
  have hk : k * (u * a.num + v * a.den) = 1 := by
    rw [hn, hd] at huv; linear_combination huv
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with rfl | rfl
  · ext <;> simp [hn, hd]
  · rcases a.normal with ha | ⟨ha, ha'⟩ <;> rcases b.normal with hb | ⟨hb, hb'⟩ <;> omega

lemma det_eq_zero_iff : det a b = 0 ↔ a = b :=
  ⟨eq_of_det_eq_zero, fun h => h ▸ det_self a⟩

lemma det_ne_zero_iff : det a b ≠ 0 ↔ a ≠ b := det_eq_zero_iff.not

/-- The cusp of a primitive integral vector. -/
def ofVec (n d : ℤ) (h : IsCoprime n d) : FareyCusp :=
  if hd : 0 < d ∨ d = 0 ∧ n = 1 then ⟨n, d, h, hd⟩
  else ⟨-n, -d, h.neg_neg, by
    rcases lt_trichotomy d 0 with hd' | rfl | hd'
    · exact Or.inl (neg_pos.2 hd')
    · rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with rfl | rfl <;> simp_all
    · exact absurd (Or.inl hd') hd⟩

/-- The vector of `ofVec n d` is `(n, d)` up to sign. -/
lemma exists_ofVec (n d : ℤ) (h : IsCoprime n d) :
    ∃ e : ℤ, e * e = 1 ∧ (ofVec n d h).num = e * n ∧ (ofVec n d h).den = e * d := by
  unfold ofVec
  split
  · exact ⟨1, rfl, (one_mul n).symm, (one_mul d).symm⟩
  · exact ⟨-1, rfl, (neg_one_mul n).symm, (neg_one_mul d).symm⟩

/-- A cusp is determined by the line of its vector. -/
lemma ofVec_eq_iff {n d : ℤ} (h : IsCoprime n d) :
    ofVec n d h = a ↔ n * a.den = d * a.num := by
  obtain ⟨e, he, hn, hd⟩ := exists_ofVec n d h
  rw [← det_eq_zero_iff, det, hn, hd]
  constructor <;> intro h'
  · linear_combination e * h' - (n * a.den - d * a.num) * he
  · linear_combination e * h'

/-! ### The action of the modular group -/

section Action

variable (g : SL(2, ℤ))

/-- The image of a primitive vector by a unimodular matrix is primitive. -/
lemma isCoprime_image (a : FareyCusp) :
    IsCoprime (g 0 0 * a.num + g 0 1 * a.den) (g 1 0 * a.num + g 1 1 * a.den) := by
  obtain ⟨x, y, hxy⟩ := a.coprime
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  exact ⟨x * g 1 1 - y * g 1 0, y * g 0 0 - x * g 0 1,
    by linear_combination (x * a.num + y * a.den) * hg + hxy⟩

instance : SMul SL(2, ℤ) FareyCusp :=
  ⟨fun g a => ofVec _ _ (isCoprime_image g a)⟩

/-- The vector of `g • a` is the image of that of `a` up to sign. -/
lemma exists_smul (a : FareyCusp) : ∃ e : ℤ, e * e = 1 ∧
    (g • a).num = e * (g 0 0 * a.num + g 0 1 * a.den) ∧
    (g • a).den = e * (g 1 0 * a.num + g 1 1 * a.den) :=
  exists_ofVec _ _ (isCoprime_image g a)

/-- A matrix sends one cusp to another when it does so on lines. -/
lemma smul_eq_iff :
    g • a = b ↔ (g 0 0 * a.num + g 0 1 * a.den) * b.den = (g 1 0 * a.num + g 1 1 * a.den) * b.num :=
  ofVec_eq_iff (isCoprime_image g a)

/-- Up to sign, a unimodular matrix preserves determinants. -/
lemma exists_det_smul (a b : FareyCusp) :
    ∃ e f : ℤ, e * e = 1 ∧ f * f = 1 ∧ det (g • a) (g • b) = e * f * det a b ∧
      (g • a).num = e * (g 0 0 * a.num + g 0 1 * a.den) ∧
      (g • b).num = f * (g 0 0 * b.num + g 0 1 * b.den) := by
  obtain ⟨e, he, hn, hd⟩ := exists_smul g a
  obtain ⟨f, hf, hn', hd'⟩ := exists_smul g b
  refine ⟨e, f, he, hf, ?_, hn, hn'⟩
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  simp only [det, hn, hd, hn', hd']
  linear_combination e * f * (a.num * b.den - a.den * b.num) * hg

instance : MulAction SL(2, ℤ) FareyCusp where
  one_smul a := by rw [smul_eq_iff]; simp [mul_comm]
  mul_smul g h a := by
    rw [smul_eq_iff]
    obtain ⟨e, -, hn, hd⟩ := exists_smul h a
    obtain ⟨f, -, hn', hd'⟩ := exists_smul g (h • a)
    simp only [hn', hd', hn, hd, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring

end Action

/-! ### The circular order -/

/-- The product of the three determinants of three cusps, positive when they are met in this
order. -/
def turn (a b c : FareyCusp) : ℤ := det a b * det b c * det c a

lemma turn_cyclic (a b c : FareyCusp) : turn b c a = turn a b c := by simp only [turn]; ring

lemma turn_reverse (a b c : FareyCusp) : turn c b a = -turn a b c := by
  simp only [turn, det]; ring

lemma turn_smul (g : SL(2, ℤ)) (a b c : FareyCusp) :
    turn (g • a) (g • b) (g • c) = turn a b c := by
  obtain ⟨e, he, hn, hd⟩ := exists_smul g a
  obtain ⟨f, hf, hn', hd'⟩ := exists_smul g b
  obtain ⟨k, hk, hn'', hd''⟩ := exists_smul g c
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have h : ∀ x y : FareyCusp, ∀ s t : ℤ,
      (s * (g 0 0 * x.num + g 0 1 * x.den)) * (t * (g 1 0 * y.num + g 1 1 * y.den)) -
        (s * (g 1 0 * x.num + g 1 1 * x.den)) * (t * (g 0 0 * y.num + g 0 1 * y.den)) =
      s * t * det x y := fun x y s t => by
    rw [det]; linear_combination s * t * (x.num * y.den - x.den * y.num) * hg
  simp only [turn, det, hn, hd, hn', hd', hn'', hd'']
  rw [h a b, h b c, h c a]
  calc _ = (e * e) * (f * f) * (k * k) * (det a b * det b c * det c a) := by ring
    _ = _ := by rw [he, hf, hk, det, det, det]; ring

instance : CircularOrder FareyCusp where
  btw a b c := 0 ≤ turn a b c
  sbtw a b c := 0 < turn a b c
  btw_refl a := by simp [turn]
  btw_cyclic_left {a b c} h := (turn_cyclic a b c).symm ▸ h
  sbtw_iff_btw_not_btw {a b c} := by
    show 0 < turn a b c ↔ 0 ≤ turn a b c ∧ ¬ 0 ≤ turn c b a
    rw [turn_reverse a b c]; omega
  sbtw_trans_left {a b c d} h h' := by
    show 0 < turn a d c
    have hp := det_plucker a b c d
    have hc : det c a = -det a c := det_swap a c
    have hd : det d c = -det c d := det_swap c d
    have hb : det c b = -det b c := det_swap b c
    have e₁ : 0 < turn a b c := h
    have e₂ : 0 < turn b d c := h'
    simp only [turn, hc, hd, hb] at e₁ e₂ ⊢
    have hq : det b c ≠ 0 := fun h₀ => by simp [h₀] at e₁
    have key : det a d * -det c d * -det a c * det b c ^ 2 =
        det a b * det b c * -det a c * det c d ^ 2 +
          det a c ^ 2 * (det b d * -det c d * -det b c) := by
      linear_combination det b c * det a c * det c d * hp
    refine pos_of_mul_pos_left (b := det b c ^ 2) ?_ (sq_nonneg _)
    rw [key]
    exact add_pos_of_nonneg_of_pos (mul_nonneg e₁.le (sq_nonneg _))
      (mul_pos (sq_pos_of_ne_zero fun h₀ => by simp [h₀] at e₁) e₂)
  btw_antisymm {a b c} h h' := by
    have h₀ : turn a b c = 0 := by
      have : 0 ≤ turn c b a := h'
      rw [turn_reverse a b c] at this
      have : 0 ≤ turn a b c := h
      omega
    simp only [turn, mul_eq_zero, det_eq_zero_iff] at h₀
    tauto
  btw_total a b c := by
    show 0 ≤ turn a b c ∨ 0 ≤ turn c b a
    rw [turn_reverse a b c]; omega

/-- Strict betweenness is positivity of the product of the determinants. -/
lemma sbtw_iff : sbtw a b c ↔ 0 < turn a b c := Iff.rfl

/-- Unimodular matrices preserve the circular order. -/
lemma sbtw_smul (g : SL(2, ℤ)) : sbtw (g • a) (g • b) (g • c) ↔ sbtw a b c := by
  rw [sbtw_iff, sbtw_iff, turn_smul]

/-! ### Crossing chords and Farey edges -/

/-- The chords `a b` and `c d` cross: each separates the ends of the other. -/
def Crosses (a b c d : FareyCusp) : Prop := det a c * det a d * (det b c * det b d) < 0

/-- Chords cross when exactly one end of one lies on each side of the other. -/
lemma crosses_iff_turn : Crosses a b c d ↔ turn a c b * turn a d b < 0 := by
  have h : turn a c b * turn a d b =
      det a b ^ 2 * (det a c * det a d * (det b c * det b d)) := by
    simp only [turn, det]; ring
  rw [Crosses, h]
  constructor
  · intro hx
    refine mul_neg_of_pos_of_neg (sq_pos_of_ne_zero fun h₀ => ?_) hx
    rw [det_eq_zero_iff] at h₀
    subst h₀
    nlinarith [mul_self_nonneg (det a c * det a d)]
  · intro hx
    by_contra hn
    exact absurd (mul_nonneg (sq_nonneg (det a b)) (not_lt.1 hn)) hx.not_ge

lemma Crosses.ne (h : Crosses a b c d) : a ≠ b := by
  rintro rfl
  exact absurd h (mul_self_nonneg _).not_gt

lemma crosses_comm : Crosses a b c d ↔ Crosses c d a b := by
  simp only [Crosses, det]; constructor <;> intro h <;> linarith

lemma crosses_swap_left : Crosses a b c d ↔ Crosses b a c d := by
  simp only [Crosses]; rw [mul_comm (det a c * det a d)]

lemma crosses_swap_right : Crosses a b c d ↔ Crosses a b d c := by
  simp only [Crosses]; rw [mul_comm (det a c), mul_comm (det b c)]

/-- Unimodular matrices preserve crossing. -/
lemma crosses_smul (g : SL(2, ℤ)) :
    Crosses (g • a) (g • b) (g • c) (g • d) ↔ Crosses a b c d := by
  simp only [crosses_iff_turn, turn_smul]

/-- The two cusps span an edge of the Farey tessellation. -/
def IsEdge (a b : FareyCusp) : Prop := det a b = 1 ∨ det a b = -1

lemma IsEdge.symm (h : IsEdge a b) : IsEdge b a := by
  rw [IsEdge, det_swap a b]; rcases h with h | h <;> simp [h]

lemma IsEdge.ne (h : IsEdge a b) : a ≠ b := by
  rintro rfl; simp [IsEdge] at h

/-- Unimodular matrices preserve Farey edges. -/
lemma isEdge_smul (g : SL(2, ℤ)) : IsEdge (g • a) (g • b) ↔ IsEdge a b := by
  obtain ⟨e, f, he, hf, h, -⟩ := exists_det_smul g a b
  unfold IsEdge
  rw [h]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with rfl | rfl <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hf with rfl | rfl <;> omega

/-- Farey edges do not cross. -/
lemma IsEdge.not_crosses (h : IsEdge a b) (h' : IsEdge c d) : ¬Crosses a b c d := by
  intro hx
  have hp : det a b * det c d = det a c * det b d - det a d * det b c := by
    linear_combination det_plucker a b c d
  have hx' : (det a c * det b d) * (det a d * det b c) < 0 := by
    unfold Crosses at hx; linarith
  have hs : det a b * det c d = 1 ∨ det a b * det c d = -1 := by
    rcases h with h | h <;> rcases h' with h' | h' <;> simp [h, h']
  rw [hp] at hs
  rcases mul_neg_iff.1 hx' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega

/-- A chord crosses only finitely many Farey edges. -/
theorem finite_setOf_crosses (a b : FareyCusp) :
    {p : FareyCusp × FareyCusp | IsEdge p.1 p.2 ∧ Crosses a b p.1 p.2}.Finite := by
  rcases eq_or_ne a b with rfl | hab
  · exact Set.finite_empty.subset fun p hp => absurd rfl hp.2.ne
  set N := |det a b|
  refine Set.Finite.of_finite_image (f := fun p => (det a p.1, det b p.1, det a p.2, det b p.2))
    (Set.Finite.subset ((Set.finite_Icc (-N) N).prod ((Set.finite_Icc (-N) N).prod
      ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)))) ?_) ?_
  · rintro _ ⟨⟨c, d⟩, ⟨he, hx⟩, rfl⟩
    change IsEdge c d at he
    change Crosses a b c d at hx
    show (det a c, det b c, det a d, det b d) ∈ _
    simp only [Set.mem_prod, Set.mem_Icc, ← abs_le]
    have hp : det a b * det c d = det a c * det b d - det a d * det b c := by
      linear_combination det_plucker a b c d
    have hx' : (det a c * det b d) * (det a d * det b c) < 0 := by
      unfold Crosses at hx; linarith
    have hN : |det a c * det b d| + |det a d * det b c| = N := by
      have h₁ : |det a c * det b d - det a d * det b c| = N := by
        rw [← hp, abs_mul]
        rcases he with he | he <;> simp [he, N]
      rw [← h₁]
      rcases mul_neg_iff.1 hx' with ⟨p₁, p₂⟩ | ⟨p₁, p₂⟩
      · rw [abs_of_pos p₁, abs_of_neg p₂, abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg p₁, abs_of_pos p₂, abs_of_neg (by linarith)]; ring
    obtain ⟨hac, hbd, had, hbc⟩ :
        1 ≤ |det a c| ∧ 1 ≤ |det b d| ∧ 1 ≤ |det a d| ∧ 1 ≤ |det b c| := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Int.one_le_abs <;> intro h₀ <;> simp [h₀] at hx'
    have hX := abs_mul (det a c) (det b d)
    have hY := abs_mul (det a d) (det b c)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    have key : ∀ x y : FareyCusp, det a x = det a y → det b x = det b y → x = y := by
      intro x y h₁ h₂
      refine eq_of_det_eq_zero ((mul_eq_zero.1 ?_).resolve_left (det_ne_zero_iff.2 hab))
      linear_combination det_plucker a b x y - det a x * h₂ + det b x * h₁
    exact Prod.ext (key _ _ h.1 h.2.1) (key _ _ h.2.2.1 h.2.2.2)

/-- Every chord that is no Farey edge crosses one: the tessellation is maximal. -/
theorem exists_crosses (hab : a ≠ b) (h : ¬IsEdge a b) :
    ∃ c d, IsEdge c d ∧ Crosses a b c d := by
  have hD : det a b ≠ 0 := det_ne_zero_iff.2 hab
  obtain ⟨x, y, hxy⟩ := a.coprime
  -- The vector `u = (-y, x)` has determinant one with that of `a`.
  set α := x * b.num + y * b.den with hα
  set D := det a b with hDdef
  set q := α / D
  set r := α % D
  have hqr : D * q + r = α := Int.mul_ediv_add_emod α D
  have hr₀ : 0 ≤ r := Int.emod_nonneg α hD
  have hr : r < |D| := Int.emod_lt_abs α hD
  have hr₁ : r ≠ 0 := by
    intro h₀
    have hn : b.num = a.num * α - y * D := by
      rw [hα, hDdef, det]; linear_combination -b.num * hxy
    have hd : b.den = a.den * α + x * D := by
      rw [hα, hDdef, det]; linear_combination -b.den * hxy
    have hu : IsUnit D := b.coprime.isUnit_of_dvd' (by
      rw [hn, ← hqr, h₀]; exact ⟨a.num * q - y, by ring⟩) (by
      rw [hd, ← hqr, h₀]; exact ⟨a.den * q + x, by ring⟩)
    exact h (Int.isUnit_iff.1 hu)
  have hc : ∀ k : ℤ, IsCoprime (k * a.num - y) (k * a.den + x) := fun k =>
    ⟨-a.den, a.num, by linear_combination hxy⟩
  -- The neighbours of `a` are the vectors `k a + u`.
  have hdet : ∀ k, ∃ e : ℤ, e * e = 1 ∧ det a (ofVec _ _ (hc k)) = e ∧
      det b (ofVec _ _ (hc k)) = e * (α - D * k) ∧
      (ofVec _ _ (hc k)).num = e * (k * a.num - y) ∧
      (ofVec _ _ (hc k)).den = e * (k * a.den + x) := by
    intro k
    obtain ⟨e, he, hn, hd⟩ := exists_ofVec _ _ (hc k)
    refine ⟨e, he, ?_, ?_, hn, hd⟩
    · simp only [det, hn, hd]; linear_combination e * hxy
    · simp only [hα, hDdef, det, hn, hd]; ring
  set k' := if 0 < D then q + 1 else q - 1 with hk'
  obtain ⟨e, he, h₁, h₂, hn, hd⟩ := hdet q
  obtain ⟨f, hf, h₁', h₂', hn', hd'⟩ := hdet k'
  refine ⟨ofVec _ _ (hc q), ofVec _ _ (hc k'), ?_, ?_⟩
  · have : det (ofVec _ _ (hc q)) (ofVec _ _ (hc k')) = e * f * (q - k') := by
      simp only [det, hn, hd, hn', hd']; linear_combination e * f * (q - k') * hxy
    unfold IsEdge
    rw [this, hk']
    rcases Int.eq_one_or_neg_one_of_mul_eq_one he with rfl | rfl <;>
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hf with rfl | rfl <;> split <;> simp
  · unfold Crosses
    rw [h₁, h₂, h₁', h₂']
    have hlt : (α - D * q) * (α - D * k') < 0 := by
      rw [show α - D * q = r by linarith]
      refine mul_neg_of_pos_of_neg (lt_of_le_of_ne hr₀ (Ne.symm hr₁)) ?_
      rw [hk']
      split
      next hpos => rw [abs_of_pos hpos] at hr; linarith
      next hneg => rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hneg) hD)] at hr; linarith
    calc e * f * (e * (α - D * q) * (f * (α - D * k'))) =
        (e * e) * (f * f) * ((α - D * q) * (α - D * k')) := by ring
      _ < 0 := by rw [he, hf]; linarith

end FareyCusp

end Canon

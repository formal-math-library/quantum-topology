/-
Signed Gauss data read off the vertical projection of a family of closed space curves.
-/
import Canon.Lemmas.Reidemeister.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.SetTheory.Cardinal.Finite
import Canon.Lemmas.Reidemeister.Periodic

/-!
# Reading the crossings off a family of closed curves

A family of closed curves in `ℝ³` is given by maps `γ i : ℝ → ℝ³`, the `i`-th one being read
modulo its period `T i`.  Seen from above, the curves may pass over each other; the places where
this happens are recorded by *signed Gauss data*: a type `C` of crossings, for every crossing its
over passage and its under passage (the two parameter points `pt c true` and `pt c false`), the
sign of the crossing, the passage that follows each passage along its curve, and the number of
curves without passages.

The same relation serves smooth links and closed polygons (through a piecewise linear
parametrisation), so that the data of a link and of a polygon inscribed in it can be compared.

* `Reidemeister.SamePoint`: two parameter points are the same point of the circles.
* `Reidemeister.SameShadowAt`: two parameter points lie above each other.
* `Reidemeister.turn`: the determinant of the horizontal velocities at two parameter points.
* `Reidemeister.IsNextPassage`: one passage is the first one met after another.
* `Reidemeister.GaussReadOff`: the data `(C, pt, sgn, nxt, loops)` are read off the curves.

The main results are `Reidemeister.GaussReadOff.transfer` (two families whose crossings
correspond, with the same heights, signs and order along the curves, have the same data),
`Reidemeister.GaussReadOff.exists_of_labelling` (a labelling of the double points by finitely
many crossings determines the data) and `Reidemeister.GaussReadOff.exists_equiv` (the data read
off one family are unique up to relabelling the crossings).
-/

namespace Reidemeister

variable {κ : Type*}

/-- The parameter points `x = (i, s)` and `y = (j, t)` are the same point of the circles: they lie
on the same circle, and `t` differs from `s` by a multiple of the period `T i` of that circle. -/
def SamePoint (T : κ → ℝ) (x y : κ × ℝ) : Prop :=
  x.1 = y.1 ∧ ∃ k : ℤ, y.2 = x.2 + k * T x.1

/-- The points of the curves at the parameter points `x` and `y` lie above each other: they have
the same first two coordinates. -/
def SameShadowAt (γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)) (x y : κ × ℝ) : Prop :=
  γ x.1 x.2 0 = γ y.1 y.2 0 ∧ γ x.1 x.2 1 = γ y.1 y.2 1

/-- The determinant of the horizontal parts of the velocities of the curves at the parameter
points `x` and `y`; it is positive when, seen from above, the curve through `y` crosses the curve
through `x` from right to left. -/
noncomputable def turn (γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)) (x y : κ × ℝ) : ℝ :=
  deriv (γ x.1) x.2 0 * deriv (γ y.1) y.2 1 - deriv (γ x.1) x.2 1 * deriv (γ y.1) y.2 0

/-- Among the parameter points `p q`, indexed by `q : Q`, the point `p b` is the first one met
after `p a` when the parameter increases along the circle of `p a`: it lies on the same circle,
one of its copies modulo the period lies after `p a` and not after the next copy of `p a`, and
no copy of any of the points lies strictly in between.  When `p a` is the only point on its
circle, it is its own successor. -/
def IsNextPassage {Q : Type*} (T : κ → ℝ) (p : Q → κ × ℝ) (a b : Q) : Prop :=
  (p b).1 = (p a).1 ∧ ∃ k : ℤ, (p a).2 < (p b).2 + k * T (p a).1 ∧
    (p b).2 + k * T (p a).1 ≤ (p a).2 + T (p a).1 ∧
    ∀ (c : Q) (l : ℤ), (p c).1 = (p a).1 →
      ¬ ((p a).2 < (p c).2 + l * T (p a).1 ∧ (p c).2 + l * T (p a).1 < (p b).2 + k * T (p a).1)

/-- The signed Gauss data `(C, pt, sgn, nxt, loops)` are read off the vertical projection of the
closed curves `γ i`, of periods `T i`.

* `pt c true` and `pt c false` are the parameter points of the over passage and of the under
  passage through the crossing `c`: they lie above each other, the first one higher.
* Different passages are different points of the circles, and every pair of different points of
  the circles that lie above each other is the pair of passages of some crossing.  In particular
  no three points of the curves lie above each other.
* At every crossing the horizontal velocities of the two passages are independent, and `sgn c`
  tells whether the under passage crosses the over passage from right to left.
* `nxt q` is the passage met first after the passage `q` along its curve.
* `loops` is the number of curves without passages. -/
structure GaussReadOff (T : κ → ℝ) (γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)) {C : Type*}
    (pt : C → Bool → κ × ℝ) (sgn : C → Bool) (nxt : C × Bool → C × Bool) (loops : ℕ) : Prop where
  /-- The two passages of a crossing lie above each other. -/
  shadow : ∀ c, SameShadowAt γ (pt c true) (pt c false)
  /-- The over passage is the higher one. -/
  height : ∀ c, γ (pt c false).1 (pt c false).2 2 < γ (pt c true).1 (pt c true).2 2
  /-- Different passages are different points of the circles. -/
  inj : ∀ c b c' b', SamePoint T (pt c b) (pt c' b') → c = c' ∧ b = b'
  /-- Every double point of the projection is a crossing. -/
  complete : ∀ x y, SameShadowAt γ x y → ¬ SamePoint T x y →
    ∃ c b, SamePoint T (pt c b) x ∧ SamePoint T (pt c (!b)) y
  /-- The two passages of a crossing are transversal in projection. -/
  turn_ne : ∀ c, turn γ (pt c true) (pt c false) ≠ 0
  /-- The sign of a crossing. -/
  sgn_iff : ∀ c, sgn c = true ↔ 0 < turn γ (pt c true) (pt c false)
  /-- The successor of a passage is the next passage along its curve. -/
  next : ∀ q : C × Bool, IsNextPassage T (fun q : C × Bool => pt q.1 q.2) q (nxt q)
  /-- The number of curves without passages. -/
  loops_eq : loops = Nat.card {i : κ // ∀ c b, (pt c b).1 ≠ i}

theorem SamePoint.refl (T : κ → ℝ) (x : κ × ℝ) : SamePoint T x x :=
  ⟨rfl, 0, by simp⟩

theorem SamePoint.symm {T : κ → ℝ} {x y : κ × ℝ} (h : SamePoint T x y) : SamePoint T y x := by
  obtain ⟨h1, k, hk⟩ := h
  refine ⟨h1.symm, -k, ?_⟩
  rw [← h1, hk]
  push_cast
  ring

theorem SamePoint.trans {T : κ → ℝ} {x y z : κ × ℝ} (h : SamePoint T x y) (h' : SamePoint T y z) :
    SamePoint T x z := by
  obtain ⟨h1, k, hk⟩ := h
  obtain ⟨h2, l, hl⟩ := h'
  refine ⟨h1.trans h2, k + l, ?_⟩
  rw [hl, hk, ← h1]
  push_cast
  ring

theorem SameShadowAt.symm {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {x y : κ × ℝ}
    (h : SameShadowAt γ x y) : SameShadowAt γ y x :=
  ⟨h.1.symm, h.2.symm⟩

theorem SameShadowAt.trans {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {x y z : κ × ℝ}
    (h : SameShadowAt γ x y) (h' : SameShadowAt γ y z) : SameShadowAt γ x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- A periodic curve takes the same value at parameter points that are the same point of the
circles. -/
theorem SamePoint.apply_eq {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, Function.Periodic (γ i) (T i)) {x y : κ × ℝ} (h : SamePoint T x y) :
    γ x.1 x.2 = γ y.1 y.2 := by
  obtain ⟨h1, k, hk⟩ := h
  rw [← h1, hk]
  exact ((hγ x.1).int_mul k x.2).symm

/-- The velocity of a periodic curve is the same at parameter points that are the same point of
the circles. -/
theorem SamePoint.deriv_eq {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, Function.Periodic (γ i) (T i)) {x y : κ × ℝ} (h : SamePoint T x y) :
    deriv (γ x.1) x.2 = deriv (γ y.1) y.2 := by
  obtain ⟨h1, k, hk⟩ := h
  rw [← h1, hk]
  exact ((periodic_deriv (hγ x.1)).int_mul k x.2).symm

/-- The determinant of the horizontal velocities does not depend on the real numbers chosen to
represent the points of the circles. -/
theorem turn_congr {T : κ → ℝ} {γ : κ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, Function.Periodic (γ i) (T i)) {x x' y y' : κ × ℝ} (hx : SamePoint T x x')
    (hy : SamePoint T y y') : turn γ x y = turn γ x' y' := by
  unfold turn
  rw [hx.deriv_eq hγ, hy.deriv_eq hγ]

/-- If `s'` and `t'` are within `δ` of `s` and `t`, and `s` is further than `2 * δ` from
`t + c`, then `s` and `s'` lie on the same side of `t + c` and `t' + c` respectively. -/
theorem lt_add_iff_of_close {δ s t s' t' c : ℝ} (hs : |s' - s| ≤ δ) (ht : |t' - t| ≤ δ)
    (hsep : 2 * δ < |s - (t + c)|) : s < t + c ↔ s' < t' + c := by
  have hs' := abs_le.1 hs
  have ht' := abs_le.1 ht
  constructor
  · intro h
    rw [abs_of_neg (by linarith)] at hsep
    linarith
  · intro h
    by_contra hcon
    rw [abs_of_nonneg (by linarith)] at hsep
    linarith

/-- Being the next passage does not depend on the real numbers chosen to represent the points
of the circles. -/
theorem IsNextPassage.congr {Q : Type*} {T : κ → ℝ} {p p' : Q → κ × ℝ}
    (hp : ∀ q, SamePoint T (p q) (p' q)) {a b : Q} (h : IsNextPassage T p a b) :
    IsNextPassage T p' a b := by
  obtain ⟨h1, k, h2, h3, h4⟩ := h
  obtain ⟨ha1, ma, ha⟩ := hp a
  obtain ⟨hb1, mb, hb⟩ := hp b
  have hba : (p b).1 = (p a).1 := h1
  refine ⟨by rw [← ha1, ← hb1, h1], k + ma - mb, ?_, ?_, ?_⟩
  · rw [ha, hb, ← ha1, hba]
    push_cast
    linarith
  · rw [ha, hb, ← ha1, hba]
    push_cast
    linarith
  · intro c l hc
    obtain ⟨hc1, mc, hcm⟩ := hp c
    have hca : (p c).1 = (p a).1 := by rw [hc1, hc, ha1]
    have := h4 c (l + mc - ma) hca
    rw [ha, hb, hcm, ← ha1, hba, hca]
    intro hcon
    apply this
    push_cast at hcon ⊢
    constructor <;> linarith [hcon.1, hcon.2]

/-- A passage has at most one next passage, provided different indices give different points of
the circles. -/
theorem IsNextPassage.unique {Q : Type*} {T : κ → ℝ} {p : Q → κ × ℝ}
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q') {a b b' : Q}
    (h : IsNextPassage T p a b) (h' : IsNextPassage T p a b') : b = b' := by
  obtain ⟨h1, k, h2, h3, h4⟩ := h
  obtain ⟨h1', k', h2', h3', h4'⟩ := h'
  apply hinj
  refine ⟨h1.trans h1'.symm, k - k', ?_⟩
  have e1 : ¬ (p b').2 + k' * T (p a).1 < (p b).2 + k * T (p a).1 :=
    fun hlt => h4 b' k' h1' ⟨h2', hlt⟩
  have e2 : ¬ (p b).2 + k * T (p a).1 < (p b').2 + k' * T (p a).1 :=
    fun hlt => h4' b k h1 ⟨h2, hlt⟩
  rw [h1]
  push_cast
  linarith [not_lt.1 e1, not_lt.1 e2]

/-- A passage is the next passage of at most one passage, provided different indices give
different points of the circles. -/
theorem IsNextPassage.unique_left {Q : Type*} {T : κ → ℝ} {p : Q → κ × ℝ}
    (hinj : ∀ q q', SamePoint T (p q) (p q') → q = q') {a a' b : Q}
    (h : IsNextPassage T p a b) (h' : IsNextPassage T p a' b) : a = a' := by
  obtain ⟨h1, k, h2, h3, h4⟩ := h
  obtain ⟨h1', k', h2', h3', h4'⟩ := h'
  have haa : (p a').1 = (p a).1 := h1'.symm.trans h1
  apply hinj
  refine ⟨haa.symm, k' - k, ?_⟩
  rw [haa] at h2' h3' h4'
  have e1 : ¬ (p a).2 < (p a').2 + (k - k' : ℤ) * T (p a).1 := by
    intro hlt
    refine h4 a' (k - k') haa ⟨hlt, ?_⟩
    push_cast
    linarith
  have e2 : ¬ (p a').2 < (p a).2 + (k' - k : ℤ) * T (p a).1 := by
    intro hlt
    refine h4' a (k' - k) rfl ⟨hlt, ?_⟩
    push_cast
    linarith
  push_cast at e1 e2 ⊢
  linarith [not_lt.1 e1, not_lt.1 e2]

/-- Among finitely many points of the circles every point has a next one: the point whose first
copy after it comes first.  The circle of the given point must have positive length. -/
theorem exists_isNextPassage {Q : Type*} [Finite Q] {T : κ → ℝ} (p : Q → κ × ℝ) (a : Q)
    (hT : 0 < T (p a).1) : ∃ b, IsNextPassage T p a b := by
  -- the first copy of a point after `p a`
  let lift : Q → ℝ := fun c => (p c).2 + (⌊((p a).2 - (p c).2) / T (p a).1⌋ + 1 : ℤ) * T (p a).1
  have hlift1 : ∀ c, (p a).2 < lift c := by
    intro c
    have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (((p a).2 - (p c).2) / T (p a).1))
    simp only [lift]
    push_cast
    linarith
  have hlift2 : ∀ c, lift c ≤ (p a).2 + T (p a).1 := by
    intro c
    have h1 := (le_div_iff₀ hT).1 (Int.floor_le (((p a).2 - (p c).2) / T (p a).1))
    simp only [lift]
    push_cast
    linarith
  have hmin : ∀ (c : Q) (l : ℤ), (p a).2 < (p c).2 + l * T (p a).1 →
      lift c ≤ (p c).2 + l * T (p a).1 := by
    intro c l hl
    have h1 : ((p a).2 - (p c).2) / T (p a).1 < l := by
      rw [div_lt_iff₀ hT]
      linarith
    have h2 : ⌊((p a).2 - (p c).2) / T (p a).1⌋ + 1 ≤ l := Int.floor_lt.2 h1
    have h3 : ((⌊((p a).2 - (p c).2) / T (p a).1⌋ + 1 : ℤ) : ℝ) ≤ l := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_right h3 hT.le
    simp only [lift]
    linarith
  obtain ⟨b, hbS, hb⟩ := Set.exists_min_image {c | (p c).1 = (p a).1} lift (Set.toFinite _)
    ⟨a, rfl⟩
  refine ⟨b, hbS, ⌊((p a).2 - (p b).2) / T (p a).1⌋ + 1, hlift1 b, hlift2 b, fun c l hc hcon => ?_⟩
  have h1 := hmin c l hcon.1
  have h2 := hb c hc
  have h3 : lift b = (p b).2 + (⌊((p a).2 - (p b).2) / T (p a).1⌋ + 1 : ℤ) * T (p a).1 := rfl
  linarith [hcon.2]

namespace GaussReadOff

variable {T T' : κ → ℝ} {γ γ' : κ → ℝ → EuclideanSpace ℝ (Fin 3)} {C : Type*}
  {pt pt' : C → Bool → κ × ℝ} {sgn : C → Bool} {nxt : C × Bool → C × Bool} {loops : ℕ}

/-- Different passages are different points of the circles. -/
theorem inj' (h : GaussReadOff T γ pt sgn nxt loops) (q q' : C × Bool)
    (hq : SamePoint T (pt q.1 q.2) (pt q'.1 q'.2)) : q = q' :=
  Prod.ext (h.inj _ _ _ _ hq).1 (h.inj _ _ _ _ hq).2

/-- The successor map of the passages is injective. -/
theorem nxt_injective (h : GaussReadOff T γ pt sgn nxt loops) : Function.Injective nxt := by
  intro q q' hqq
  have h1 := h.next q
  have h2 := h.next q'
  rw [← hqq] at h2
  exact IsNextPassage.unique_left h.inj' h1 h2

/-- The successor map of the passages of finitely many crossings is a permutation. -/
theorem nxt_bijective [Finite C] (h : GaussReadOff T γ pt sgn nxt loops) :
    Function.Bijective nxt :=
  Finite.injective_iff_bijective.1 h.nxt_injective

/-- **Transfer of Gauss data.**  Let the data `(C, pt, sgn, nxt, loops)` be read off the curves
`γ`, and let `pt'` label the double points of the projection of a second family `γ'` by the same
crossings, on the same circles, with the same heights and signs.  If the order of the passages
along the circles is the same for both families, that is, if for any two passages and any number
of full turns the first passage lies before the shifted second one for `γ` exactly when it does
for `γ'`, then the same data are read off `γ'` through `pt'`. -/
theorem transfer (h : GaussReadOff T γ pt sgn nxt loops)
    (hcomp : ∀ c b, (pt' c b).1 = (pt c b).1)
    (hshadow : ∀ c, SameShadowAt γ' (pt' c true) (pt' c false))
    (hheight : ∀ c, γ' (pt' c false).1 (pt' c false).2 2 < γ' (pt' c true).1 (pt' c true).2 2)
    (hcomplete : ∀ x y, SameShadowAt γ' x y → ¬ SamePoint T' x y →
      ∃ c b, SamePoint T' (pt' c b) x ∧ SamePoint T' (pt' c (!b)) y)
    (hturn : ∀ c, turn γ' (pt' c true) (pt' c false) ≠ 0)
    (hsgn : ∀ c, 0 < turn γ (pt c true) (pt c false) ↔ 0 < turn γ' (pt' c true) (pt' c false))
    (hord : ∀ (q q' : C × Bool) (k : ℤ), (pt q'.1 q'.2).1 = (pt q.1 q.2).1 →
      ((pt q.1 q.2).2 < (pt q'.1 q'.2).2 + k * T (pt q.1 q.2).1 ↔
        (pt' q.1 q.2).2 < (pt' q'.1 q'.2).2 + k * T' (pt q.1 q.2).1)) :
    GaussReadOff T' γ' pt' sgn nxt loops where
  shadow := hshadow
  height := hheight
  inj c b c' b' hs := by
    obtain ⟨h1, k, hk⟩ := hs
    have h1' : (pt c' b').1 = (pt c b).1 := by rw [← hcomp, ← hcomp, h1]
    have e1 := hord (c, b) (c', b') (-k) h1'
    have e2 := hord (c', b') (c, b) k h1'.symm
    simp only at e1 e2
    rw [h1'] at e2
    rw [hcomp c b] at hk
    have n1 : ¬ (pt' c b).2 < (pt' c' b').2 + (-k : ℤ) * T' (pt c b).1 := by
      rw [hk]; push_cast; linarith
    have n2 : ¬ (pt' c' b').2 < (pt' c b).2 + (k : ℤ) * T' (pt c b).1 := by
      rw [hk]; linarith
    have m1 := not_lt.1 (mt e1.1 n1)
    have m2 := not_lt.1 (mt e2.1 n2)
    refine h.inj c b c' b' ⟨h1'.symm, k, ?_⟩
    push_cast at m1
    linarith
  complete := hcomplete
  turn_ne := hturn
  sgn_iff c := (h.sgn_iff c).trans (hsgn c)
  next q := by
    obtain ⟨h1, k, h2, h3, h4⟩ := h.next q
    simp only at h1 h2 h3 h4
    refine ⟨by simp only [hcomp]; exact h1, k, ?_, ?_, ?_⟩
    · simp only [hcomp]
      exact (hord q (nxt q) k h1).1 h2
    · simp only [hcomp]
      have e := hord q (nxt q) (k - 1) h1
      have n : ¬ (pt q.1 q.2).2 <
          (pt (nxt q).1 (nxt q).2).2 + ((k - 1 : ℤ) : ℝ) * T (pt q.1 q.2).1 := by
        push_cast; linarith
      have := not_lt.1 (mt e.2 n)
      push_cast at this
      linarith
    · intro c l hc hcon
      simp only [hcomp] at hc hcon
      refine h4 c l hc ⟨(hord q c l hc).2 hcon.1, ?_⟩
      have e := hord c (nxt q) (k - l) (h1.trans hc.symm)
      rw [hc] at e
      have : (pt c.1 c.2).2 <
          (pt (nxt q).1 (nxt q).2).2 + ((k - l : ℤ) : ℝ) * T (pt q.1 q.2).1 := by
        refine e.2 ?_
        push_cast
        linarith [hcon.2]
      push_cast at this
      linarith
  loops_eq := by
    rw [h.loops_eq]
    simp only [hcomp]

/-- **Transfer of Gauss data to a nearby family.**  Let the data `(C, pt, sgn, nxt, loops)` be
read off the curves `γ`, and let `pt'` label the double points of the projection of a second
family `γ'` with the same periods by the same crossings, with the same heights and signs, each
passage of `γ'` lying on the same circle as the corresponding passage of `γ`, at a parameter
within `δ` of it.  If different passages of `γ`, and different copies of one passage, are more
than `2 * δ` apart, then the same data are read off `γ'` through `pt'`. -/
theorem transfer_of_close (h : GaussReadOff T γ pt sgn nxt loops) {δ : ℝ}
    (hcomp : ∀ c b, (pt' c b).1 = (pt c b).1)
    (hclose : ∀ c b, |(pt' c b).2 - (pt c b).2| ≤ δ)
    (hsep : ∀ (q q' : C × Bool) (k : ℤ), (pt q'.1 q'.2).1 = (pt q.1 q.2).1 → (q ≠ q' ∨ k ≠ 0) →
      2 * δ < |(pt q.1 q.2).2 - ((pt q'.1 q'.2).2 + k * T (pt q.1 q.2).1)|)
    (hshadow : ∀ c, SameShadowAt γ' (pt' c true) (pt' c false))
    (hheight : ∀ c, γ' (pt' c false).1 (pt' c false).2 2 < γ' (pt' c true).1 (pt' c true).2 2)
    (hcomplete : ∀ x y, SameShadowAt γ' x y → ¬ SamePoint T x y →
      ∃ c b, SamePoint T (pt' c b) x ∧ SamePoint T (pt' c (!b)) y)
    (hturn : ∀ c, turn γ' (pt' c true) (pt' c false) ≠ 0)
    (hsgn : ∀ c, 0 < turn γ (pt c true) (pt c false) ↔ 0 < turn γ' (pt' c true) (pt' c false)) :
    GaussReadOff T γ' pt' sgn nxt loops := by
  refine h.transfer hcomp hshadow hheight hcomplete hturn hsgn fun q q' k hq => ?_
  by_cases hqk : q = q' ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hqk
    simp
  · refine lt_add_iff_of_close (hclose _ _) (hclose _ _) (hsep q q' k hq ?_)
    by_contra hcon
    exact hqk ⟨not_not.1 fun h1 => hcon (Or.inl h1), not_not.1 fun h1 => hcon (Or.inr h1)⟩

/-- **Existence of Gauss data.**  A labelling `pt` of the double points of the projection of a
family of closed curves of positive periods by finitely many crossings, with the higher passage
first and transversal passages at every crossing, extends to Gauss data read off the curves: the
signs, the successor map and the number of curves without passages are determined by it. -/
theorem exists_of_labelling [Finite C] (hT : ∀ i, 0 < T i)
    (hshadow : ∀ c, SameShadowAt γ (pt c true) (pt c false))
    (hheight : ∀ c, γ (pt c false).1 (pt c false).2 2 < γ (pt c true).1 (pt c true).2 2)
    (hinj : ∀ c b c' b', SamePoint T (pt c b) (pt c' b') → c = c' ∧ b = b')
    (hcomplete : ∀ x y, SameShadowAt γ x y → ¬ SamePoint T x y →
      ∃ c b, SamePoint T (pt c b) x ∧ SamePoint T (pt c (!b)) y)
    (hturn : ∀ c, turn γ (pt c true) (pt c false) ≠ 0) :
    ∃ (sgn : C → Bool) (nxt : C × Bool → C × Bool) (loops : ℕ),
      GaussReadOff T γ pt sgn nxt loops := by
  classical
  have hnext : ∀ q : C × Bool, ∃ q', IsNextPassage T (fun q : C × Bool => pt q.1 q.2) q q' :=
    fun q => exists_isNextPassage _ q (hT _)
  choose nxt hnxt using hnext
  exact ⟨fun c => decide (0 < turn γ (pt c true) (pt c false)), nxt, _,
    ⟨hshadow, hheight, hinj, hcomplete, hturn, fun c => by simp, hnxt, rfl⟩⟩

/-- Every crossing of data read off a family of periodic curves is a crossing of any other data
read off the same family, with the same over passage and the same under passage. -/
theorem exists_samePoint {C' : Type*} {pt₂ : C' → Bool → κ × ℝ} {sgn₂ : C' → Bool}
    {nxt₂ : C' × Bool → C' × Bool} {loops₂ : ℕ} (hγ : ∀ i, Function.Periodic (γ i) (T i))
    (h : GaussReadOff T γ pt sgn nxt loops) (h₂ : GaussReadOff T γ pt₂ sgn₂ nxt₂ loops₂) (c : C) :
    ∃ c', ∀ b, SamePoint T (pt c b) (pt₂ c' b) := by
  have hne : ¬ SamePoint T (pt c true) (pt c false) := fun hs => by
    simpa using (h.inj _ _ _ _ hs).2
  obtain ⟨c', b, hb1, hb2⟩ := h₂.complete _ _ (h.shadow c) hne
  refine ⟨c', ?_⟩
  cases b
  · exfalso
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hb1.apply_eq hγ)
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hb2.apply_eq hγ)
    simp only [Bool.not_false] at e1 e2
    linarith [h.height c, h₂.height c']
  · intro b
    cases b
    · exact hb2.symm
    · exact hb1.symm

/-- **Uniqueness of Gauss data.**  Two sets of data read off the same family of periodic curves
differ by a relabelling of the crossings: there is a bijection of the crossings under which the
passages are the same points of the circles, and which respects the signs and the successor
maps; the numbers of curves without passages agree. -/
theorem exists_equiv {C' : Type*} {pt₂ : C' → Bool → κ × ℝ} {sgn₂ : C' → Bool}
    {nxt₂ : C' × Bool → C' × Bool} {loops₂ : ℕ} (hγ : ∀ i, Function.Periodic (γ i) (T i))
    (h : GaussReadOff T γ pt sgn nxt loops) (h₂ : GaussReadOff T γ pt₂ sgn₂ nxt₂ loops₂) :
    ∃ e : C ≃ C', (∀ c b, SamePoint T (pt c b) (pt₂ (e c) b)) ∧ (∀ c, sgn₂ (e c) = sgn c) ∧
      (∀ q : C × Bool, nxt₂ (e q.1, q.2) = (e (nxt q).1, (nxt q).2)) ∧ loops₂ = loops := by
  choose e he using h.exists_samePoint hγ h₂
  choose f hf using h₂.exists_samePoint hγ h
  have hfe : ∀ c, f (e c) = c := fun c =>
    (h.inj _ true _ true ((hf (e c) true).symm.trans (he c true).symm)).1
  have hef : ∀ c, e (f c) = c := fun c =>
    (h₂.inj _ true _ true ((he (f c) true).symm.trans (hf c true).symm)).1
  refine ⟨⟨e, f, hfe, hef⟩, he, fun c => ?_, fun q => ?_, ?_⟩
  · have ht : turn γ (pt c true) (pt c false) = turn γ (pt₂ (e c) true) (pt₂ (e c) false) :=
      turn_congr hγ (he c true) (he c false)
    have h1 := h.sgn_iff c
    have h2 := h₂.sgn_iff (e c)
    rw [← ht] at h2
    exact Bool.eq_iff_iff.2 (h2.trans h1.symm)
  · -- both sides are the next passage after `e q` for the second labelling
    have h1 : IsNextPassage T (fun q : C' × Bool => pt₂ q.1 q.2) (e q.1, q.2) (nxt₂ (e q.1, q.2)) :=
      h₂.next _
    have h2 : IsNextPassage T (fun q : C × Bool => pt₂ (e q.1) q.2) q (nxt q) :=
      IsNextPassage.congr (fun q : C × Bool => he q.1 q.2) (h.next q)
    have h3 : IsNextPassage T (fun q : C' × Bool => pt₂ q.1 q.2) (e q.1, q.2)
        (e (nxt q).1, (nxt q).2) := by
      obtain ⟨a1, k, a2, a3, a4⟩ := h2
      refine ⟨a1, k, a2, a3, fun c l hc => ?_⟩
      have := a4 (f c.1, c.2) l
      simp only [hef] at this
      exact this hc
    exact IsNextPassage.unique h₂.inj' h1 h3
  · rw [h.loops_eq, h₂.loops_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi c b hc => ?_, fun hi c b hc => ?_⟩)
    · exact hi (e c) b ((he c b).1.symm.trans hc)
    · exact hi (f c) b ((hf c b).1.symm.trans hc)

end GaussReadOff

end Reidemeister

/-
The cores of a finger are a graph over the level of its planar chart.
-/
import Canon.Lemmas.Skein.Fibred.FingerCores
import Canon.Lemmas.Skein.TwoStrand.CoresModel
import Canon.Lemmas.Skein.TwoStrand.SmoothAbsScale

/-!
# The finger is a graph over the level of its planar chart

A finger is a band which runs along three parallel lines `far`, `inn`, `out` and turns back
twice: between `far` and `inn` (zone `B`) and between `out` and `inn` (zone `A`).  In unwrapped
coordinates `(y, X, W)` its centre line is the set `Skein.Fibred.fingerCores`: pieces of the
three lines and the centre lines of the turn-backs (`Skein.TwoStrand.turnBackCores`) in two
tilted planes.

The main result is pure calculus: a function `Λ` of `(y, X)` with the sign pattern of the planar
chart of the finger (`Skein.Fibred.exists_fingerChart`) is injective on the centre line, takes
there only values which it takes on the line `far`, and has nonzero derivative along every
immersed curve which stays on the centre line.  So the centre line is a graph over `Λ`.

The proof has two parts.  The centre line is a chain of arcs along each of which `Λ` is
strictly monotone: pieces of the lines, and for every half of a turn-back its two legs and its
tip.  And near each of its points the centre line lies in the zero set of one equation
`legCentre (y - y₀) = μ smoothAbs (5 (X - X₀) / (3 μ))`, whose gradient is not parallel to that
of `Λ`.

## Main definitions

* `Skein.Fibred.IsRisingArc`: a set on which a function is injective, with its least and its
  greatest value at two given points.
* `Skein.Fibred.halfTurn`: one half of the centre line of a turn-back, in the picture.
* `Skein.Fibred.IsCapSign`: the sign pattern of a function on the rectangle of a half
  turn-back.
* `Skein.Fibred.turnLocus`: the zero set of the equation of a turn-back.
* `Skein.Fibred.IsFingerLevel`: the sign pattern of the level of the planar chart.

## Main statements

* `Skein.Fibred.isRisingArc_halfTurn`: a function with the sign pattern of a half turn-back
  rises along its centre line.
* `Skein.Fibred.IsCapSign.transversal`, `Skein.Fibred.line_transversal`: its gradient is not
  parallel to the gradient of the equation of the turn-back.
* `Skein.Fibred.deriv_comp_ne_zero_of_turnLocus`: a function with this property has nonzero
  derivative along the immersed curves on the zero set.
* `Skein.Fibred.fingerCores_injOn_and_deriv`: the finger is a graph over the level.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Skein.Fibred

open TwoStrand

/-! ### Arcs along which a function rises -/

/-- The set `S` is an arc from `a` to `b` along which `f` rises: `f` is injective on `S` and
takes on `S` its least value at `a` and its greatest value at `b`. -/
structure IsRisingArc {α : Type*} (f : α → ℝ) (S : Set α) (a b : α) : Prop where
  /-- The arc contains its lower end. -/
  left_mem : a ∈ S
  /-- The arc contains its upper end. -/
  right_mem : b ∈ S
  /-- The function is injective on the arc. -/
  injOn : InjOn f S
  /-- The values of the function on the arc lie between its values at the ends. -/
  le : ∀ p ∈ S, f a ≤ f p ∧ f p ≤ f b

namespace IsRisingArc

variable {α : Type*} {f : α → ℝ} {S T : Set α} {a b c : α}

/-- Two rising arcs with a common end form a rising arc. -/
theorem union (h : IsRisingArc f S a b) (h' : IsRisingArc f T b c) :
    IsRisingArc f (S ∪ T) a c := by
  have key : ∀ p ∈ S, ∀ q ∈ T, f p = f q → p = q := fun p hp q hq hpq => by
    have h1 : f p = f b := le_antisymm (h.le p hp).2 (hpq ▸ (h'.le q hq).1)
    have h2 : f q = f b := hpq ▸ h1
    rw [h.injOn hp h.right_mem h1, h'.injOn hq h'.left_mem h2]
  refine ⟨Or.inl h.left_mem, Or.inr h'.right_mem, ?_, ?_⟩
  · rintro p (hp | hp) q (hq | hq) hpq
    · exact h.injOn hp hq hpq
    · exact key p hp q hq hpq
    · exact (key q hq p hp hpq.symm).symm
    · exact h'.injOn hp hq hpq
  · rintro p (hp | hp)
    · exact ⟨(h.le p hp).1, (h.le p hp).2.trans (h'.le c h'.right_mem).1⟩
    · exact ⟨(h.le b h.right_mem).1.trans (h'.le p hp).1, (h'.le p hp).2⟩

/-- A rising arc with its ends rewritten. -/
theorem congr {a' b' : α} (h : IsRisingArc f S a b) (ha : a = a') (hb : b = b') :
    IsRisingArc f S a' b' :=
  ha ▸ hb ▸ h

/-- A subset of a rising arc which contains its ends is a rising arc. -/
theorem mono (h : IsRisingArc f S a b) (hT : T ⊆ S) (ha : a ∈ T) (hb : b ∈ T) :
    IsRisingArc f T a b :=
  ⟨ha, hb, h.injOn.mono hT, fun p hp => h.le p (hT hp)⟩

/-- An arc along which `-f` rises is a rising arc of `f` in the other direction. -/
theorem of_neg (h : IsRisingArc (fun p => -f p) S a b) : IsRisingArc f S b a :=
  ⟨h.right_mem, h.left_mem, fun p hp q hq hpq => h.injOn hp hq (by simp only [hpq]),
    fun p hp => ⟨by linarith [(h.le p hp).2], by linarith [(h.le p hp).1]⟩⟩

/-- The image of an interval under a map along which `f` is strictly increasing is a rising
arc. -/
theorem image_of_strictMonoOn {g : ℝ → α} {u v : ℝ} (huv : u ≤ v)
    (h : StrictMonoOn (fun r => f (g r)) (Icc u v)) : IsRisingArc f (g '' Icc u v) (g u) (g v) := by
  refine ⟨mem_image_of_mem g (left_mem_Icc.2 huv), mem_image_of_mem g (right_mem_Icc.2 huv),
    ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ hrr'
    rw [h.injOn hr hr' hrr']
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨h.monotoneOn (left_mem_Icc.2 huv) hr hr.1, h.monotoneOn hr (right_mem_Icc.2 huv) hr.2⟩

/-- The image of an interval under a map along which `f` is strictly decreasing is a rising arc
from the image of the upper end to the image of the lower end. -/
theorem image_of_strictAntiOn {g : ℝ → α} {u v : ℝ} (huv : u ≤ v)
    (h : StrictAntiOn (fun r => f (g r)) (Icc u v)) : IsRisingArc f (g '' Icc u v) (g v) (g u) := by
  refine ⟨mem_image_of_mem g (right_mem_Icc.2 huv), mem_image_of_mem g (left_mem_Icc.2 huv),
    ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ hrr'
    rw [h.injOn hr hr' hrr']
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨h.antitoneOn hr (right_mem_Icc.2 huv) hr.2, h.antitoneOn (left_mem_Icc.2 huv) hr hr.1⟩

end IsRisingArc

/-! ### Calculus along curves of the plane -/

/-- The derivative of a function of the plane along a curve. -/
theorem hasDerivAt_comp_prodMk {G : ℝ × ℝ → ℝ} {Y Z : ℝ → ℝ} {Y' Z' r : ℝ}
    (hG : DifferentiableAt ℝ G (Y r, Z r)) (hY : HasDerivAt Y Y' r) (hZ : HasDerivAt Z Z' r) :
    HasDerivAt (fun r => G (Y r, Z r))
      (Y' * fderiv ℝ G (Y r, Z r) (1, 0) + Z' * fderiv ℝ G (Y r, Z r) (0, 1)) r := by
  have h1 : HasDerivAt (fun r => (Y r, Z r)) (Y', Z') r := hY.prodMk hZ
  have h2 := hG.hasFDerivAt.comp_hasDerivAt r h1
  have e : fderiv ℝ G (Y r, Z r) (Y', Z') =
      Y' * fderiv ℝ G (Y r, Z r) (1, 0) + Z' * fderiv ℝ G (Y r, Z r) (0, 1) := by
    have e1 : ((Y', Z') : ℝ × ℝ) = Y' • ((1, 0) : ℝ × ℝ) + Z' • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [← e]
  exact h2

/-- A function with positive derivative on an interval is strictly increasing there. -/
theorem strictMonoOn_Icc_of_hasDerivAt_pos {f f' : ℝ → ℝ} {u v : ℝ}
    (h : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Icc u v, 0 < f' x) :
    StrictMonoOn f (Icc u v) :=
  strictMonoOn_of_deriv_pos (convex_Icc u v)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [(h x (interior_subset hx)).deriv]
      exact hpos x (interior_subset hx)

/-- A function with negative derivative on an interval is strictly decreasing there. -/
theorem strictAntiOn_Icc_of_hasDerivAt_neg {f f' : ℝ → ℝ} {u v : ℝ}
    (h : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Icc u v, f' x < 0) :
    StrictAntiOn f (Icc u v) :=
  strictAntiOn_of_deriv_neg (convex_Icc u v)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [(h x (interior_subset hx)).deriv]
      exact hneg x (interior_subset hx)

/-! ### The cores of the finger and their pieces -/

/-- One half of the centre line of a turn-back, in the picture: the points
`(y₀ + ε r, X₀ + 3 q / 5, W₀ + c q)` with `8 μ ≤ r ≤ δ` for which `(r, q)` lies on the centre
line `legCentre h μ r = μ smoothAbs (q / μ)` of the turn-backs.  Here `ε = 1` for the upper half
and `ε = -1` for the lower half. -/
def halfTurn (h μ δ y₀ X₀ W₀ c ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ r q : ℝ, 8 * μ ≤ r ∧ r ≤ δ ∧ legCentre h μ r = μ * smoothAbs (q / μ) ∧
    p 0 = y₀ + ε * r ∧ p 1 = X₀ + 3 / 5 * q ∧ p 2 = W₀ + c * q}

/-- The image of the centre lines of the turn-backs under an affine map of the picture is made
of an upper and a lower half. -/
theorem image_turnBackCores_subset {h μ δ : ℝ} (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    (y₀ X₀ W₀ c : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ turnBackCores h μ δ) :
    (0 < q 0 ∧ (!₂[y₀ + q 0, X₀ + 3 / 5 * q 1, W₀ + c * q 1] : EuclideanSpace ℝ (Fin 3)) ∈
        halfTurn h μ δ y₀ X₀ W₀ c 1) ∨
      (q 0 < 0 ∧ (!₂[y₀ + q 0, X₀ + 3 / 5 * q 1, W₀ + c * q 1] : EuclideanSpace ℝ (Fin 3)) ∈
        halfTurn h μ δ y₀ X₀ W₀ c (-1)) := by
  obtain ⟨-, h8, hδ, heq⟩ := (mem_turnBackCores_iff hμ hμh).1 hq
  rcases lt_or_ge 0 (q 0) with h0 | h0
  · rw [abs_of_pos h0] at h8 hδ heq
    exact Or.inl ⟨h0, q 0, q 1, h8, hδ, heq, by simp, rfl, rfl⟩
  · have h0' : q 0 < 0 := by
      rcases eq_or_lt_of_le h0 with h' | h'
      · rw [h', abs_zero] at h8
        linarith
      · exact h'
    rw [abs_of_neg h0'] at h8 hδ heq
    exact Or.inr ⟨h0', -q 0, q 1, h8, hδ, heq, by simp, rfl, rfl⟩

/-- The cores of the finger are made of seven pieces: pieces of the three lines and four halves
of turn-backs. -/
theorem mem_fingerCores_cases {s μ a P : ℝ} (hμ : 0 < μ) (hμs : 8 * μ ≤ 5 * s / 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ fingerCores s μ a P) :
    (p 1 = 3 * s ∧ p 2 = 0 ∧ 3 * a / 8 ≤ |p 0 - a / 2|) ∨
    (p 1 = 0 ∧ p 2 = 4 * s ∧ 3 * a / 8 ≤ |p 0 - a / 2| ∧ -(a / 8) ≤ p 0 ∧
      p 0 ≤ P - 7 * a / 8) ∨
    (p 1 = -(3 * s) ∧ p 2 = 0 ∧ -(a / 8) ≤ p 0 ∧ p 0 ≤ P - 7 * a / 8) ∨
    p ∈ halfTurn (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) 1 ∨
    p ∈ halfTurn (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) (-1) ∨
    p ∈ halfTurn (5 * s / 2) μ (3 * a / 8) (-(a / 2)) (-(3 * s / 2)) (2 * s) (4 / 5) 1 ∨
    p ∈ halfTurn (5 * s / 2) μ (3 * a / 8) (P - a / 2) (-(3 * s / 2)) (2 * s) (4 / 5) (-1) := by
  rcases hp with ((((hp | hp) | hp) | ⟨q, hq, rfl⟩) | ⟨q, ⟨hq, hq0⟩, rfl⟩) | ⟨q, ⟨hq, hq0⟩, rfl⟩
  all_goals beta_reduce
  · exact Or.inl hp
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl hp))
  · have e : (!₂[a / 2 + q 0, 3 * s / 2 + 3 / 5 * q 1, 2 * s - 4 / 5 * q 1] :
        EuclideanSpace ℝ (Fin 3)) =
        !₂[a / 2 + q 0, 3 * s / 2 + 3 / 5 * q 1, 2 * s + -(4 / 5) * q 1] := by
      rw [show 2 * s - 4 / 5 * q 1 = 2 * s + -(4 / 5) * q 1 by ring]
    rw [e]
    rcases image_turnBackCores_subset hμ hμs (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) hq with
      h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.2)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.2))))
  · rcases image_turnBackCores_subset hμ hμs (-(a / 2)) (-(3 * s / 2)) (2 * s) (4 / 5) hq with
      h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.2)))))
    · exact absurd hq0 (not_lt.2 h.1.le)
  · rcases image_turnBackCores_subset hμ hμs (P - a / 2) (-(3 * s / 2)) (2 * s) (4 / 5) hq with
      h | h
    · exact absurd hq0 (not_lt.2 h.1.le)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.2)))))

/-! ### The centre line of a turn-back: its tip and its legs -/

section Model

variable {h μ δ : ℝ}

/-- A point of `ℝ³` is determined by its three coordinates. -/
theorem eq_vec3 {p : EuclideanSpace ℝ (Fin 3)} {x y z : ℝ} (h0 : p 0 = x) (h1 : p 1 = y)
    (h2 : p 2 = z) : p = !₂[x, y, z] := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The rounded absolute value at the scale `μ` lies between `μ` and `5 μ` on `[-5 μ, 5 μ]`. -/
theorem mul_smoothAbs_div_mem (hμ : 0 < μ) {q : ℝ} (hq : |q| ≤ 5 * μ) :
    μ ≤ μ * smoothAbs (q / μ) ∧ μ * smoothAbs (q / μ) ≤ 5 * μ := by
  refine ⟨le_mul_smoothAbs_div hμ q, ?_⟩
  rcases le_total (3 / 2 * μ) |q| with h1 | h1
  · rw [mul_smoothAbs_div hμ h1]
    exact hq
  · linarith [mul_smoothAbs_div_le hμ q]

/-- The centre line of the legs at the height `13 μ`. -/
theorem legCentre_thirteen (h : ℝ) (hμ : 0 < μ) : legCentre h μ (13 * μ) = 5 * μ := by
  have h13 : |13 * μ| = 13 * μ := abs_of_pos (by positivity)
  rw [legCentre_eq_abs_sub hμ (by rw [h13]; linarith) (by rw [h13]; linarith), h13]
  ring

/-- From the height `13 μ` on the legs are at least `5 μ` away from the axis. -/
theorem five_mul_le_legCentre (hμ : 0 < μ) (hμh : 8 * μ ≤ h) {r : ℝ} (hr : 13 * μ ≤ r) :
    5 * μ ≤ legCentre h μ r := by
  have h13 : |13 * μ| = 13 * μ := abs_of_pos (by positivity)
  have h1 := legCentre_le_legCentre (y₁ := 13 * μ) (y₂ := r) hμ hμh (by rw [h13]; linarith)
    (by rw [h13, abs_of_pos (by linarith)]; exact hr)
  rwa [legCentre_thirteen h hμ] at h1

/-- **The tip and the legs.**  A point `(r, q)` of the centre line of the upper turn-back lies
on its tip, where `|q| ≤ 5 μ` and the line is the graph `r = 8 μ + μ smoothAbs (q / μ)`, or on
one of its two legs, where `13 μ ≤ r` and the line is the graph `q = ± legCentre h μ r`. -/
theorem tip_or_leg (hμ : 0 < μ) (hμh : 8 * μ ≤ h) {r q : ℝ} (hr : 8 * μ ≤ r)
    (heq : legCentre h μ r = μ * smoothAbs (q / μ)) :
    (|q| ≤ 5 * μ ∧ r = 8 * μ + μ * smoothAbs (q / μ) ∧ r ≤ 13 * μ) ∨
      (5 * μ ≤ q ∧ 13 * μ ≤ r ∧ q = legCentre h μ r) ∨
      (q ≤ -(5 * μ) ∧ 13 * μ ≤ r ∧ q = -legCentre h μ r) := by
  have hr0 : |r| = r := abs_of_pos (by linarith)
  rcases le_or_gt |q| (5 * μ) with hq | hq
  · left
    have h1 := (mul_smoothAbs_div_mem hμ hq).2
    have h2 : r < 29 / 2 * μ := by
      by_contra hcon
      rw [not_lt] at hcon
      have := le_legCentre (h := h) hμ hμh (y := r) (by rw [hr0]; exact hcon)
      linarith
    have h3 : legCentre h μ r = r - 8 * μ := by
      rw [legCentre_eq_abs_sub hμ (by rw [hr0]; linarith) (by rw [hr0]; exact h2.le), hr0]
    exact ⟨hq, by linarith, by linarith⟩
  · right
    have h1 : μ * smoothAbs (q / μ) = |q| := mul_smoothAbs_div hμ (by linarith)
    have h2 : 13 * μ ≤ r := by
      by_contra hcon
      rw [not_le] at hcon
      have h3 : legCentre h μ r = r - 8 * μ := by
        rw [legCentre_eq_abs_sub hμ (by rw [hr0]; linarith) (by rw [hr0]; linarith), hr0]
      linarith
    rcases abs_cases q with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨by linarith, h2, by linarith⟩
    · exact Or.inr ⟨by linarith, h2, by linarith⟩

/-- The slope of the centre lines of the legs is odd. -/
theorem deriv_legCentre_neg (h μ r : ℝ) :
    deriv (legCentre h μ) (-r) = -deriv (legCentre h μ) r := by
  have h1 : (fun x => legCentre h μ (-x)) = legCentre h μ := funext (legCentre_neg h μ)
  have h2 := deriv_comp_neg (legCentre h μ) r
  rw [h1] at h2
  rw [h2, neg_neg]

/-- The derivative of the centre line of the legs. -/
theorem hasDerivAt_legCentre (h μ r : ℝ) :
    HasDerivAt (legCentre h μ) (deriv (legCentre h μ) r) r :=
  ((contDiff_legCentre h μ).differentiable (by simp) r).hasDerivAt

/-- The slope of the rounded absolute value is `1` from `3/2` on. -/
theorem deriv_smoothAbs_of_le {u : ℝ} (hu : 3 / 2 ≤ u) : deriv smoothAbs u = 1 := by
  have h1 := Kink.mul_deriv_smoothAbs_of_two_le (u := u) (by nlinarith)
  rw [abs_of_pos (by linarith)] at h1
  exact mul_left_cancel₀ (by linarith : u ≠ 0) (by rw [h1, mul_one])

/-- The slope of the rounded absolute value is `-1` up to `-3/2`. -/
theorem deriv_smoothAbs_of_le_neg {u : ℝ} (hu : u ≤ -(3 / 2)) : deriv smoothAbs u = -1 := by
  have h1 := Kink.mul_deriv_smoothAbs_of_two_le (u := u) (by nlinarith)
  rw [abs_of_neg (by linarith)] at h1
  exact mul_left_cancel₀ (by linarith : u ≠ 0) (by rw [h1, mul_neg_one])

end Model

/-! ### A function with the sign pattern of a half turn-back -/

/-- The sign pattern of a function `G` of the plane on the rectangle `8 μ ≤ ε (y - y₀) ≤ δ`,
`|X - X₀| ≤ 3 h / 5` of one half of a turn-back (`ε = 1` for the upper half, `ε = -1` for the
lower half): `G` increases across the rectangle; along the heights it moves away from the middle
line `X = X₀`, in the direction `ε`, on both sides; and near the middle line its derivative
across dominates. -/
structure IsCapSign (G : ℝ × ℝ → ℝ) (h μ δ y₀ X₀ ε : ℝ) : Prop where
  /-- `G` increases across the rectangle. -/
  dX_pos : ∀ y X : ℝ, 8 * μ ≤ ε * (y - y₀) → ε * (y - y₀) ≤ δ → |X - X₀| ≤ 3 / 5 * h →
    0 < fderiv ℝ G (y, X) (0, 1)
  /-- On the right of the middle line `G` increases in the direction `ε` of the heights. -/
  dy_pos : ∀ y X : ℝ, 8 * μ ≤ ε * (y - y₀) → ε * (y - y₀) ≤ δ → |X - X₀| ≤ 3 / 5 * h →
    μ ≤ X - X₀ → 0 < ε * fderiv ℝ G (y, X) (1, 0)
  /-- On the left of the middle line `G` decreases in the direction `ε` of the heights. -/
  dy_neg : ∀ y X : ℝ, 8 * μ ≤ ε * (y - y₀) → ε * (y - y₀) ≤ δ → |X - X₀| ≤ 3 / 5 * h →
    X - X₀ ≤ -μ → ε * fderiv ℝ G (y, X) (1, 0) < 0
  /-- Near the middle line the derivative across dominates. -/
  dom : ∀ y X : ℝ, 8 * μ ≤ ε * (y - y₀) → ε * (y - y₀) ≤ δ → |X - X₀| ≤ 3 * μ →
    5 / 3 * |fderiv ℝ G (y, X) (1, 0)| < fderiv ℝ G (y, X) (0, 1)

section HalfTurn

variable {G : ℝ × ℝ → ℝ} {h μ δ y₀ X₀ W₀ c ε : ℝ}

/-- The coordinates of a point of a half turn-back: its distance `q` from the middle line is at
most `h`. -/
theorem exists_of_mem_halfTurn (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ halfTurn h μ δ y₀ X₀ W₀ c ε) :
    ∃ r q : ℝ, 8 * μ ≤ r ∧ r ≤ δ ∧ |q| ≤ h ∧ legCentre h μ r = μ * smoothAbs (q / μ) ∧
      p 0 = y₀ + ε * r ∧ p 1 = X₀ + 3 / 5 * q ∧ p 2 = W₀ + c * q := by
  obtain ⟨r, q, h8, hδ, heq, h0, h1, h2⟩ := hp
  refine ⟨r, q, h8, hδ, ?_, heq, h0, h1, h2⟩
  have := abs_le_mul_smoothAbs_div hμ q
  have := legCentre_le hμ hμh r
  linarith

/-- **A half turn-back is a rising arc.**  A function with the sign pattern of a half turn-back
is injective on its centre line and rises along it from the end of the left leg to the end of
the right leg. -/
theorem isRisingArc_halfTurn (hG : Differentiable ℝ G) (hμ : 0 < μ) (hμh : 8 * μ ≤ h)
    (hδ : 33 * μ ≤ δ) (hε : ε = 1 ∨ ε = -1) (hS : IsCapSign G h μ δ y₀ X₀ ε) :
    IsRisingArc (fun p : EuclideanSpace ℝ (Fin 3) => G (p 0, p 1))
      (halfTurn h μ δ y₀ X₀ W₀ c ε) !₂[y₀ + ε * δ, X₀ - 3 / 5 * h, W₀ - c * h]
      !₂[y₀ + ε * δ, X₀ + 3 / 5 * h, W₀ + c * h] := by
  have hεε : ε * ε = 1 := by rcases hε with h' | h' <;> rw [h'] <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with h' | h' <;> rw [h'] <;> norm_num
  have hrect : ∀ y : ℝ, ε * (y₀ + ε * y - y₀) = y := fun y => by
    rw [add_sub_cancel_left, ← mul_assoc, hεε, one_mul]
  have hlcδ : legCentre h μ δ = h := legCentre_eq hμ (by rw [abs_of_pos (by linarith)]; exact hδ)
  have hsA5 : μ * smoothAbs (5 * μ / μ) = 5 * μ := by
    rw [mul_smoothAbs_div hμ (by rw [abs_of_pos (by positivity)]; linarith),
      abs_of_pos (by positivity)]
  have hsA5' : μ * smoothAbs (-(5 * μ) / μ) = 5 * μ := by
    rw [neg_div, smoothAbs_neg, hsA5]
  have hsAh : μ * smoothAbs (h / μ) = h := by
    rw [mul_smoothAbs_div hμ (by rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by linarith)]
  -- the three pieces
  set gL : ℝ → EuclideanSpace ℝ (Fin 3) := fun r =>
    !₂[y₀ + ε * r, X₀ - 3 / 5 * legCentre h μ r, W₀ - c * legCentre h μ r] with hgL
  set gT : ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q, W₀ + c * q] with hgT
  set gR : ℝ → EuclideanSpace ℝ (Fin 3) := fun r =>
    !₂[y₀ + ε * r, X₀ + 3 / 5 * legCentre h μ r, W₀ + c * legCentre h μ r] with hgR
  have hleg : ∀ r ∈ Icc (13 * μ) δ, 5 * μ ≤ legCentre h μ r ∧ legCentre h μ r ≤ h ∧
      0 ≤ deriv (legCentre h μ) r := fun r hr =>
    ⟨five_mul_le_legCentre hμ hμh hr.1, legCentre_le hμ hμh r,
      deriv_legCentre_nonneg hμ hμh (by linarith [hr.1])⟩
  -- the left leg
  have hL : StrictAntiOn (fun r => G ((gL r) 0, (gL r) 1)) (Icc (13 * μ) δ) := by
    refine strictAntiOn_Icc_of_hasDerivAt_neg (f' := fun r =>
      ε * fderiv ℝ G (y₀ + ε * r, X₀ - 3 / 5 * legCentre h μ r) (1, 0) +
        -(3 / 5 * deriv (legCentre h μ) r) *
          fderiv ℝ G (y₀ + ε * r, X₀ - 3 / 5 * legCentre h μ r) (0, 1)) (fun r _ => ?_)
      (fun r hr => ?_)
    · have hY : HasDerivAt (fun r : ℝ => y₀ + ε * r) ε r := by
        simpa using ((hasDerivAt_id r).const_mul ε).const_add y₀
      have hZ : HasDerivAt (fun r : ℝ => X₀ - 3 / 5 * legCentre h μ r)
          (-(3 / 5 * deriv (legCentre h μ) r)) r :=
        ((hasDerivAt_legCentre h μ r).const_mul (3 / 5)).const_sub X₀
      exact hasDerivAt_comp_prodMk (hG _) hY hZ
    · obtain ⟨h5, hh, hd⟩ := hleg r hr
      have hx : |X₀ - 3 / 5 * legCentre h μ r - X₀| ≤ 3 / 5 * h :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have h1 := hS.dX_pos (y₀ + ε * r) (X₀ - 3 / 5 * legCentre h μ r)
        (by rw [hrect]; linarith [hr.1]) (by rw [hrect]; exact hr.2) hx
      have h2 := hS.dy_neg (y₀ + ε * r) (X₀ - 3 / 5 * legCentre h μ r)
        (by rw [hrect]; linarith [hr.1]) (by rw [hrect]; exact hr.2) hx (by linarith)
      have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) hd) h1.le
      show ε * fderiv ℝ G (y₀ + ε * r, X₀ - 3 / 5 * legCentre h μ r) (1, 0) +
        -(3 / 5 * deriv (legCentre h μ) r) *
          fderiv ℝ G (y₀ + ε * r, X₀ - 3 / 5 * legCentre h μ r) (0, 1) < 0
      linarith
  -- the right leg
  have hR : StrictMonoOn (fun r => G ((gR r) 0, (gR r) 1)) (Icc (13 * μ) δ) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (f' := fun r =>
      ε * fderiv ℝ G (y₀ + ε * r, X₀ + 3 / 5 * legCentre h μ r) (1, 0) +
        3 / 5 * deriv (legCentre h μ) r *
          fderiv ℝ G (y₀ + ε * r, X₀ + 3 / 5 * legCentre h μ r) (0, 1)) (fun r _ => ?_)
      (fun r hr => ?_)
    · have hY : HasDerivAt (fun r : ℝ => y₀ + ε * r) ε r := by
        simpa using ((hasDerivAt_id r).const_mul ε).const_add y₀
      have hZ : HasDerivAt (fun r : ℝ => X₀ + 3 / 5 * legCentre h μ r)
          (3 / 5 * deriv (legCentre h μ) r) r :=
        ((hasDerivAt_legCentre h μ r).const_mul (3 / 5)).const_add X₀
      exact hasDerivAt_comp_prodMk (hG _) hY hZ
    · obtain ⟨h5, hh, hd⟩ := hleg r hr
      have hx : |X₀ + 3 / 5 * legCentre h μ r - X₀| ≤ 3 / 5 * h :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have h1 := hS.dX_pos (y₀ + ε * r) (X₀ + 3 / 5 * legCentre h μ r)
        (by rw [hrect]; linarith [hr.1]) (by rw [hrect]; exact hr.2) hx
      have h2 := hS.dy_pos (y₀ + ε * r) (X₀ + 3 / 5 * legCentre h μ r)
        (by rw [hrect]; linarith [hr.1]) (by rw [hrect]; exact hr.2) hx (by linarith)
      have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) hd) h1.le
      show 0 < ε * fderiv ℝ G (y₀ + ε * r, X₀ + 3 / 5 * legCentre h μ r) (1, 0) +
        3 / 5 * deriv (legCentre h μ) r *
          fderiv ℝ G (y₀ + ε * r, X₀ + 3 / 5 * legCentre h μ r) (0, 1)
      linarith
  -- the tip
  have hT : StrictMonoOn (fun q => G ((gT q) 0, (gT q) 1)) (Icc (-(5 * μ)) (5 * μ)) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (f' := fun q =>
      ε * deriv smoothAbs (q / μ) *
          fderiv ℝ G (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q) (1, 0) +
        3 / 5 * fderiv ℝ G (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q) (0, 1))
      (fun q _ => ?_) (fun q hq => ?_)
    · have hY : HasDerivAt (fun q : ℝ => y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)))
          (ε * deriv smoothAbs (q / μ)) q :=
        (((hasDerivAt_mul_smoothAbs_div hμ q).const_add (8 * μ)).const_mul ε).const_add y₀
      have hZ : HasDerivAt (fun q : ℝ => X₀ + 3 / 5 * q) (3 / 5) q := by
        simpa using ((hasDerivAt_id q).const_mul (3 / 5 : ℝ)).const_add X₀
      exact hasDerivAt_comp_prodMk (hG _) hY hZ
    · have hq' : |q| ≤ 5 * μ := abs_le.2 hq
      obtain ⟨m1, m2⟩ := mul_smoothAbs_div_mem hμ hq'
      have hx : |X₀ + 3 / 5 * q - X₀| ≤ 3 * μ := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
        linarith
      have h1 := hS.dom (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ))) (X₀ + 3 / 5 * q)
        (by rw [hrect]; linarith) (by rw [hrect]; linarith) hx
      have h2 : |ε * deriv smoothAbs (q / μ) *
          fderiv ℝ G (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q) (1, 0)| ≤
          |fderiv ℝ G (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q) (1, 0)| := by
        rw [abs_mul, abs_mul, hεabs, one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_smoothAbs_le _)
      have h3 := neg_abs_le (ε * deriv smoothAbs (q / μ) *
        fderiv ℝ G (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q) (1, 0))
      show 0 < ε * deriv smoothAbs (q / μ) *
          fderiv ℝ G (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q) (1, 0) +
        3 / 5 * fderiv ℝ G (y₀ + ε * (8 * μ + μ * smoothAbs (q / μ)), X₀ + 3 / 5 * q) (0, 1)
      linarith
  -- the three arcs and their common ends
  have h13 : 13 * μ ≤ δ := by linarith
  have aL := IsRisingArc.image_of_strictAntiOn (f := fun p : EuclideanSpace ℝ (Fin 3) =>
    G (p 0, p 1)) (g := gL) h13 hL
  have aT := IsRisingArc.image_of_strictMonoOn (f := fun p : EuclideanSpace ℝ (Fin 3) =>
    G (p 0, p 1)) (g := gT) (by linarith : -(5 * μ) ≤ 5 * μ) hT
  have aR := IsRisingArc.image_of_strictMonoOn (f := fun p : EuclideanSpace ℝ (Fin 3) =>
    G (p 0, p 1)) (g := gR) h13 hR
  have e1 : gL (13 * μ) = gT (-(5 * μ)) := by
    show (!₂[y₀ + ε * (13 * μ), X₀ - 3 / 5 * legCentre h μ (13 * μ),
      W₀ - c * legCentre h μ (13 * μ)] : EuclideanSpace ℝ (Fin 3)) =
      !₂[y₀ + ε * (8 * μ + μ * smoothAbs (-(5 * μ) / μ)), X₀ + 3 / 5 * -(5 * μ),
        W₀ + c * -(5 * μ)]
    rw [legCentre_thirteen h hμ, hsA5']
    exact eq_vec3 (by show y₀ + ε * (13 * μ) = _; ring) (by show X₀ - 3 / 5 * (5 * μ) = _; ring)
      (by show W₀ - c * (5 * μ) = _; ring)
  have e2 : gT (5 * μ) = gR (13 * μ) := by
    show (!₂[y₀ + ε * (8 * μ + μ * smoothAbs (5 * μ / μ)), X₀ + 3 / 5 * (5 * μ),
      W₀ + c * (5 * μ)] : EuclideanSpace ℝ (Fin 3)) =
      !₂[y₀ + ε * (13 * μ), X₀ + 3 / 5 * legCentre h μ (13 * μ),
        W₀ + c * legCentre h μ (13 * μ)]
    rw [legCentre_thirteen h hμ, hsA5]
    exact eq_vec3 (by show y₀ + ε * (8 * μ + 5 * μ) = _; ring) rfl rfl
  have e3 : gL δ = !₂[y₀ + ε * δ, X₀ - 3 / 5 * h, W₀ - c * h] := by
    show (!₂[y₀ + ε * δ, X₀ - 3 / 5 * legCentre h μ δ, W₀ - c * legCentre h μ δ] :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [hlcδ]
  have e4 : gR δ = !₂[y₀ + ε * δ, X₀ + 3 / 5 * h, W₀ + c * h] := by
    show (!₂[y₀ + ε * δ, X₀ + 3 / 5 * legCentre h μ δ, W₀ + c * legCentre h μ δ] :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [hlcδ]
  rw [e1] at aL
  rw [e2] at aT
  have total := (aL.union aT).union aR
  rw [e3, e4] at total
  refine total.mono ?_ ?_ ?_
  · rintro p ⟨r, q, h8, hrδ, heq, h0, h1, h2⟩
    rcases tip_or_leg hμ hμh h8 heq with ⟨hq, hr, -⟩ | ⟨hq, hr, hqr⟩ | ⟨hq, hr, hqr⟩
    · refine Or.inl (Or.inr ⟨q, abs_le.1 hq, ?_⟩)
      exact (eq_vec3 (by rw [h0, hr]) h1 h2).symm
    · refine Or.inr ⟨r, ⟨hr, hrδ⟩, ?_⟩
      exact (eq_vec3 h0 (by rw [h1, hqr]) (by rw [h2, hqr])).symm
    · refine Or.inl (Or.inl ⟨r, ⟨hr, hrδ⟩, ?_⟩)
      exact (eq_vec3 h0 (by rw [h1, hqr]; ring) (by rw [h2, hqr]; ring)).symm
  · refine ⟨δ, -h, by linarith, le_rfl, ?_, rfl, ?_, ?_⟩
    · rw [hlcδ, neg_div, smoothAbs_neg, hsAh]
    · show X₀ - 3 / 5 * h = _
      ring
    · show W₀ - c * h = _
      ring
  · exact ⟨δ, h, by linarith, le_rfl, by rw [hlcδ, hsAh], rfl, rfl, rfl⟩

/-- **Transversality on a half turn-back.**  At every point of the centre line of a half
turn-back the gradient of a function with its sign pattern is not parallel to the gradient of
the equation `legCentre h μ (y - y₀) = μ smoothAbs (5 (X - X₀) / (3 μ))` of the centre line. -/
theorem IsCapSign.transversal (hμ : 0 < μ) (hμh : 8 * μ ≤ h) (hε : ε = 1 ∨ ε = -1)
    (hS : IsCapSign G h μ δ y₀ X₀ ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ halfTurn h μ δ y₀ X₀ W₀ c ε) :
    deriv (legCentre h μ) (p 0 - y₀) * fderiv ℝ G (p 0, p 1) (0, 1) +
      5 / 3 * deriv smoothAbs (5 / 3 * (p 1 - X₀) / μ) * fderiv ℝ G (p 0, p 1) (1, 0) ≠ 0 := by
  have hεε : ε * ε = 1 := by rcases hε with h' | h' <;> rw [h'] <;> norm_num
  obtain ⟨r, q, h8, hrδ, hqh, heq, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh hp
  have e0 : p 0 - y₀ = ε * r := by rw [h0]; ring
  have e1 : 5 / 3 * (p 1 - X₀) / μ = q / μ := by rw [h1]; ring
  have hd : deriv (legCentre h μ) (ε * r) = ε * deriv (legCentre h μ) r := by
    rcases hε with h' | h' <;> rw [h']
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, deriv_legCentre_neg]
  have hy : ε * (p 0 - y₀) = r := by rw [e0, ← mul_assoc, hεε, one_mul]
  have hx' : p 1 - X₀ = 3 / 5 * q := by rw [h1]; ring
  have hx : |p 1 - X₀| ≤ 3 / 5 * h := by
    rw [hx', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
    linarith
  have hX := hS.dX_pos (p 0) (p 1) (by rw [hy]; exact h8) (by rw [hy]; exact hrδ) hx
  rw [e0, e1, hd]
  rcases tip_or_leg hμ hμh h8 heq with ⟨hq, -, hr13⟩ | ⟨hq, hr, -⟩ | ⟨hq, hr, -⟩
  · -- the tip
    have hdom := hS.dom (p 0) (p 1) (by rw [hy]; exact h8) (by rw [hy]; exact hrδ) (by
      rw [hx', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
      linarith)
    rw [deriv_legCentre_of_le hμ (by linarith) (by linarith), mul_one]
    have hb : |5 / 3 * deriv smoothAbs (q / μ) * fderiv ℝ G (p 0, p 1) (1, 0)| ≤
        5 / 3 * |fderiv ℝ G (p 0, p 1) (1, 0)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (abs_deriv_smoothAbs_le _)) (by norm_num)
    have hb1 := neg_abs_le (5 / 3 * deriv smoothAbs (q / μ) * fderiv ℝ G (p 0, p 1) (1, 0))
    have hb2 := le_abs_self (5 / 3 * deriv smoothAbs (q / μ) * fderiv ℝ G (p 0, p 1) (1, 0))
    rcases hε with h' | h' <;> rw [h'] <;> intro hz <;> linarith
  · -- the right leg
    have hpos := hS.dy_pos (p 0) (p 1) (by rw [hy]; exact h8) (by rw [hy]; exact hrδ) hx
      (by rw [hx']; linarith)
    have hd' := deriv_legCentre_nonneg hμ hμh (y := r) (by linarith)
    rw [deriv_smoothAbs_of_le (by rw [le_div_iff₀ hμ]; linarith)]
    intro hz
    have e : deriv (legCentre h μ) r * fderiv ℝ G (p 0, p 1) (0, 1) +
        5 / 3 * (ε * fderiv ℝ G (p 0, p 1) (1, 0)) =
        ε * (ε * deriv (legCentre h μ) r * fderiv ℝ G (p 0, p 1) (0, 1) +
          5 / 3 * 1 * fderiv ℝ G (p 0, p 1) (1, 0)) := by
      linear_combination
        -(deriv (legCentre h μ) r * fderiv ℝ G (p 0, p 1) (0, 1)) * hεε
    rw [hz, mul_zero] at e
    have := mul_nonneg hd' hX.le
    linarith
  · -- the left leg
    have hneg := hS.dy_neg (p 0) (p 1) (by rw [hy]; exact h8) (by rw [hy]; exact hrδ) hx
      (by rw [hx']; linarith)
    have hd' := deriv_legCentre_nonneg hμ hμh (y := r) (by linarith)
    rw [deriv_smoothAbs_of_le_neg (by rw [div_le_iff₀ hμ]; linarith)]
    intro hz
    have e : deriv (legCentre h μ) r * fderiv ℝ G (p 0, p 1) (0, 1) -
        5 / 3 * (ε * fderiv ℝ G (p 0, p 1) (1, 0)) =
        ε * (ε * deriv (legCentre h μ) r * fderiv ℝ G (p 0, p 1) (0, 1) +
          5 / 3 * -1 * fderiv ℝ G (p 0, p 1) (1, 0)) := by
      linear_combination
        -(deriv (legCentre h μ) r * fderiv ℝ G (p 0, p 1) (0, 1)) * hεε
    rw [hz, mul_zero] at e
    have := mul_nonneg hd' hX.le
    linarith

end HalfTurn

/-! ### The equation of a turn-back and curves on its zero set -/

/-- The zero set of the equation of the turn-backs with the centre `(y₀, X₀)`: the points
`(y, X, W)` with `legCentre h μ (y - y₀) = μ smoothAbs (5 (X - X₀) / (3 μ))` in the plane
`W = W₀ + 5 c (X - X₀) / 3`.  It contains both halves of the centre line of the turn-backs and
the lines which continue their legs. -/
def turnLocus (h μ y₀ X₀ W₀ c : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | legCentre h μ (p 0 - y₀) = μ * smoothAbs (5 / 3 * (p 1 - X₀) / μ) ∧
    p 2 = W₀ + c * (5 / 3 * (p 1 - X₀))}

section Locus

variable {h μ δ y₀ X₀ W₀ c ε : ℝ}

/-- A half turn-back lies in the zero set of its equation. -/
theorem halfTurn_subset_turnLocus (hε : ε = 1 ∨ ε = -1) :
    halfTurn h μ δ y₀ X₀ W₀ c ε ⊆ turnLocus h μ y₀ X₀ W₀ c := by
  rintro p ⟨r, q, -, -, heq, h0, h1, h2⟩
  have e1 : 5 / 3 * (p 1 - X₀) = q := by rw [h1]; ring
  have e0 : legCentre h μ (p 0 - y₀) = legCentre h μ r := by
    rw [h0, add_sub_cancel_left]
    rcases hε with h' | h' <;> rw [h']
    · rw [one_mul]
    · rw [neg_one_mul, legCentre_neg]
  exact ⟨by rw [e0, e1, heq], by rw [e1, h2]⟩

/-- A line which continues a leg of the turn-backs lies in the zero set of their equation. -/
theorem mem_turnLocus_of_line (hμ : 0 < μ) (hμh : 8 * μ ≤ h) {p : EuclideanSpace ℝ (Fin 3)}
    (hy : 33 * μ ≤ |p 0 - y₀|) (hX : |5 / 3 * (p 1 - X₀)| = h)
    (hW : p 2 = W₀ + c * (5 / 3 * (p 1 - X₀))) : p ∈ turnLocus h μ y₀ X₀ W₀ c :=
  ⟨by rw [legCentre_eq hμ hy, mul_smoothAbs_div hμ (by rw [hX]; linarith), hX], hW⟩

/-- The centre lines of the legs are locally constant beyond the height `33 μ`. -/
theorem deriv_legCentre_of_lt_abs (h : ℝ) (hμ : 0 < μ) {y : ℝ} (hy : 33 * μ < |y|) :
    deriv (legCentre h μ) y = 0 := by
  have he : legCentre h μ =ᶠ[𝓝 y] fun _ => h := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
    exact legCentre_eq hμ (le_of_lt hz)
  rw [he.deriv_eq]
  exact deriv_const y h

/-- **Transversality on a line.**  At a point of a line which continues a leg of the turn-backs
the gradient of the equation of the turn-backs points across, so it is not parallel to the
gradient of a function whose derivative along the line does not vanish. -/
theorem line_transversal (hμ : 0 < μ) (hμh : 8 * μ ≤ h) {Λ : ℝ × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hy : 33 * μ < |p 0 - y₀|) (hX : |5 / 3 * (p 1 - X₀)| = h)
    (hΛ : fderiv ℝ Λ (p 0, p 1) (1, 0) ≠ 0) :
    deriv (legCentre h μ) (p 0 - y₀) * fderiv ℝ Λ (p 0, p 1) (0, 1) +
      5 / 3 * deriv smoothAbs (5 / 3 * (p 1 - X₀) / μ) * fderiv ℝ Λ (p 0, p 1) (1, 0) ≠ 0 := by
  rw [deriv_legCentre_of_lt_abs h hμ hy, zero_mul, zero_add]
  rcases abs_cases (5 / 3 * (p 1 - X₀)) with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [deriv_smoothAbs_of_le (by rw [le_div_iff₀ hμ]; linarith)]
    exact mul_ne_zero (by norm_num) hΛ
  · rw [deriv_smoothAbs_of_le_neg (by rw [div_le_iff₀ hμ]; linarith)]
    exact mul_ne_zero (by norm_num) hΛ

/-- **Curves on the zero set.**  Let a curve of `ℝ³` with nonzero velocity at the time `t` stay,
near `t`, on the zero set of the equation of the turn-backs.  If the gradient of a function `Λ`
of the first two coordinates is not parallel, at the point of the curve, to the gradient of the
equation, then `Λ` has nonzero derivative along the curve at `t`. -/
theorem deriv_comp_ne_zero_of_turnLocus (hμ : 0 < μ) {Λ : ℝ × ℝ → ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hΛ : DifferentiableAt ℝ Λ (γ t 0, γ t 1))
    (hγ : DifferentiableAt ℝ γ t) (hγ' : deriv γ t ≠ 0)
    (hev : ∀ᶠ r in 𝓝 t, γ r ∈ turnLocus h μ y₀ X₀ W₀ c)
    (hne : deriv (legCentre h μ) (γ t 0 - y₀) * fderiv ℝ Λ (γ t 0, γ t 1) (0, 1) +
      5 / 3 * deriv smoothAbs (5 / 3 * (γ t 1 - X₀) / μ) * fderiv ℝ Λ (γ t 0, γ t 1) (1, 0) ≠
        0) :
    deriv (fun r => Λ (γ r 0, γ r 1)) t ≠ 0 := by
  have hco : ∀ i : Fin 3, HasDerivAt (fun r => γ r i) (deriv γ t i) t := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hγ.hasDerivAt
  have h1' := (hasDerivAt_legCentre h μ (γ t 0 - y₀)).comp t ((hco 0).sub_const y₀)
  have h1 : HasDerivAt (fun r => legCentre h μ (γ r 0 - y₀))
      (deriv (legCentre h μ) (γ t 0 - y₀) * deriv γ t 0) t := h1'
  have h2' := (hasDerivAt_mul_smoothAbs_div hμ (5 / 3 * (γ t 1 - X₀))).comp t
    (((hco 1).sub_const X₀).const_mul (5 / 3))
  have h2 : HasDerivAt (fun r => μ * smoothAbs (5 / 3 * (γ r 1 - X₀) / μ))
      (deriv smoothAbs (5 / 3 * (γ t 1 - X₀) / μ) * (5 / 3 * deriv γ t 1)) t := h2'
  have e12 : deriv (legCentre h μ) (γ t 0 - y₀) * deriv γ t 0 =
      deriv smoothAbs (5 / 3 * (γ t 1 - X₀) / μ) * (5 / 3 * deriv γ t 1) :=
    h1.unique (h2.congr_of_eventuallyEq (hev.mono fun r hr => hr.1))
  have h3 : HasDerivAt (fun r => W₀ + c * (5 / 3 * (γ r 1 - X₀))) (c * (5 / 3 * deriv γ t 1)) t :=
    ((((hco 1).sub_const X₀).const_mul (5 / 3)).const_mul c).const_add W₀
  have e3 : deriv γ t 2 = c * (5 / 3 * deriv γ t 1) :=
    (hco 2).unique (h3.congr_of_eventuallyEq (hev.mono fun r hr => hr.2))
  have h4 := hasDerivAt_comp_prodMk hΛ (hco 0) (hco 1)
  rw [h4.deriv]
  intro hz
  have hu : deriv γ t 0 = 0 := by
    have : deriv γ t 0 * (deriv (legCentre h μ) (γ t 0 - y₀) * fderiv ℝ Λ (γ t 0, γ t 1) (0, 1) +
        5 / 3 * deriv smoothAbs (5 / 3 * (γ t 1 - X₀) / μ) *
          fderiv ℝ Λ (γ t 0, γ t 1) (1, 0)) = 0 := by
      linear_combination 5 / 3 * deriv smoothAbs (5 / 3 * (γ t 1 - X₀) / μ) * hz +
        fderiv ℝ Λ (γ t 0, γ t 1) (0, 1) * e12
    exact (mul_eq_zero.1 this).resolve_right hne
  have hv : deriv γ t 1 = 0 := by
    have : deriv γ t 1 * (deriv (legCentre h μ) (γ t 0 - y₀) * fderiv ℝ Λ (γ t 0, γ t 1) (0, 1) +
        5 / 3 * deriv smoothAbs (5 / 3 * (γ t 1 - X₀) / μ) *
          fderiv ℝ Λ (γ t 0, γ t 1) (1, 0)) = 0 := by
      linear_combination deriv (legCentre h μ) (γ t 0 - y₀) * hz -
        fderiv ℝ Λ (γ t 0, γ t 1) (1, 0) * e12
    exact (mul_eq_zero.1 this).resolve_right hne
  apply hγ'
  ext i
  fin_cases i
  · exact hu
  · exact hv
  · show deriv γ t 2 = 0
    rw [e3, hv]
    ring

end Locus

/-! ### The sign pattern of the level of a finger -/

/-- The sign pattern of the level `Λ` of the planar chart of a finger on the slab
`-a/2 + 4 μ < y < P - a/2 - 4 μ`, `|X| ≤ 3 s`: `∂Λ/∂y` is positive near the lines `out` and
`far` and negative near `inn` away from the height `a/2`, `∂Λ/∂X` has the sign of `y - a/2`
and dominates near the tips. -/
def IsFingerLevel (Λ : ℝ × ℝ → ℝ) (s μ a P : ℝ) : Prop :=
  ∀ y X : ℝ, -(a / 2) + 4 * μ < y → y < P - a / 2 - 4 * μ → -(3 * s) ≤ X → X ≤ 3 * s →
    (3 * s / 2 + μ ≤ |X| → 0 < fderiv ℝ Λ (y, X) (1, 0)) ∧
    (|X| ≤ 3 * s / 2 - μ → 8 * μ ≤ |y - a / 2| → fderiv ℝ Λ (y, X) (1, 0) < 0) ∧
    (a / 2 + 8 * μ ≤ y → 0 < fderiv ℝ Λ (y, X) (0, 1)) ∧
    (y ≤ a / 2 - 8 * μ → fderiv ℝ Λ (y, X) (0, 1) < 0) ∧
    (8 * μ ≤ |y - a / 2| → |(|X| - 3 * s / 2)| ≤ 3 * μ →
      5 / 3 * |fderiv ℝ Λ (y, X) (1, 0)| < |fderiv ℝ Λ (y, X) (0, 1)|)

namespace IsFingerLevel

variable {Λ : ℝ × ℝ → ℝ} {s μ a P : ℝ}

/-- The upper half of the turn-back of `far` and `inn`: the level has its sign pattern. -/
theorem isCapSign_upper_far (hΛ : IsFingerLevel Λ s μ a P) (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) :
    IsCapSign Λ (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) 1 := by
  have hrect : ∀ y X : ℝ, 8 * μ ≤ 1 * (y - a / 2) → 1 * (y - a / 2) ≤ 3 * a / 8 →
      |X - 3 * s / 2| ≤ 3 / 5 * (5 * s / 2) →
      -(a / 2) + 4 * μ < y ∧ y < P - a / 2 - 4 * μ ∧ 0 ≤ X ∧ X ≤ 3 * s ∧ a / 2 + 8 * μ ≤ y ∧
        8 * μ ≤ |y - a / 2| := by
    intro y X h1 h2 h3
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [abs_of_nonneg (by linarith)]; linarith⟩
  have hdX : ∀ y X : ℝ, 8 * μ ≤ 1 * (y - a / 2) → 1 * (y - a / 2) ≤ 3 * a / 8 →
      |X - 3 * s / 2| ≤ 3 / 5 * (5 * s / 2) → 0 < fderiv ℝ Λ (y, X) (0, 1) := by
    intro y X h1 h2 h3
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := hrect y X h1 h2 h3
    exact (hΛ y X r1 r2 (by linarith) r4).2.2.1 r5
  refine ⟨hdX, fun y X h1 h2 h3 h4 => ?_, fun y X h1 h2 h3 h4 => ?_, fun y X h1 h2 h3 => ?_⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    rw [one_mul]
    exact (hΛ y X r1 r2 (by linarith) r4).1 (by rw [abs_of_nonneg r3]; linarith)
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    rw [one_mul]
    exact (hΛ y X r1 r2 (by linarith) r4).2.1 (by rw [abs_of_nonneg r3]; linarith) r6
  · have h3' : |X - 3 * s / 2| ≤ 3 / 5 * (5 * s / 2) := by linarith
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3'
    have h5 := (hΛ y X r1 r2 (by linarith) r4).2.2.2.2 r6 (by rwa [abs_of_nonneg r3])
    rwa [abs_of_pos (hdX y X h1 h2 h3')] at h5

/-- The lower half of the turn-back of `far` and `inn`: minus the level has its sign
pattern. -/
theorem isCapSign_lower_far (hΛ : IsFingerLevel Λ s μ a P) (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) :
    IsCapSign (fun p => -Λ p) (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) (-1) := by
  have hrect : ∀ y X : ℝ, 8 * μ ≤ -1 * (y - a / 2) → -1 * (y - a / 2) ≤ 3 * a / 8 →
      |X - 3 * s / 2| ≤ 3 / 5 * (5 * s / 2) →
      -(a / 2) + 4 * μ < y ∧ y < P - a / 2 - 4 * μ ∧ 0 ≤ X ∧ X ≤ 3 * s ∧ y ≤ a / 2 - 8 * μ ∧
        8 * μ ≤ |y - a / 2| := by
    intro y X h1 h2 h3
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [abs_of_nonpos (by linarith)]; linarith⟩
  have hdX : ∀ y X : ℝ, 8 * μ ≤ -1 * (y - a / 2) → -1 * (y - a / 2) ≤ 3 * a / 8 →
      |X - 3 * s / 2| ≤ 3 / 5 * (5 * s / 2) → fderiv ℝ Λ (y, X) (0, 1) < 0 := by
    intro y X h1 h2 h3
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := hrect y X h1 h2 h3
    exact (hΛ y X r1 r2 (by linarith) r4).2.2.2.1 r5
  have hfd : ∀ x v : ℝ × ℝ, fderiv ℝ (fun p => -Λ p) x v = -fderiv ℝ Λ x v := fun x v => by
    simp
  refine ⟨fun y X h1 h2 h3 => ?_, fun y X h1 h2 h3 h4 => ?_, fun y X h1 h2 h3 h4 => ?_,
    fun y X h1 h2 h3 => ?_⟩
  · rw [hfd]
    linarith [hdX y X h1 h2 h3]
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    rw [hfd]
    linarith [(hΛ y X r1 r2 (by linarith) r4).1 (by rw [abs_of_nonneg r3]; linarith)]
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    rw [hfd]
    linarith [(hΛ y X r1 r2 (by linarith) r4).2.1 (by rw [abs_of_nonneg r3]; linarith) r6]
  · have h3' : |X - 3 * s / 2| ≤ 3 / 5 * (5 * s / 2) := by linarith
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3'
    have h5 := (hΛ y X r1 r2 (by linarith) r4).2.2.2.2 r6 (by rwa [abs_of_nonneg r3])
    rw [abs_of_neg (hdX y X h1 h2 h3')] at h5
    rw [hfd, hfd, abs_neg]
    exact h5

/-- The upper half of the turn-back of `out` and `inn`: minus the level has its sign
pattern. -/
theorem isCapSign_upper_out (hΛ : IsFingerLevel Λ s μ a P) (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) :
    IsCapSign (fun p => -Λ p) (5 * s / 2) μ (3 * a / 8) (-(a / 2)) (-(3 * s / 2)) 1 := by
  have hrect : ∀ y X : ℝ, 8 * μ ≤ 1 * (y - -(a / 2)) → 1 * (y - -(a / 2)) ≤ 3 * a / 8 →
      |X - -(3 * s / 2)| ≤ 3 / 5 * (5 * s / 2) →
      -(a / 2) + 4 * μ < y ∧ y < P - a / 2 - 4 * μ ∧ -(3 * s) ≤ X ∧ X ≤ 0 ∧
        y ≤ a / 2 - 8 * μ ∧ 8 * μ ≤ |y - a / 2| := by
    intro y X h1 h2 h3
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [abs_of_nonpos (by linarith)]; linarith⟩
  have hdX : ∀ y X : ℝ, 8 * μ ≤ 1 * (y - -(a / 2)) → 1 * (y - -(a / 2)) ≤ 3 * a / 8 →
      |X - -(3 * s / 2)| ≤ 3 / 5 * (5 * s / 2) → fderiv ℝ Λ (y, X) (0, 1) < 0 := by
    intro y X h1 h2 h3
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := hrect y X h1 h2 h3
    exact (hΛ y X r1 r2 r3 (by linarith)).2.2.2.1 r5
  have hfd : ∀ x v : ℝ × ℝ, fderiv ℝ (fun p => -Λ p) x v = -fderiv ℝ Λ x v := fun x v => by
    simp
  refine ⟨fun y X h1 h2 h3 => ?_, fun y X h1 h2 h3 h4 => ?_, fun y X h1 h2 h3 h4 => ?_,
    fun y X h1 h2 h3 => ?_⟩
  · rw [hfd]
    linarith [hdX y X h1 h2 h3]
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    rw [hfd, one_mul]
    linarith [(hΛ y X r1 r2 r3 (by linarith)).2.1 (by rw [abs_of_nonpos r4]; linarith) r6]
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    rw [hfd, one_mul]
    linarith [(hΛ y X r1 r2 r3 (by linarith)).1 (by rw [abs_of_nonpos r4]; linarith)]
  · have h3' : |X - -(3 * s / 2)| ≤ 3 / 5 * (5 * s / 2) := by linarith
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3'
    have h5 := (hΛ y X r1 r2 r3 (by linarith)).2.2.2.2 r6 (by
      rw [abs_of_nonpos r4, ← abs_neg]
      rwa [show -(-X - 3 * s / 2) = X - -(3 * s / 2) by ring])
    rw [abs_of_neg (hdX y X h1 h2 h3')] at h5
    rw [hfd, hfd, abs_neg]
    exact h5

/-- The lower half of the turn-back of `out` and `inn`, seen at the top of the unwrapped
picture: the level has its sign pattern. -/
theorem isCapSign_lower_out (hΛ : IsFingerLevel Λ s μ a P) (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) :
    IsCapSign Λ (5 * s / 2) μ (3 * a / 8) (P - a / 2) (-(3 * s / 2)) (-1) := by
  have hrect : ∀ y X : ℝ, 8 * μ ≤ -1 * (y - (P - a / 2)) → -1 * (y - (P - a / 2)) ≤ 3 * a / 8 →
      |X - -(3 * s / 2)| ≤ 3 / 5 * (5 * s / 2) →
      -(a / 2) + 4 * μ < y ∧ y < P - a / 2 - 4 * μ ∧ -(3 * s) ≤ X ∧ X ≤ 0 ∧
        a / 2 + 8 * μ ≤ y ∧ 8 * μ ≤ |y - a / 2| := by
    intro y X h1 h2 h3
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by rw [abs_of_nonneg (by linarith)]; linarith⟩
  have hdX : ∀ y X : ℝ, 8 * μ ≤ -1 * (y - (P - a / 2)) → -1 * (y - (P - a / 2)) ≤ 3 * a / 8 →
      |X - -(3 * s / 2)| ≤ 3 / 5 * (5 * s / 2) → 0 < fderiv ℝ Λ (y, X) (0, 1) := by
    intro y X h1 h2 h3
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := hrect y X h1 h2 h3
    exact (hΛ y X r1 r2 r3 (by linarith)).2.2.1 r5
  refine ⟨hdX, fun y X h1 h2 h3 h4 => ?_, fun y X h1 h2 h3 h4 => ?_, fun y X h1 h2 h3 => ?_⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    linarith [(hΛ y X r1 r2 r3 (by linarith)).2.1 (by rw [abs_of_nonpos r4]; linarith) r6]
  · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3
    linarith [(hΛ y X r1 r2 r3 (by linarith)).1 (by rw [abs_of_nonpos r4]; linarith)]
  · have h3' : |X - -(3 * s / 2)| ≤ 3 / 5 * (5 * s / 2) := by linarith
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrect y X h1 h2 h3'
    have h5 := (hΛ y X r1 r2 r3 (by linarith)).2.2.2.2 r6 (by
      rw [abs_of_nonpos r4, ← abs_neg]
      rwa [show -(-X - 3 * s / 2) = X - -(3 * s / 2) by ring])
    rwa [abs_of_pos (hdX y X h1 h2 h3')] at h5

end IsFingerLevel

/-! ### Pieces of vertical lines -/

section Lines

variable {Λ : ℝ × ℝ → ℝ}

/-- The derivative of a function of the plane along a vertical line. -/
theorem hasDerivAt_comp_line (hΛ : Differentiable ℝ Λ) (X₀ y : ℝ) :
    HasDerivAt (fun y => Λ (y, X₀)) (fderiv ℝ Λ (y, X₀) (1, 0)) y := by
  have h := hasDerivAt_comp_prodMk (G := Λ) (Y := fun y : ℝ => y) (Z := fun _ : ℝ => X₀) (hΛ _)
    (hasDerivAt_id y) (hasDerivAt_const y X₀)
  simp only [one_mul, zero_mul, add_zero] at h
  exact h

/-- A piece of a vertical line along which the function increases with the height is a rising
arc from its lower end to its upper end. -/
theorem isRisingArc_line_of_pos (hΛ : Differentiable ℝ Λ) (X₀ W₀ : ℝ) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ y ∈ Icc u v, 0 < fderiv ℝ Λ (y, X₀) (1, 0)) :
    IsRisingArc (fun p : EuclideanSpace ℝ (Fin 3) => Λ (p 0, p 1))
      ((fun y : ℝ => (!₂[y, X₀, W₀] : EuclideanSpace ℝ (Fin 3))) '' Icc u v)
      !₂[u, X₀, W₀] !₂[v, X₀, W₀] :=
  IsRisingArc.image_of_strictMonoOn (f := fun p : EuclideanSpace ℝ (Fin 3) => Λ (p 0, p 1))
    (g := fun y : ℝ => (!₂[y, X₀, W₀] : EuclideanSpace ℝ (Fin 3))) huv
    (strictMonoOn_Icc_of_hasDerivAt_pos (f' := fun y => fderiv ℝ Λ (y, X₀) (1, 0))
      (fun y _ => hasDerivAt_comp_line hΛ X₀ y) h)

/-- A piece of a vertical line along which the function decreases with the height is a rising
arc from its upper end to its lower end. -/
theorem isRisingArc_line_of_neg (hΛ : Differentiable ℝ Λ) (X₀ W₀ : ℝ) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ y ∈ Icc u v, fderiv ℝ Λ (y, X₀) (1, 0) < 0) :
    IsRisingArc (fun p : EuclideanSpace ℝ (Fin 3) => Λ (p 0, p 1))
      ((fun y : ℝ => (!₂[y, X₀, W₀] : EuclideanSpace ℝ (Fin 3))) '' Icc u v)
      !₂[v, X₀, W₀] !₂[u, X₀, W₀] :=
  IsRisingArc.image_of_strictAntiOn (f := fun p : EuclideanSpace ℝ (Fin 3) => Λ (p 0, p 1))
    (g := fun y : ℝ => (!₂[y, X₀, W₀] : EuclideanSpace ℝ (Fin 3))) huv
    (strictAntiOn_Icc_of_hasDerivAt_neg (f' := fun y => fderiv ℝ Λ (y, X₀) (1, 0))
      (fun y _ => hasDerivAt_comp_line hΛ X₀ y) h)

end Lines

/-! ### The cores of the finger near each of the three turn-backs -/

section Near

variable {s μ a P : ℝ}

/-- On the side of the line `far`, and beside the zone `B`, the cores of the finger lie in the
zero set of the equation of the turn-backs of `far` and `inn`. -/
theorem mem_turnLocus_far_of_mem_fingerCores (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ fingerCores s μ a P) (hN : s < p 1 ∨ (-s < p 1 ∧ 0 < p 0 ∧ p 0 < a)) :
    p ∈ turnLocus (5 * s / 2) μ (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) := by
  have hμh : 8 * μ ≤ 5 * s / 2 := by linarith
  have hh : |5 * s / 2| = 5 * s / 2 := abs_of_pos (by linarith)
  rcases mem_fingerCores_cases hμ hμh hp with h | h | h | h | h | h | h
  · refine mem_turnLocus_of_line hμ hμh (le_trans (by linarith) h.2.2) ?_ ?_
    · rw [h.1, ← hh]
      congr 1
      ring
    · rw [h.1, h.2.1]
      ring
  · refine mem_turnLocus_of_line hμ hμh (le_trans (by linarith) h.2.2.1) ?_ ?_
    · rw [h.1, ← hh, ← abs_neg]
      congr 1
      ring
    · rw [h.1, h.2.1]
      ring
  · exfalso
    rcases hN with h' | ⟨h', -, -⟩ <;> rw [h.1] at h' <;> linarith
  · exact halfTurn_subset_turnLocus (Or.inl rfl) h
  · exact halfTurn_subset_turnLocus (Or.inr rfl) h
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rcases hN with h' | ⟨-, h', -⟩
    · rw [h1] at h'
      linarith
    · rw [h0] at h'
      linarith
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rcases hN with h' | ⟨-, -, h'⟩
    · rw [h1] at h'
      linarith
    · rw [h0] at h'
      linarith

/-- Below the zone `B`, on the side of the lines `inn` and `out`, the cores of the finger lie
in the zero set of the equation of the turn-backs of `out` and `inn` at the bottom of the
unwrapped picture. -/
theorem mem_turnLocus_low_of_mem_fingerCores (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ fingerCores s μ a P) (hN : (p 1 < s ∧ p 0 < a / 16) ∨ (p 1 < -s ∧ p 0 < P / 2)) :
    p ∈ turnLocus (5 * s / 2) μ (-(a / 2)) (-(3 * s / 2)) (2 * s) (4 / 5) := by
  have hμh : 8 * μ ≤ 5 * s / 2 := by linarith
  have hh : |5 * s / 2| = 5 * s / 2 := abs_of_pos (by linarith)
  rcases mem_fingerCores_cases hμ hμh hp with h | h | h | h | h | h | h
  · exfalso
    rcases hN with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h.1] at h' <;> linarith
  · refine mem_turnLocus_of_line hμ hμh ?_ ?_ ?_
    · rw [abs_of_nonneg (by linarith [h.2.2.2.1])]
      linarith [h.2.2.2.1]
    · rw [h.1, ← hh]
      congr 1
      ring
    · rw [h.1, h.2.1]
      ring
  · refine mem_turnLocus_of_line hμ hμh ?_ ?_ ?_
    · rw [abs_of_nonneg (by linarith [h.2.2.1])]
      linarith [h.2.2.1]
    · rw [h.1, ← hh, ← abs_neg]
      congr 1
      ring
    · rw [h.1, h.2.1]
      ring
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rcases hN with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h0] at h'
      linarith
    · rw [h1] at h'
      linarith
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rcases hN with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h0] at h'
      linarith
    · rw [h1] at h'
      linarith
  · exact halfTurn_subset_turnLocus (Or.inl rfl) h
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    rcases hN with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h0] at h' <;> linarith

/-- Above the zone `B`, on the side of the lines `inn` and `out`, the cores of the finger lie
in the zero set of the equation of the turn-backs of `out` and `inn` at the top of the unwrapped
picture. -/
theorem mem_turnLocus_high_of_mem_fingerCores (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ fingerCores s μ a P)
    (hN : (p 1 < s ∧ 15 * a / 16 < p 0) ∨ (p 1 < -s ∧ P / 4 < p 0)) :
    p ∈ turnLocus (5 * s / 2) μ (P - a / 2) (-(3 * s / 2)) (2 * s) (4 / 5) := by
  have hμh : 8 * μ ≤ 5 * s / 2 := by linarith
  have hh : |5 * s / 2| = 5 * s / 2 := abs_of_pos (by linarith)
  rcases mem_fingerCores_cases hμ hμh hp with h | h | h | h | h | h | h
  · exfalso
    rcases hN with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h.1] at h' <;> linarith
  · refine mem_turnLocus_of_line hμ hμh ?_ ?_ ?_
    · rw [abs_of_nonpos (by linarith [h.2.2.2.2])]
      linarith [h.2.2.2.2]
    · rw [h.1, ← hh]
      congr 1
      ring
    · rw [h.1, h.2.1]
      ring
  · refine mem_turnLocus_of_line hμ hμh ?_ ?_ ?_
    · rw [abs_of_nonpos (by linarith [h.2.2.2])]
      linarith [h.2.2.2]
    · rw [h.1, ← hh, ← abs_neg]
      congr 1
      ring
    · rw [h.1, h.2.1]
      ring
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rcases hN with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h0] at h'
      linarith
    · rw [h1] at h'
      linarith
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rcases hN with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h0] at h'
      linarith
    · rw [h1] at h'
      linarith
  · exfalso
    obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
    rcases hN with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h0] at h' <;> linarith
  · exact halfTurn_subset_turnLocus (Or.inr rfl) h

end Near

/-! ### The finger is a graph over the level -/

/-- **The finger is a graph over `Λ`** (calculus only).  Let `Λ` be a smooth function of
`(y, X)` with the sign pattern of the planar chart of the finger on the slab
`-a/2 + 4 μ < y < P - a/2 - 4 μ`, `|X| ≤ 3 s` (`a = 5 s / 3`, `P = 8 s`, `56 μ ≤ s`).  Then on the
cores of the finger in the slab: `Λ` is injective; the values of `Λ` off the line `far` are
values of `Λ` on the line `far` over the zone `B`; the depth stays in `[0, 4 s]`; and `Λ` has
nonzero derivative along every immersed curve which stays on the cores. -/
theorem fingerCores_injOn_and_deriv {s μ a P : ℝ} (hμ : 0 < μ) (hμs : 56 * μ ≤ s)
    (ha : a = 5 * s / 3) (hP : P = 8 * s) {Λ : ℝ × ℝ → ℝ} (hΛ : ContDiff ℝ ∞ Λ)
    (hsign : ∀ y X : ℝ, -(a / 2) + 4 * μ < y → y < P - a / 2 - 4 * μ → -(3 * s) ≤ X →
      X ≤ 3 * s →
        (3 * s / 2 + μ ≤ |X| → 0 < fderiv ℝ Λ (y, X) (1, 0)) ∧
        (|X| ≤ 3 * s / 2 - μ → 8 * μ ≤ |y - a / 2| → fderiv ℝ Λ (y, X) (1, 0) < 0) ∧
        (a / 2 + 8 * μ ≤ y → 0 < fderiv ℝ Λ (y, X) (0, 1)) ∧
        (y ≤ a / 2 - 8 * μ → fderiv ℝ Λ (y, X) (0, 1) < 0) ∧
        (8 * μ ≤ |y - a / 2| → |(|X| - 3 * s / 2)| ≤ 3 * μ →
          5 / 3 * |fderiv ℝ Λ (y, X) (1, 0)| < |fderiv ℝ Λ (y, X) (0, 1)|)) :
    InjOn (fun p : EuclideanSpace ℝ (Fin 3) => Λ (p 0, p 1))
        (fingerCores s μ a P ∩ {p | -(a / 2) + 4 * μ < p 0 ∧ p 0 < P - a / 2 - 4 * μ}) ∧
      (∀ p ∈ fingerCores s μ a P, -(a / 2) + 4 * μ < p 0 → p 0 < P - a / 2 - 4 * μ →
        (p 1 = 3 * s ∧ p 2 = 0) ∨
          ∃ y ∈ Icc (a / 8) (7 * a / 8), Λ (y, 3 * s) = Λ (p 0, p 1)) ∧
      (∀ p ∈ fingerCores s μ a P, -(3 * s) ≤ p 1 ∧ p 1 ≤ 3 * s ∧ 0 ≤ p 2 ∧ p 2 ≤ 4 * s) ∧
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ), DifferentiableAt ℝ γ t → deriv γ t ≠ 0 →
        (∀ᶠ r in 𝓝 t, γ r ∈ fingerCores s μ a P ∧ -(a / 2) + 4 * μ < γ r 0 ∧
          γ r 0 < P - a / 2 - 4 * μ) →
        deriv (fun r => Λ (γ r 0, γ r 1)) t ≠ 0 := by
  have hS : IsFingerLevel Λ s μ a P := hsign
  have hΛd : Differentiable ℝ Λ := hΛ.differentiable (by simp)
  have hμh : 8 * μ ≤ 5 * s / 2 := by linarith
  have hδ : 33 * μ ≤ 3 * a / 8 := by linarith
  -- the derivative of the level along the three lines
  have hfar : ∀ y : ℝ, -(a / 2) + 4 * μ < y → y < P - a / 2 - 4 * μ →
      0 < fderiv ℝ Λ (y, 3 * s) (1, 0) := fun y h1 h2 =>
    (hS y (3 * s) h1 h2 (by linarith) le_rfl).1 (by rw [abs_of_pos (by linarith)]; linarith)
  have hout : ∀ y : ℝ, -(a / 2) + 4 * μ < y → y < P - a / 2 - 4 * μ →
      0 < fderiv ℝ Λ (y, -(3 * s)) (1, 0) := fun y h1 h2 =>
    (hS y (-(3 * s)) h1 h2 le_rfl (by linarith)).1
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have hinn : ∀ y : ℝ, -(a / 2) + 4 * μ < y → y < P - a / 2 - 4 * μ → 8 * μ ≤ |y - a / 2| →
      fderiv ℝ Λ (y, 0) (1, 0) < 0 := fun y h1 h2 h3 =>
    (hS y 0 h1 h2 (by linarith) (by linarith)).2.1 (by rw [abs_zero]; linarith) h3
  -- the chain of arcs from the lower end of the zone `B` on `far` to its upper end
  have c1 := ((isRisingArc_halfTurn (W₀ := 2 * s) (c := -(4 / 5)) hΛd.neg hμ hμh hδ
    (Or.inr rfl) (hS.isCapSign_lower_far hμ hμs ha hP)).of_neg).congr
    (a' := !₂[a / 8, 3 * s, 0]) (b' := !₂[a / 8, 0, 4 * s])
    (eq_vec3 (by show a / 2 + -1 * (3 * a / 8) = a / 8; ring)
      (by show 3 * s / 2 + 3 / 5 * (5 * s / 2) = 3 * s; ring)
      (by show 2 * s + -(4 / 5) * (5 * s / 2) = 0; ring))
    (eq_vec3 (by show a / 2 + -1 * (3 * a / 8) = a / 8; ring)
      (by show 3 * s / 2 - 3 / 5 * (5 * s / 2) = 0; ring)
      (by show 2 * s - -(4 / 5) * (5 * s / 2) = 4 * s; ring))
  have c2 := isRisingArc_line_of_neg hΛd 0 (4 * s) (u := -(a / 8)) (v := a / 8) (by linarith)
    fun y hy => hinn y (by linarith [hy.1]) (by linarith [hy.2])
      (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
  have c3 := ((isRisingArc_halfTurn (W₀ := 2 * s) (c := 4 / 5) hΛd.neg hμ hμh hδ
    (Or.inl rfl) (hS.isCapSign_upper_out hμ hμs ha hP)).of_neg).congr
    (a' := !₂[-(a / 8), 0, 4 * s]) (b' := !₂[-(a / 8), -(3 * s), 0])
    (eq_vec3 (by show -(a / 2) + 1 * (3 * a / 8) = -(a / 8); ring)
      (by show -(3 * s / 2) + 3 / 5 * (5 * s / 2) = 0; ring)
      (by show 2 * s + 4 / 5 * (5 * s / 2) = 4 * s; ring))
    (eq_vec3 (by show -(a / 2) + 1 * (3 * a / 8) = -(a / 8); ring)
      (by show -(3 * s / 2) - 3 / 5 * (5 * s / 2) = -(3 * s); ring)
      (by show 2 * s - 4 / 5 * (5 * s / 2) = 0; ring))
  have c4 := isRisingArc_line_of_pos hΛd (-(3 * s)) 0 (u := -(a / 8)) (v := P - 7 * a / 8)
    (by linarith) fun y hy => hout y (by linarith [hy.1]) (by linarith [hy.2])
  have c5 := (isRisingArc_halfTurn (W₀ := 2 * s) (c := 4 / 5) hΛd hμ hμh hδ
    (Or.inr rfl) (hS.isCapSign_lower_out hμ hμs ha hP)).congr
    (a' := !₂[P - 7 * a / 8, -(3 * s), 0]) (b' := !₂[P - 7 * a / 8, 0, 4 * s])
    (eq_vec3 (by show P - a / 2 + -1 * (3 * a / 8) = P - 7 * a / 8; ring)
      (by show -(3 * s / 2) - 3 / 5 * (5 * s / 2) = -(3 * s); ring)
      (by show 2 * s - 4 / 5 * (5 * s / 2) = 0; ring))
    (eq_vec3 (by show P - a / 2 + -1 * (3 * a / 8) = P - 7 * a / 8; ring)
      (by show -(3 * s / 2) + 3 / 5 * (5 * s / 2) = 0; ring)
      (by show 2 * s + 4 / 5 * (5 * s / 2) = 4 * s; ring))
  have c6 := isRisingArc_line_of_neg hΛd 0 (4 * s) (u := 7 * a / 8) (v := P - 7 * a / 8)
    (by linarith) fun y hy => hinn y (by linarith [hy.1]) (by linarith [hy.2])
      (by rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1])
  have c7 := (isRisingArc_halfTurn (W₀ := 2 * s) (c := -(4 / 5)) hΛd hμ hμh hδ
    (Or.inl rfl) (hS.isCapSign_upper_far hμ hμs ha hP)).congr
    (a' := !₂[7 * a / 8, 0, 4 * s]) (b' := !₂[7 * a / 8, 3 * s, 0])
    (eq_vec3 (by show a / 2 + 1 * (3 * a / 8) = 7 * a / 8; ring)
      (by show 3 * s / 2 - 3 / 5 * (5 * s / 2) = 0; ring)
      (by show 2 * s - -(4 / 5) * (5 * s / 2) = 4 * s; ring))
    (eq_vec3 (by show a / 2 + 1 * (3 * a / 8) = 7 * a / 8; ring)
      (by show 3 * s / 2 + 3 / 5 * (5 * s / 2) = 3 * s; ring)
      (by show 2 * s + -(4 / 5) * (5 * s / 2) = 0; ring))
  have hM := (((((c1.union c2).union c3).union c4).union c5).union c6).union c7
  -- every point of the cores in the slab lies on `far` or on the chain
  have hcl : ∀ p ∈ fingerCores s μ a P,
      (p 1 = 3 * s ∧ p 2 = 0 ∧ 3 * a / 8 ≤ |p 0 - a / 2|) ∨
        p ∈ halfTurn (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) (-1) ∪
          (fun y : ℝ => (!₂[y, 0, 4 * s] : EuclideanSpace ℝ (Fin 3))) ''
            Icc (-(a / 8)) (a / 8) ∪
          halfTurn (5 * s / 2) μ (3 * a / 8) (-(a / 2)) (-(3 * s / 2)) (2 * s) (4 / 5) 1 ∪
          (fun y : ℝ => (!₂[y, -(3 * s), 0] : EuclideanSpace ℝ (Fin 3))) ''
            Icc (-(a / 8)) (P - 7 * a / 8) ∪
          halfTurn (5 * s / 2) μ (3 * a / 8) (P - a / 2) (-(3 * s / 2)) (2 * s) (4 / 5) (-1) ∪
          (fun y : ℝ => (!₂[y, 0, 4 * s] : EuclideanSpace ℝ (Fin 3))) ''
            Icc (7 * a / 8) (P - 7 * a / 8) ∪
          halfTurn (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) 1 := by
    intro p hp
    rcases mem_fingerCores_cases hμ hμh hp with h | h | h | h | h | h | h
    · exact Or.inl h
    · right
      rcases le_abs'.1 h.2.2.1 with h' | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨p 0, ⟨h.2.2.2.1, by linarith⟩, (eq_vec3 rfl h.1 h.2.1).symm⟩)))))
      · exact Or.inl (Or.inr ⟨p 0, ⟨by linarith, h.2.2.2.2⟩, (eq_vec3 rfl h.1 h.2.1).symm⟩)
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨p 0, ⟨h.2.2.1, h.2.2.2⟩, (eq_vec3 rfl h.1 h.2.1).symm⟩))))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
  -- the level increases along `far`
  have hfarmono : ∀ y y' : ℝ, -(a / 2) + 4 * μ < y → y' < P - a / 2 - 4 * μ → y < y' →
      Λ (y, 3 * s) < Λ (y', 3 * s) := fun y y' h1 h2 hlt =>
    strictMonoOn_Icc_of_hasDerivAt_pos (f := fun y => Λ (y, 3 * s))
      (f' := fun y => fderiv ℝ Λ (y, 3 * s) (1, 0)) (fun x _ => hasDerivAt_comp_line hΛd (3 * s) x)
      (fun x hx => hfar x (by linarith [hx.1]) (by linarith [hx.2])) (left_mem_Icc.2 hlt.le)
      (right_mem_Icc.2 hlt.le) hlt
  -- a point of `far` and a point of the chain with the same level coincide
  have hfarM : ∀ p p' : EuclideanSpace ℝ (Fin 3), p 1 = 3 * s → p 2 = 0 →
      3 * a / 8 ≤ |p 0 - a / 2| → -(a / 2) + 4 * μ < p 0 → p 0 < P - a / 2 - 4 * μ →
      p' ∈ halfTurn (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) (-1) ∪
          (fun y : ℝ => (!₂[y, 0, 4 * s] : EuclideanSpace ℝ (Fin 3))) ''
            Icc (-(a / 8)) (a / 8) ∪
          halfTurn (5 * s / 2) μ (3 * a / 8) (-(a / 2)) (-(3 * s / 2)) (2 * s) (4 / 5) 1 ∪
          (fun y : ℝ => (!₂[y, -(3 * s), 0] : EuclideanSpace ℝ (Fin 3))) ''
            Icc (-(a / 8)) (P - 7 * a / 8) ∪
          halfTurn (5 * s / 2) μ (3 * a / 8) (P - a / 2) (-(3 * s / 2)) (2 * s) (4 / 5) (-1) ∪
          (fun y : ℝ => (!₂[y, 0, 4 * s] : EuclideanSpace ℝ (Fin 3))) ''
            Icc (7 * a / 8) (P - 7 * a / 8) ∪
          halfTurn (5 * s / 2) μ (3 * a / 8) (a / 2) (3 * s / 2) (2 * s) (-(4 / 5)) 1 →
      Λ (p 0, p 1) = Λ (p' 0, p' 1) → p = p' := by
    intro p p' h1 h2 h3 hy1 hy2 hp' heq
    rw [h1] at heq
    obtain ⟨hb1, hb2⟩ := hM.le p' hp'
    have hb1' : Λ (a / 8, 3 * s) ≤ Λ (p' 0, p' 1) := hb1
    have hb2' : Λ (p' 0, p' 1) ≤ Λ (7 * a / 8, 3 * s) := hb2
    rcases le_abs'.1 h3 with h' | h'
    · have h0 : p 0 = a / 8 := by
        by_contra hne
        have := hfarmono (p 0) (a / 8) hy1 (by linarith)
          (lt_of_le_of_ne (by linarith) hne)
        linarith
      have e1 : p = !₂[a / 8, 3 * s, 0] := eq_vec3 h0 h1 h2
      have e2 : p' = !₂[a / 8, 3 * s, 0] :=
        hM.injOn hp' hM.left_mem (by
          show Λ (p' 0, p' 1) = Λ (a / 8, 3 * s)
          rw [← heq, h0])
      rw [e1, e2]
    · have h0 : p 0 = 7 * a / 8 := by
        by_contra hne
        have := hfarmono (7 * a / 8) (p 0) (by linarith) hy2
          (lt_of_le_of_ne (by linarith) (Ne.symm hne))
        linarith
      have e1 : p = !₂[7 * a / 8, 3 * s, 0] := eq_vec3 h0 h1 h2
      have e2 : p' = !₂[7 * a / 8, 3 * s, 0] :=
        hM.injOn hp' hM.right_mem (by
          show Λ (p' 0, p' 1) = Λ (7 * a / 8, 3 * s)
          rw [← heq, h0])
      rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- injectivity
    rintro p ⟨hp, hy1, hy2⟩ p' ⟨hp', hy1', hy2'⟩ heq
    have heq' : Λ (p 0, p 1) = Λ (p' 0, p' 1) := heq
    rcases hcl p hp with h | h <;> rcases hcl p' hp' with h' | h'
    · have h0 : p 0 = p' 0 := by
        rw [h.1, h'.1] at heq'
        rcases lt_trichotomy (p 0) (p' 0) with hlt | he | hgt
        · linarith [hfarmono _ _ hy1 hy2' hlt]
        · exact he
        · linarith [hfarmono _ _ hy1' hy2 hgt]
      exact (eq_vec3 h0 h.1 h.2.1).trans (eq_vec3 rfl h'.1 h'.2.1).symm
    · exact hfarM p p' h.1 h.2.1 h.2.2 hy1 hy2 h' heq'
    · exact (hfarM p' p h'.1 h'.2.1 h'.2.2 hy1' hy2' h heq'.symm).symm
    · exact hM.injOn h h' heq
  · -- the levels off `far` are levels of `far` over the zone `B`
    intro p hp _ _
    rcases hcl p hp with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · right
      have hcont : ContinuousOn (fun y : ℝ => Λ (y, 3 * s)) (Icc (a / 8) (7 * a / 8)) :=
        (hΛ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      obtain ⟨y, hy, hyeq⟩ := intermediate_value_Icc (by linarith : a / 8 ≤ 7 * a / 8) hcont
        (show Λ (p 0, p 1) ∈ Icc (Λ (a / 8, 3 * s)) (Λ (7 * a / 8, 3 * s)) from hM.le p h)
      exact ⟨y, hy, hyeq⟩
  · -- the position across and the depth
    intro p hp
    rcases mem_fingerCores_cases hμ hμh hp with h | h | h | h | h | h | h
    · rw [h.1, h.2.1]
      exact ⟨by linarith, le_rfl, le_rfl, by linarith⟩
    · rw [h.1, h.2.1]
      exact ⟨by linarith, by linarith, by linarith, le_rfl⟩
    · rw [h.1, h.2.1]
      exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩
    all_goals
      obtain ⟨r, q, -, -, hq, -, -, h1, h2⟩ := exists_of_mem_halfTurn hμ hμh h
      obtain ⟨q1, q2⟩ := abs_le.1 hq
      rw [h1, h2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- the derivative along curves on the cores
    intro γ t hγ hγ' hev
    obtain ⟨hp, hy1, hy2⟩ := hev.self_of_nhds
    have c0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 := by fun_prop
    have c1' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 := by fun_prop
    have step : ∀ (y₀ X₀ c : ℝ) (N : Set (EuclideanSpace ℝ (Fin 3))), IsOpen N → γ t ∈ N →
        (∀ p ∈ fingerCores s μ a P, p ∈ N → p ∈ turnLocus (5 * s / 2) μ y₀ X₀ (2 * s) c) →
        deriv (legCentre (5 * s / 2) μ) (γ t 0 - y₀) * fderiv ℝ Λ (γ t 0, γ t 1) (0, 1) +
          5 / 3 * deriv smoothAbs (5 / 3 * (γ t 1 - X₀) / μ) *
            fderiv ℝ Λ (γ t 0, γ t 1) (1, 0) ≠ 0 →
        deriv (fun r => Λ (γ r 0, γ r 1)) t ≠ 0 := by
      intro y₀ X₀ c N hN hmem hsub hne
      refine deriv_comp_ne_zero_of_turnLocus (W₀ := 2 * s) (c := c) hμ (hΛd _) hγ hγ' ?_ hne
      filter_upwards [hev, hγ.continuousAt.preimage_mem_nhds (hN.mem_nhds hmem)] with r hr hrN
      exact hsub _ hr.1 hrN
    have hNB : IsOpen {p : EuclideanSpace ℝ (Fin 3) | s < p 1 ∨ (-s < p 1 ∧ 0 < p 0 ∧ p 0 < a)} :=
      (isOpen_lt continuous_const c1').union ((isOpen_lt continuous_const c1').inter
        ((isOpen_lt continuous_const c0).inter (isOpen_lt c0 continuous_const)))
    have hNA : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
        (p 1 < s ∧ p 0 < a / 16) ∨ (p 1 < -s ∧ p 0 < P / 2)} :=
      ((isOpen_lt c1' continuous_const).inter (isOpen_lt c0 continuous_const)).union
        ((isOpen_lt c1' continuous_const).inter (isOpen_lt c0 continuous_const))
    have hNA' : IsOpen {p : EuclideanSpace ℝ (Fin 3) |
        (p 1 < s ∧ 15 * a / 16 < p 0) ∨ (p 1 < -s ∧ P / 4 < p 0)} :=
      ((isOpen_lt c1' continuous_const).inter (isOpen_lt continuous_const c0)).union
        ((isOpen_lt c1' continuous_const).inter (isOpen_lt continuous_const c0))
    have stepB := step (a / 2) (3 * s / 2) (-(4 / 5)) _ hNB
    have stepA := step (-(a / 2)) (-(3 * s / 2)) (4 / 5) _ hNA
    have stepA' := step (P - a / 2) (-(3 * s / 2)) (4 / 5) _ hNA'
    have hh : |5 * s / 2| = 5 * s / 2 := abs_of_pos (by linarith)
    have hfd : ∀ x v : ℝ × ℝ, fderiv ℝ (fun p => -Λ p) x v = -fderiv ℝ Λ x v := fun x v => by
      simp
    rcases mem_fingerCores_cases hμ hμh hp with h | h | h | h | h | h | h
    · -- on `far`
      refine stepB (Or.inl (by rw [h.1]; linarith))
        (fun p hp hN => mem_turnLocus_far_of_mem_fingerCores hμ hμs ha hP hp hN)
        (line_transversal hμ hμh (lt_of_lt_of_le (by linarith) h.2.2) ?_ ?_)
      · rw [h.1, ← hh]
        congr 1
        ring
      · rw [h.1]
        exact (hfar _ hy1 hy2).ne'
    · -- on `inn`
      have hΛy : fderiv ℝ Λ (γ t 0, γ t 1) (1, 0) ≠ 0 := by
        rw [h.1]
        exact (hinn _ hy1 hy2 (le_trans (by linarith) h.2.2.1)).ne
      rcases lt_or_ge (γ t 0) (a / 16) with hlow | hlow
      · refine stepA (Or.inl ⟨by rw [h.1]; linarith, hlow⟩)
          (fun p hp hN => mem_turnLocus_low_of_mem_fingerCores hμ hμs ha hP hp hN)
          (line_transversal hμ hμh ?_ ?_ hΛy)
        · rw [abs_of_nonneg (by linarith [h.2.2.2.1])]
          linarith [h.2.2.2.1]
        · rw [h.1, ← hh]
          congr 1
          ring
      · rcases lt_or_ge (15 * a / 16) (γ t 0) with hhigh | hhigh
        · refine stepA' (Or.inl ⟨by rw [h.1]; linarith, hhigh⟩)
            (fun p hp hN => mem_turnLocus_high_of_mem_fingerCores hμ hμs ha hP hp hN)
            (line_transversal hμ hμh ?_ ?_ hΛy)
          · rw [abs_of_nonpos (by linarith [h.2.2.2.2])]
            linarith [h.2.2.2.2]
          · rw [h.1, ← hh]
            congr 1
            ring
        · refine stepB (Or.inr ⟨by rw [h.1]; linarith, by linarith, by linarith⟩)
            (fun p hp hN => mem_turnLocus_far_of_mem_fingerCores hμ hμs ha hP hp hN)
            (line_transversal hμ hμh (lt_of_lt_of_le (by linarith) h.2.2.1) ?_ hΛy)
          rw [h.1, ← hh, ← abs_neg]
          congr 1
          ring
    · -- on `out`
      have hΛy : fderiv ℝ Λ (γ t 0, γ t 1) (1, 0) ≠ 0 := by
        rw [h.1]
        exact (hout _ hy1 hy2).ne'
      rcases lt_or_ge (γ t 0) (P / 2) with hlow | hlow
      · refine stepA (Or.inr ⟨by rw [h.1]; linarith, hlow⟩)
          (fun p hp hN => mem_turnLocus_low_of_mem_fingerCores hμ hμs ha hP hp hN)
          (line_transversal hμ hμh ?_ ?_ hΛy)
        · rw [abs_of_nonneg (by linarith [h.2.2.1])]
          linarith [h.2.2.1]
        · rw [h.1, ← hh, ← abs_neg]
          congr 1
          ring
      · refine stepA' (Or.inr ⟨by rw [h.1]; linarith, by linarith⟩)
          (fun p hp hN => mem_turnLocus_high_of_mem_fingerCores hμ hμs ha hP hp hN)
          (line_transversal hμ hμh ?_ ?_ hΛy)
        · rw [abs_of_nonpos (by linarith [h.2.2.2])]
          linarith [h.2.2.2]
        · rw [h.1, ← hh, ← abs_neg]
          congr 1
          ring
    · -- on the upper half of the turn-back of `far` and `inn`
      obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
      obtain ⟨q1, q2⟩ := abs_le.1 hq
      exact stepB (Or.inr ⟨by rw [h1]; linarith, by rw [h0]; linarith, by rw [h0]; linarith⟩)
        (fun p hp hN => mem_turnLocus_far_of_mem_fingerCores hμ hμs ha hP hp hN)
        ((hS.isCapSign_upper_far hμ hμs ha hP).transversal hμ hμh (Or.inl rfl) h)
    · -- on the lower half of the turn-back of `far` and `inn`
      obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
      obtain ⟨q1, q2⟩ := abs_le.1 hq
      have ht := (hS.isCapSign_lower_far hμ hμs ha hP).transversal hμ hμh (Or.inr rfl) h
      rw [hfd, hfd] at ht
      refine stepB (Or.inr ⟨by rw [h1]; linarith, by rw [h0]; linarith, by rw [h0]; linarith⟩)
        (fun p hp hN => mem_turnLocus_far_of_mem_fingerCores hμ hμs ha hP hp hN) fun hz => ht ?_
      linear_combination -hz
    · -- on the upper half of the turn-back of `out` and `inn`
      obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
      obtain ⟨q1, q2⟩ := abs_le.1 hq
      have ht := (hS.isCapSign_upper_out hμ hμs ha hP).transversal hμ hμh (Or.inl rfl) h
      rw [hfd, hfd] at ht
      refine stepA (Or.inl ⟨by rw [h1]; linarith, by rw [h0]; linarith⟩)
        (fun p hp hN => mem_turnLocus_low_of_mem_fingerCores hμ hμs ha hP hp hN) fun hz => ht ?_
      linear_combination -hz
    · -- on the lower half of the turn-back of `out` and `inn`
      obtain ⟨r, q, h8, hr, hq, -, h0, h1, -⟩ := exists_of_mem_halfTurn hμ hμh h
      obtain ⟨q1, q2⟩ := abs_le.1 hq
      exact stepA' (Or.inl ⟨by rw [h1]; linarith, by rw [h0]; linarith⟩)
        (fun p hp hN => mem_turnLocus_high_of_mem_fingerCores hμ hμs ha hP hp hN)
        ((hS.isCapSign_lower_out hμ hμs ha hP).transversal hμ hμh (Or.inr rfl) h)

end Skein.Fibred

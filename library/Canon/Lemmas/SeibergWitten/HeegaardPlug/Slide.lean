/-
Lines of exact fields that slide in the neck of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CalmPoints
import Canon.Manifold.CompactIsotopy

/-!
# Lines that slide

In the neck of a handle the plane `p 2 = 0` consists of lines of the field. We move one of them in
this plane, and change the metric there. Exact fields that belong to the moving line have length one
along it, to second order.

## Main definitions

* `SeibergWitten.HeegaardPlug.Slide`: a line that moves in the plane of a neck, and a metric.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide`: exact fields that belong to such a line.
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillAt`: the slide passes a static field.
-/

open Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A line that moves in the plane `y = 0` of a neck with the coordinates `(x + i y, t)`, where the
metric is `((dx + b dt) / k) ^ 2 + dy ^ 2 + dt ^ 2`. At the time `s` it consists of the points
`(curve (s, t), t)`. For `t < first` and `last < t` nothing happens. -/
structure Slide where
  /-- The first coordinate of the line. -/
  curve : ℝ × ℝ → ℝ
  /-- The number `b`. -/
  shear : ℝ × ℝ → ℝ
  /-- The number `k`. -/
  width : ℝ × ℝ → ℝ
  /-- The line moves from here on. -/
  first : ℝ
  /-- The line moves up to here. -/
  last : ℝ

namespace Slide

variable (E : Slide)

/-- The slope of the line at the time `s`. -/
def slope (s t : ℝ) : ℝ := deriv (fun t => E.curve (s, t)) t

/-- Lines with the slope of the line at the time `s` are closer to each other by this factor than
their first coordinates. -/
def density (s x t : ℝ) : ℝ := (√((E.slope s t + E.shear (x, t)) ^ 2 + E.width (x, t) ^ 2))⁻¹

/-- The field of the one-form `- y f (dx - m dt)`, where `m` is the slope of the line at the time
`s` and `f` is the density. In the plane `y = 0` it has length one, to second order. -/
def vector (s : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  let x := p.1.re
  let t := p.2
  E.width (x, t) • (⟨E.slope s t * E.density s x t, -(p.1.im *
    (deriv (fun t => E.density s x t) t + E.slope s t * deriv (fun x => E.density s x t) x))⟩,
      E.density s x t)

/-- The metric has the period `w`, and it is nearly flat. The line has a small slope. It moves in
the inner part of a neck of the length `d`. -/
structure IsFlat (w d : ℝ) : Prop where
  contDiff_curve : ContDiff ℝ ∞ E.curve
  contDiff_shear : ContDiff ℝ ∞ E.shear
  contDiff_width : ContDiff ℝ ∞ E.width
  shear_add (x t : ℝ) : E.shear (x + w, t) = E.shear (x, t)
  width_add (x t : ℝ) : E.width (x + w, t) = E.width (x, t)
  abs_slope_add_le (s x t : ℝ) : |E.slope s t + E.shear (x, t)| ≤ 1 / 8
  abs_width_sub_le (x t : ℝ) : |E.width (x, t) - 1| ≤ 1 / 8
  one_le : 1 ≤ E.first
  lt : E.first < E.last
  le_sub : E.last ≤ d - 1
  curve_eq (s t : ℝ) (ht : t ∉ Icc E.first E.last) : E.curve (s, t) = E.curve (0, t)
  shear_eq_zero (x t : ℝ) (ht : t ∉ Icc E.first E.last) : E.shear (x, t) = 0
  width_eq_one (x t : ℝ) (ht : t ∉ Icc E.first E.last) : E.width (x, t) = 1

/-- The part of a handle in which the line moves. -/
def part {w d : ℝ} (H : Handle w d) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | √(p 0 ^ 2 + p 1 ^ 2) ∈ Icc (H.radius E.first) (H.radius E.last) ∧ |p 2| ≤ 1}

end Slide

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)

/-- The coordinates `(x + i y, t)` in the neck of the handle `j`. -/
def neck (p : ℂ × ℝ) : M := N.handle j (neckPoint w H.radius p)

/-- For `|y| < r` the metric of `G` in the neck of the handle `j` is that of the slide `E`, if all
lengths are divided by `μ`. -/
def HasNeckMetric (E : Slide) (r : ℝ) (G : ExactField o) : Prop :=
  ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| < r → ∀ (q : ℂ × ℝ) (u : Fin 3 → ℝ),
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (z, t) q = G.vector u (N.neck j (z, t)) →
      u ⬝ᵥ u = μ ^ 2 * (((q.1.re + E.shear (z.re, t) * q.2) / E.width (z.re, t)) ^ 2 +
        q.1.im ^ 2 + q.2 ^ 2)

/-- The isotopy `Θ` moves the exact fields `K s`, and in the neck of the handle `j` it moves a line
as the slide `E` does. Off the part of the handle where the line moves `Θ` rests, and the frame is
that of `N`. Near the plane of the neck the fields have the metric of the slide, and near the line
they are the fields of the slide. -/
structure IsSlide (E : Slide) (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : ℝ → ExactField o) : Prop where
  isFlat : E.IsFlat w d
  isIsotopy : IsCompactlySupportedIsotopy (𝓡 3) Θ
  frame_eq (s : ℝ) : (K s).frame = (K 0).frame
  pullback_form (s : ℝ) : pullback (𝓡 3) (𝓡 3) (Θ s) (K s).form = (K 0).form
  eq_of_notMem (x : M) (hx : x ∉ N.handle j '' E.part H) :
    (∀ s, Θ s x = x) ∧ ∀ k, (K 0).frame k x = N.frame k x
  exists_pos : ∃ r > 0, N.HasNeckMetric j E r (K 0) ∧ ∀ (s : ℝ) (z : ℂ) (t : ℝ), t ∈ Ioo 0 d →
    |z.im| < r → (∃ y : ℝ, (z.im = 0 → y = 0) ∧ Θ s (N.neck j (z, t)) =
      N.neck j (⟨z.re + E.curve (s, t) - E.curve (0, t), y⟩, t)) ∧
    (|z.re - E.curve (s, t)| < r →
      (K s).vector ((K s).field (N.neck j (z, t))) (N.neck j (z, t)) = (zeroSign j / μ) •
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (z, t) (E.vector s (z, t)))

/-- At the place `s` the slide `K` passes the static field `G`, whose lines lead the points `x i` of
the curves to the handles. The line in the neck is the same one. Near the calm points the fields and
the frames agree. Everywhere the matrix of the frame of the slide in that of `N` is symmetric and
positive definite, and no field between the two fields has a zero off the zeros of `G`. -/
structure IsStillAt (E : Slide) (K : ℝ → ExactField o) (y : SymmetricProductSpace S g)
    (x : Fin g ⊕ Fin g → ℝ) (G : ExactField o) (s : ℝ) : Prop where
  neck_eq (t : ℝ) (ht : t ∈ Ioo 0 d) : N.neck j ((E.curve (s, t) : ℂ), t) =
    N.neck j ((x j * Real.smoothTransition ((t - 1) / (d - 2)) : ℝ), t)
  eventually_eq : ∀ᶠ z in 𝓝ˢ (N.calm y x j),
    (K s).field z = G.field z ∧ ∀ k, (K 0).frame k z = N.frame k z
  posDef (z : M) : (frameMatrix N.isFrame (K 0).frame z).PosDef
  eq_zero (z : M) (t : ℝ) (ht : t ∈ Icc 0 1) (h : (1 - t) • G.field z + t • (K s).field z = 0) :
    G.field z = 0

end AlignedField

end SeibergWitten.HeegaardPlug

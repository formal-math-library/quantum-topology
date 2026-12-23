/-
Exact fields with handles in the place of the zeros of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Collar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStrip

/-!
# Aligned fields

The complex of a three-manifold belongs to fields with linear zeros. To count its trajectories we
compare them with fields in which the handles are made to measure: each has a flat tube about the
line of a given point of the diagram. Outside a small set nothing changes.

The pages end at a short distance from the curves of the diagram. Behind them the circles are
squeezed until they are as small as the handle.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsSqueeze`: the complex structure behind the pages.
* `SeibergWitten.HeegaardPlug.ExactField.IsScaled`: a part of a field is like one on `ℝ³`.
* `SeibergWitten.HeegaardPlug.AlignedField`: these fields.
* `SeibergWitten.HeegaardPlug.AlignedField.IsFlat`: their handles lie in the flat balls of a field.
-/

open Complex HeegaardFloer Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- In the coordinates `P` of a collar the complex structure of the surface takes `1` to `ν`. It
changes with the time `t ≥ 0`, and in the end the circles shrink like `exp (-t)`. A line that comes
in at a slope is moved by as much as in the surface in the time one. -/
structure IsSqueeze {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (w δ : ℝ) (P : ℂ → S)
    (ν : ℂ × ℝ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ ν ({z | |z.im| < δ} ×ˢ univ)
  add_period (z : ℂ) (t : ℝ) : ν (z + w, t) = ν (z, t)
  im_pos (z : ℂ) (t : ℝ) (hz : |z.im| < δ) : 0 < (ν (z, t)).im
  mfderiv_apply (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ≤ 1 / 8) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (ν (z, t))) =
      I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (1 : ℂ))
  exists_eq_exp : ∃ k : ℝ, 0 < k ∧ ∀ z t, |z.im| < δ → 1 ≤ t → ν (z, t) = k * Real.exp (-2 * t) * I
  integral_eq (x : ℝ) : ∫ t in Ioi (0 : ℝ), ν (x, t) = ν (x, 0)

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- In the coordinates `φ` on the ball of radius `B` the exact field `N` is `σ` times the field `H`
on `ℝ³`, if all lengths are multiplied by `μ`. -/
structure ExactField.IsScaled (N : ExactField o)
    (H : ExactField (Manifold.Orientation.euclidean 3)) (σ μ B : ℝ)
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M) : Prop where
  isSmoothChart : IsSmoothChart (𝓡 3) (𝓡 3) φ
  source_eq : φ.source = ball 0 B
  mfderiv_frame (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) (k : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) φ p (H.frame k p) = μ • N.frame k (φ p)
  field_apply (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ball 0 B) : N.field (φ p) = σ • H.field p

/-- The sign of a zero: the lines of the curves `a` begin at a zero, and those of `b` end at one. -/
def zeroSign : Fin g ⊕ Fin g → ℝ := Sum.elim (fun _ => 1) fun _ => -1

/-- An exact field that is equal to `F` off the set `A`, and has the handle `H` in the scale `μ` at
each zero. The two-form changes in the cores of the handles only. The pages end at the times `1 + ε`
and `2 - ε`. Behind them the collars `P` are squeezed by `ν` until the handles begin. The lines
behind the pages and those of the points `P j 0` in the handles are lines of `F`, and nowhere is the
field opposite to `F`. -/
structure AlignedField (F : PlugField o ι a b c thin T L) (A : Set M) (H : Handle w d)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ μ B : ℝ)
    extends ExactField o where
  /-- Coordinates at the zeros. -/
  handle : Fin g ⊕ Fin g → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M
  /-- Coordinates along the lines behind the pages. -/
  line : Fin g ⊕ Fin g → ℂ × ℝ → M
  /-- The times from the pages to the ends of the necks. -/
  delay : Fin g ⊕ Fin g → ℝ
  /-- Until this time before the ends of the necks, in units of `μ`, the lines fill the collars. -/
  reach : ℝ
  frame_eq (x : M) (hx : x ∉ A) (k : Fin 3) : frame k x = F.frame k x
  form_eq (x : M) (hx : ∀ j, x ∉ handle j '' closedBall 0 H.core) : form x = F.form x
  abs_form_sub_le (x : M) (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u ≤ 1) :
    |form x (fun _ => F.vector u x) - F.form x (fun _ => F.vector u x)| ≤ μ
  exists_path : ∃ Q : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
    (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => Q p i j) ∧ (∀ p, 0 < (Q p).det) ∧
      (∀ x, Q (0, x) = 1) ∧ (∀ i x, frame i x = ∑ j, Q (1, x) i j • F.frame j x) ∧
        ∀ s, ∀ x ∉ A, Q (s, x) = 1
  vector_ne (x : M) (hx : field x ≠ 0) (k : ℝ) (hk : 0 ≤ k) :
    toExactField.vector (field x) x ≠ -k • F.vector (F.field x) x
  isScaled (j : Fin g ⊕ Fin g) : toExactField.IsScaled H.toExactField (zeroSign j) μ B (handle j)
  handle_zero (j : Fin g ⊕ Fin g) :
    handle j 0 = Sum.elim (fun i => F.lower i 0) (fun i => F.upper i 0) j
  handle_subset (j : Fin g ⊕ Fin g) : (handle j).target ⊆ A
  exists_page_eq_axis (j : Fin g ⊕ Fin g) (r : ℝ) (hr : r ∈ Ioo 0 B) :
    ∃ t, (P j 0, t) ∈ F.page.source ∧ F.page (P j 0, t) = handle j (spacePoint (r, 0))
  dotProduct_self (x : M) (hx : ∀ j, x ∉ handle j '' closedBall 0 H.core) : field x ⬝ᵥ field x = 1
  lt_delay (j : Fin g ⊕ Fin g) : μ * (d + 2) < delay j
  turn_eq (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ)
    (ht : t ∈ Icc μ (delay j - μ * (d + 1))) :
    ν j (z, t / μ) = μ ^ 2 * H.stretch ((delay j - t) / μ) ^ 2 * I
  exp_le (j : Fin g ⊕ Fin g) (t : ℝ) (ht : t ∈ Icc 0 (delay j)) :
    δ * Real.exp (-2 * t / μ) ≤ μ ^ 2 * H.stretch ((delay j - t) / μ) ^ 2
  height_eq_zero (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ) : F.height (P j z) = 0
  page_mem (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ∈ Ioo (-δ) (μ / 16)) :
    (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t)) ∈ F.page.source
  line_eq_page (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : t ∈ Ioo (-δ) (μ / 16)) :
    line j (z, t) = F.page (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε + t))
  line_eq_handle (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (ht : 0 < t) (hz : |z.im| < H.stretch t ^ 2)
    (hB : neckPoint w H.radius (z, t) ∈ ball 0 B) :
    line j (z.re + zeroSign j * μ ^ 2 * z.im * I, delay j - μ * t) =
      handle j (neckPoint w H.radius (z, t))
  isLineStrip_wide (j : Fin g ⊕ Fin g) : toExactField.IsLineStrip (-zeroSign j) w
    (wideDomain δ μ (delay j - μ * reach) (-δ) (delay j)) (line j)
  isLineMap_wide (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ wideDomain δ μ (delay j - μ * reach) (-δ) (delay j - μ * (d + 1))) :
    toExactField.IsLineMap (-zeroSign j) (ν j (p.1, p.2 / μ)) (line j) p
  exists_page_eq_line_wide (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ wideDomain δ μ (delay j - μ * reach) (-δ) (delay j)) :
    ∃ t, (P j p.1, t) ∈ F.page.source ∧ F.page (P j p.1, t) = line j p
  line_mem_wide (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ wideDomain δ μ (delay j - μ * reach) (-δ) (delay j)) (ht : 0 < p.2) : line j p ∈ A
  line_notMem_wide (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p ∈ wideDomain δ μ (delay j - μ * reach) (-δ) (delay j)) :
    line j p ∉ handle j '' closedBall 0 (H.radius 0)
  disjoint_wide : Pairwise fun i j => Disjoint
    ((handle i).target ∪ line i '' wideDomain δ μ (delay i - μ * reach) (-δ) (delay i))
    ((handle j).target ∪ line j '' wideDomain δ μ (delay j - μ * reach) (-δ) (delay j))

namespace AlignedField

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g)

/-- The handles lie in the flat balls `f` of a field, with the factor `ρ` for lengths. -/
def IsFlat (ρ : ℝ) (f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M) : Prop :=
  ∀ j, ∃ l α : ℝ, 0 < l ∧ ρ ^ 2 * l ^ 3 = μ ^ 2 ∧ ∀ p : ℂ × ℝ, spacePoint p ∈ ball 0 B →
    l * ‖spacePoint p‖ < 1 ∧ N.handle j (spacePoint p) = f j (l * exp (α * I) * p.1, l * p.2)

theorem isLineStrip :
    N.IsLineStrip (-zeroSign j) w (lineDomain δ μ (-δ) (N.delay j)) (N.line j) :=
  (N.isLineStrip_wide j).mono (isOpen_lineDomain _ _ _ _) lineDomain_subset_wideDomain

theorem isLineMap (z : ℂ) (t : ℝ) (ht : t ∈ Ioo (-δ) (N.delay j - μ * (d + 1)))
    (hz : |z.im| < δ * Real.exp (-2 * max t 0 / μ)) :
    N.IsLineMap (-zeroSign j) (ν j (z, t / μ)) (N.line j) (z, t) :=
  N.isLineMap_wide j (z, t) (lineDomain_subset_wideDomain ⟨ht, hz⟩)

theorem exists_page_eq_line (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    ∃ t, (P j p.1, t) ∈ F.page.source ∧ F.page (P j p.1, t) = N.line j p :=
  N.exists_page_eq_line_wide j p (lineDomain_subset_wideDomain hp)

theorem line_mem (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (ht : 0 < p.2) :
    N.line j p ∈ A :=
  N.line_mem_wide j p (lineDomain_subset_wideDomain hp) ht

theorem line_notMem (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    N.line j p ∉ N.handle j '' closedBall 0 (H.radius 0) :=
  N.line_notMem_wide j p (lineDomain_subset_wideDomain hp)

theorem disjoint : Pairwise fun i j => Disjoint
    ((N.handle i).target ∪ N.line i '' lineDomain δ μ (-δ) (N.delay i))
    ((N.handle j).target ∪ N.line j '' lineDomain δ μ (-δ) (N.delay j)) := fun _ _ hij =>
  (N.disjoint_wide hij).mono
    (union_subset_union_right _ (image_mono lineDomain_subset_wideDomain))
    (union_subset_union_right _ (image_mono lineDomain_subset_wideDomain))

end AlignedField

end SeibergWitten.HeegaardPlug

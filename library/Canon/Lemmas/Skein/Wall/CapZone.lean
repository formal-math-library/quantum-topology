/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CapWindows

/-!
# The pieces of the surgery at the cap as windows, and the cut at `x₀ = 231/100`

The surgery at the cap (`Skein.KRel.IsStrandParam.exists_capParam_windows`) gives a
parametrisation `(c₃, a₃)` of the third tangle of the picture of an exchange of states in which
every piece of the surgery is an affine window of a band.  This file reads the windows as
lengthwise pieces, and locates the part `x₀ ≤ 231/100` of the half-ball of the picture, which
the cap sweeps between its parameters `q = -9/10` and `q = 9/10`.

## Main statements

* `Skein.KRel.isLengthwisePieceAt_of_window`: a strip which is an affine window of a band over
  an open set of parameters is a lengthwise piece of the band, at interior parameters.
* `Skein.KRel.isLengthwisePieceAt_capPieceMap_of_window`: a piece of the surgery which is a
  window of a band is a lengthwise piece of it, also within the margin of a mated end.
* `Skein.KRel.IsStrandParam.isLengthwisePieceAt_capPieceMap_none_upper`, `…_lower`: near its
  ends the cap piece is a lengthwise piece of the rectangles of the two strands.
* `Skein.KRel.IsStrandParam.capPieceMap_none_mem_iff`: the points of the cap piece in the part
  `x₀ ≤ 231/100` of the half-ball are those between the two cuts.
* `Skein.KRel.IsStrandParam.runsAlongAt_of_windows`: the parametrisation with standard strands
  runs along a parametrisation in which the pieces are windows, at every parameter whose core
  point is off the part `x₀ ≤ 231/100` of the half-ball and off the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

open RibbonSurgery

/-! ### Affine windows -/

section Window

variable {M : Type*} {R b : ℝ × ℝ → M} {s₀ w : ℝ}

/-- **A window is a lengthwise piece.**  Let the band `b` be the strip `R` along the affine
window `x ↦ s₀ + w x` over an open set `U` of parameters of the strip, the window lying in a
set `D`.  Then at every parameter `x` of `U` the strip is a lengthwise piece of the band, and
the parameter `s₀ + w x` of the band is an interior point of `D`. -/
theorem isLengthwisePieceAt_of_window {D U : Set ℝ} (hw : w ≠ 0) (hU : IsOpen U)
    (hwin : ∀ x ∈ U, s₀ + w * x ∈ D ∧ ∀ t ∈ Icc (-1 : ℝ) 1, b (s₀ + w * x, t) = R (x, t))
    {x : ℝ} (hx : x ∈ U) :
    s₀ + w * x ∈ interior D ∧ IsLengthwisePieceAt R b x (s₀ + w * x) := by
  constructor
  · refine mem_interior.2 ⟨(fun s => (s - s₀) / w) ⁻¹' U, fun s hs => ?_,
      hU.preimage (by fun_prop), ?_⟩
    · have h1 := (hwin _ hs).1
      rwa [mul_div_cancel₀ _ hw, add_sub_cancel] at h1
    · show (s₀ + w * x - s₀) / w ∈ U
      rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hw]
  · refine ⟨w, hw, ?_⟩
    filter_upwards [hU.mem_nhds hx] with x₁ hx₁ t ht
    rw [← (hwin x₁ hx₁).2 t ht]
    congr 2
    ring

end Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ} {q : ℝ → ℝ} {n₃ m₃ : ℕ} {c₃ : Fin n₃ → ℝ × ℝ → S × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → S × ℝ}

/-! ### The pieces as lengthwise pieces -/

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- A piece of the surgery at the cap which is a window of a band is a lengthwise piece of this
band at every parameter inside its length or within the margin of a mated end, and the
parameter of the band is an interior one. -/
theorem isLengthwisePieceAt_capPieceMap_of_window {p : Option (Fin n ⊕ Fin m)}
    {k : Fin n₃ ⊕ Fin m₃} {s₀ w : ℝ} (hw : w ≠ 0)
    (hwin : ∀ x, (0 ≤ x ∨ (capPieceMate (n := n) ju jl eu el (p, false) ≠ none ∧
          -(1 / (8 * (μu + μl))) < x)) →
        (x ≤ capPieceLen ju jl eu el μu μl p ∨ (capPieceMate (n := n) ju jl eu el (p, true) ≠ none ∧
          x < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))) →
        s₀ + w * x ∈ coreDom (n := n₃) (m := m₃) k ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c₃ a₃ k (s₀ + w * x, t) =
          capPieceMap ju jl eu el μu μl ψ f q c a p (x, t))
    {x : ℝ} (hx0 : 0 < x ∨ (capPieceMate (n := n) ju jl eu el (p, false) ≠ none ∧
      -(1 / (8 * (μu + μl))) < x))
    (hx1 : x < capPieceLen ju jl eu el μu μl p ∨
      (capPieceMate (n := n) ju jl eu el (p, true) ≠ none ∧
        x < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))) :
    s₀ + w * x ∈ interior (coreDom (n := n₃) (m := m₃) k) ∧
      IsLengthwisePieceAt (capPieceMap ju jl eu el μu μl ψ f q c a p) (Sum.elim c₃ a₃ k) x
        (s₀ + w * x) := by
  have h1 : IsOpen {x : ℝ | 0 < x ∨ (capPieceMate (n := n) ju jl eu el (p, false) ≠ none ∧
      -(1 / (8 * (μu + μl))) < x)} :=
    (isOpen_lt continuous_const continuous_id).union
      (isOpen_const.inter (isOpen_lt continuous_const continuous_id))
  have h2 : IsOpen {x : ℝ | x < capPieceLen ju jl eu el μu μl p ∨
      (capPieceMate (n := n) ju jl eu el (p, true) ≠ none ∧
        x < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))} :=
    (isOpen_lt continuous_id continuous_const).union
      (isOpen_const.inter (isOpen_lt continuous_id continuous_const))
  exact isLengthwisePieceAt_of_window hw (h1.inter h2)
    (fun y hy => hwin y (hy.1.imp le_of_lt id) (hy.2.imp le_of_lt id)) ⟨hx0, hx1⟩

namespace IsStrandParam

/-- Near its first end the cap piece is a lengthwise piece of the rectangle of the upper
strand, at an interior parameter. -/
theorem isLengthwisePieceAt_capPieceMap_none_upper
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w)) {x : ℝ} (hx : |x| < 1 / (8 * μu)) :
    fromEnd eu (19 / 8 / μu - x) ∈ interior (coreDom (n := n) (m := m) (Sum.inr ju)) ∧
      IsLengthwisePieceAt (capPieceMap ju jl eu el μu μl ψ f q c a none)
        (Sum.elim c a (Sum.inr ju)) x (fromEnd eu (19 / 8 / μu - x)) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have h52 := h.speed_upper
  have h8 : 0 < 1 / (8 * μu) := by positivity
  have e19 : 19 / 8 / μu = 19 * (1 / (8 * μu)) := by
    field_simp
  have e52 : 5 / 2 / μu = 20 * (1 / (8 * μu)) := by
    field_simp
    norm_num
  have h1 : 5 / 2 / μu ≤ 1 := (div_le_one hμu).2 h52
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hkey : ∀ x₁ : ℝ, |x₁| < 1 / (8 * μu) → ∀ t ∈ Icc (-1 : ℝ) 1,
      a ju (fromEnd eu (19 / 8 / μu - x₁), t) =
        capPieceMap ju jl eu el μu μl ψ f q c a none (x₁, t) := by
    intro x₁ hx₁ t ht
    obtain ⟨h3, h4⟩ := abs_lt.1 hx₁
    have e1 : capPieceMap ju jl eu el μu μl ψ f q c a none (x₁, t) =
        upperStrand ψ f (19 / 8 - μu * x₁, t) :=
      endChart_cap_false (ju := ju) (jl := jl) (eu := eu) (el := el) (c := c) (a := a) hμu hμl
        hq0 h4.le t
    rw [e1, h.upper (19 / 8 / μu - x₁) ⟨by rw [e19]; linarith, by rw [e19, e52]; linarith⟩ t ht]
    congr 2
    field_simp
  have hnhds : ∀ᶠ x₁ in 𝓝 x, |x₁| < 1 / (8 * μu) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have hτ0 : 0 < 19 / 8 / μu - x := by rw [e19]; linarith
  have hτ1 : 19 / 8 / μu - x < 1 := by
    have : 19 / 8 / μu - x < 5 / 2 / μu := by rw [e19, e52]; linarith
    linarith
  constructor
  · rw [coreDom_inr, interior_Icc]
    cases eu
    · exact ⟨hτ0, hτ1⟩
    · exact ⟨by rw [fromEnd_true]; linarith, by rw [fromEnd_true]; linarith⟩
  · cases eu
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [hnhds] with x₁ hx₁ t ht
      rw [← hkey x₁ hx₁ t ht]
      show a ju (_, t) = a ju (_, t)
      congr 2
      rw [fromEnd_false, fromEnd_false]
      ring
    · refine ⟨1, one_ne_zero, ?_⟩
      filter_upwards [hnhds] with x₁ hx₁ t ht
      rw [← hkey x₁ hx₁ t ht]
      show a ju (_, t) = a ju (_, t)
      congr 2
      rw [fromEnd_true, fromEnd_true]
      ring

/-- Near its second end the cap piece is a lengthwise piece of the rectangle of the lower
strand, at an interior parameter. -/
theorem isLengthwisePieceAt_capPieceMap_none_lower
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) {x : ℝ}
    (hx : |capPieceLen (n := n) ju jl eu el μu μl none - x| < 1 / (8 * μl)) :
    fromEnd el (19 / 8 / μl - (capPieceLen (n := n) ju jl eu el μu μl none - x)) ∈
        interior (coreDom (n := n) (m := m) (Sum.inr jl)) ∧
      IsLengthwisePieceAt (capPieceMap ju jl eu el μu μl ψ f q c a none)
        (Sum.elim c a (Sum.inr jl)) x
        (fromEnd el (19 / 8 / μl - (capPieceLen (n := n) ju jl eu el μu μl none - x))) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have h52 := h.speed_lower
  have h8 : 0 < 1 / (8 * μl) := by positivity
  have e19 : 19 / 8 / μl = 19 * (1 / (8 * μl)) := by
    field_simp
  have e52 : 5 / 2 / μl = 20 * (1 / (8 * μl)) := by
    field_simp
    norm_num
  have h1 : 5 / 2 / μl ≤ 1 := (div_le_one hμl).2 h52
  set ℓ : ℝ := capPieceLen (n := n) ju jl eu el μu μl none with hℓ
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hkey : ∀ x₁ : ℝ, |ℓ - x₁| < 1 / (8 * μl) → ∀ t ∈ Icc (-1 : ℝ) 1,
      a jl (fromEnd el (19 / 8 / μl - (ℓ - x₁)), t) =
        capPieceMap ju jl eu el μu μl ψ f q c a none (x₁, t) := by
    intro x₁ hx₁ t ht
    obtain ⟨h3, h4⟩ := abs_lt.1 hx₁
    have e1 : capPieceMap ju jl eu el μu μl ψ f q c a none (ℓ - (ℓ - x₁), t) =
        lowerStrand ψ f (19 / 8 - μl * (ℓ - x₁), t) :=
      endChart_cap_true (ju := ju) (jl := jl) (eu := eu) (el := el) (c := c) (a := a) hμu
        hμl hq1 h4.le t
    rw [sub_sub_cancel] at e1
    rw [e1, h.lower (19 / 8 / μl - (ℓ - x₁)) ⟨by rw [e19]; linarith, by rw [e19, e52]; linarith⟩
      t ht]
    congr 2
    field_simp
  have hnhds : ∀ᶠ x₁ in 𝓝 x, |ℓ - x₁| < 1 / (8 * μl) :=
    (isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_id))
      continuous_const).mem_nhds hx
  have hτ0 : 0 < 19 / 8 / μl - (ℓ - x) := by rw [e19]; linarith
  have hτ1 : 19 / 8 / μl - (ℓ - x) < 1 := by
    have : 19 / 8 / μl - (ℓ - x) < 5 / 2 / μl := by rw [e19, e52]; linarith
    linarith
  constructor
  · rw [coreDom_inr, interior_Icc]
    cases el
    · exact ⟨hτ0, hτ1⟩
    · exact ⟨by rw [fromEnd_true]; linarith, by rw [fromEnd_true]; linarith⟩
  · cases el
    · refine ⟨1, one_ne_zero, ?_⟩
      filter_upwards [hnhds] with x₁ hx₁ t ht
      rw [← hkey x₁ hx₁ t ht]
      show a jl (_, t) = a jl (_, t)
      congr 2
      rw [fromEnd_false, fromEnd_false]
      ring
    · refine ⟨-1, by norm_num, ?_⟩
      filter_upwards [hnhds] with x₁ hx₁ t ht
      rw [← hkey x₁ hx₁ t ht]
      show a jl (_, t) = a jl (_, t)
      congr 2
      rw [fromEnd_true, fromEnd_true]
      ring

/-! ### The zone `x₀ ≤ 231/100` -/

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The parameter of the cap at the two cuts: `q = -9/10` at the distance `13 / (200 μu)` from
the first end of the cap piece and `q = 9/10` at the distance `13 / (200 μl)` from its second
end. -/
theorem capParam_cut (hμu : 0 < μu) (hμl : 0 < μl)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) :
    q ((μu + μl) * (13 / (200 * μu) - 1 / (8 * μu))) = -(9 / 10) ∧
      q ((μu + μl) * (capPieceLen (n := n) ju jl eu el μu μl none - 13 / (200 * μl) -
        1 / (8 * μu))) = 9 / 10 := by
  have hμ : 0 < μu + μl := add_pos hμu hμl
  have h81 : √(81 / 100 : ℝ) = 9 / 10 := by
    rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · have e : (μu + μl) * (13 / (200 * μu) - 1 / (8 * μu)) = -(3 / 50) * ((μu + μl) / μu) := by
      field_simp
      ring
    have hw : (μu + μl) * (13 / (200 * μu) - 1 / (8 * μu)) ≤ 0 := by
      rw [e]
      have : 0 < (μu + μl) / μu := by positivity
      nlinarith
    have e' : 3 / 4 - μu / (μu + μl) * ((μu + μl) * (13 / (200 * μu) - 1 / (8 * μu))) =
        81 / 100 := by
      field_simp
      ring
    rw [hq0 _ hw, e', h81]
  · change q ((μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) -
      13 / (200 * μl) - 1 / (8 * μu))) = 9 / 10
    have e : (μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) -
        13 / (200 * μl) - 1 / (8 * μu)) = 1 / 2 + 3 / 50 * ((μu + μl) / μl) := by
      field_simp
      ring
    have hw : 1 / 2 ≤ (μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) -
        13 / (200 * μl) - 1 / (8 * μu)) := by
      rw [e]
      have : 0 < (μu + μl) / μl := by positivity
      linarith
    have e' : 3 / 4 + μl / (μu + μl) * ((μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) +
        1 / (8 * μl) - 13 / (200 * μl) - 1 / (8 * μu)) - 1 / 2) = 81 / 100 := by
      rw [e]
      field_simp
      ring
    rw [hq1 _ hw, e', h81]

/-- **The cap piece in the zone `x₀ ≤ 231/100`.**  A point of the cap piece lies in the part
`x₀ ≤ 231/100` of the half-ball exactly when its parameter is between the two cuts. -/
theorem capPieceMap_none_mem_iff (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hq' : ∀ w, 0 < deriv q w) (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) {y : ℝ}
    (hy : y ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    capPieceMap ju jl eu el μu μl ψ f q c a none (y, t) ∈
        Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) ↔
      y ∈ Icc (13 / (200 * μu))
        (capPieceLen (n := n) ju jl eu el μu μl none - 13 / (200 * μl)) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  have hmono : StrictMono q := strictMono_of_deriv_pos hq'
  obtain ⟨hc0, hc1⟩ := capParam_cut (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el)
    hμu hμl hq0 hq1
  have hsq := capParam_sq_le (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) hμu hμl hq'
    hq0 hq1 hy
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = q ((μu + μl) * (y - 1 / (8 * μu))) := ⟨_, rfl⟩
  rw [← hQ] at hsq
  have hpt : capPieceMap ju jl eu el μu μl ψ f q c a none (y, t) =
      halfChart ψ f (capCurve (Q, t)) := by
    rw [hQ]
    rfl
  have hbox : capCurve (Q, t) ∈ halfBox :=
    capCurve_mem_halfBox_of_sq_le (by show Q ^ 2 ≤ 3 / 2; linarith) ht
  have h1 : capPieceMap ju jl eu el μu μl ψ f q c a none (y, t) ∈
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) ↔ Q ^ 2 ≤ 81 / 100 := by
    rw [hpt, image_halfBall_le_eq]
    constructor
    · rintro ⟨z, ⟨hz, hz2⟩, he⟩
      have hz2' : z.1.1 ≤ 231 / 100 := hz2
      rw [injOn_halfChart h.injOn_chart h.height.2 hz hbox he] at hz2'
      have h3 : 3 / 2 + Q ^ 2 ≤ 231 / 100 := hz2'
      linarith
    · intro hQ2
      exact ⟨capCurve (Q, t), ⟨hbox, by show 3 / 2 + Q ^ 2 ≤ 231 / 100; linarith⟩, rfl⟩
  have h2 : Q ^ 2 ≤ 81 / 100 ↔ -(9 / 10) ≤ Q ∧ Q ≤ 9 / 10 := by
    constructor
    · intro hq2
      constructor <;> nlinarith
    · rintro ⟨h3, h4⟩
      nlinarith
  have h3 : -(9 / 10) ≤ Q ↔ 13 / (200 * μu) ≤ y := by
    rw [← hc0, hQ, hmono.le_iff_le, mul_le_mul_iff_right₀ hμ]
    constructor <;> intro h5 <;> linarith
  have h4 : Q ≤ 9 / 10 ↔ y ≤ capPieceLen (n := n) ju jl eu el μu μl none - 13 / (200 * μl) := by
    rw [← hc1, hQ, hmono.le_iff_le, mul_le_mul_iff_right₀ hμ]
    constructor <;> intro h5 <;> linarith
  rw [h1, h2, h3, h4]
  rfl

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The points of the upper strand over `x₀ ≤ 231/100` lie in the part `x₀ ≤ 231/100` of the
half-ball. -/
theorem upperStrand_mem_image_halfBall_cut {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) (231 / 100))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    upperStrand ψ f (x, s) ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) := by
  rw [image_halfBall_le_eq]
  exact ⟨upperStrandCurve (x, s),
    ⟨upperStrandCurve_mem_halfBox ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, hs⟩, hx.2⟩, rfl⟩

omit [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] in
/-- The points of the lower strand over `x₀ ≤ 231/100` lie in the part `x₀ ≤ 231/100` of the
half-ball. -/
theorem lowerStrand_mem_image_halfBall_cut {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) (231 / 100))
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    lowerStrand ψ f (x, s) ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) := by
  rw [image_halfBall_le_eq]
  exact ⟨lowerStrandCurve (x, s),
    ⟨lowerStrandCurve_mem_halfBox ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, hs⟩, hx.2⟩, rfl⟩

/-! ### The strands run along the windows -/

/-- **The parametrisation with standard strands runs along a parametrisation in which the
pieces of the surgery at the cap are windows**, at the parameters whose core point is not in
the part `x₀ ≤ 231/100` of the half-ball and not over the boundary: away from the cuts a band
is a piece of the surgery, and near a cut a strand is a part of the cap piece. -/
theorem runsAlongAt_of_windows (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (hwin : ∀ p, ∃ (k : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ), w ≠ 0 ∧
      ∀ x, (0 ≤ x ∨ (capPieceMate (n := n) ju jl eu el (p, false) ≠ none ∧
          -(1 / (8 * (μu + μl))) < x)) →
        (x ≤ capPieceLen ju jl eu el μu μl p ∨
          (capPieceMate (n := n) ju jl eu el (p, true) ≠ none ∧
            x < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))) →
        s₀ + w * x ∈ coreDom (n := n₃) (m := m₃) k ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c₃ a₃ k (s₀ + w * x, t) =
          capPieceMap ju jl eu el μu μl ψ f q c a p (x, t))
    (k₀ : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k₀)
    (hZ : core c a k₀ s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}))
    (hb : (core c a k₀ s).1 ∉ I.boundary S) : RunsAlongAt c a c₃ a₃ k₀ s := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  have hne := h.ne_and_lt.1
  obtain ⟨hρ0, -⟩ := h.capMargin_pos_lt
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h8u : 0 < 1 / (8 * μu) := by positivity
  have h8l : 0 < 1 / (8 * μl) := by positivity
  have hρu : 1 / (8 * (μu + μl)) < 1 / (8 * μu) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hρl : 1 / (8 * (μu + μl)) < 1 / (8 * μl) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlen : capPieceLen (n := n) ju jl eu el μu μl none =
      1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) := rfl
  have h2μ : 0 < 1 / (2 * (μu + μl)) := by positivity
  -- a parameter of the piece of a band, inside the length or the margin of a mated end
  have hpiece : ∀ (k : Fin n ⊕ Fin m) (x : ℝ),
      (0 < x ∨ (capPieceMate (n := n) ju jl eu el (some k, false) ≠ none ∧
        -(1 / (8 * (μu + μl))) < x)) →
      (x < capPieceLen ju jl eu el μu μl (some k) ∨
        (capPieceMate (n := n) ju jl eu el (some k, true) ≠ none ∧
          x < capPieceLen ju jl eu el μu μl (some k) + 1 / (8 * (μu + μl)))) →
      RunsAlongAt c a c₃ a₃ k (capPieceStart ju jl eu el μu μl k + x) := by
    intro k x hx0 hx1
    obtain ⟨k', s₀, w, hw, hwp⟩ := hwin (some k)
    obtain ⟨hint, hL⟩ := isLengthwisePieceAt_capPieceMap_of_window hw hwp hx0 hx1
    refine ⟨k', s₀ + w * x, hint,
      IsLengthwisePieceAt.trans ⟨1, one_ne_zero, Eventually.of_forall fun s₁ t _ => ?_⟩ hL⟩
    rw [capPieceMap_some]
    show Sum.elim c a k (capPieceStart ju jl eu el μu μl k +
      (x + 1 * (s₁ - (capPieceStart ju jl eu el μu μl k + x))), t) = Sum.elim c a k (s₁, t)
    rw [show capPieceStart ju jl eu el μu μl k +
      (x + 1 * (s₁ - (capPieceStart ju jl eu el μu μl k + x))) = s₁ by ring]
  rcases k₀ with i | j
  · -- a closed band is a piece, up to its period
    obtain ⟨k', s', hint, hL⟩ := hpiece (Sum.inl i) (Int.fract s)
      (Or.inr ⟨by simp [capPieceMate], by linarith [Int.fract_nonneg s]⟩)
      (Or.inl (Int.fract_lt_one s))
    refine ⟨k', s', hint,
      IsLengthwisePieceAt.trans ⟨1, one_ne_zero, Eventually.of_forall fun s₁ t _ => ?_⟩ hL⟩
    have e : capPieceStart ju jl eu el μu μl (Sum.inl i : Fin n ⊕ Fin m) + Int.fract s +
        1 * (s₁ - s) = s₁ + ((-⌊s⌋ : ℤ) : ℝ) := by
      show (0 : ℝ) + Int.fract s + 1 * (s₁ - s) = _
      rw [Int.fract]
      push_cast
      ring
    show c i (_, t) = c i (s₁, t)
    rw [e]
    exact apply_add_int_of_periodic (h.param.1.1.2.1 i) _ s₁ t
  · have hint : s ∈ Ioo (0 : ℝ) 1 := by
      have h1 := RibbonSurgery.mem_interior_coreDom h.param.1 hs
        fun hbd => hb ((mem_boundary_prod_iff _).1 hbd)
      rwa [coreDom_inr, interior_Icc] at h1
    by_cases hin : (0 < s - capTrim ju jl eu el μu μl j false ∨
        (capPieceMate (n := n) ju jl eu el (some (Sum.inr j), false) ≠ none ∧
          -(1 / (8 * (μu + μl))) < s - capTrim ju jl eu el μu μl j false)) ∧
      (s - capTrim ju jl eu el μu μl j false <
          capPieceLen (n := n) ju jl eu el μu μl (some (Sum.inr j)) ∨
        (capPieceMate (n := n) ju jl eu el (some (Sum.inr j), true) ≠ none ∧
          s - capTrim ju jl eu el μu μl j false <
            capPieceLen (n := n) ju jl eu el μu μl (some (Sum.inr j)) + 1 / (8 * (μu + μl))))
    · -- inside the piece of the rectangle
      have h1 := hpiece (Sum.inr j) (s - capTrim ju jl eu el μu μl j false) hin.1 hin.2
      have e : capPieceStart ju jl eu el μu μl (Sum.inr j : Fin n ⊕ Fin m) +
          (s - capTrim ju jl eu el μu μl j false) = s := by
        show capTrim ju jl eu el μu μl j false + (s - capTrim ju jl eu el μu μl j false) = s
        ring
      rwa [e] at h1
    · -- near a cut: the end of the cut and the distance from it
      obtain ⟨e, hm, hτ⟩ : ∃ e : Bool,
          capPieceMate (n := n) ju jl eu el (some (Sum.inr j), e) ≠ none ∧
            fromEnd e s ≤ capTrim ju jl eu el μu μl j e - 1 / (8 * (μu + μl)) := by
        rw [not_and_or] at hin
        rcases hin with hin | hin
        · rw [not_or, not_and] at hin
          have hm : capPieceMate (n := n) ju jl eu el (some (Sum.inr j), false) ≠ none := by
            intro hm
            rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
              (μl := μl) j false with ⟨-, -, hm'⟩ | ⟨-, -, hm'⟩ | ⟨-, -, ht, -⟩
            · rw [hm'] at hm
              exact absurd hm (by simp)
            · rw [hm'] at hm
              exact absurd hm (by simp)
            · rw [ht] at hin
              linarith [hin.1, hint.1]
          refine ⟨false, hm, ?_⟩
          have := hin.2 hm
          rw [fromEnd_false]
          linarith
        · rw [not_or, not_and] at hin
          have hlen' : capPieceLen (n := n) ju jl eu el μu μl (some (Sum.inr j)) =
              1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true := rfl
          rw [hlen'] at hin
          have hm : capPieceMate (n := n) ju jl eu el (some (Sum.inr j), true) ≠ none := by
            intro hm
            rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
              (μl := μl) j true with ⟨-, -, hm'⟩ | ⟨-, -, hm'⟩ | ⟨-, -, ht, -⟩
            · rw [hm'] at hm
              exact absurd hm (by simp)
            · rw [hm'] at hm
              exact absurd hm (by simp)
            · rw [ht] at hin
              linarith [hin.1, hint.2]
          refine ⟨true, hm, ?_⟩
          have := hin.2 hm
          rw [fromEnd_true]
          linarith
      have hτ0 : 0 < fromEnd e s := by
        cases e
        · exact hint.1
        · rw [fromEnd_true]
          linarith [hint.2]
      rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
        (μl := μl) j e with ⟨hje, htrim, -⟩ | ⟨hje, htrim, -⟩ | ⟨-, -, -, hm'⟩
      · -- the upper strand is the first part of the cap piece
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hje
        rw [htrim] at hτ
        have e19 : 19 / 8 / μu = 19 * (1 / (8 * μu)) := by
          field_simp
        have e52 : 5 / 2 / μu = 20 * (1 / (8 * μu)) := by
          field_simp
          norm_num
        have hcore : core c a (Sum.inr j) s = upperStrand ψ f (μu * fromEnd e s, 0) := by
          have h1 := h.upper (fromEnd e s) ⟨hτ0.le, by rw [e52]; rw [e19] at hτ; linarith⟩ 0 h0
          rwa [fromEnd_fromEnd] at h1
        have hx231 : 231 / 100 < μu * fromEnd e s := by
          by_contra hcon
          exact hZ (hcore ▸ upperStrand_mem_image_halfBall_cut
            ⟨mul_nonneg hμu.le hτ0.le, not_lt.1 hcon⟩ h0)
        have hτ231 : 231 / 100 * (8 * (1 / (8 * μu))) < fromEnd e s := by
          have e1 : 231 / 100 * (8 * (1 / (8 * μu))) = 231 / 100 / μu := by
            field_simp
          rw [e1, div_lt_iff₀ hμu]
          linarith
        have hx : |19 / 8 / μu - fromEnd e s| < 1 / (8 * μu) := by
          rw [abs_lt, e19]
          constructor <;> linarith
        obtain ⟨-, hS⟩ := h.isLengthwisePieceAt_capPieceMap_none_upper (q := q) hq0 hx
        rw [sub_sub_cancel, fromEnd_fromEnd] at hS
        obtain ⟨k', s₀, w, hw, hwp⟩ := hwin none
        obtain ⟨hint', hL⟩ := isLengthwisePieceAt_capPieceMap_of_window hw hwp
          (x := 19 / 8 / μu - fromEnd e s) (Or.inl (by linarith))
          (Or.inl (by rw [hlen, e19]; linarith))
        exact ⟨k', _, hint', hS.symm.trans hL⟩
      · -- the lower strand is the last part of the cap piece
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hje
        rw [htrim] at hτ
        have e19 : 19 / 8 / μl = 19 * (1 / (8 * μl)) := by
          field_simp
        have e52 : 5 / 2 / μl = 20 * (1 / (8 * μl)) := by
          field_simp
          norm_num
        have hcore : core c a (Sum.inr j) s = lowerStrand ψ f (μl * fromEnd e s, 0) := by
          have h1 := h.lower (fromEnd e s) ⟨hτ0.le, by rw [e52]; rw [e19] at hτ; linarith⟩ 0 h0
          rwa [fromEnd_fromEnd] at h1
        have hx231 : 231 / 100 < μl * fromEnd e s := by
          by_contra hcon
          exact hZ (hcore ▸ lowerStrand_mem_image_halfBall_cut
            ⟨mul_nonneg hμl.le hτ0.le, not_lt.1 hcon⟩ h0)
        have hτ231 : 231 / 100 * (8 * (1 / (8 * μl))) < fromEnd e s := by
          have e1 : 231 / 100 * (8 * (1 / (8 * μl))) = 231 / 100 / μl := by
            field_simp
          rw [e1, div_lt_iff₀ hμl]
          linarith
        obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = capPieceLen (n := n) ju j eu e μu μl none -
            (19 / 8 / μl - fromEnd e s) := ⟨_, rfl⟩
        have hxsub : capPieceLen (n := n) ju j eu e μu μl none - x =
            19 / 8 / μl - fromEnd e s := by
          rw [hxdef]
          ring
        have hx : |capPieceLen (n := n) ju j eu e μu μl none - x| < 1 / (8 * μl) := by
          rw [hxsub, abs_lt, e19]
          constructor <;> linarith
        obtain ⟨-, hS⟩ := h.isLengthwisePieceAt_capPieceMap_none_lower (q := q) hq1 hx
        rw [hxsub, sub_sub_cancel, fromEnd_fromEnd] at hS
        obtain ⟨k', s₀, w, hw, hwp⟩ := hwin none
        obtain ⟨hint', hL⟩ := isLengthwisePieceAt_capPieceMap_of_window hw hwp (x := x)
          (Or.inl (by rw [hxdef, hlen, e19]; linarith))
          (Or.inl (by rw [hxdef, e19]; linarith))
        exact ⟨k', _, hint', hS.symm.trans hL⟩
      · exact absurd hm' hm

end IsStrandParam

end Skein.KRel

/-
Transversals of a system of bands of the strip and the framed set of a germ in the box.
-/
import Canon.Lemmas.Skein.BigonBox
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Transversals of bands of the strip and the framed set of a germ in the box

The vocabulary in which the tangles of the thickened strip `[0, 1] × ℝ × ℝ` are compared with
the framed tangles of the box, inside the ball of a skein relation and outside it.

## Main definitions

* `Skein.Bigon.collarPt`: the squeeze of the thickened strip onto its middle third, which is
  what the collar at the time `1` does to the points that it does not shift.
* `Skein.Bigon.germFraming c a`: the framed set in the box of the germ `(c, a)`.
* `Skein.Bigon.IsTransversal c a f`: `f` is, on `[-1/2, 1/2]`, a segment across a band of the
  system `(c, a)`.
* `Skein.Bigon.endAt`, `Skein.Bigon.SameEndGerms a a' ε`: the arcs `a'` are near their ends
  identically arcs of `a` near their ends.
* `Skein.Bigon.pt3`, `Skein.Bigon.boxChart φ`: the chart of the box given by a chart `φ` of the
  thickened strip.

## Main statements

* `Skein.Bigon.IsBoxModel.framing_eq`: the framed set of a box model of a germ is the framed set
  of the germ.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m m' : ℕ}

/-- The squeeze of the thickened strip onto its middle third `1/3 ≤ x ≤ 2/3`: the collar at the
time `1` moves every point which is not shifted by this map. -/
def collarPt (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((projIcc 0 1 zero_le_one (squeeze 1 (p.1.1 : ℝ)), p.1.2), p.2)

/-- The framed set in the box of a germ: the images under `boxMap` of the points of the cores,
each with its vector `boxFrame`.  It is the framed set of every box model of the germ. -/
def germFraming (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, q = (boxMap (a j (t, 0)), boxFrame (a j) t)} ∪
    {q | ∃ i, ∃ t : ℝ, q = (boxMap (c i (t, 0)), boxFrame (c i) t)}

/-- The map `f` is, on `[-1/2, 1/2]`, a *transversal* of the system of bands `(c, a)`: the
segment `t ↦ b (s, t)` across a band `b` at a parameter `s` of its core.  (Only the half
`|t| ≤ 1/2` of the transversal is compared: there a band with ends and its germ `clampArc`
agree.) -/
def IsTransversal (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Prop :=
  ∃ k : Fin n ⊕ Fin m, ∃ s ∈ coreDom (n := n) (m := m) k,
    ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), Sum.elim c a k (s, t) = f t

/-- A transversal is known by its values on `[-1/2, 1/2]`. -/
theorem IsTransversal.congr {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {f g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTransversal c a f) (hfg : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = g t) :
    IsTransversal c a g := by
  obtain ⟨k, s, hs, hk⟩ := h
  exact ⟨k, s, hs, fun t ht => (hk t ht).trans (hfg t ht)⟩

/-- The transversals of a system of bands. -/
theorem isTransversal_elim (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) :
    IsTransversal c a fun t => Sum.elim c a k (s, t) :=
  ⟨k, s, hs, fun _ _ => rfl⟩

/-- The germ of a system of bands has the same transversals. -/
theorem isTransversal_clampArc_iff {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} :
    IsTransversal c (clampArc a) f ↔ IsTransversal c a f := by
  have key : ∀ (k : Fin n ⊕ Fin m) (s : ℝ), ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      Sum.elim c (clampArc a) k (s, t) = Sum.elim c a k (s, t) := by
    intro k s t ht
    rcases k with i | j
    · rfl
    · exact clampArc_of_abs_le a j s (abs_le.2 ht)
  constructor
  · rintro ⟨k, s, hs, hk⟩
    exact ⟨k, s, hs, fun t ht => (key k s t ht).symm.trans (hk t ht)⟩
  · rintro ⟨k, s, hs, hk⟩
    exact ⟨k, s, hs, fun t ht => (key k s t ht).trans (hk t ht)⟩

/-- Where a system of bands runs along another, its transversal is a transversal of the
other. -/
theorem _root_.Skein.KRel.RunsAlongAt.isTransversal
    {n' : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {k : Fin n ⊕ Fin m} {s : ℝ}
    (h : RunsAlongAt c a c' a' k s) : IsTransversal c' a' fun t => Sum.elim c a k (s, t) := by
  obtain ⟨k', s', hs', w, -, hw⟩ := h
  have h0 := hw.self_of_nhds
  refine ⟨k', s', interior_subset hs', fun t ht => ?_⟩
  have := h0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using this

/-- The parameter at the distance `τ` from the end `e` of an arc: `τ` for the end `t = 0`
(`e = false`) and `1 - τ` for the end `t = 1`. -/
def endAt (e : Bool) (τ : ℝ) : ℝ :=
  cond e (1 - τ) τ

/-- Every end of the arcs `a'` is, up to the distance `ε` from the end, identically an end of
the arcs `a`, run through from the end at the same speed. -/
def SameEndGerms (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ε : ℝ) : Prop :=
  ∀ (j' : Fin m') (e' : Bool), ∃ (j : Fin m) (e : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
    a' j' (endAt e' τ, s) = a j (endAt e τ, s)

/-- The point of the Euclidean space `ℝ³` with the coordinates `p`. -/
def pt3 (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2.1, p.2.2]

/-- The chart of the box given by a chart `φ` of the thickened strip: `φ`, then the squeeze of
the collar, then the map to the box. -/
def boxChart (φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (p : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  boxMap (collarPt (φ (pt3 p)))

/-! ### The framed set of a box model -/

/-- The framed set of a box model of a germ is the framed set of the germ. -/
theorem IsBoxModel.framing_eq {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {B : FramedTangleB m n}
    (h : IsBoxModel c a B) : B.framing = germFraming c a := by
  obtain ⟨-, -, harc, hcircle⟩ := h
  ext q
  constructor
  · rintro (⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩)
    · exact Or.inl ⟨j, t, ht, by rw [(harc j t ht).1, (harc j t ht).2]⟩
    · exact Or.inr ⟨i, t, by rw [(hcircle i t).1, (hcircle i t).2]⟩
  · rintro (⟨j, t, ht, rfl⟩ | ⟨i, t, rfl⟩)
    · exact Or.inl ⟨j, t, ht, by rw [(harc j t ht).1, (harc j t ht).2]⟩
    · exact Or.inr ⟨i, t, by rw [(hcircle i t).1, (hcircle i t).2]⟩

end Bigon

end Skein

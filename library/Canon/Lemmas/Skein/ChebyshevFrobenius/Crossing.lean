/-
Crossings of a family of bands in an oriented coordinate ball: the vocabulary of the transport of
the once-punctured torus to a crossing.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.Punctured.Basic
import Canon.Surface.Torus

/-!
# Crossings of bands, named

A skein triple is given by an oriented coordinate ball in which a family of bands is the
standard crossing (`Skein.IsSkeinTriple`).  This file names the data of such a crossing
(`Skein.KCF.IsCrossing`: the ball, the bands, the two bands through the ball with the lengthwise
parametrisations of their pieces), the family of bands with the crossing changed
(`Skein.KCF.IsCrossingChange`), the sets swept out by the two smoothings
(`Skein.KCF.smoothingSet`), and the flat ribbons of the once-punctured torus
(`Skein.KCF.IsFlatRibbon`) over which the bands of a crossing are graphs in the model of the
crossing.

## Main definitions

* `Skein.KCF.torusOr`: the orientation of the once-punctured torus restricted from the torus.
* `Skein.KCF.overStripBar`, `Skein.KCF.underStripBar`: the two bands of the standard crossing
  with their heights reversed.
* `Skein.KCF.IsCrossing`, `Skein.KCF.IsCrossingChange`, `Skein.KCF.smoothingSet`,
  `Skein.KCF.IsFlatRibbon`.

## Main results

* `Skein.KCF.IsCrossing.exists_of_mem_ball`: a point of a band of a crossing in the ball lies on
  one of the two pieces of the crossing.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The orientation of the once-punctured torus restricted from the standard orientation of the
torus. -/
abbrev torusOr : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus :=
  Surface.torusOrientation.restrictOpens Surface.puncturedTorus

/-- The upper band of the standard crossing with its height reversed:
`overStripBar (t, s)` is the point `(t, s / 4, -hill t)`.  It is the lower band of the crossing
with the other strand on top. -/
def overStripBar (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2 / 4, -hill p.1]

/-- The lower band of the standard crossing with its height reversed:
`underStripBar (t, s)` is the point `(s / 4, t, hill t)`.  It is the upper band of the crossing
with the other strand on top. -/
def underStripBar (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2 / 4, p.1, hill p.1]

/-- **Crossing data.**  The family of bands `b` meets the oriented coordinate ball `φ` in the
standard crossing; the upper band of the crossing is the piece `(x, s) ↦ b i₁ (t₁ + c₁ x, e₁ s)`
of the band `i₁`, and the lower band is the piece `(y, s) ↦ b i₂ (t₂ + c₂ y, e₂ s)` of the band
`i₂`.  These are the conditions of `Skein.IsSkeinTriple` on the link `L₊`, with the band indices,
the speeds `c₁`, `c₂` and the transverse signs `e₁`, `e₂` of `Skein.IsCrossStrip` named. -/
structure IsCrossing (o : Manifold.Orientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ) : Prop where
  /-- The map `φ` parametrises an oriented coordinate ball. -/
  ball : IsOrientedBall o φ
  /-- The maps `b` form a family of bands. -/
  bands : IsBandFamily I b
  /-- The upper piece is run through at a nonzero speed. -/
  speed₁ : c₁ ≠ 0
  /-- The lower piece is run through at a nonzero speed. -/
  speed₂ : c₂ ≠ 0
  /-- The transverse sign of the upper piece. -/
  sign₁ : |e₁| = 1
  /-- The transverse sign of the lower piece. -/
  sign₂ : |e₂| = 1
  /-- The upper band of the standard crossing is a lengthwise piece of the band `i₁`. -/
  upper : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s))
  /-- The lower band of the standard crossing is a lengthwise piece of the band `i₂`. -/
  lower : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))
  /-- In the ball the bands are the standard crossing. -/
  inter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)

/-- **The crossing change.**  The family of bands `b'` is the family `b` with its crossing in the
ball `φ` changed: with the same lengthwise parametrisations as in `Skein.KCF.IsCrossing`, the two
pieces in the ball have their heights reversed, so that the band `i₂` passes over the band `i₁`,
and on the strips `ℝ × [-1, 1]` nothing is changed outside the ball. -/
structure IsCrossingChange (φ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b b' : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ) : Prop where
  /-- The maps `b'` form a family of bands. -/
  bands : IsBandFamily I b'
  /-- The piece of the band `i₁` in the ball, with its height reversed. -/
  upper : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b' i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStripBar (x, s))
  /-- The piece of the band `i₂` in the ball, with its height reversed. -/
  lower : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b' i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStripBar (y, s))
  /-- Outside the ball the bands are unchanged. -/
  off : ∀ i s u, |u| ≤ 1 → b i (s, u) ∉ φ '' standardBall → b' i (s, u) = b i (s, u)

/-- The set swept out by a smoothing of the crossing of the family of bands `b` in the ball `φ`:
the bands outside the ball, together with the image of the standard picture `T` of the
smoothing, `Skein.zeroSmoothing` or `Skein.inftySmoothing`. -/
def smoothingSet (φ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ} (b : Fin n → ℝ × ℝ → M)
    (T : Set (EuclideanSpace ℝ (Fin 3))) : Set M :=
  bandSet b \ φ '' standardBall ∪ φ '' (T ∩ standardBall)

/-- **A flat ribbon of the once-punctured torus of slope `±w`**: an embedded annulus `τ` in the
surface whose centre line, the set of the points `τ (s, 0)`, is the closed curve covered by a
curve of the plane which advances by the integer vector `w`, or by `-w`, in one turn.  Only the
centre line as a set is compared with the curve of the plane, not its parametrisation. -/
def IsFlatRibbon (τ : ℝ × ℝ → Surface.puncturedTorus) (w : ℤ × ℤ) : Prop :=
  IsBandFamily ((𝓡 1).prod (𝓡 1)) (fun _ : Fin 1 => τ) ∧
    ∃ (c : ℝ → ℝ × ℝ) (w' : ℤ × ℤ), (w' = w ∨ w' = -w) ∧ Punctured.IsPLoop c w' ∧
      range (fun s : ℝ => τ (s, 0)) = range fun s : ℝ => Punctured.proj (c s)

/-- A point of a band of a crossing which lies in the ball is a point of one of the two pieces of
the crossing: of the upper piece if the band is `i₁`, of the lower piece if the band is `i₂`. -/
theorem IsCrossing.exists_of_mem_ball {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {i : Fin n} {s w : ℝ}
    (hw : |w| ≤ 1) (hmem : b i (s, w) ∈ φ '' standardBall) :
    (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ,
        s = t₁ + c₁ * x + k ∧ w = e₁ * v) ∨
      (i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ,
        s = t₂ + c₂ * y + k ∧ w = e₂ * v) := by
  have hin : b i (s, w) ∈ bandSet b ∩ φ '' standardBall := ⟨⟨i, s, w, hw, rfl⟩, hmem⟩
  rw [h.inter, crossingTangle_inter_standardBall, image_union] at hin
  have habs : ∀ {e v : ℝ}, |e| = 1 → v ∈ Icc (-1 : ℝ) 1 → |e * v| ≤ 1 := fun he hv => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hv
  rcases hin with ⟨_, ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩, heq⟩ | ⟨_, ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩, heq⟩
  · left
    rw [← h.upper x hx v hv] at heq
    obtain ⟨hi, hw', k, hk⟩ := h.bands.2.2.2.1 i₁ i _ _ s w (habs h.sign₁ hv) hw heq
    exact ⟨hi.symm, x, hx, v, hv, k, hk, hw'.symm⟩
  · right
    rw [← h.lower y hy v hv] at heq
    obtain ⟨hi, hw', k, hk⟩ := h.bands.2.2.2.1 i₂ i _ _ s w (habs h.sign₂ hv) hw heq
    exact ⟨hi.symm, y, hy, v, hv, k, hk, hw'.symm⟩

end Skein.KCF

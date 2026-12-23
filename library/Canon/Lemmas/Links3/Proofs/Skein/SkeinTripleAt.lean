import Canon.Lemmas.Skein.ChebyshevFrobenius.SkeinTripleAt

/-!
# Skein triples and skein triples with named data

`Skein.IsSkeinTriple o L₊ L₀ L∞` asserts that there are an oriented coordinate ball and a family
of bands of `L₊` which show the three framed links as a crossing and its two smoothings.
`Skein.KCF.IsSkeinTripleAt` is the same with these data as arguments.

## Main results

* `Published3.Links.isSkeinTripleAt_iff`: given data name a skein triple exactly if they satisfy the
  conditions of `Skein.IsSkeinTriple` and of the two strips `Skein.IsCrossStrip`.
* `Published3.Links.exists_pieces_isSkeinTripleAt_iff`: a given ball and given bands are the data of
  a skein triple, for some pieces of the bands, exactly if they satisfy the conditions of
  `Skein.IsSkeinTriple`.
* `Published3.Links.exists_isSkeinTripleAt_iff`: three framed links are a skein triple exactly if
  they are a skein triple at some data.
-/

open Set Skein
open scoped Manifold ContDiff

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}

section Data

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **The data of a skein triple**: a ball, a family of bands and pieces of two of the bands are the
data of a skein triple exactly if the ball and the bands satisfy the conditions of
`Skein.IsSkeinTriple` and the two pieces those of `Skein.IsCrossStrip`. -/
theorem isSkeinTripleAt_iff {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} :
    KCF.IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li ↔
      IsOrientedBall o φ ∧
      (IsBandFamily I b ∧ (Lp : Set M) = bandSet b ∧
        (c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          b i₁ (t₁ + c₁ * t, e₁ * s) = φ (overStrip (t, s))) ∧
        (c₂ ≠ 0 ∧ |e₂| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          b i₂ (t₂ + c₂ * t, e₂ * s) = φ (underStrip (t, s)))) ∧
      (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      (L0 : Set M) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
      (Li : Set M) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
      (Lp : Set M) \ φ '' standardBall = (L0 : Set M) \ φ '' standardBall ∧
      (Lp : Set M) \ φ '' standardBall = (Li : Set M) \ φ '' standardBall :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ =>
      ⟨h1, ⟨h2, h3, ⟨h4, h5, h6⟩, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩,
    fun ⟨h1, ⟨h2, h3, ⟨h4, h5, h6⟩, h7, h8, h9⟩, h10, h11, h12, h13, h14⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

/-- **The balls and bands of a skein triple**: for a given ball and given bands there are pieces of
two of the bands that make them the data of a skein triple exactly if the ball and the bands
satisfy the conditions of `Skein.IsSkeinTriple`. -/
theorem exists_pieces_isSkeinTripleAt_iff :
    (∃ (i₁ i₂ : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ),
        KCF.IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) ↔
      IsOrientedBall o φ ∧
      (IsBandFamily I b ∧ (Lp : Set M) = bandSet b ∧
        IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip) ∧
      (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      (L0 : Set M) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
      (Li : Set M) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
      (Lp : Set M) \ φ '' standardBall = (L0 : Set M) \ φ '' standardBall ∧
      (Lp : Set M) \ φ '' standardBall = (Li : Set M) \ φ '' standardBall := by
  simp only [isSkeinTripleAt_iff]
  exact ⟨fun ⟨i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, h1, ⟨h2, h3, h4, h5⟩, h6⟩ =>
      ⟨h1, ⟨h2, h3, ⟨i₁, t₁, c₁, e₁, h4⟩, ⟨i₂, t₂, c₂, e₂, h5⟩⟩, h6⟩,
    fun ⟨h1, ⟨h2, h3, ⟨i₁, t₁, c₁, e₁, h4⟩, ⟨i₂, t₂, c₂, e₂, h5⟩⟩, h6⟩ =>
      ⟨i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, h1, ⟨h2, h3, h4, h5⟩, h6⟩⟩

end Data

/-- **Skein triples agree**: three framed links are a skein triple exactly if they are one at some
ball `φ`, for some bands `b` and some pieces of two of the bands. -/
theorem exists_isSkeinTripleAt_iff :
    (∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (n : ℕ) (b : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n)
        (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ),
        KCF.IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) ↔
      IsSkeinTriple o Lp L0 Li :=
  KCF.isSkeinTriple_iff_exists.symm

end Published3.Links

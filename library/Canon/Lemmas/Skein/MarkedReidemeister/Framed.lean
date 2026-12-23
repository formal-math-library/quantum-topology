/-
Bands realising a marked diagram, and band families carried by ambient isotopies.
-/
import Canon.Skein.Realization
import Canon.Lemmas.Skein.IsotopyExtension.Carry
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Skein.ComponentCount

/-!
# Realising bands and carried band families

Vocabulary of the proof of `Diagram.MarkedDiagram.ambientIsotopic_isRealization_iff`.

* `Diagram.MarkedDiagram.IsRealizationBand D o p b`: the family of bands `b` realises the marked
  diagram `D`; `Diagram.MarkedDiagram.isRealization_iff` unfolds `IsRealization` into it.
* `Diagram.MarkedDiagram.BandCarries I g g'`: a compactly supported diffeotopy carries the family
  of bands `g` to the family `g'`, point by point on the strips; unlike ambient isotopy of the
  unions of the bands this keeps the numbering of the bands.
* `Diagram.MarkedDiagram.FramedOver D o p g`: the cores of the family of bands `g` are the cores
  of a family of bands realising `D`, with the same types of bands; the framing of `g` is free.
* `Diagram.MarkedDiagram.IsCoreFamily2π`: families of core systems of period `2π`.
-/

open scoped Manifold ContDiff Topology

namespace Diagram

namespace MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n n' : ℕ}

/-- The strips of `n` bands. -/
def strips (n : ℕ) : Set (Fin n × ℝ × ℝ) := {x | x.2.2 ∈ Set.Icc (-1 : ℝ) 1}

/-- A compactly supported diffeotopy of `M` carries the family of bands `g` to the family of
bands `g'`, point by point on the strips. -/
def BandCarries (I : ModelWithCorners ℝ E H) (g g' : Fin n → ℝ × ℝ → M) : Prop :=
  Skein.IsotopyCarries I (strips n) (fun x => g x.1 x.2) (fun x => g' x.1 x.2)

/-- The two families of bands have the same types: the `i`-th bands are both annuli or both
Möbius bands. -/
def SameType (g b : Fin n → ℝ × ℝ → M) : Prop :=
  ∀ i, (∀ s u, g i (s + 2 * Real.pi, u) = g i (s, u)) ↔
    ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)

omit [TopologicalSpace M] [ChartedSpace H M] in
theorem bandSet_eq_image (b : Fin n → ℝ × ℝ → M) :
    Skein.bandSet b = (fun x : Fin n × ℝ × ℝ => b x.1 x.2) '' strips n := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨(i, s, t), abs_le.1 ht, rfl⟩
  · rintro ⟨⟨i, s, t⟩, ht, rfl⟩
    exact ⟨i, s, t, abs_le.2 ht, rfl⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The image of a band under a map is the band of the composed family. -/
theorem band_comp {N : Type*} (f : M → N) (b : Fin n → ℝ × ℝ → M) (i : Fin n) :
    Skein.band (fun i q => f (b i q)) i = f '' Skein.band b i := by
  unfold Skein.band
  rw [Set.image_image]

theorem BandCarries.refl (g : Fin n → ℝ × ℝ → M) : BandCarries I g g :=
  Skein.IsotopyCarries.refl _ _

theorem BandCarries.trans {g g' g'' : Fin n → ℝ × ℝ → M} (h : BandCarries I g g')
    (h' : BandCarries I g' g'') : BandCarries I g g'' :=
  Skein.IsotopyCarries.trans h h'

/-- Families of bands carried one to the other sweep out ambient isotopic sets. -/
theorem BandCarries.ambientIsotopic {g g' : Fin n → ℝ × ℝ → M} (h : BandCarries I g g') :
    Skein.AmbientIsotopic I (Skein.bandSet g) (Skein.bandSet g') := by
  rw [bandSet_eq_image, bandSet_eq_image]
  exact Skein.IsotopyCarries.ambientIsotopic h

variable [T2Space M] [IsManifold I ∞ M]

variable (I) in
/-- The family of curves `C u i`, of period `2π`, is a smooth family of core systems, in the
sense of `Skein.Fibred.IsCoreFamily` after the change of parameter to period `1`. -/
def IsCoreFamily2π (C : ℝ → Fin n → ℝ → M) : Prop :=
  Skein.Fibred.IsCoreFamily I fun u i s => C u i (2 * Real.pi * s)

/-- The family of bands `b` realises the marked diagram `D`: the data of
`Diagram.MarkedDiagram.IsRealization` other than the bundle.  The bands are pairwise disjoint
embedded annuli and Möbius bands, the core of the `i`-th band projects to the `i`-th curve of
`D` parameter by parameter, the projection of each band has injective differential on the strip,
and at every vertex there is a chart of `M` as in `IsRealization`. -/
def IsRealizationBand (D : MarkedDiagram J F n) (o : Manifold.Orientation I M) (p : M → F)
    (b : Fin n → ℝ × ℝ → M) : Prop :=
  Skein.IsTwistedBandFamily I b ∧
    (∀ i s, p (b i (s, 0)) = D i s) ∧
    (∀ i s, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b i x)) (s, u))) ∧
    ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ ∧
        (∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0])) ∧
        (∀ z ∈ Set.Icc (0 : ℝ) 1,
          (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[0, 0, z]) ∧
        ∀ᶠ τ in 𝓝 (0 : ℝ), Ψ !₂[τ, 0, 1] = b i (s + D.aheadSign i s * τ, 0) ∧
          Ψ !₂[0, τ, 0] = b j (t + D.aheadSign j t * τ, 0)

/-- A set realises a marked diagram exactly if the map is the projection of an `I`-bundle with
zero section and the set is swept out by a family of bands realising the diagram. -/
theorem isRealization_iff {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F}
    {L : Set M} : D.IsRealization o p L ↔
      (∃ s : F → M, Manifold.IsIBundleWithZeroSection I J p s) ∧
        ∃ b, IsRealizationBand D o p b ∧ L = Skein.bandSet b := by
  constructor
  · rintro ⟨hs, b, h1, h2, h3, h4, h5⟩
    exact ⟨hs, b, ⟨h1, h3, h4, h5⟩, h2⟩
  · rintro ⟨hs, b, ⟨h1, h3, h4, h5⟩, h2⟩
    exact ⟨hs, b, h1, h2, h3, h4, h5⟩

/-- The family of bands `g` is **framed over** the marked diagram `D`: its cores are the cores
of a family of bands realising `D`, and its bands have the same types; nothing is asked of the
framing of `g`. -/
def FramedOver (D : MarkedDiagram J F n) (o : Manifold.Orientation I M) (p : M → F)
    (g : Fin n → ℝ × ℝ → M) : Prop :=
  Skein.IsTwistedBandFamily I g ∧ ∃ b, IsRealizationBand D o p b ∧
    (∀ i s, g i (s, 0) = b i (s, 0)) ∧ SameType g b

/-- A family of bands realising a diagram is framed over it. -/
theorem IsRealizationBand.framedOver {D : MarkedDiagram J F n} {o : Manifold.Orientation I M}
    {p : M → F} {b : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b) : FramedOver D o p b :=
  ⟨hb.1, b, hb, fun _ _ => rfl, fun _ => Iff.rfl⟩

end MarkedDiagram

end Diagram

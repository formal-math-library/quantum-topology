/-
The relative Kauffman skein module without framed points: transversality is void.
-/
import Canon.Lemmas.Skein.Relative.WithoutFramedPoints
import Canon.Lemmas.Skein.RelativeKauffman.DirectedTransfer

/-!
# The relative Kauffman skein module without framed points

Without framed points no band of a relative framed link meets the boundary, so the relative Kauffman
skein module is the module of the links whose bands may touch the boundary.

## Main results

* `Skein.isMadeTransverse_fin_zero`: links, isotopies and skein relations are transverse.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {ξ : Fin 0 → ℝ → W}

/-- Without framed points the Kauffman quadruples agree. -/
theorem isRelKauffmanQuadruple_fin_zero_iff_directed {o : Manifold.Orientation I W}
    {Lp Lm L0 Li : Set W} : IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li ↔
      Directed.IsRelKauffmanQuadruple o N ξ Lp Lm L0 Li := by
  simp only [IsRelKauffmanQuadruple, Directed.IsRelKauffmanQuadruple, isRelBandSystem_fin_zero_iff,
    isRelLink_fin_zero_iff_directed]

/-- Without framed points the twists of the framing agree. -/
theorem isRelFramingTwist_fin_zero_iff_directed {o : Manifold.Orientation I W} {L L' : Set W} :
    IsRelFramingTwist o N ξ L L' ↔ Directed.IsRelFramingTwist o N ξ L L' := by
  simp only [IsRelFramingTwist, Directed.IsRelFramingTwist, isRelBandSystem_fin_zero_iff,
    isRelLink_fin_zero_iff_directed]

/-- **Without framed points links, isotopies and skein relations are transverse.** -/
theorem isMadeTransverse_fin_zero (o : Manifold.Orientation I W) (N : Set W)
    (ξ : Fin 0 → ℝ → W) : IsMadeTransverse o N ξ := by
  have hd : ∀ L : Directed.RelLink I N ξ, IsDirectedRelLink I N ξ L.1 := fun L =>
    isDirectedRelLink_fin_zero_iff.2 (isRelLink_fin_zero_iff_directed.2 L.2)
  exact
    { isotopic_iff := fun L L' => relIsotopic_fin_zero_iff_directed L.2.1 L'.2.1 _ _
      exists_isotopic := fun L => ⟨⟨L.1, hd L⟩, .refl _⟩
      quadruple := fun Lp Lm L0 Li h => isRelKauffmanQuadruple_fin_zero_iff_directed.1 h
      exists_quadruple := fun Lp Lm L0 Li h => ⟨⟨_, hd Lp⟩, ⟨_, hd Lm⟩, ⟨_, hd L0⟩, ⟨_, hd Li⟩,
        isRelKauffmanQuadruple_fin_zero_iff_directed.2 h, .refl _, .refl _, .refl _, .refl _⟩
      twist := fun L L' h => isRelFramingTwist_fin_zero_iff_directed.1 h
      exists_twist := fun L L' h => ⟨⟨_, hd L⟩, ⟨_, hd L'⟩,
        isRelFramingTwist_fin_zero_iff_directed.2 h, .refl _, .refl _⟩
      exists_trivialUnion := fun L L' h => ⟨⟨_, hd L⟩, ⟨_, hd L'⟩,
        ⟨(hd L).1, (hd L').1, h.2.2⟩, .refl _, .refl _, id⟩ }

end Skein

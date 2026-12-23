/-
Smooth oriented surfaces of the same type `(g, 0, p)` are diffeomorphic.
-/
import Canon.Lemmas.Bordism.PuncturedPieceDiffeo
import Canon.Lemmas.Manifold.DiffeomorphOfInterior
import Canon.Lemmas.Manifold.ProperFunction
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarExists
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.EndCylinder.Gluing
import Canon.Lemmas.Surface.EndCylinder.Interior
import Canon.Lemmas.Surface.EulerType

/-!
# The smooth classification of the punctured surfaces

A surface of type `(g, 0, p)` is a closed orientable surface of genus `g` with `p` points
removed, up to homeomorphism (`Surface.IsOfType`).  This file proves that the type determines a
smooth oriented surface up to orientation-preserving diffeomorphism.

A proper smooth function on such a surface `F` has regular levels in the ends, each a union of
`p` circles which cut off the punctures.  Beyond a level the ends are half-open cylinders
(`Surface.exists_endCylinder`), and pushing the cylinders into a collar of the level maps `F`
diffeomorphically onto the interior of the compact piece below the level
(`Surface.IsEndLevel.exists_bordism_injective_range_eq_interior`), which is a bordism `W` from
the empty manifold to `p` circles.  The bordism is connected of genus `g`
(`BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior`), and two such
bordisms are diffeomorphic (`BordismB.exists_diffeomorph_of_genus_eq_of_card_eq`); a
diffeomorphism of the bordisms restricts to their interiors.

## Main results

* `Surface.IsOfType.exists_bordism_injective_range_eq_interior`: a smooth oriented surface of
  type `(g, 0, p)` is the interior of a compact bordism.
* `Surface.exists_diffeomorph_of_isOfType_punctured`: two smooth oriented surfaces of the same
  type `(g, 0, p)`, over any models and in any universes, are diffeomorphic by an
  orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Surface

section HalfSpace

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {g p : ℕ}

/-- **A punctured surface is the interior of a compact bordism.**  A smooth oriented surface of
type `(g, 0, p)`, charted over the half-plane, is mapped onto the interior of a bordism from the
empty manifold to a closed one-manifold by an injective local diffeomorphism which preserves the
orientations. -/
theorem IsOfType.exists_bordism_injective_range_eq_interior
    (o : Manifold.Orientation (𝓡∂ 2) F) (hF : IsOfType F g 0 p) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L) (K : F → W.carrier),
      Injective K ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ K ∧ o.Preserves W.orientation K ∧
        range K = (𝓡∂ 2).interior W.carrier := by
  have := hF.t2Space
  have := hF.secondCountableTopology
  have := hF.boundarylessManifold (𝓡∂ 2)
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  -- charts of the ends, a proper function, and bicollared levels in the ends
  obtain ⟨e, he⟩ := hF.exists_isEndCharts
  obtain ⟨f, hf, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ 2) (F := F)
      fun x => hF.isInteriorPoint (𝓡∂ 2) x
  obtain ⟨c, hmono, hge, hc⟩ := he.exists_strictMono_isEndLevel o hf hproper hreg
  have hlev : ∀ n, IsEndLevel e f (c n) := fun n => (hc n).1
  have D : ∀ n, LevelCollar o f (c n) := fun n => (hc n).2.some
  -- the ends beyond the first level are cylinders
  choose φ hφ using fun (j : Fin p) (n : ℕ) =>
    BordismB.ClosedOrientedManifold.exists_isParam (D n).L ((hlev n).endComponent (D n) j)
  choose Ψ ε hε hloc hinj hβ himage _ using fun j =>
    exists_endCylinder hmono hge hlev D j (hφ j)
  exact (hlev 0).exists_bordism_injective_range_eq_interior (D 0) (fun j => hφ j 0) hε hloc hinj
    hβ himage

/-- Two smooth oriented surfaces of the same type `(g, 0, p)`, charted over the half-plane on
types of the lowest universe, are diffeomorphic by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isOfType_halfSpace {F' : Type} [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace 2) F'] [IsManifold (𝓡∂ 2) ∞ F']
    (o : Manifold.Orientation (𝓡∂ 2) F) (o' : Manifold.Orientation (𝓡∂ 2) F')
    (hF : IsOfType F g 0 p) (hF' : IsOfType F' g 0 p) :
    ∃ Φ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F', o.Preserves o' Φ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨L, W, K, hK, hKloc, hKo, hKr⟩ := hF.exists_bordism_injective_range_eq_interior o
  obtain ⟨L', W', K', hK', hK'loc, hK'o, hK'r⟩ :=
    hF'.exists_bordism_injective_range_eq_interior o'
  -- the two bordisms are connected of genus `g` with `p` circles
  have hemb : Topology.IsOpenEmbedding K :=
    .of_continuous_injective_isOpenMap hKloc.contMDiff.continuous hK hKloc.isOpenMap
  have hemb' : Topology.IsOpenEmbedding K' :=
    .of_continuous_injective_isOpenMap hK'loc.contMDiff.continuous hK' hK'loc.isOpenMap
  obtain ⟨hconn, hgen, hcard⟩ :=
    BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W hF
      (hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hKr))
  obtain ⟨hconn', hgen', hcard'⟩ :=
    BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W' hF'
      (hemb'.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hK'r))
  obtain ⟨ψ, hψ⟩ := BordismB.exists_diffeomorph_of_genus_eq_of_card_eq W W'
    (fun c c' => (hgen c).trans (hgen' c').symm) (Nat.add_left_cancel (hcard.trans hcard'.symm))
  -- the diffeomorphism of the bordisms restricts to their interiors
  have := hF.connectedSpace
  obtain ⟨Φ, hΦ⟩ :=
    Manifold.exists_diffeomorph_of_range_eq_interior hn hK hKloc hKr hK' hK'loc hK'r ψ
  exact ⟨Φ, Manifold.Orientation.preserves_of_comp_eq hKo hK'o hψ
    (hKloc.contMDiff.mdifferentiable hn) (hK'loc.contMDiff.mdifferentiable hn)
    (ψ.mdifferentiable hn) (Φ.mdifferentiable hn) hΦ⟩

end HalfSpace

/-- **The smooth classification of the punctured surfaces.**  Two smooth oriented surfaces of
the same type `(g, 0, p)`: closed surfaces of genus `g` with `p` points removed, charted over any
models with corners and on types of any universes, are diffeomorphic by an orientation-preserving
diffeomorphism. -/
theorem exists_diffeomorph_of_isOfType_punctured
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    (o : Manifold.Orientation I S) (o' : Manifold.Orientation I' S') {g p : ℕ}
    (hS : IsOfType S g 0 p) (hS' : IsOfType S' g 0 p) :
    ∃ Φ : S ≃ₘ^∞⟮I, I'⟯ S', o.Preserves o' Φ := by
  obtain ⟨F, _, _, _, oF, Φ₀, hF, hΦ₀⟩ := Skein.exists_halfSpace_model o hS
  obtain ⟨F', _, _, _, oF', Φ₁, hF', hΦ₁⟩ := Skein.exists_halfSpace_model o' hS'
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_halfSpace oF oF' hF hF'
  exact ⟨Φ₀.trans (Φ.trans Φ₁.symm),
    hΦ₀.diffeomorph_trans (hΦ.diffeomorph_trans hΦ₁.diffeomorph_symm)⟩

end Surface

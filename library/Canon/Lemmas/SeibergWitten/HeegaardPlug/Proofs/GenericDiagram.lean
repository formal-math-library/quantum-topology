/-
Every closed connected oriented three-manifold has a generic diagram that is strongly admissible.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Overlay
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotConnected
import Canon.Lemmas.HeegaardFloer.Proofs.StronglyAdmissibleExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GenericDiagram

/-!
# Generic diagrams exist

Winding makes an admissible diagram of positive genus strongly admissible for a given `Spin^c`
structure.  Both properties speak of the circles in the three-manifold only, so the complex
structure of the Heegaard surface can be changed to a generic one afterwards.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isGenericDiagram_over`: another complex structure on the
  surface of an admissible diagram makes it generic.
* `SeibergWitten.HeegaardPlug.exists_isGenericDiagram`: the diagram.
-/

open FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Set
open FloerTheory.TwistedInfinity (IsOverlay)
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- An admissible diagram of positive genus which is strongly admissible for a given structure. -/
private theorem exists_isAdmissible_isAdmissibleFor [ConnectedSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ D : AnalyticDiagram o, 0 < D.genus ∧ D.IsAdmissible ∧ D.IsAdmissibleFor .infinity s := by
  obtain ⟨M, Φ, hΦ⟩ := MOV.exists_smallModel o
  have : ConnectedSpace M.carrier :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  obtain ⟨t, ht⟩ := exists_isCarriedBy Φ s
  obtain ⟨D₀, hk, -, ⟨H₁, H₂, ι, hD₀⟩, -⟩ :=
    Diag.exists_isDiagramOf_isAdmissible (Manifold.Orientation.ofOther M.orientation)
  have hc := hD₀.complexStructure
  obtain ⟨B, hB, -, -⟩ :=
    (MOV.Stage.hasPartners_isStronglyAdmissibleFor (Manifold.Orientation.ofOther M.orientation)
      t).exists_isotopic (MOV.Stage.ofDiagram hk hD₀)
      (BP.isSide_interior_fst hc.isHeegaardSplitting hc.contMDiff hc.isEmbedding
        hc.injective_mfderiv hc.range_eq)
  obtain ⟨D, hg, hD, hs⟩ := MOV.Stage.exists_analyticDiagram_stronglyAdmissible hB
  have hpos := B.diagram.d_pos
  rw [B.d_eq_genus_add_one_sub_one, ← hg] at hpos
  refine ⟨pushforwardDiagram D Φ.symm hΦ.diffeomorph_symm, hpos, ?_,
    isAdmissibleFor_pushforwardDiagram ⟨fun _ => hs,
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hD t⟩ Φ.symm
      hΦ.diffeomorph_symm ht.symm⟩
  have h := Manifold3.IsAdmissibleDiagram.image Φ.symm.toHomeomorph.isEmbedding hD
  rwa [image_inter Φ.symm.toHomeomorph.injective, image_singleton] at h

omit [CompactSpace Y] in
/-- The discs of index one are clean, and all are limits of clean discs. -/
private theorem isGenericDiagram_of {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
    (hg : 0 < E.genus) (hadm : E.IsAdmissible)
    (hJ : complexStructurePath E.SymProduct ∈ GenericPaths E)
    (h : ∀ (x y : E.SymProduct) (u : holomorphicDiscs E.lower E.upper x y),
      (HasMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) x y u.1 1 →
        ∀ ζ ∈ verticalStrip 0 1, IsCleanAt E.basepoint (fun ζ => stripForm u.1 (ζ.re, ζ.im)) ζ) ∧
      u ∈ closure {v | ∀ ζ ∈ verticalStrip 0 1,
        IsCleanAt E.basepoint (fun ζ => stripForm v.1 (ζ.re, ζ.im)) ζ}) : IsGenericDiagram E :=
  ⟨hg, hadm, hJ, fun hu hu' => (h _ _ ⟨_, hu, hu'⟩).1, fun hu hu' => by
    refine closure_mono ?_ (closure_subtype.1 (h _ _ ⟨_, hu, hu'⟩).2)
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.2.1, v.2.2, hv⟩⟩

/-- **Another complex structure** on the surface of an admissible diagram makes it generic. -/
theorem exists_isGenericDiagram_over {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
    (hD : 0 < D.genus) (hadm : D.IsAdmissible) :
    ∃ (E : AnalyticDiagram o) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface),
      IsGenericDiagram E ∧ IsOverlay D D.upper D.basepoint E e := by
  obtain ⟨E, e, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hA, -, hJ, hclean⟩ :=
    exists_diffeomorph_complexStructurePath_mem D hD
  exact ⟨E, e, isGenericDiagram_of (h1 ▸ hD) (hA hadm) hJ hclean,
    h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Generic diagrams exist** that are strongly admissible for a given structure. -/
theorem exists_isGenericDiagram [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ E : AnalyticDiagram o, IsGenericDiagram E ∧ E.IsAdmissibleFor .infinity s := by
  obtain ⟨D, hg, hD, hs⟩ := exists_isAdmissible_isAdmissibleFor o s
  obtain ⟨E, -, ⟨hE, -⟩, hA, hS, hJ, hclean⟩ := exists_diffeomorph_complexStructurePath_mem D hg
  exact ⟨E, isGenericDiagram_of (hE ▸ hg) (hA hD) hJ hclean, hS _ _ hs⟩

end SeibergWitten.HeegaardPlug

end

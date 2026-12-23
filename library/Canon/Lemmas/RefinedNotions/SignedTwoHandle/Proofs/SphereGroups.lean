/-
The Floer groups over the integers of the three-sphere, in the objects of pairs of handlebodies.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.Integrality
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.PlainReadings
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SurfaceGroups

/-!
# Floer groups of vertices with all generators

The group of a vertex is a part of the object of its pair of handlebodies.  It is all of this
object when all generators of the diagram have the structure of the vertex.  This is so for every
diagram of a manifold that has a diagram without circles, as such a manifold is a three-sphere.

## Main results

* `RefinedNotions.SignedNaturality.OwnGroups.isIso_homAll`: the groups of vertices with all generators.
* `RefinedNotions.SignedNaturality.isIntegralHomologySphere_of_genus_eq_zero`: manifolds that have
  diagrams without circles.
* `RefinedNotions.SignedNaturality.spinGenerators_eq_univ_of_genus_eq_zero`: their generators.
-/

open CategoryTheory Set FloerAnalysis FurtherTheory.FloerNaturality HeegaardFloer Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap pairModel
open BasedSurface FarFloer.ContactIndependence StatementNotions
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n : FloerVertex X .hat s} {F : BasedSurface}

section Groups

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {T : SurfaceTheory .hat SignedGroup.{0}} (G : OwnGroups T s)
  {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}
  (h : IsUnsignedPair s n.diagram d P) (hne : (n.diagram.spinGenerators s).Nonempty)
  (hn : n.diagram.spinGenerators s = univ)
include hne hn

namespace OwnGroups

/-- The group of a vertex is the object of its pair when all generators have its structure. -/
theorem isIso_hom {E : PointedDiagram} {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
    (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) {κ : H1 E.Surface} (hκ : P.IsSignClass e κ)
    (v : PairVertex e m .hat P.chern) : IsIso (G.hom hk he ho h hκ v) := by
  obtain ⟨w, hw⟩ := h.exists_isReadVertex hk he hne
  have hd := genus_pos_of_diffeomorph (e := e) hk d
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have ha := (h.isSystemMap (hg := hd) hne hχ hk he hκ).agreeOn
  have := T.isIso_carry (m := (0 : Fin 1)) (m' := m) (κ := 0) (κ' := κ)
    (isCarried_ownPath hd hk hw) ha fun x _ => (hn ▸ mem_univ x : x ∈ n.diagram.spinGenerators s)
  rw [← G.hom_eq hk he ho h hκ v hd hne hχ, h.ownHom_eq T hk he hd hne hχ hκ hw v (h₀ := ha)]
  infer_instance

/-- **The group of a vertex** is the object of its pair of handlebodies when all generators of the
diagram have its structure. -/
theorem isIso_homAll (N : SurfaceNecks T) : IsIso ((G.plainReading N).homAll ho h) := by
  have key : ∀ {g : ℕ} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ N.pairModel.surface g}
      {P : SignedPair (N.pairModel.surface g)} (h : IsUnsignedPair s n.diagram d P),
      IsIso ((G.plainReading N).hom ho h) := fun {g} {_ P} h => match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.isIso_hom ho h hne hn _ _ _ _
  exact key _

end OwnGroups

end Groups

/-- **A manifold that has a diagram without circles** is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_genus_eq_zero {D : AnalyticDiagram X.orientation}
    (h₀ : D.genus = 0) : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier := by
  have hs : Manifold3.IsHeegaardSplitting 0 D.lowerBody D.upperBody :=
    h₀ ▸ D.isDiagram.complexStructure.isHeegaardSplitting
  obtain ⟨φ⟩ := hs.nonempty_homeomorph_sphere
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := φ.toHomotopyEquiv.simplyConnectedSpace
  exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance, inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩

/-- **All generators have the same structure** when the manifold has a diagram without circles. -/
theorem spinGenerators_eq_univ_of_genus_eq_zero {n₀ : FloerVertex X .hat s}
    (h₀ : n₀.diagram.genus = 0) : n.diagram.spinGenerators s = univ := by
  obtain ⟨u⟩ := FloerTheory.InvolutiveCobordism.nonempty_unique_spinClass X
    (isIntegralHomologySphere_of_genus_eq_zero h₀)
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram x
  exact (u.uniq t).trans (u.uniq s).symm ▸ ht

/-- **The groups of vertices** of a manifold that has a diagram without circles are the objects of
their pairs of handlebodies. -/
theorem OwnGroups.isIso_homAll_of_genus_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))]
    {T : SurfaceTheory .hat SignedGroup.{0}} (G : OwnGroups T s) (N : SurfaceNecks T)
    {n₀ : FloerVertex X .hat s} (h₀ : n₀.diagram.genus = 0) {o : n.diagram.Orientations}
    (ho : IsAbsoluteFor s o) {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}
    (h : IsUnsignedPair s n.diagram d P) : IsIso ((G.plainReading N).homAll ho h) :=
  G.isIso_homAll ho h (FloerTheory.InvolutiveCobordism.spinGenerators_nonempty
    (isIntegralHomologySphere_of_genus_eq_zero h₀) _ _)
      (spinGenerators_eq_univ_of_genus_eq_zero h₀) N

end RefinedNotions.SignedNaturality

end

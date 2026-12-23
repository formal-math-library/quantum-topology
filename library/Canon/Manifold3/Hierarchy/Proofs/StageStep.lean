/-
Steps of plans: stages with witness surfaces that pass a test.
-/
import Canon.Manifold3.Hierarchy.Proofs.BallsStage
import Canon.Manifold3.Hierarchy.Proofs.CutUnique

/-!
# Steps of plans

A step is a list of an orientable irreducible 3-manifold with numbers of discs whose flat surface
is a connected witness and that pass a given test.  When the test passes every such witness, steps
pass to joined lists, and a witness surface realised flat in a list puts a cut in front of a plan
of any manifold cut along it.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.IsStageStep`, `IsExactTest`.
* `NormalSurfaces.Haken.Hierarchy.passesToJoin_isStageStep`.
* `NormalSurfaces.Haken.Hierarchy.HasPlan.of_realised`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Metric Topology Manifold3
open NormalSurface NormalSurfaces.Retriangulate TetrahedralGluing

namespace NormalSurfaces.Haken.Hierarchy

/-- The list `d` of an orientable irreducible manifold and numbers `w` of discs on it with a
connected witness as flat surface. -/
def IsWitnessStage (d : ℕ × List (List ℕ)) (w : List ℕ) : Prop :=
  IsTetrahedronList d ∧ Canon.IsOrientableManifold 3 (tetrahedraSpace d) ∧
    Manifold3.IsIrreducible (tetrahedraSpace d) ∧
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ) (S : Set (tetrahedraSpace d)),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ coordinateList y = w ∧
      Subtype.val '' S = (⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
        flatBand y t {0}) ∧
      IsTopologicalHaken.IsWitness S ∧ IsConnected S

/-- A test that passes every connected witness stage. -/
def IsExactTest (test : ℕ × List (List ℕ) → List ℕ → Bool) : Prop :=
  ∀ d w, IsWitnessStage d w → test d w = true

/-- A step: a witness stage that passes the test. -/
def IsStageStep (test : ℕ × List (List ℕ) → List ℕ → Bool) (d : ℕ × List (List ℕ))
    (w : List ℕ) : Prop :=
  test d w = true ∧ IsWitnessStage d w

variable {test : ℕ × List (List ℕ) → List ℕ → Bool}

/-- **Steps pass to joined lists.** -/
theorem passesToJoin_isStageStep (hexact : IsExactTest test) :
    PassesToJoin (IsStageStep test) := by
  intro d d₀ V y hd hd₀ hlab hy hstep hd₀'
  obtain ⟨-, -, hX, hi, V', y', S, hlab', -, hyw, hS, hw, hconn⟩ := hstep
  obtain rfl : V' = V :=
    funext fun t => funext fun b => Fin.ext ((hlab' t b).symm.trans (hlab t b))
  obtain rfl : y' = y := funext fun p => by
    rw [← coordAt_coordinateList y' p.1 p.2, hyw, coordAt_coordinateList]
  obtain ⟨hX₀, hi₀⟩ : Canon.IsOrientableManifold 3 (tetrahedraSpace d₀) ∧
      Manifold3.IsIrreducible (tetrahedraSpace d₀) := by
    rcases hd₀' with ⟨n, rfl⟩ | ⟨w, -, -, h1, h2, -⟩
    exacts [stage_ballsList n, ⟨h1, h2⟩]
  obtain ⟨W, hW, hyW, hJ, hiJ, T, hT, hwT, hconnT, -⟩ :=
    stage_joinList hd hd₀ hX hX₀ hi hi₀ hlab hy hS hw
  have h : IsWitnessStage (joinList d d₀) (coordinateList (joinNumbers d d₀ y')) :=
    ⟨isTetrahedronList_joinList hd hd₀, hJ, hiJ, W, _, T, hW, hyW, rfl, hT, hwT, hconnT hconn⟩
  exact ⟨hexact _ _ h, h⟩

/-- **A witness surface realised flat puts a cut in front of a plan.**  The homeomorphism `h`
carries the surface to the flat surface and a manifold cut along it to what the bands leave, and
some manifold cut along the surface has a plan. -/
theorem HasPlan.of_realised (hexact : IsExactTest test) {X : Type} [TopologicalSpace X]
    (hX : Canon.IsOrientableManifold 3 X) (hi : Manifold3.IsIrreducible X) {S Z Z₀ : Set X}
    (hSc : IsCompact S) (hw : IsTopologicalHaken.IsWitness S) (hconn : IsConnected S)
    {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (h : X ≃ₜ tetrahedraSpace d)
    (hS : (Subtype.val ∘ h) '' S = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
      flatBand y t {0})
    (hZ₀ : IsCutAlong S Z₀) (hZ₀' : (Subtype.val ∘ h) '' Z₀ = cutComplement V y)
    (hZ : IsCutAlong S Z) (hplan : HasPlan (IsStageStep test) Z) :
    HasPlan (IsStageStep test) X := by
  have hstage : IsWitnessStage d (coordinateList y) := by
    refine ⟨hd, hX.of_homeomorph h, hi.of_isOpenEmbedding_of_isClosed_range h.symm.isOpenEmbedding
      h.symm.isClosedEmbedding.isClosed_range, V, y, h '' S, hlab, hy, rfl, ?_,
      isWitness_image_of_isOpenEmbedding hw h.isOpenEmbedding h.isClosedEmbedding.isClosed_range
        (TopManifold.IsTopologicalManifold.ofOther (hX.of_homeomorph h).1),
      hconn.image _ h.continuous.continuousOn⟩
    rw [← image_comp]
    exact hS
  have := hX.1.t2Space
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hlab hy
  obtain ⟨u⟩ := nonempty_homeomorph_of_isCutAlong hSc hZ hZ₀
  exact .cut hd hlab hy ⟨hexact _ _ hstage, hstage⟩ h.symm (hplan.of_homeomorph
    (u.trans ((((IsEmbedding.subtypeVal.comp h.isEmbedding).homeomorphImage Z₀).trans
      (.setCongr hZ₀')).trans e.symm)))

end NormalSurfaces.Haken.Hierarchy

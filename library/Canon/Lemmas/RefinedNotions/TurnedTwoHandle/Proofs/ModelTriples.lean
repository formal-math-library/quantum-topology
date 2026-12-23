/-
The map of a two-handle turned around, on all surfaces.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.StripMoves
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatModel
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.PairStructures
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TripleReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading

/-!
# The map of a two-handle turned around on all surfaces

A biholomorphism identifies the surfaces of the two diagrams of a two-handle turned around, so both
are read on one surface. There the map of the two-handle is the natural map of an exchange of the
second handlebody. Both diagrams are admissible for all structures.

## Main results

* `RefinedNotions.exists_isReadOn_turned`: one surface for both diagrams.
* `RefinedNotions.isAdmissible_turned`: both diagrams are admissible.
* `RefinedNotions.exists_comp_hatHoms`: the map of a two-handle turned around.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}

section Diagrams

variable {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J)

/-- **One surface** for both diagrams of a two-handle turned around. -/
theorem exists_isReadOn_turned {F : BasedSurface} {d₀ : D₀.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (h₀ : F.IsReadOn D₀.basepoint d₀) : ∃ d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F,
      (∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) ∧ F.IsReadOn D.basepoint d := by
  obtain ⟨-, -, -, hw, -, h₁, h₂⟩ := σ.surfaceEquiv.2.1
  obtain ⟨e, he, e'⟩ :=
    FloerTheory.ConjugationDegree.exists_diffeomorph_of_holomorphic σ.surfaceEquiv.1 h₁ h₂
  have hs : ∀ x, e.symm (σ.surfaceEquiv.1 x) = x := fun x =>
    e.toEquiv.symm_apply_eq.2 (congrFun e' x).symm
  refine ⟨e.symm.trans d₀, fun x => congrArg d₀ (hs x), ?_⟩
  have h3 : e.symm D.basepoint = D₀.basepoint := hw ▸ hs _
  exact (h3 ▸ h₀).comp (MOV.isOrientationPreservingOn_symm he)

include σ in
/-- **Both diagrams** of a two-handle turned around are admissible. -/
theorem isAdmissible_turned : D₀.IsAdmissible ∧ D.IsAdmissible := by
  have hA := isAdmissible_triple σ (pos_of_turnedTwoHandle σ)
  have hι₀ := D₀.isDiagram.complexStructure
  have hι := D.isDiagram.complexStructure
  obtain ⟨hl, hu, -, hw, -⟩ := σ.surfaceEquiv.2.1
  have h01 := (Manifold3.isAdmissibleDiagram_image_iff hι₀.isEmbedding).2
    (hA.pair (i := 0) (j := 1) (by decide))
  have h02 := (Manifold3.isAdmissibleDiagram_image_iff (hι.isEmbedding.comp
    σ.surfaceEquiv.1.isEmbedding)).2 (hA.pair (i := 0) (j := 2) (by decide))
  have hc : ∀ {k k' : ℕ} {a : Fin k → Circle → D₀.Surface} {b : Fin k' → Circle → D.Surface},
      (range fun i => range (σ.surfaceEquiv.1 ∘ a i)) = range (range ∘ b) →
        Manifold3.circleSet (fun i => (D.inclusion ∘ σ.surfaceEquiv.1) ∘ a i) =
          Manifold3.circleSet fun i => D.inclusion ∘ b i := fun {k k' a b} h => by
    have h1 : ⋃ i, range (σ.surfaceEquiv.1 ∘ a i) = ⋃ i, range (b i) := by
      rw [← sUnion_range, h, sUnion_range]
      rfl
    simp only [Manifold3.circleSet, comp_assoc, range_comp D.inclusion, ← image_iUnion, h1]
  constructor
  · rw [image_univ, hι₀.range_eq, ← range_comp] at h01
    rwa [AnalyticDiagram.IsAdmissible, ← range_const (ι := Fin 1)]
  · rw [image_univ, σ.surfaceEquiv.1.surjective.range_comp, hι.range_eq, ← range_comp] at h02
    rw [AnalyticDiagram.IsAdmissible, ← hw, ← range_const (ι := Fin 1),
      Manifold3.IsAdmissibleDiagram, ← hc hl, ← hc hu]
    exact h02

end Diagrams

variable {s₀ : (reversed X₀).SpinClass} {s : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat s₀} {n : FloerVertex (reversed X) .hat s}
  (σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path)

/-- The map of a two-handle turned around over the model surfaces. -/
theorem exists_comp_hatNaturalHoms {g : ℕ}
    {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ (pairModel .hat).surface g}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ (pairModel .hat).surface g}
    {P Q : BodyPair ((pairModel .hat).surface g)}
    (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x) (hP : IsDiagramPair s₀ n₀.diagram d₀ P)
    (hQ : IsDiagramPair s n.diagram d Q) (hR : IsUpperExchange P Q) :
    ∃ π : totalComplex n ⟶ (pairModel .hat).obj Q,
      (∀ μ, σ.IsMap (n₀.diagram.spinGenerators s₀) univ μ →
        ∃ (φ : n₀.Chains →ₗ[ZMod 2] TotalChains n) (hφ : _), InducesOnHomology φ μ ∧
          VariableComplex.homMk (C := vertexComplex n₀) (C' := totalComplex n) φ hφ ≫ π =
            (pairReading .hat s₀).hom hP ≫ hatNaturalHoms.hom hR) ∧
      ∀ t (ht : n.diagram.IsAdmissibleFor .hat t),
        (∀ h' : IsDiagramPair t n.diagram d Q,
          inclusion (withClass n ht) ≫ π = (pairReading .hat t).hom (n := withClass n ht) h' ∧
            ∃ r : (pairModel .hat).obj Q ⟶ vertexComplex (withClass n ht),
              π ≫ r = projection (withClass n ht)) ∧
        (¬ IsDiagramPair t n.diagram d Q → ∃ h₀, inclusion (withClass n ht) ≫ π =
          VariableComplex.homMk (C := vertexComplex (withClass n ht))
            (C' := (pairModel .hat).obj Q) 0 h₀) := by
  match g with
  | 0 => exact (isEmpty_bodyPair.false P).elim
  | g + 1 =>
    exact exists_projection_comp σ (modelStage g).k_eq_one (modelStage g).isReadOn_chart hσ hP hQ hR
      ((modelStage g).vertex .hat P) ((modelStage g).vertex .hat Q)

variable {F : BasedSurface} {d₀ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P Q : BodyPair F}

/-- **The map of a two-handle turned around**, on any surface, is the natural map of an exchange of
the second handlebody in the generators with the label of the second pair. -/
theorem exists_comp_hatHoms (hσ : ∀ x, d (σ.surfaceEquiv.1 x) = d₀ x)
    (hP : IsDiagramPair s₀ n₀.diagram d₀ P) (hQ : IsDiagramPair s n.diagram d Q)
    (hR : IsUpperExchange P Q) :
    ∃ π : totalComplex n ⟶ (pairModel .hat).toBendTheory.obj Q,
      (∀ μ, σ.IsMap (n₀.diagram.spinGenerators s₀) univ μ →
        ∃ (φ : n₀.Chains →ₗ[ZMod 2] TotalChains n) (hφ : _), InducesOnHomology φ μ ∧
          VariableComplex.homMk (C := vertexComplex n₀) (C' := totalComplex n) φ hφ ≫ π =
            (pairReading .hat s₀).homAll hP ≫ hatHoms.hom hR) ∧
      ∀ t (ht : n.diagram.IsAdmissibleFor .hat t),
        (∀ h' : IsDiagramPair t n.diagram d Q,
          inclusion (withClass n ht) ≫ π = (pairReading .hat t).homAll (n := withClass n ht) h' ∧
            ∃ r : (pairModel .hat).toBendTheory.obj Q ⟶ vertexComplex (withClass n ht),
              π ≫ r = projection (withClass n ht)) ∧
        (¬ IsDiagramPair t n.diagram d Q → inclusion (withClass n ht) ≫ π = 0) := by
  let e := (pairModel .hat).chart F
  obtain ⟨π, h1, h2⟩ := exists_comp_hatNaturalHoms σ (fun x => congrArg e (hσ x)) (hP.map e)
    (hQ.map e) (hR.move e)
  refine ⟨π, h1, fun t ht => ⟨fun h' => (h2 t ht).1 (h'.map e), fun h' => ?_⟩⟩
  have e1 : BodyPair.move e.symm (BodyPair.move e Q) = Q := bodyPairs.move_symm_eq rfl
  have e2 : (d.trans e.toDiffeomorph).trans e.symm.toDiffeomorph = d :=
    Diffeomorph.ext fun x => e.toDiffeomorph.symm_apply_apply _
  obtain ⟨h₀, e₀⟩ := (h2 t ht).2 fun h3 => h' (e1 ▸ e2 ▸ h3.map e.symm)
  exact e₀

end RefinedNotions

end

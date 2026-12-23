/-
Readings of two vertices with small changes between them are unchanged.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.UnchangedSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.JoinedChanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SurfaceUniqueness

/-!
# Small changes between readings

A vertex of the hat flavour is read on the surface of a pointed diagram.  If small changes join the
paths of two vertices, then regular paths near their readings have the same complexes.  So on one
embedded diagram every identification of the two vertices is homotopic to the map of the generators.

## Main results

* `RefinedNotions.OpenBookClass.exists_isReading_refl`: a vertex is read on its own surface.
* `RefinedNotions.OpenBookClass.isUnchanged_of_areJoinedBySmallChanges`: readings of two vertices.
* `RefinedNotions.OpenBookClass.areHomotopic_sameGenerators`: identifications on one diagram.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality StatementNotions
open RefinedNotions.SignedNaturality (HatDatum isJoined_of_areJoinedBySmallChanges)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1} [Fact (1 ≤ (3 : ℝ≥0∞))]

section Marking

variable {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface} {h : IsPair hd a b}
  {n : FloerVertex X f s} {Z : MarkedSurface B.Surface} {r : PathDatum (h.generators s) Z}
  {k : Z.Carrier ≃ₜ n.diagram.Surface}

/-- **A vertex is read on its own surface**, marked by the surface of any other reading. -/
theorem exists_isReading_refl (H : IsReading s h n Z r k) :
    ∃ (Φ : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface)
      (M : IsDiagramMarking h.diagram n.diagram Φ), n.diagram.inclusion ∘ Φ = B.inclusion ∧
        ReadsGenerators n.diagram s Φ (h.generators s) ∧ IsReading s h n M.surface
          (M.vertexDatum (n := n) (h.generators s)) (Homeomorph.refl _) := by
  obtain ⟨Φ, hΦ, hι⟩ := exists_marking hd H.bodies.1 H.bodies.2
  have e : ⇑Φ = k ∘ Z.map := funext fun p =>
    n.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hι p).trans (congrFun H.inclusion p).symm)
  have M : IsDiagramMarking h.diagram n.diagram Φ :=
    ⟨hΦ, fun _ => (congrFun e B.basepoint).trans H.basepoint, e ▸ H.lower, e ▸ H.upper⟩
  refine ⟨Φ, M, hι, fun y => ?_, ⟨mdifferentiable_id, mdifferentiable_id⟩, H.bodies, hι,
    M.basepoint 0, M.lower, M.upper, M.intertwinesPaths n.path⟩
  obtain ⟨g, hg⟩ := H.exists_equiv
  rw [← e] at hg
  refine ⟨fun hy => ⟨g.symm ⟨y, hy⟩, (hg _ ⟨y, hy⟩).2 (g.apply_symm_apply _).symm⟩,
    fun ⟨x, hx⟩ => ?_⟩
  rw [show y = (g x).1 from Subtype.ext (Carries.unique (h := Φ.toHomeomorph.symm)
    (Carries.symm (h := Φ.toHomeomorph) hx) (Carries.symm (h := Φ.toHomeomorph) ((hg x _).2 rfl)))]
  exact (g x).2

end Marking

section Vertices

variable {n n' : FloerVertex X .hat s} {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  (hQ : IsSidedClass (E := AnalyticBridge.pointed B hd) (0 : Fin 1) (spinTuples s B)
    fun {_} => IsGuardedSetting χ (0 : Fin 1) B.lower B.upper)
  (hR : HasReferences (E := AnalyticBridge.pointed B hd) (0 : Fin 1)
    (fun {_} => IsGuardedSetting χ (0 : Fin 1) B.lower B.upper) B.lower B.upper)
  (hχ : IsChernFunction B.inclusion X.orientation s χ)

/-- Two readings of one vertex are unchanged. -/
theorem isUnchanged_of_isReading {v : SpinVertex .hat s hd χ} {Z Z' : MarkedSurface B.Surface}
    {r : PathDatum (v.isPair.generators s) Z} {r' : PathDatum (v.isPair.generators s) Z'} {k k'}
    (H : IsReading s v.isPair n Z r k) (H' : IsReading s v.isPair n Z' r' k') :
    IsUnchanged hQ hR v r r' :=
  vertexIso_eq_homMk_id hQ hR { v with surface := Z, path := r } r' (H.isCopy H' (κ := .refl _) rfl
    mdifferentiable_id mdifferentiable_id (intertwinesPaths_castPath_self rfl _))

/-- **Small changes** leave the complexes of readings unchanged. -/
theorem isUnchanged_of_areJoinedBySmallChanges
    (small : AreJoinedBySmallChanges .hat s n.path n'.path) {v : SpinVertex .hat s hd χ}
    (hT : ∀ A, HasThirdCircles v A) {Z Z' : MarkedSurface B.Surface}
    {r : PathDatum (v.isPair.generators s) Z} {r' : PathDatum (v.isPair.generators s) Z'} {k k'}
    (H : IsReading s v.isPair n Z r k) (H' : IsReading s v.isPair n' Z' r' k') :
    IsUnchanged hQ hR v r r' := by
  obtain ⟨Φ, M, hι, hG, HM⟩ := exists_isReading_refl H
  obtain ⟨Φ', M', hι', -, HM'⟩ := exists_isReading_refl H'
  have hS := isDiscSetting_vertex hQ v
  let q := M.vertexDatum (n := n) (v.isPair.generators s)
  let q' := M'.vertexDatum (n := n') (v.isPair.generators s)
  obtain ⟨h₀, h₁, hj⟩ := isJoined_of_areJoinedBySmallChanges small M M' (hι'.trans hι.symm)
    (m := 0) hG rfl (fun x hx y h => (hS.closed x y h).1 hx) hS.antichain q.2.2.1 q'.2.2.1
  obtain ⟨O, hO, O', hO', h⟩ := isUnchangedNear_of_isJoined hQ hR hT hj
  exact (isUnchanged_of_isReading hQ hR H HM).trans ((h q.2 q'.2 (mem_of_mem_nhds hO)
    (mem_of_mem_nhds hO')).trans (isUnchanged_of_isReading hQ hR HM' H'))

/-- **Small changes are the identity of the generators**: a naturality map on one surface between
two vertices that are joined by small changes is homotopic to the map of the generators. -/
theorem areHomotopic_sameGenerators (small : AreJoinedBySmallChanges .hat s n.path n'.path)
    {κ : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hκ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram κ)
    (hT : ∀ (v : SpinVertex .hat s hd χ) (A), HasThirdCircles v A)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsIdentification n n' hQ hR φ) :
    n.AreHomotopic n' φ (sameGenerators .hat s κ) := by
  obtain ⟨hφ, ⟨a, b, ha, hb, hx, hra, hrb, hs, Z, r⟩,
    ⟨a', b', ha', hb', hx', hra', hrb', hs', Z', r'⟩, _, _, ⟨h1, h2, k, H, rfl⟩,
    ⟨h1', h2', k', H', rfl⟩, e⟩ := hφ
  obtain ⟨-, hl, hu⟩ := isOver_image (hd := hd) hκ
  dsimp only at h1 h2 h1' h2'
  obtain rfl := (h1.trans hl).trans h1'.symm
  obtain rfl := (h2.trans hu).trans h2'.symm
  obtain ⟨hid, e'⟩ := isUnchanged_of_areJoinedBySmallChanges hQ hR small
    (v := ⟨a, b, ha, hb, hx, hra, hrb, hs, Z, r⟩) (hT _) H H'
  have h₁ := (VariableComplex.homMk_eq_iff (H'.isEquivariantChainMap.1.comp hφ)
    (hid.comp H.isEquivariantChainMap.1)).1 (e.trans (congrArg (CategoryStruct.comp
      (VariableComplex.isoOfBijective H.isEquivariantChainMap.1 H.isEquivariantChainMap.2).hom) e'))
  exact .of_comp_left H'.isEquivariantChainMap.1 H'.isEquivariantChainMap.2 (Eq.mpr
    (congrArg (AreEquivariantlyHomotopic _ _ _ _ _) (H.comp_sameGenerators H' hκ)) h₁)

end Vertices

end RefinedNotions.OpenBookClass

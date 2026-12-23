/-
Paths that are carried to the path of a vertex over its own surface, and its readings.
-/
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnGroups
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.SameCircles

/-!
# The path of a vertex and its readings

A vertex has a path over its own surface.  It is carried to the path of every reading of the vertex
on another surface.  For circles on the embedded surface that are those of a vertex, each surface
with the complex structure of the vertex has a path that is carried to that of the vertex.

## Main results

* `RefinedNotions.SignedNaturality.isCarried_ownPath`: readings.
* `RefinedNotions.SignedNaturality.exists_isCarried_ownPath`: circles on the embedded surface.
* `RefinedNotions.SignedNaturality.isCarried_ownPath_of_isTransport`: diffeomorphisms of the manifold.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {s : X.SpinClass}

section Reading

variable {Q : PointedDiagram} {S S' : TupleSystem Q} {a b : CircleFamily Q}
  {ha : IsDiagramFamily Q a} {hb : IsDiagramFamily Q b} {hx : CurveFamily.Crosses a b}
  {Z Z' : MarkedSurface Q.Surface}

/-- A path for a part of the generators is carried to its copies for all of them. -/
theorem isCarried_of_isCopy (hk : Q.k = 1) {r : CirclePath S ha hb hx Z}
    {q : CirclePath S' ha hb hx Z'} (h : IsCopy r.2.1 q.2.1)
    (hS : ∀ x : (withCircles ha hb hx).Generator, x.1 ∈ S a b → x.1 ∈ S' a b)
    (hcl : FloerAnalysis.FlavourLevels.IsClassClosed (withCircles ha hb hx) {x | x.1 ∈ S a b}) :
    IsCarried (.refl _ _ _) r q where
  diagram := isCarriedDiagram_refl hk rfl rfl
  mem x hx := by
    have h := hS x hx
    rwa [← (isCarriedDiagram_refl_generatorEquiv hk rfl rfl).1 rfl] at h
  isClassClosed := hcl
  path := ⟨copyMap Z Z', h.holomorphic, copyMap_map, h.intertwinesPaths⟩

variable {n : FloerVertex X .hat s} {hd : 0 < n.diagram.genus + 1 - 1}
  {ψ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}

/-- Each path for the circles of a vertex, over its own surface, is carried to its copies on the
surfaces that mark the diagram. -/
theorem isCarried_of_isDiagramMarking (hk : Q.k = 1)
    (H : IsDiagramMarking (withCircles ha hb hx) n.diagram ψ)
    {j : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      (FloerAnalysis.Isotopy.isDiagramFamily_lower _)
      (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
      (AnalyticBridge.pointed n.diagram hd).crosses (ownSurface n hd)} {q : CirclePath S ha hb hx Z}
    (hS : ∀ (x : n.diagram.spinGenerators s) {y}, Carries ψ y x.1.1 → y ∈ S a b)
    (hq : ∃ k : Z.Carrier ≃ₜ n.diagram.Surface,
      (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm) ∧
        (∀ p, k (Z.map p) = ψ p) ∧ IntertwinesPaths k q.2.1 j.2.1) :
    IsCarried (P := AnalyticBridge.pointed n.diagram hd) ψ.symm j q := by
  have D : IsCarriedDiagram (withCircles ha hb hx) (AnalyticBridge.pointed n.diagram hd) ψ :=
    ⟨hk, rfl, H.orientation, fun j _ => H.basepoint j, H.lower, H.upper⟩
  refine ⟨D.symm, fun x hx => hS ⟨x, hx⟩ (Carries.symm (h := ψ.symm.toHomeomorph)
    (D.symm.carries_iff.2 rfl)), isClassClosed_spinGenerators' hd s, ?_⟩
  obtain ⟨k, hk, hmap, hJ⟩ := hq
  exact ⟨k.symm, ⟨hk.2, hk.1⟩, fun p => k.symm_apply_eq.2
    ((hmap _).trans (ψ.apply_symm_apply p)).symm,
      hJ.symm (exists_diffeomorph_carries_of_mdifferentiable hk.1 hk.2 H.points_eq)⟩

variable {m : Fin Q.k}
  {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily Q) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily Q} {w : CircleVertex m .hat S R a₀ b₀}

/-- **The path of a vertex** is carried to that of each reading. -/
theorem isCarried_ownPath (hd : 0 < n.diagram.genus + 1 - 1) (hQ : Q.k = 1)
    (hw : IsReadVertex n ψ w) :
    IsCarried (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (ownPath n hd) w.path :=
  isCarried_of_isDiagramMarking hQ hw.marking hw.mem hw.path

end Reading

variable {n n' : FloerVertex X .hat s} {hd : 0 < n.diagram.genus + 1 - 1}
  {hd' : 0 < n'.diagram.genus + 1 - 1}
  {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  (hΨ : IsOrientationPreservingOn Ψ univ)
include hΨ

/-- **Circles on the embedded surface.**  When some circles on the surface of `n` are those of `n'`
in the manifold, each surface with the complex structure of `n'` has a path for them that is carried
to the path of `n'`. -/
theorem exists_isCarried_ownPath (hι : n'.diagram.inclusion ∘ Ψ = n.diagram.inclusion)
    (h₁ : n'.diagram.lowerBody = n.diagram.lowerBody)
    (h₂ : n'.diagram.upperBody = n.diagram.upperBody)
    {a b : CircleFamily (AnalyticBridge.pointed n.diagram hd)}
    {ha : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) a}
    {hb : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) b} {hx : CurveFamily.Crosses a b}
    (hl : (range fun i => range (n.diagram.inclusion ∘ a i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i))
    (hu : (range fun i => range (n.diagram.inclusion ∘ b i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i))
    {Z : MarkedSurface (AnalyticBridge.pointed n.diagram hd).Surface}
    {κ : Z.Carrier ≃ₜ n'.diagram.Surface}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Z.map p) = Ψ p) :
    ∃ q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram) ha hb hx Z,
      IsCarried (P := AnalyticBridge.pointed n.diagram hd)
        (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd') := by
  have h : IsPair hd a b := ⟨ha, hb, hx⟩
  obtain ⟨Z₀, k, hk⟩ := h.exists_isReading n' n.inclusion_basepoint h₁ h₂ hl hu
  obtain ⟨r, H⟩ : ∃ r, IsReading s h n' Z₀ r k := hk n'.path n'.mem_generic
  have e : k ∘ Z₀.map = Ψ := funext fun p =>
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun H.inclusion p).trans (congrFun hι p).symm)
  have D : IsCarriedDiagram (withCircles ha hb hx) (AnalyticBridge.pointed n'.diagram hd') Ψ :=
    ⟨rfl, rfl, hΨ, fun _ _ => e ▸ H.basepoint, e ▸ H.lower, e ▸ H.upper⟩
  obtain ⟨E, hE⟩ := H.exists_equiv
  rw [e] at hE
  have hS : ∀ x, x ∈ {x | x.1 ∈ spinTuples s n.diagram a b} ↔
      D.generatorEquiv x ∈ n'.diagram.spinGenerators s := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h := D.carries_iff.1 ((hE _ ⟨x, hx⟩).2 (E.apply_symm_apply ⟨x, hx⟩).symm)
      exact h ▸ (E.symm ⟨x, hx⟩).2
    · have h := D.carries_iff.1 ((hE ⟨_, hx⟩ _).2 rfl)
      exact D.generatorEquiv.injective h ▸ (E ⟨_, hx⟩).2
  have hD : ∀ x ∈ {x | x.1 ∈ spinTuples s n.diagram a b}, D.generatorEquiv x ∈
      {x | x.1 ∈ spinTuples s n'.diagram n'.diagram.lower n'.diagram.upper} := fun x => (hS x).1
  exact exists_isCarried_of_mdifferentiable (Z' := ownSurface n' hd') hκ hm D hD
    (D.isClassClosed hS (isClassClosed_spinGenerators' hd' s)) (ownPath n' hd')

/-- **Diffeomorphisms of the manifold** carry the path of a vertex to that of its image. -/
theorem isCarried_ownPath_of_isTransport {δ : BasedDiffeomorphism X X} (hδ : δ.PushesForward s s)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsTransport δ.toDiffeomorph n.diagram n.path n'.diagram n'.path k)
    (hm : ∀ p, k p = Ψ p) : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ (ownPath n hd) (ownPath n' hd') := by
  obtain ⟨E, hE⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hδ hk.1 hk.2.1
  have hι : n'.diagram.inclusion ∘ Ψ = δ.toDiffeomorph ∘ n.diagram.inclusion :=
    (congrArg _ (funext hm).symm).trans hk.1.2.2.2.1
  have hinj := n'.diagram.isDiagram.complexStructure.isEmbedding.injective
  have D : IsCarriedDiagram (AnalyticBridge.pointed n.diagram hd)
      (AnalyticBridge.pointed n'.diagram hd') Ψ :=
    ⟨rfl, rfl, hΨ, fun _ _ => (hm _).symm.trans hk.1.2.2.2.2.2.2,
      range_range_eq_of_inclusion hinj hι ((congrArg range (funext fun i =>
        range_comp δ.toDiffeomorph _)).trans hk.1.2.2.2.2.1),
      range_range_eq_of_inclusion hinj hι ((congrArg range (funext fun i =>
        range_comp δ.toDiffeomorph _)).trans hk.1.2.2.2.2.2.1)⟩
  refine ⟨D, fun x hx => ?_, isClassClosed_spinGenerators' hd s, k, ⟨hk.2.1, hk.2.2.1⟩, hm,
    hk.2.2.2⟩
  have h := hE ⟨x, hx⟩
  rw [funext hm] at h
  exact D.carries_iff.1 h ▸ (E ⟨x, hx⟩).2

end RefinedNotions.SignedNaturality

import Canon.Other.Proofs.Floer.Heegaard.KnotDiagram
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.CutDiagram
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Genus
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SelfIndexing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting

/-!
# The diagram of a flow with one source and one sink

The cores of the saddles of index one and of those of index two on the middle surface, when they
are transverse, and a point off them are a pointed diagram. It is read off from any self-indexing
function for which the flow is gradient-like, the surface being placed at the level `3 / 2`.

## Main definitions

* `HeegaardFlow.MiddleSurface.SaddleBands.diagram`: the diagram.

## Main results

* `HeegaardFlow.MiddleSurface.isMorseDiagram_of_middleSurface`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- An orientation preserving change of the source keeps a map, with a vector in front, orientation
preserving. -/
theorem preservesOrientation_normalFirstMap_comp {E E' F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {I : ModelWithCorners ℝ E H₁} {I' : ModelWithCorners ℝ E' H₂} {J : ModelWithCorners ℝ F H₃}
    {N N' W : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I 1 N]
    [TopologicalSpace N'] [ChartedSpace H₂ N'] [IsManifold I' 1 N'] [TopologicalSpace W]
    [ChartedSpace H₃ W] [IsManifold J 1 W] {f : N → W} {g : N' → N} {y : N'} {ν : F}
    {o : Orientation ℝ E (Fin (Module.finrank ℝ E))}
    {o' : Orientation ℝ E' (Fin (Module.finrank ℝ E'))}
    {p : Orientation ℝ F (Fin (Module.finrank ℝ F))}
    (hf : PreservesOrientation (normalFirstMap J I f (g y) ν).toLinearMap
      (prodOrientation realOrientation o) p)
    (hg : PreservesOrientation (differential I' I g y).toLinearMap o' o)
    (hfd : MDifferentiableAt I J f (g y)) (hgd : MDifferentiableAt I' I g y) :
    PreservesOrientation (normalFirstMap J I' (f ∘ g) y ν).toLinearMap
      (prodOrientation realOrientation o') p := by
  convert ((preservesOrientation_id realOrientation).prodMap hg).comp hf using 1
  refine LinearMap.ext fun z => ?_
  simp only [normalFirstMap, differential, mfderiv_comp y hfd hgd]
  rfl

namespace HeegaardFlow.MiddleSurface

open Floer.Heegaard

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}

/-- The orbit through a point of the collar comes from `p` exactly when its foot does. -/
theorem tendsto_atBot_collar_iff (z : m.surface.carrier) (s : ℝ) (p : M.carrier) :
    Tendsto (fun t => H.flow t (m.collar (z, s))) atBot (𝓝 p) ↔ z ∈ m.comingFrom p := by
  rw [m.collar_eq_flow z s, H.toLinearZeroFlow.tendsto_atBot_flow_iff,
    ← funext (m.collar_eq_flow z)]
  rfl

/-- The orbit through a point of the collar goes to `p` exactly when the reversed one comes from
it. -/
theorem tendsto_atTop_collar_iff (z : m.surface.carrier) (s : ℝ) (p : M.carrier) :
    Tendsto (fun t => H.flow t (m.collar (z, s))) atTop (𝓝 p) ↔ z ∈ m.reverse.comingFrom p := by
  rw [m.collar_eq_flow z s, H.toLinearZeroFlow.tendsto_atTop_flow_iff,
    ← funext (m.collar_eq_flow z)]
  refine ⟨fun h => h.comp tendsto_neg_atBot_atTop, fun h => ?_⟩
  exact (h.comp tendsto_neg_atTop_atBot).congr fun t => congrArg (fun u => m.collar (z, u))
    (neg_neg t)

/-- An integral curve of the field is the orbit of its starting point. -/
theorem eq_flow_of_isMIntegralCurve {γ : ℝ → M.carrier} {x : M.carrier}
    (hγ : IsMIntegralCurve (I := 𝓡 3) γ fun y => H.field y) (h0 : γ 0 = x) :
    γ = fun t => H.flow t x :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (H.contMDiff_field.of_le (by simp)) hγ (H.isFlow.isIntegralCurve x)
    (h0.trans (H.isFlow.map_zero x).symm)

section

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable (P : PointedHeegaardDiagram) (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)

/-- A diagram with one base point whose surface is carried to the middle surface, preserving
orientation, with its circles to the cores, is read off from a self-indexing function for which
the flow is gradient-like and whose critical points are the zeros, the surface being placed at
the level `3 / 2`. -/
theorem isMorseDiagram_of_middleSurface
    (hφ : IsOrientationPreserving P.orientation m.surface.orientation φ)
    (hn : P.numBasepoints = 1)
    (eα : Fin (P.genus + P.numBasepoints - 1) ≃ H.zeros 1)
    (hα : ∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1)
    (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ H.reverse.zeros 1)
    (hβ : ∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1)
    {f : M.carrier → ℝ} (hf : IsSelfIndexing 3 f) (hg : IsGradientLike f H.field)
    (hval : ∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p ∧ f p = i)
    (hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i)
    {τ : m.surface.carrier → ℝ} (hτ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ)
    (hlev : f ⁻¹' {3 / 2} = range fun p => m.collar (p, τ p)) :
    P.IsMorseDiagram M f H.field fun x => m.collar (φ x, τ (φ x)) := by
  have hcv : ∀ (i : ℕ) p, (IsCriticalPoint (𝓡 3) f p ∧ f p = (i : ℝ)) ↔ p ∈ H.zeros i :=
    fun i p => ⟨fun ⟨hc, he⟩ => by
      obtain ⟨j, hj⟩ := hcrit p hc
      exact (Nat.cast_injective ((hval j p hj).2.symm.trans he) : j = i) ▸ hj, hval i p⟩
  have hcard : ∀ (i : ℕ) (c : ℝ), c = i → (H.zeros i).card = 1 →
      Nat.card {p // IsCriticalPoint (𝓡 3) f p ∧ f p = c} = 1 := fun i c hc h1 => by
    subst hc
    rw [Nat.card_congr (Equiv.subtypeEquivRight (hcv i)), Nat.card_eq_finsetCard, h1]
  have hrange : range (fun x => m.collar (φ x, τ (φ x))) = range fun z => m.collar (z, τ z) :=
    φ.surjective.range_comp fun z => m.collar (z, τ z)
  have hemb : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      ((fun p => m.collar (p, τ p)) ∘ φ) :=
    isSmoothEmbedding_comp_diffeomorph (N := M.carrier) (M := m.surface.carrier)
      (M' := P.surface) (f := fun p => m.collar (p, τ p)) (m.isSmoothEmbedding_graph hτ) φ
  refine ⟨hf, hg, hemb,
    hrange.trans hlev.symm,
    fun y => ?_,
    hn.symm ▸ hcard 0 0 (by simp) H.card_zeros_zero,
    hn.symm ▸ hcard 3 3 (by norm_num) H.card_zeros_three, ?_, ?_⟩
  · exact preservesOrientation_normalFirstMap_comp (f := fun p => m.collar (p, τ p)) (g := φ)
      (m.preservesOrientation_normalFirstMap_graph hτ (φ y))
      (hφ y) ((m.isSmoothEmbedding_graph hτ).contMDiff.mdifferentiable (by simp) _)
      (φ.contMDiff.mdifferentiable (by simp) _)
  · let p : H.zeros 1 ≃ {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 1} :=
      Equiv.subtypeEquivRight fun x => by simpa using (hcv 1 x).symm
    refine ⟨eα.trans p, fun i => ?_⟩
    rw [← image_image (fun z => m.collar (z, τ z)) φ, hα, hrange]
    ext x
    constructor
    · rintro ⟨z, hz', rfl⟩
      exact ⟨mem_range_self z, fun t => H.flow t (m.collar (z, τ z)),
        H.isFlow.isIntegralCurve _, H.isFlow.map_zero _, (tendsto_atBot_collar_iff z _ _).2 hz'⟩
    · rintro ⟨⟨z, rfl⟩, γ, hγ, h0, hlim⟩
      rw [eq_flow_of_isMIntegralCurve hγ h0] at hlim
      exact ⟨z, (tendsto_atBot_collar_iff z _ _).1 hlim, rfl⟩
  · let p : H.reverse.zeros 1 ≃ {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 2} :=
      Equiv.subtypeEquivRight fun x => by
        rw [show H.reverse.zeros 1 = H.zeros 2 from
          H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega)]
        simpa using (hcv 2 x).symm
    refine ⟨eβ.trans p, fun i => ?_⟩
    rw [← image_image (fun z => m.collar (z, τ z)) φ, hβ, hrange]
    ext x
    constructor
    · rintro ⟨z, hz', rfl⟩
      exact ⟨mem_range_self z, fun t => H.flow t (m.collar (z, τ z)),
        H.isFlow.isIntegralCurve _, H.isFlow.map_zero _, (tendsto_atTop_collar_iff z _ _).2 hz'⟩
    · rintro ⟨⟨z, rfl⟩, γ, hγ, h0, hlim⟩
      rw [eq_flow_of_isMIntegralCurve hγ h0] at hlim
      exact ⟨z, (tendsto_atTop_collar_iff z _ _).1 hlim, rfl⟩

end

namespace SaddleBands

variable (B : m.SaddleBands) (B' : m.reverse.SaddleBands) {g : ℕ} (e : Fin g ≃ H.zeros 1)
  (e' : Fin g ≃ H.reverse.zeros 1)

/-- The pointed diagram of the cores of a middle surface, in given numberings, when the cores are
transverse, with a base point off them. -/
def diagram (hab : ∀ i j, (B.core (e i)).IsTransverse (B'.core (e' j)))
    (w : m.surface.carrier) (hwa : ∀ i, w ∉ m.comingFrom (e i).1)
    (hwb : ∀ j, w ∉ m.reverse.comingFrom (e' j).1) : PointedHeegaardDiagram :=
  @CutVertex.diagram g m.surface m.connectedSpace (B.cutVertex e) (B'.cutVertex e') hab w
    (fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hwa i ((B.range_core (e i)).le hi))
    fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hwb j ((B'.range_core (e' j)).le hj)

variable {B B' e e'} {hab : ∀ i j, (B.core (e i)).IsTransverse (B'.core (e' j))}
  {w : m.surface.carrier} {hwa : ∀ i, w ∉ m.comingFrom (e i).1}
  {hwb : ∀ j, w ∉ m.reverse.comingFrom (e' j).1}

/-- The alpha circles of the diagram are the feet of the orbits leaving the saddles of index
one. -/
theorem diagram_alpha (i : Fin g) :
    (B.diagram B' e e' hab w hwa hwb).curves.alpha i = m.comingFrom (e i).1 :=
  B.range_core (e i)

/-- The beta circles of the diagram are the feet of the orbits entering the saddles of index
two. -/
theorem diagram_beta (j : Fin g) :
    (B.diagram B' e e' hab w hwa hwb).curves.beta j = m.reverse.comingFrom (e' j).1 :=
  B'.range_core (e' j)

end SaddleBands

end HeegaardFlow.MiddleSurface

end Canon

end

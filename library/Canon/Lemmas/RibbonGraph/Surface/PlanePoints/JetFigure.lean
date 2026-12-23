/-
The strand traced by a moving framed point depends only on the positions and the framings.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack

/-!
# Strands of a moving framed point

A family of embeddings, in a time of the height, moves a single framed point along a strand. Two
families, with any times and even on different surfaces, give the same figure as soon as they
move their points through the same positions with the same framings at every height.

## Main statements

* `RibbonGraphB.SurfaceDiagram.figure_mapLevel_verticals_congr`: the figures are equal.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (ℝ × ℝ) M'] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M']
  [IsOrientedAtlas M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N]
  {U : Opens M} {U' : Opens M'} {V V' : Opens N}
  {f : ℝ → M → N} {f' : ℝ → M' → N} {c c' : ℝ → ℝ} {t₀ t₁ t₀' t₁' : ℝ}

namespace SurfaceDiagram

/-- The figures of two moving framed points agree if their positions and framings agree at all
heights. -/
theorem figure_mapLevel_verticals_congr (hf : IsEmbeddingIsotopy f U V)
    (hf' : IsEmbeddingIsotopy f' U' V') (hL : IsLevelChange c id t₀ t₁)
    (hL' : IsLevelChange c' id t₀' t₁') {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {X' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U' C} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M}
    {ξ' : TangentBundle 𝓘(ℝ, ℝ × ℝ) M'} {a : C × Bool} (hX : X.pts = {(ξ, a)})
    (hX' : X'.pts = {(ξ', a)}) (hpt : ∀ s, f (c s) ξ.proj = f' (c' s) ξ'.proj)
    (hvec : ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f (c s)) ξ.proj ξ.snd : ℝ × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f' (c' s)) ξ'.proj ξ'.snd : ℝ × ℝ)) :
    ((verticals X).mapLevel hf hL).figure = ((verticals X').mapLevel hf' hL').figure := by
  have he : ∀ r, (X.enum r).1 = (ξ, a) := fun r =>
    mem_singleton_iff.1 (hX.subst (motive := fun S => (X.enum r).1 ∈ S) (X.enum r).2)
  have he' : ∀ r, (X'.enum r).1 = (ξ', a) := fun r =>
    mem_singleton_iff.1 (hX'.subst (motive := fun S => (X'.enum r).1 ∈ S) (X'.enum r).2)
  have hne : Nonempty (Fin (Nat.card X.pts)) :=
    ⟨X.enum.symm ⟨(ξ, a), by rw [hX]; exact mem_singleton _⟩⟩
  have hne' : Nonempty (Fin (Nat.card X'.pts)) :=
    ⟨X'.enum.symm ⟨(ξ', a), by rw [hX']; exact mem_singleton _⟩⟩
  have hs : ∀ r r', ((verticals X).mapLevel hf hL).strand r =
      ((verticals X').mapLevel hf' hL').strand r' := fun r r' => funext fun s => by
    show levelMap f c id ((X.enum r).1.1.proj, s) = levelMap f' c' id ((X'.enum r').1.1.proj, s)
    exact Prod.ext (by rw [levelMap, levelMap]; simp only [he r, he' r']; exact hpt s) rfl
  have hfr : ∀ r r', ((verticals X).mapLevel hf hL).framing r =
      ((verticals X').mapLevel hf' hL').framing r' := fun r r' => funext fun s => by
    have key : ∀ (x : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool)
        (x' : TangentBundle 𝓘(ℝ, ℝ × ℝ) M' × C × Bool), x = (ξ, a) → x' = (ξ', a) →
        spaceMapCLM (levelMap f c id) (x.1.proj, s)
          ((x.1.snd : ℝ × ℝ).1, (x.1.snd : ℝ × ℝ).2, 0) =
        spaceMapCLM (levelMap f' c' id) (x'.1.proj, s)
          ((x'.1.snd : ℝ × ℝ).1, (x'.1.snd : ℝ × ℝ).2, 0) := by
      rintro x x' rfl rfl
      rw [spaceMapCLM_levelMap_horizontal hf.contMDiff hL.contDiff_time hL.contDiff_height,
        spaceMapCLM_levelMap_horizontal hf'.contMDiff hL'.contDiff_time hL'.contDiff_height]
      exact Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) (hvec s) :)
        (Prod.ext (congrArg (fun z : ℝ × ℝ => z.2) (hvec s) :) rfl)
    exact key _ _ (he r) (he' r')
  have hc : ∀ r r', ((verticals X).mapLevel hf hL).colouring.ribbon r =
      ((verticals X').mapLevel hf' hL').colouring.ribbon r' ∧
      ((verticals X).mapLevel hf hL).graph.dir r =
        ((verticals X').mapLevel hf' hL').graph.dir r' := fun r r' => by
    show (X.enum r).1.2.1 = (X'.enum r').1.2.1 ∧ (X.enum r).1.2.2 = (X'.enum r').1.2.2
    simp only [he r, he' r', and_self]
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs', a, ha, b, hb, w, rfl⟩
      obtain ⟨r'⟩ := hne'
      refine ⟨r', s, hs', a, ha, b, hb, w, ?_⟩
      rw [hs r r', hfr r r', (hc r r').1, (hc r r').2]
    · rintro ⟨r', s, hs', a, ha, b, hb, w, rfl⟩
      obtain ⟨r⟩ := hne
      refine ⟨r, s, hs', a, ha, b, hb, w, ?_⟩
      rw [hs r r', hfr r r', (hc r r').1, (hc r r').2]
  · ext w
    constructor
    · rintro ⟨c₀, -⟩
      exact c₀.elim0
    · rintro ⟨c₀, -⟩
      exact c₀.elim0

end SurfaceDiagram

end RibbonGraphB

end

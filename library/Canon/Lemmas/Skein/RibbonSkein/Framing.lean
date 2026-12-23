/-
Ribbon graphs of space that differ in framing or direction only.
-/
import Canon.Lemmas.RibbonGraph.LoopFraming
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.Skein.RibbonSkein.Instance
import Canon.Lemmas.Skein.RibbonSkein.Space

/-!
# Framing and direction in isotopy and in the skein relation

The stationary family of maps is an ambient isotopy from a ribbon graph to itself only, as the
image of a graph under a map keeps the framing and the direction of every ribbon.  In space a
closed ribbon diagram is determined, up to figures, by the graph that it draws.  In a cube far
from the unit cube the graphs drawn by two diagrams form an instance of the skein relation only
if they are equal, as all their ribbons are then outside the cube.

## Main results

* `RibbonSkein.EmbeddedRibbonGraph.isAmbientIsotopy_stationary_iff`
* `RibbonGraphB.spaceGraph_ne_of_figure_ne`
* `RibbonSkein.IsRelationInstance.spaceGraph_eq_of_far`
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace RibbonSkein.EmbeddedRibbonGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The stationary family is an ambient isotopy from `T` to `T'` exactly when `T'` is `T`. -/
theorem isAmbientIsotopy_stationary_iff {T T' : InManifold V o} :
    IsAmbientIsotopy (fun _ => id) T T' ↔ T = T' := by
  have key : ∀ T : InManifold V o,
      (fun z : (Σ x : M, TangentSpace I x × TangentSpace I x × V) =>
          (⟨id z.1, mfderiv I I id z.1 z.2.1, mfderiv I I id z.1 z.2.2.1, z.2.2.2⟩ :
            Σ x : M, TangentSpace I x × TangentSpace I x × V)) '' T.strands = T.strands ∧
        (fun w : (unitSquare → M) × Arrow V => (id ∘ w.1, w.2)) '' T.coupons = T.coupons := by
    intro T
    constructor
    · convert image_id T.strands using 2 with z
      rw [mfderiv_id]
      rfl
    · exact image_id T.coupons
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h.2.2.2
    refine InManifold.ext_figure (Prod.ext ?_ ?_)
    · exact (key T).1.symm.trans h1.symm
    · exact (key T).2.symm.trans h2.symm
  · rintro rfl
    exact ⟨contMDiff_snd, fun _ => rfl, fun _ => ⟨Diffeomorph.refl I M ∞, rfl⟩,
      (key T).1.symm, (key T).2.symm⟩

end RibbonSkein.EmbeddedRibbonGraph

namespace RibbonGraphB

/-- Diagrams with different coloured points, tangent and framing vectors draw different graphs
of space. -/
theorem spaceGraph_ne_of_figure_ne {D D' : Diagram (Boundary.empty : Boundary V) Boundary.empty}
    (h : D.figure.1 ≠ D'.figure.1) : spaceGraph D ≠ spaceGraph D' := by
  intro e
  apply h
  have e1 : (spaceGraph D).strands = (spaceGraph D').strands := congrArg InManifold.strands e
  have hinj : Function.Injective
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V =>
        (⟨id z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id z.1 z.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id z.1 z.2.2.1, z.2.2.2⟩ :
          Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
            TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × V)) := by
    rintro ⟨x, τ, ν, X⟩ ⟨x', τ', ν', X'⟩ he
    obtain ⟨rfl, he'⟩ := Sigma.mk.inj he
    have he'' := eq_of_heq he'
    simp only [mfderiv_id] at he''
    exact congrArg (Prod.mk x) he''
  exact hinj.image_injective e1

end RibbonGraphB

namespace RibbonSkein.IsRelationInstance

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

/-- Graphs of space drawn in the unit cube that form an instance of the skein relation in the
translate of the cube by `(10, 0, 0)` are all equal: they have to coincide outside it. -/
theorem spaceGraph_eq_of_far {n : ℕ} {c : Fin n → k}
    {Λ : Fin n → Diagram (Boundary.empty : Boundary V) Boundary.empty}
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (h : IsRelationInstance θ spaceManifoldOrientation c (fun i => spaceGraph (Λ i))
      (spaceTranslation (10, 0, 0)) D) (i j : Fin n) : spaceGraph (Λ i) = spaceGraph (Λ j) := by
  have hout : ∀ l, ∀ x ∈ (spaceGraph (Λ l)).support,
      x ∈ ((spaceTranslation (10, 0, 0) : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) '' Icc 0 1)ᶜ := by
    rintro l x hx ⟨p, hp, rfl⟩
    rw [spaceGraph, InManifold.Drawing.support_graph] at hx
    obtain ⟨q, hq, he⟩ := hx
    have hq1 : q.1 ≤ 1 :=
      ((support_subset_cube_of_pts_eq_empty (Λ l) rfl rfl hq).2).1
    have he1 : q.1 = p.1 + 10 := congrArg Prod.fst he
    have hp1 : (0 : ℝ) ≤ p.1 := hp.1.1
    linarith
  have hpart : ∀ l, ManifoldFigure.part (spaceGraph (Λ l)).figure
      ((spaceTranslation (10, 0, 0) : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) '' Icc 0 1)ᶜ =
        (spaceGraph (Λ l)).figure := by
    intro l
    refine Prod.ext ?_ ?_
    · exact sep_eq_self_iff_mem_true.2 fun z hz =>
        hout l _ (InManifold.fst_mem_support_of_mem_strands _ hz)
    · refine sep_eq_self_iff_mem_true.2 fun w hw => ?_
      obtain ⟨y, hy⟩ : (range w.1).Nonempty :=
        ⟨_, mem_range_self ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
      exact ⟨y, hy, hout l _ (InManifold.range_subset_support_of_mem_coupons _ hw hy)⟩
  have h3 := h.2.2.1 i j
  rw [hpart i, hpart j] at h3
  exact InManifold.ext_figure h3

end RibbonSkein.IsRelationInstance

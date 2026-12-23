/-
Diagrams with rescaled framings of their boundary points, for the locality of skein categories
in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reframing the boundary of a diagram

The figure of a diagram determines the framings of its boundary points up to positive factors.
Conversely a diagram can be given any such boundaries without changing its figure.

## Main statements

* `RibbonGraphB.SurfaceBoundary.exists_framing_smul`: boundaries with one cylinder differ by
  positive factors of the framings.
* `RibbonGraphB.SurfaceDiagram.exists_reframe`: the diagram with the other boundaries.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Boundaries with the same cylinder have the same points up to positive factors of the
framings. -/
theorem SurfaceBoundary.exists_framing_smul {U' : Opens M}
    {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {A' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U' C}
    (h : A.cylinder = A'.cylinder) {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (ha : a ∈ A.pts) :
    ∃ a' ∈ A'.pts, a'.1.proj = a.1.proj ∧ a'.2 = a.2 ∧
      ∃ y > (0 : ℝ), (a'.1.snd : ℝ × ℝ) = y • (a.1.snd : ℝ × ℝ) := by
  have hz : (((a.1.proj, (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ) * outward a.2.2),
      ((1 : ℝ) * (a.1.snd : ℝ × ℝ).1, (1 : ℝ) * (a.1.snd : ℝ × ℝ).2, (0 : ℝ)), a.2.1) :
        (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ A.cylinder.1 :=
    ⟨a, ha, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [h] at hz
  obtain ⟨a', ha', t, -, x, hx, y, hy, w, e⟩ := hz
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨hp, -⟩, ⟨-, -, hd⟩, ⟨h1, h2, -⟩, hc⟩ := e
  refine ⟨a', ha', hp.symm, Prod.ext hc.symm ?_, y⁻¹, inv_pos.2 hy, ?_⟩
  · rcases hb : a.2.2 <;> rcases hb' : a'.2.2 <;> simp [outward, hb, hb'] at hd ⊢ <;> linarith
  · rw [one_mul] at h1 h2
    refine Prod.ext ?_ ?_
    · show (a'.1.snd : ℝ × ℝ).1 = y⁻¹ * (a.1.snd : ℝ × ℝ).1
      rw [h1]
      field_simp
    · show (a'.1.snd : ℝ × ℝ).2 = y⁻¹ * (a.1.snd : ℝ × ℝ).2
      rw [h2]
      field_simp

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {A A' B B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

omit [IsOrientedAtlas M] in
/-- A smooth multiple of a smooth vector field along a curve is smooth. -/
theorem contMDiff_smul_tangent {γ : ℝ → M} {v : ℝ → ℝ × ℝ × ℝ} {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨γ s, ((v s).1, (v s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨γ s, ((μ s • v s).1, (μ s • v s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) := by
  intro x
  have h := contMDiffAt_totalSpace.1 (hv x)
  refine contMDiffAt_totalSpace.2 ⟨h.1, ?_⟩
  refine ((hμ.contMDiff x).smul h.2).congr_of_eventuallyEq ?_
  filter_upwards [h.1.continuousAt.preimage_mem_nhds ((trivializationAt (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (γ x)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' _))] with y hy
  exact ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (γ x)).linear ℝ
    hy).map_smul (μ y) ((v y).1, (v y).2.1)

namespace SurfaceDiagram

/-- **Reframing.** A diagram has, with the same figure, every bottom and top that differ from its
own by positive factors of the framings. -/
theorem exists_reframe (S : SurfaceDiagram U A B) (hA : A.cylinder = A'.cylinder)
    (hB : B.cylinder = B'.cylinder) : ∃ T : SurfaceDiagram U A' B', T.figure = S.figure := by
  classical
  -- the factor at each base
  have hfac : ∀ b : Fin S.graph.ribbons × Bool, ∃ y > (0 : ℝ), S.graph.IsFree b →
      ∃ top, ∃ a ∈ (if top then B' else A').pts, S.colouring.ribbon b.1 = a.2.1 ∧
        a.2.2 = S.graph.upward b top ∧ S.strand b.1 (level b.2) = (a.1.proj, level top) ∧
        y • S.framing b.1 (level b.2) = ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0) ∧
        ∀ᶠ s in 𝓝[Icc 0 1] (level b.2), (S.strand b.1 s).1 = a.1.proj ∧
          S.framing b.1 s = S.framing b.1 (level b.2) := by
    intro b
    by_cases hb : S.graph.IsFree b
    · obtain ⟨top, a, ha, hcol, hdir, h1, h2, h3⟩ := S.free_end b hb
      obtain ⟨a', ha', hp, he, y, hy, hs⟩ : ∃ a' ∈ (if top then B' else A').pts,
          a'.1.proj = a.1.proj ∧ a'.2 = a.2 ∧
            ∃ y > (0 : ℝ), (a'.1.snd : ℝ × ℝ) = y • (a.1.snd : ℝ × ℝ) := by
        cases top
        · exact SurfaceBoundary.exists_framing_smul hA ha
        · exact SurfaceBoundary.exists_framing_smul hB ha
      refine ⟨y, hy, fun _ => ⟨top, a', ha', hcol.trans (congrArg Prod.fst he).symm,
        (congrArg Prod.snd he).trans hdir, ?_, ?_, ?_⟩⟩
      · rw [h1, hp]
      · rw [h2, hs, Prod.smul_mk, Prod.smul_mk, smul_zero]
        rfl
      · exact h3.mono fun s hs' => ⟨hs'.1.trans hp.symm, hs'.2⟩
    · exact ⟨1, one_pos, fun h => absurd h hb⟩
  choose c hc hspec using hfac
  have hone : ∀ r, S.graph.annular r = true → ∀ e, ¬ S.graph.IsFree (r, e) := fun r hr e h => by
    simp [RibbonGraphB.IsFree, hr] at h
  -- the positive multiplier of a ribbon, constant near its ends
  set μ : Fin S.graph.ribbons → ℝ → ℝ := fun r s =>
    if S.graph.annular r then 1
    else c (r, false) + (c (r, true) - c (r, false)) * Real.smoothTransition (3 * s - 1) with hμ
  have hμpos : ∀ r s, 0 < μ r s := by
    intro r s
    simp only [hμ]
    split_ifs
    · exact one_pos
    · have h1 := hc (r, false)
      have h2 := hc (r, true)
      have h3 := Real.smoothTransition.nonneg (3 * s - 1)
      have h4 := Real.smoothTransition.le_one (3 * s - 1)
      rcases h4.eq_or_lt with e | e
      · rw [e]
        linarith
      · nlinarith [mul_pos h1 (sub_pos.2 e), mul_nonneg h2.le h3]
  have hμd : ∀ r, ContDiff ℝ ∞ (μ r) := by
    intro r
    simp only [hμ]
    split_ifs
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hμend : ∀ r e, S.graph.annular r = false → ∀ᶠ s in 𝓝 (level e), μ r s = c (r, e) := by
    intro r e hr
    cases e
    · filter_upwards [(gt_mem_nhds (show level false < (1 / 3 : ℝ) by norm_num [level]))] with s hs
      simp [hμ, hr, Real.smoothTransition.zero_of_nonpos (show 3 * s - 1 ≤ 0 by linarith)]
    · filter_upwards [(lt_mem_nhds (show (2 / 3 : ℝ) < level true by norm_num [level]))] with s hs
      simp [hμ, hr, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * s - 1 by linarith)]
  refine ⟨{
    graph := S.graph
    colouring := S.colouring
    strand := S.strand
    framing := fun r s => μ r s • S.framing r s
    plaque := S.plaque
    boundary_covered := ?_
    plaque_upward := S.plaque_upward
    strand_contMDiff := S.strand_contMDiff
    framing_contMDiff := ?_
    plaque_contMDiff := S.plaque_contMDiff
    framing_independent := ?_
    plaque_immersion := S.plaque_immersion
    annular_periodic := ?_
    strand_injective := S.strand_injective
    plaque_injective := S.plaque_injective
    strand_plaque := S.strand_plaque
    legs_attached := ?_
    strand_mem := S.strand_mem
    plaque_mem := S.plaque_mem
    free_end := ?_ }, ?_⟩
  · intro top a' ha'
    obtain ⟨a, ha, hp⟩ : ∃ a ∈ (if top then B else A).pts, a.1.proj = a'.1.proj := by
      cases top
      · obtain ⟨a, ha, hp, -⟩ := SurfaceBoundary.exists_framing_smul hA.symm ha'
        exact ⟨a, ha, hp⟩
      · obtain ⟨a, ha, hp, -⟩ := SurfaceBoundary.exists_framing_smul hB.symm ha'
        exact ⟨a, ha, hp⟩
    obtain ⟨b, hb, h⟩ := S.boundary_covered top a ha
    exact ⟨b, hb, h.trans (by rw [hp])⟩
  · intro r
    exact ⟨contMDiff_smul_tangent (hμd r) (S.framing_contMDiff r).1,
      (hμd r).mul (S.framing_contMDiff r).2⟩
  · intro r s hs
    have h := LinearIndependent.pair_iff.1 (S.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun x y e => ?_
    rw [smul_smul] at e
    exact ⟨(h _ _ e).1, (mul_eq_zero.1 (h _ _ e).2).resolve_right (hμpos r s).ne'⟩
  · intro r hr
    refine ⟨(S.annular_periodic r hr).1, fun s => ?_⟩
    simp only [hμ, hr, ↓reduceIte, one_smul]
    exact (S.annular_periodic r hr).2 s
  · intro c' top
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c' top
    refine ⟨xs, h1, h2, h3.imp fun b x h => ⟨h.1, h.2.1, ?_⟩⟩
    rw [det3_smul_right]
    exact mul_pos (hμpos _ _) h.2.2
  · intro b hb
    obtain ⟨top, a', ha', hcol, hdir, h1, h2, h3⟩ := hspec b hb
    have hev := hμend b.1 b.2 hb.1
    have h2' : μ b.1 (level b.2) • S.framing b.1 (level b.2) =
        ((a'.1.snd : ℝ × ℝ).1, (a'.1.snd : ℝ × ℝ).2, 0) := by
      rw [hev.self_of_nhds, h2]
    refine ⟨top, a', ha', hcol, hdir, h1, h2', ?_⟩
    filter_upwards [h3, nhdsWithin_le_nhds hev] with s hs hs'
    exact ⟨hs.1, by rw [hs', hev.self_of_nhds, hs.2]⟩
  · refine Prod.ext (Set.ext fun z => ?_) rfl
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, d, rfl⟩
      refine ⟨r, s, hs, a, ha, b * μ r s, mul_pos hb (hμpos r s), d, ?_⟩
      dsimp only
      rw [smul_smul]
    · rintro ⟨r, s, hs, a, ha, b, hb, d, rfl⟩
      refine ⟨r, s, hs, a, ha, b / μ r s, div_pos hb (hμpos r s), d, ?_⟩
      dsimp only
      rw [smul_smul, div_mul_cancel₀ _ (hμpos r s).ne']

end SurfaceDiagram

end RibbonGraphB

end

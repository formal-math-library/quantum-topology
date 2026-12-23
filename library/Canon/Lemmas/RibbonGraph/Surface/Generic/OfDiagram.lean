/-
Paths of diagrams given by families of maps of a diagram over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Regular
import Canon.Lemmas.RibbonGraph.Surface.EndCollar
import Canon.Lemmas.RibbonGraph.Surface.FigureFrame
import Canon.Lemmas.RibbonGraph.Surface.Motion
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level

/-!
# Paths of diagrams from moving diagrams

A smooth family of maps of `M × ℝ` that fixes the bottom and top points of a diagram and, at each
time of `[0, 1]`, carries it injectively onto a diagram gives a path of diagrams: the images of its
ribbons and coupons. The regular heights of the images, and the parts of these over open subsets,
are those of any diagram with the figure of the image.

## Main statements

* `RibbonGraphB.SurfaceDiagram.isDiagramPath_of_family`: the path of a moving diagram.
* `RibbonGraphB.SurfaceDiagram.isDiagramPath_const`: the constant path.
* `RibbonGraphB.SurfaceDiagram.isRegularLevel_of_isRegularHeight`,
  `RibbonGraphB.SurfaceDiagram.isRegularLevel_iff_isRegularHeight`,
  `RibbonGraphB.SurfaceDiagram.liesOverBetween_iff`: the comparison with the image diagram.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S E : SurfaceDiagram U A B} {G : M × ℝ → M × ℝ}

/-- The height component of the image of a multiple of the velocity of a ribbon. -/
theorem spaceMapDeriv_velocity_height {r : Fin S.graph.ribbons} {s : ℝ}
    (hG : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) G
      (S.strand r s)) (k : ℝ) :
    (spaceMapDeriv G (S.strand r s) (k • spaceDeriv (S.strand r) s 1)).2.2 =
      k * deriv (fun y => (G (S.strand r y)).2) s := by
  rw [← spaceMapCLM_apply, map_smul,
    ← spaceDeriv_comp_space hG ((S.contMDiff_strand r).mdifferentiableAt (by simp)) 1]
  show k * fderiv ℝ (fun y => (G (S.strand r y)).2) s 1 = _
  rw [fderiv_apply_one_eq_deriv]

/-- The diagram with the figure of an image has the points of the image. -/
theorem support_eq_image (hE : E.figure = S.figure.mapSpace G) : E.support = G '' S.support := by
  rw [E.support_eq_figure, hE, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]

/-- A height that is regular for the images of the ribbons and coupons under a map, differentiable
at the points of the diagram, is a regular level of every diagram with the figure of the image. -/
theorem isRegularLevel_of_isRegularHeight {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {T : SurfaceDiagram U A' B'}
    (hG : ∀ x ∈ S.support,
      MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) G x)
    (hT : T.figure = S.figure.mapSpace G) {h : ℝ}
    (hh : IsRegularHeight (fun r s => G (S.strand r s)) (fun c q => G (S.plaque c q)) h) :
    T.IsRegularLevel h := by
  obtain ⟨h1, h2⟩ := hh
  have hout : ∀ b : Bool, outward b ≠ 0 := fun b => by cases b <;> norm_num [outward]
  refine ⟨fun c' q hq e => ?_, fun r' s' hs' e h0 => ?_⟩
  · have hw : (unitSquare.domRestrict (T.plaque c'), Arrow.mk (T.colouring.coupon c')) ∈
        (S.figure.mapSpace G).2 := hT ▸ mem_range_self c'
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hw
    exact h1 c q hq ((congrArg (fun w => (w.1 ⟨q, hq⟩).2) hc).trans e)
  · have hmem : (T.strand r' s', (1 * outward (T.graph.dir r')) • spaceDeriv (T.strand r') s' 1,
        (1 : ℝ) • T.framing r' s' + (0 : ℝ) • spaceDeriv (T.strand r') s' 1,
        T.colouring.ribbon r') ∈ (S.figure.mapSpace G).1 :=
      hT ▸ ⟨r', s', hs', 1, one_pos, 1, one_pos, 0, rfl⟩
    obtain ⟨_, ⟨r, s, hs, a, ha, b, -, c, rfl⟩, e'⟩ := hmem
    have e1 : (G (S.strand r s)).2 = h := (congrArg (fun z => z.1.2) e').trans e
    have e2 := congrArg (fun z => z.2.1.2.2) e'
    simp only [spaceMapDeriv_velocity_height (hG _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))),
      Prod.smul_snd, spaceDeriv_snd_snd, h0, smul_eq_mul, mul_zero] at e2
    exact h2 r s hs e1 ((mul_eq_zero.1 e2).resolve_left (mul_ne_zero ha.ne' (hout _)))

/-- A height is a regular level of a diagram with the figure of an image exactly when it is
regular for the images of the ribbons and coupons. -/
theorem isRegularLevel_iff_isRegularHeight
    (hG : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) G)
    (hE : E.figure = S.figure.mapSpace G) (h : ℝ) :
    E.IsRegularLevel h ↔
      IsRegularHeight (fun r s => G (S.strand r s)) (fun c q => G (S.plaque c q)) h := by
  have hout : ∀ b : Bool, outward b ≠ 0 := fun b => by cases b <;> norm_num [outward]
  constructor
  · intro he
    refine ⟨fun c q hq e => ?_, fun r s hs e h0 => ?_⟩
    · obtain ⟨c', hc'⟩ := exists_plaque_map_of_figure_eq hE c fun q _ => hG _
      exact he.avoid c' q hq (by rw [(hc' q hq).1]; exact e)
    · have hmem : (G (S.strand r s), spaceMapDeriv G (S.strand r s)
          ((1 * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1),
          spaceMapDeriv G (S.strand r s)
            ((1 : ℝ) • S.framing r s + (0 : ℝ) • spaceDeriv (S.strand r) s 1),
          S.colouring.ribbon r) ∈ E.figure.1 := by
        rw [hE]
        exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
      obtain ⟨r', s', hs', a, ha, b, -, c, e'⟩ := hmem
      have e1 : (E.strand r' s').2 = h := (congrArg (fun z => z.1.2) e').symm.trans e
      have e2 := congrArg (fun z => z.2.1.2.2) e'
      simp only [spaceMapDeriv_velocity_height (hG _), h0, mul_zero, Prod.smul_snd,
        spaceDeriv_snd_snd, smul_eq_mul] at e2
      exact he.speed_ne r' s' hs' e1
        ((mul_eq_zero.1 e2.symm).resolve_left (mul_ne_zero ha.ne' (hout _)))
  · exact isRegularLevel_of_isRegularHeight (fun x _ => hG x) hE

/-- The part of a diagram with the figure of an image between two heights lies over an open set
exactly when that of the images of the ribbons and coupons does. -/
theorem liesOverBetween_iff (hE : E.figure = S.figure.mapSpace G) (a b : ℝ) (O : Opens M) :
    LiesOverBetween (fun r s => G (S.strand r s)) (fun c q => G (S.plaque c q)) a b O ↔
      ∀ x ∈ E.support, x.2 ∈ Icc a b → x.1 ∈ O := by
  rw [support_eq_image hE, forall_mem_image]
  constructor
  · rintro ⟨h1, h2⟩ x (hx | hx) <;> obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    · exact h1 i y hy
    · exact h2 i y hy
  · exact fun h => ⟨fun r s hs => h (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)),
      fun c q hq => h (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))⟩

/-- A regular level of a diagram is a regular height of its ribbons and coupons. -/
theorem isRegularLevel_iff (S : SurfaceDiagram U A B) (h : ℝ) :
    S.IsRegularLevel h ↔ IsRegularHeight S.strand S.plaque h :=
  ⟨fun h => ⟨h.avoid, h.speed_ne⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Near a parameter at which the image of a ribbon reaches the bottom or the top, the image stays
over one point of the surface. -/
theorem eventually_fst_map_eq (hG : Continuous G) (hE : E.figure = S.figure.mapSpace G) {top : Bool}
    (r : Fin S.graph.ribbons) {s₀ : ℝ} (h : (G (S.strand r s₀)).2 = level top) :
    ∀ᶠ s in 𝓝[Icc 0 1] s₀, (G (S.strand r s)).1 = (G (S.strand r s₀)).1 := by
  have : T1Space M := ChartedSpace.t1Space (ℝ × ℝ) M
  obtain ⟨δ, hδ, -, hcol, -⟩ := E.exists_end_collar
  set T : Set M := (fun a => a.1.proj) '' (if top then B else A).pts with hT
  have hfin : T.Finite := (if top then B else A).finite.image _
  have hc : Continuous fun s => G (S.strand r s) := hG.comp (S.contMDiff_strand r).continuous
  -- close to the face the image lies over points of the boundary
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, |(G (S.strand r s)).2 - level top| ≤ δ →
      (G (S.strand r s)).1 ∈ T := fun s hs hsδ => by
    have hz : (G (S.strand r s), spaceMapDeriv G (S.strand r s)
        ((1 * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1),
        spaceMapDeriv G (S.strand r s)
          ((1 : ℝ) • S.framing r s + (0 : ℝ) • spaceDeriv (S.strand r) s 1),
        S.colouring.ribbon r) ∈ E.figure.1 := by
      rw [hE]
      exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    obtain ⟨a, ha, t, -, x, -, y, -, w, e⟩ := (hcol top _ hsδ).1 hz
    exact ⟨a, ha, (congrArg (fun z => z.1.1) e).symm⟩
  have h1 : ∀ᶠ s in 𝓝 s₀, |(G (S.strand r s)).2 - level top| < δ :=
    ((hc.snd.sub continuous_const).abs.tendsto' s₀ 0 (by simp [h])).eventually
      (eventually_lt_nhds hδ)
  have h2 : ∀ᶠ s in 𝓝 s₀, (G (S.strand r s)).1 ∉ T \ {(G (S.strand r s₀)).1} :=
    hc.fst.continuousAt.eventually ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 (mem_singleton _))
  filter_upwards [nhdsWithin_le_nhds (h1.and h2), self_mem_nhdsWithin] with s hs hsI
  by_contra hne
  exact hs.2 ⟨hmem s hsI hs.1.le, hne⟩

variable {F : ℝ → M × ℝ → M × ℝ}

/-- **The path of a moving diagram.** A smooth family of maps that fixes the bottom and top points
of a diagram and carries it, at each time, injectively onto a diagram gives a path of diagrams. -/
theorem isDiagramPath_of_family
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => F z.1 z.2))
    (hface : ∀ t ∈ Icc (0 : ℝ) 1, ∀ top, ∀ a ∈ (if top then B else A).pts,
      F t (a.1.proj, level top) = (a.1.proj, level top))
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (F t) S.support ∧
      ∃ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (F t)) :
    IsDiagramPath S.graph U (fun t r s => F t (S.strand r s))
      (fun t c q => F t (S.plaque c q)) := by
  have hFt : ∀ t, MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F t) :=
    fun t => (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hms : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s ∈ S.support := fun r s hs =>
    Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
  have hmp : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∈ S.support := fun c q hq =>
    Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  have hcomp : ∀ t r s, spaceDeriv (fun y => F t (S.strand r y)) s 1 =
      spaceMapCLM (F t) (S.strand r s) (spaceDeriv (S.strand r) s 1) := fun t r s =>
    spaceDeriv_comp_space (hFt t _) ((S.contMDiff_strand r).mdifferentiableAt (by simp)) 1
  have hcompq : ∀ t c q v, spaceDeriv (fun y => F t (S.plaque c y)) q v =
      spaceMapCLM (F t) (S.plaque c q) (spaceDeriv (S.plaque c) q v) := fun t c q v =>
    spaceDeriv_comp_space (hFt t _) ((S.contMDiff_plaque c).mdifferentiableAt (by simp)) v
  -- the images are inside, apart from the bottom and top points
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, x.2 ∈ Ioo (0 : ℝ) 1 →
      (F t x).1 ∈ U ∧ (F t x).2 ∈ Ioo (0 : ℝ) 1 := by
    intro t ht x hx hx2
    obtain ⟨hinj, E, hE⟩ := hS t ht
    have hmem : F t x ∈ E.support := support_eq_image hE ▸ mem_image_of_mem _ hx
    refine (E.mem_inside_or_mem_face hmem).elim id ?_
    rintro ⟨top, a, ha, e⟩
    rw [← hface t ht top a ha] at e
    rw [hinj hx (S.boundary_mem_support top a ha) e] at hx2
    exact absurd hx2 (level_notMem_openUnit top)
  refine ⟨fun r => ?_, fun c => ?_, fun t ht r s hs => ?_,
    fun t _ r hr s => congrArg (F t) ((S.annular_periodic r hr).1 s),
    fun t ht r r' s hs s' hs' e =>
      S.strand_injective r r' s s' hs hs' ((hS t ht).1 (hms r s hs) (hms r' s' hs') e),
    fun t ht c q hq => ?_, fun t ht c q hq => ?_, fun t ht c c' q hq q' hq' e => ?_,
    fun t ht r c s hs q hq e => ?_, fun t ht c top => ?_, fun t ht r s hs hs' => ?_,
    fun t ht c q hq => ?_, fun b hb => ?_, fun b hb t ht => ?_⟩
  · exact hF.comp (contDiff_fst.contMDiff.prodMk
      ((S.contMDiff_strand r).comp contDiff_snd.contMDiff))
  · exact hF.comp (contDiff_fst.contMDiff.prodMk
      ((S.contMDiff_plaque c).comp contDiff_snd.contMDiff))
  · obtain ⟨E, hE⟩ := (hS t ht).2
    have hli := (linearIndependent_map_of_figure_eq hE
      (z := (S.strand r s, ((1 : ℝ) * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1,
        (1 : ℝ) • S.framing r s + (0 : ℝ) • spaceDeriv (S.strand r) s 1, S.colouring.ribbon r))
      ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩).ne_zero 0
    intro e
    refine hli ?_
    simp only [Matrix.cons_val_zero]
    rw [← spaceMapCLM_apply, map_smul, ← hcomp, e, smul_zero]
  · obtain ⟨E, hE⟩ := (hS t ht).2
    obtain ⟨c', hc'⟩ := exists_plaque_map_of_figure_eq hE c fun q _ => hFt t _
    rw [hcompq, spaceMapCLM_apply, ← (hc' q hq).2]
    exact E.plaque_upward c' q hq
  · obtain ⟨E, hE⟩ := (hS t ht).2
    obtain ⟨c', hc'⟩ := exists_plaque_map_of_figure_eq hE c fun q _ => hFt t _
    have e : spaceDeriv (fun y => F t (S.plaque c y)) q = spaceDeriv (E.plaque c') q :=
      funext fun v => by rw [hcompq, spaceMapCLM_apply, ← (hc' q hq).2 v]
    rw [e]
    exact E.plaque_immersion c' q hq
  · exact S.plaque_injective c c' q q' hq hq'
      ((hS t ht).1 (hmp c q hq) (hmp c' q' hq') e)
  · exact S.strand_plaque r c s q hs hq ((hS t ht).1 (hms r s hs) (hmp c q hq) e)
  · obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp ?_⟩
    rintro b x ⟨h1, ⟨a, d, hd, h2⟩, -⟩
    refine ⟨congrArg (F t) h1, a, d, hd, ?_⟩
    rw [hcomp, hcompq, hcompq, ← map_smul, ← map_smul, ← map_smul, ← map_add, h2, h1]
  · exact hin t ht _ (hms r s hs) (S.strand_mem r s hs hs').2
  · exact hin t ht _ (hmp c q hq) (S.plaque_mem c q hq).2
  · obtain ⟨top, a, ha, -, -, h3, -, -⟩ := S.free_end b hb
    refine ⟨top, a.1.proj, S.fst_mem_of_mem_support (S.boundary_mem_support top a ha), fun t ht =>
      ⟨(congrArg (F t) h3).trans (hface t ht top a ha), fun h0 => ?_⟩⟩
    obtain ⟨E, hE⟩ := (hS t ht).2
    have hreg := (isRegularLevel_iff_isRegularHeight (hFt t) hE (level top)).1
      (E.isStraightLevel_level top).toIsRegularLevel
    refine hreg.2 b.1 (level b.2) (level_mem_Icc _) ?_ h0
    show (F t (S.strand b.1 (level b.2))).2 = level top
    rw [h3, hface t ht top a ha]
  · obtain ⟨top, a, ha, -, -, h3, -, -⟩ := S.free_end b hb
    obtain ⟨E, hE⟩ := (hS t ht).2
    exact eventually_fst_map_eq (hFt t).continuous hE b.1
      (congrArg Prod.snd ((congrArg (F t) h3).trans (hface t ht top a ha)))

/-- The constant path of a diagram. -/
theorem isDiagramPath_const (S : SurfaceDiagram U A B) :
    IsDiagramPath S.graph U (fun _ => S.strand) (fun _ => S.plaque) :=
  isDiagramPath_of_family (F := fun _ q => q) contMDiff_snd (fun _ _ _ _ _ => rfl)
    fun _ _ => ⟨injOn_id _, S, (SurfaceFigure.mapSpace_id _).symm⟩

end RibbonGraphB.SurfaceDiagram

end

/-
Every two composable ribbon diagrams over an open subset of the plane have a stack.
-/
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkeinSquare
import Canon.Lemmas.RibbonGraph.Surface.MapRelations
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Canon.Lemmas.RibbonGraph.Surface.PlaneMaps
import Canon.Lemmas.RibbonGraph.Surface.FigureImage

/-!
# Stacks of ribbon diagrams over open subsets of the plane

Over the open square of the plane every two composable ribbon diagrams have a stack
(`RibbonGraphB.SurfaceDiagram.exists_isStack_of_square`). This file carries that over to every
open subset of the plane: a disc, an annulus, the plane itself.

Two diagrams over the plane have compact sets of points, so they lie over a bounded open box.
A dilation followed by a translation carries the box onto the open square; there the images of
the two diagrams have a stack, and the inverse map carries it back to a stack of the two
diagrams over the plane. A stack of two diagrams over an open subset `U` of a surface, formed
over a larger open subset, consists of the points of the two diagrams, which lie over `U`, so
it is a diagram over `U`.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.restrict`: a diagram over a surface whose points lie over an
  open subset, as a diagram over that subset.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isStack_of_le`: if every two composable diagrams over an
  open subset `V` of a surface have a stack, so have every two over each open subset of `V`.
* `RibbonGraphB.SurfaceDiagram.exists_isStack_top_plane`: every two composable diagrams over
  the plane have a stack.
* `RibbonGraphB.SurfaceDiagram.exists_isStack_of_plane`: every two composable diagrams over an
  open subset of the plane have a stack.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P]

/-! ### Images of figures under composites -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under the identity is the figure. -/
theorem SurfaceFigure.map_id (T : SurfaceFigure M C) : T.map (id : M → M) = T := by
  have key : ∀ (p : M) (v : ℝ × ℝ × ℝ), mapDeriv (id : M → M) p v = v := by
    intro p v
    unfold mapDeriv
    rw [mfderiv_id]
    rfl
  refine Prod.ext ?_ ?_
  · show _ '' T.1 = T.1
    conv_rhs => rw [← image_id T.1]
    refine image_congr fun z _ => ?_
    simp only [key, id]
  · show _ '' T.2 = T.2
    conv_rhs => rw [← image_id T.2]
    rfl

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U V : Opens M}

/-! ### Diagrams over a smaller surface -/

/-- If every two composable diagrams over the open subset `V` of a surface have a stack, then
so have every two composable diagrams over each open subset `U` of `V`: their stack over `V`
consists of their points, which lie over `U`. -/
theorem exists_isStack_of_le (h : U ≤ V)
    (hV : ∀ {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} (F : SurfaceDiagram V X Y)
      (G : SurfaceDiagram V Y Z), ∃ H : SurfaceDiagram V X Z, F.IsStack G H)
    {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U A B)
    (G : SurfaceDiagram U B D) : ∃ H : SurfaceDiagram U A D, F.IsStack G H := by
  obtain ⟨H', hH'⟩ := hV (F.inclusion h) (G.inclusion h)
  have hU : ∀ p ∈ H'.support, p.1 ∈ U := by
    intro p hp
    rw [hH'.support_eq] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact F.fst_mem_of_mem_support (p := q) hq
    · exact G.fst_mem_of_mem_support (p := q) hq
  obtain ⟨H, hH⟩ := H'.exists_figure_eq_of_pts A D rfl rfl hU
  exact ⟨H, by rw [IsStack, hH]; exact hH'⟩

end SurfaceDiagram

/-! ### Boundaries moved there and back -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the image of a boundary under two differentiable maps of surfaces whose
composite is the identity has the points of the boundary. -/
theorem SurfaceBoundary.pts_map_map_of_comp_eq_id {W : Opens M}
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) {g : M → N} {h : N → M} (hhg : h ∘ g = id)
    (hg : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p)
    (hh : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h p)
    (V : Opens N) (hV : ∀ p ∈ W, g p ∈ V) (hinj : InjOn g W)
    (hd : ∀ p ∈ W, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p))
    (V' : Opens M) (hV' : ∀ p ∈ V, h p ∈ V') (hinj' : InjOn h V)
    (hd' : ∀ p ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h p)) :
    ((X.map g V hV hinj hd).map h V' hV' hinj' hd').pts = X.pts := by
  show _ '' (_ '' X.pts) = X.pts
  rw [image_image]
  conv_rhs => rw [← image_id X.pts]
  refine image_congr fun a _ => ?_
  have e := tangentMap_comp_at a.1 (hh (g a.1.proj)) (hg a.1.proj)
  rw [hhg, tangentMap_id] at e
  exact Prod.ext e.symm rfl

/-! ### Dilations followed by translations -/

/-- A dilation of the plane followed by a translation is smooth. -/
theorem contMDiff_const_smul_add_const_plane (c : ℝ) (b : ℝ × ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => c • q + b) :=
  ((contDiff_id.const_smul c).add contDiff_const).contMDiff

/-- The differential of a dilation of the plane with a non-zero ratio followed by a translation
has a positive determinant. -/
theorem det_mfderiv_const_smul_add_const_plane_pos {c : ℝ} (hc : c ≠ 0) (b p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q + b) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have h : (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = c ^ 2 := by
    rw [det_plane]
    simp [sq]
  exact (sq_pos_iff.2 hc).trans_eq
    ((congrArg ContinuousLinearMap.det (mfderiv_const_smul_add_const_plane c b p)).trans h).symm

namespace SurfaceDiagram

/-! ### Stacks over the plane -/

/-- Every two composable diagrams over the plane have a stack. The two diagrams lie over a
bounded open box; a dilation followed by a translation carries the box onto the open square,
where the images of the two diagrams have a stack, and the inverse map carries this stack
back. -/
theorem exists_isStack_top_plane {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (F : SurfaceDiagram ⊤ A B) (G : SurfaceDiagram ⊤ B D) :
    ∃ H : SurfaceDiagram ⊤ A D, F.IsStack G H := by
  obtain ⟨R, hR⟩ := (F.isCompact_support.union G.isCompact_support).isBounded.exists_norm_le
  obtain ⟨r, hr0, hRr⟩ : ∃ r : ℝ, 0 < r ∧ R < r :=
    ⟨|R| + 1, by positivity, (le_abs_self R).trans_lt (lt_add_one _)⟩
  have hbox : ∀ p ∈ F.support ∪ G.support, p.1.1 ∈ Ioo (-r) r ∧ p.1.2 ∈ Ioo (-r) r := by
    intro p hp
    have h1 : ‖p‖ ≤ R := hR p hp
    have h2 : |p.1.1| ≤ ‖p‖ := (norm_fst_le p.1).trans (norm_fst_le p)
    have h3 : |p.1.2| ≤ ‖p‖ := (norm_snd_le p.1).trans (norm_fst_le p)
    exact ⟨abs_lt.1 (by linarith), abs_lt.1 (by linarith)⟩
  let W : Opens (ℝ × ℝ) := ⟨Ioo (-r) r ×ˢ Ioo (-r) r, isOpen_Ioo.prod isOpen_Ioo⟩
  have hFW : ∀ p ∈ F.support, p.1 ∈ W := fun p hp => hbox p (Or.inl hp)
  have hGW : ∀ p ∈ G.support, p.1 ∈ W := fun p hp => hbox p (Or.inr hp)
  let A₀ : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C :=
    A.restrict W fun a ha => hFW _ (F.boundary_mem_support false a ha)
  let B₀ : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C :=
    B.restrict W fun a ha => hFW _ (F.boundary_mem_support true a ha)
  let D₀ : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C :=
    D.restrict W fun a ha => hGW _ (G.boundary_mem_support true a ha)
  obtain ⟨F₀, hF₀⟩ := F.exists_figure_eq_of_pts A₀ B₀ rfl rfl hFW
  obtain ⟨G₀, hG₀⟩ := G.exists_figure_eq_of_pts B₀ D₀ rfl rfl hGW
  obtain ⟨c, hc0, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c * r = 1 / 2 :=
    ⟨(2 * r)⁻¹, by positivity, by field_simp⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun q => c • q + ((1 / 2 : ℝ), (1 / 2 : ℝ))
  let h : ℝ × ℝ → ℝ × ℝ := fun q => (2 * r) • q + (-r, -r)
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g := contMDiff_const_smul_add_const_plane _ _
  have hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ h := contMDiff_const_smul_add_const_plane _ _
  have hgW : ∀ p ∈ W, g p ∈ (openSquareOpens : Opens (ℝ × ℝ)) := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have e1 := mul_lt_mul_of_pos_left hx1 hc0
    have e2 := mul_lt_mul_of_pos_left hx2 hc0
    have e3 := mul_lt_mul_of_pos_left hy1 hc0
    have e4 := mul_lt_mul_of_pos_left hy2 hc0
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show (0 : ℝ) < c * x + 1 / 2
      linarith
    · show c * x + 1 / 2 < (1 : ℝ)
      linarith
    · show (0 : ℝ) < c * y + 1 / 2
      linarith
    · show c * y + 1 / 2 < (1 : ℝ)
      linarith
  have hginj : Function.Injective g := fun p q hpq =>
    smul_right_injective (ℝ × ℝ) hc0.ne' (add_right_cancel hpq)
  have hhinj : Function.Injective h := fun p q hpq =>
    smul_right_injective (ℝ × ℝ) (by positivity : (2 * r) ≠ 0) (add_right_cancel hpq)
  have hgdet : ∀ p ∈ W, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
    fun p _ => det_mfderiv_const_smul_add_const_plane_pos hc0.ne' _ p
  have hhdet : ∀ p ∈ (openSquareOpens : Opens (ℝ × ℝ)),
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det :=
    fun p _ => det_mfderiv_const_smul_add_const_plane_pos (by positivity) _ p
  have hhg : h ∘ g = id := by
    funext q
    refine Prod.ext ?_ ?_
    · show 2 * r * (c * q.1 + 1 / 2) + -r = q.1
      linear_combination (2 * q.1) * hcr
    · show 2 * r * (c * q.2 + 1 / 2) + -r = q.2
      linear_combination (2 * q.2) * hcr
  have hgd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p :=
    fun p => hg.mdifferentiableAt (by simp)
  have hhd : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) h p :=
    fun p => hh.mdifferentiableAt (by simp)
  obtain ⟨H₁, hH₁⟩ := exists_isStack_of_square
    (F₀.map g openSquareOpens hg hgW hginj.injOn hgdet)
    (G₀.map g openSquareOpens hg hgW hginj.injOn hgdet)
  have hH₂ := hH₁.map h ⊤ hh (fun _ _ => trivial) hhinj.injOn hhdet
  have key : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (S : SurfaceDiagram W X Y),
      ((S.map g openSquareOpens hg hgW hginj.injOn hgdet).map h ⊤ hh (fun _ _ => trivial)
        hhinj.injOn hhdet).figure = S.figure := by
    intro X Y S
    have e1 := figure_map (S.map g openSquareOpens hg hgW hginj.injOn hgdet) h ⊤ hh
      (fun _ _ => trivial) hhinj.injOn hhdet
    have e2 := figure_map S g openSquareOpens hg hgW hginj.injOn hgdet
    exact e1.trans (by rw [e2, SurfaceFigure.map_map _ hgd hhd, hhg, SurfaceFigure.map_id])
  obtain ⟨H, hH⟩ := (H₁.map h ⊤ hh (fun _ _ => trivial) hhinj.injOn hhdet).exists_figure_eq_of_pts
    A D (A₀.pts_map_map_of_comp_eq_id hhg hgd hhd _ _ _ _ _ _ _ _).symm
    (D₀.pts_map_map_of_comp_eq_id hhg hgd hhd _ _ _ _ _ _ _ _).symm (fun _ _ => trivial)
  refine ⟨H, ?_⟩
  rw [IsStack, hH, ← hF₀, ← hG₀, ← key F₀, ← key G₀]
  exact hH₂

/-- Every two composable diagrams over an open subset of the plane have a stack: their stack
over the plane consists of their points, so it lies over the open subset. -/
theorem exists_isStack_of_plane {U : Opens (ℝ × ℝ)} {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (F : SurfaceDiagram U A B) (G : SurfaceDiagram U B D) :
    ∃ H : SurfaceDiagram U A D, F.IsStack G H :=
  exists_isStack_of_le le_top (fun F G => exists_isStack_top_plane F G) F G

end SurfaceDiagram

end RibbonGraphB

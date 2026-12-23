/-
Gluing a drawn cylinder to a drawing in a collar.
-/
import Canon.Lemmas.CGP.CylinderGluing
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.Stretch
import Canon.Lemmas.Supplements.CollarDrawings.Surface
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# Gluing a drawn cylinder to a drawing in a collar

A bordism with a drawing in its collar, glued to a cylinder with a drawing, is the same bordism with
the stack of the two drawings in its collar.

## Main results

* `Supplements.map_image_openPart`: maps that carry one chart to another carry drawings to
  drawings.
* `Supplements.PlaneDisc.isGluing_collarGraph`: **the gluing.**
-/

universe v u

open BordismB CategoryTheory DGGPR Filter Function Manifold MonoidalCategory RibbonGraphB Set
open CGP (cylinderPoint)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

variable {C : Type u} [Category.{v} C]

/-- A map of bordisms that carries one chart of the layer to another, after the map `s` of space,
carries a drawing to the drawing moved by `s`. -/
theorem map_image_openPart {M N M' N' : ClosedOrientedManifold 2} {W : BordismB M N}
    {W' : BordismB M' N'} {c : ℝ × ℝ × ℝ → W.carrier} {c' : ℝ × ℝ × ℝ → W'.carrier}
    {j : W.carrier → W'.carrier} {s : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hc : IsLayerChart W c)
    (hj : ∀ p ∈ layer, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (c p))
    (hc' : ∀ p ∈ layer, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c' (s p))
    (hs : Differentiable ℝ s) (h : ∀ p ∈ layer, j (c p) = c' (s p)) (F : Figure C)
    (hF : ∀ w ∈ F.2, ∀ q, w.1 q ∈ layer) :
    BordismFigure.map j (Figure.image (𝓡∂ (2 + 1)) c (openPart F)) =
      Figure.image (𝓡∂ (2 + 1)) c' ((openPart F).map s) := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' _) = _ '' (_ '' _)
    rw [image_image, image_image]
    refine image_congr fun z hz => ?_
    have hz' : z.1 ∈ layer := openCube_subset_layer hz.2
    have hcz : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c z.1 :=
      (hc.contMDiffOn.contMDiffAt (isOpen_layer.mem_nhds hz')).mdifferentiableAt (by simp)
    refine (map_pushPoint z (hj _ hz') hcz).trans ?_
    have he : j ∘ c =ᶠ[𝓝 z.1] c' ∘ s := by
      filter_upwards [isOpen_layer.mem_nhds hz'] with p hp using h p hp
    have hd : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ c) z.1 v =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c' (s z.1) (fderiv ℝ s z.1 v) := fun v =>
      (DFunLike.congr_fun he.mfderiv_eq v).trans
        (mfderiv_comp_apply_of_eq rfl (hc' _ hz') (hs _) _)
    exact figurePoint_ext (h _ hz') (hd _) (hd _) _
  · ext w
    constructor
    · rintro ⟨w₁, ⟨w₀, hw₀, e, hw⟩, rfl⟩
      refine ⟨_, ⟨w₀, hw₀, rfl⟩, e, ?_⟩
      have hjc : j ∘ c ∘ w₀.1 = c' ∘ s ∘ w₀.1 := funext fun q => h _ (hF _ hw₀ q)
      exact hjc ▸ hw.comp_left j
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, e, ρ, hρ, hb⟩
      refine ⟨(c ∘ w₀.1 ∘ ρ, w.2), ⟨w₀, hw₀, e, ρ, fun _ => rfl, hb⟩, Prod.ext ?_ rfl⟩
      exact funext fun q => (h _ (hF _ hw₀ _)).trans (hρ q).symm

namespace PlaneDisc

section Maps

variable {M F : ClosedOrientedManifold 2} (d : PlaneDisc F) (W : BordismB M F) {σ β : ℝ → ℝ}

/-- The shift of the collar puts a drawing into the lower half of a drawing twice as deep. -/
theorem collarTwist_collarChart (hσ : IsCollarShift σ) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    collarTwist W.outCollar σ (d.collarChart W (fun t => 1 * (1 - t)) p) =
      d.collarChart W (fun t => 2 * (1 - t)) (squeeze false p) := by
  simp only [collarChart, squeeze, level, Bool.false_eq_true, if_false, one_mul]
  rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ (sub_nonneg.2 hp.2),
    hσ.eq_add_one _ (by linarith [hp.1])]
  congr 3
  ring

/-- The drawing in the cylinder fills the upper half of it. -/
theorem cylinderToOutCollar_cylinderChart (hβ : IsCylinderReparam β) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    cylinderToOutCollar W (BordismB.cylinder F) (cylinderDiffeomorph F) β
        (d.cylinderChart (invFun β) p) =
      d.collarChart W (fun t => 2 * (1 - t)) (squeeze true p) := by
  obtain ⟨u, hu, hβu⟩ := hβ.exists_eq hp
  simp only [cylinderToOutCollar, cylinderChart, CGP.cylinderDiffeomorph_cylinderPoint, collarChart,
    squeeze, level, if_true, ← hβu, hβ.invFun_apply, projIcc_of_mem _ hu]
  congr 3
  ring

end Maps

/-- The points of the two halves of the open cube away from the level between them. -/
theorem _root_.Supplements.squeeze_mem_openCube_iff (top : Bool) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    squeeze top p ∈ openCube ∧ (squeeze top p).2.2 ≠ 1 / 2 ↔ p ∈ openCube := by
  obtain ⟨h₀, h₁⟩ := hp
  cases top <;> simp only [openCube, squeeze, level, mem_ofPred_eq, mem_Ioo, if_true,
    Bool.false_eq_true, if_false, and_assoc] <;> refine and_congr_right fun _ => ?_
  · exact ⟨fun ⟨h₂, _, h₄⟩ => ⟨by linarith, lt_of_le_of_ne h₁ fun h => h₄ (by rw [h]; norm_num)⟩,
      fun ⟨h₂, h₃⟩ => ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨fun ⟨_, h₃, h₄⟩ => ⟨lt_of_le_of_ne h₀ fun h => h₄ (by rw [← h]; norm_num), by linarith⟩,
      fun ⟨h₂, h₃⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

variable [MonoidalCategory C] [RightRigidCategory C] (L : ExtendedSurface) (d : PlaneDisc L.surface)
  (W : BordismB (DecoratedSurface.empty (C := C)).surface L.surface) {A B : Boundary C}
  {σ β : ℝ → ℝ}

/-- **Gluing a drawn cylinder to a drawing in a collar** gives the stack of the two drawings. -/
theorem isGluing_collarGraph (hβ : IsCylinderReparam β) {D : Diagram Boundary.empty A}
    {D' : Diagram A B} {H : Diagram Boundary.empty B} (hH : D.IsStack D' H) (n : ℤ) :
    DecoratedCobordism.IsGluing (S := .empty) (S' := surface L d A) (S'' := surface L d B)
      ⟨W, collarGraph L d W one_pos D, n⟩
      ⟨BordismB.cylinder L.surface, cylinderGraph L d hβ D', 0⟩
      ⟨W, collarGraph L d W two_pos H, n⟩ := by
  obtain ⟨σ, hσ⟩ := exists_isCollarShift
  have hj := BordismB.isGluing_collarTwist_cylinderToOutCollar W (BordismB.cylinder L.surface)
    (cylinderDiffeomorph L.surface) hσ hβ (fun _ => rfl) (fun _ => rfl)
  set j₁ := collarTwist W.outCollar σ
  set j₂ := cylinderToOutCollar W (BordismB.cylinder L.surface) (cylinderDiffeomorph L.surface) β
  have hne : layer.Nonempty := ⟨(0, 0, 1 / 2), by norm_num [layer]⟩
  have hs : ∀ top, Differentiable ℝ (squeeze top) := fun top =>
    (contDiff_squeeze top).differentiable (by simp)
  have hsl : ∀ top, ∀ p ∈ layer, squeeze top p ∈ layer := by
    rintro (_ | _) p ⟨h₁, h₂⟩ <;> simp only [layer, squeeze, level, mem_ofPred_eq, mem_Ioo, if_true,
      Bool.false_eq_true, if_false] <;> constructor <;> linarith
  have hc₂ : ∀ top, ∀ p ∈ layer, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (d.collarChart W fun t => 2 * (1 - t)) (squeeze top p) := fun top p hp =>
    ((isLayerChart_collar L d W two_pos).contMDiffOn.contMDiffAt
      (isOpen_layer.mem_nhds (hsl top p hp))).mdifferentiableAt (by simp)
  have e₁ := map_image_openPart (isLayerChart_collar L d W one_pos) (j := j₁)
    (fun p hp => (hj.isLocalDiffeomorphAt_left _ fun h => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact (collarGraph L d W one_pos D).chart_ne_outEnd hne hp y hy).mdifferentiableAt (by simp))
    (hc₂ false) (hs false)
    (fun p hp => collarTwist_collarChart d W hσ (Ioo_subset_Icc_self hp)) D.figure
    fun w hw q => openCube_subset_layer (D.figure_subset_cube.2 w hw q)
  have e₂ := map_image_openPart (isLayerChart_cylinder L d hβ) (j := j₂)
    (fun p hp => (hj.isLocalDiffeomorphAt_right _ fun h => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h
      exact (cylinderGraph L d hβ D').chart_ne_inEnd hne hp y hy).mdifferentiableAt (by simp))
    (hc₂ true) (hs true)
    (fun p hp => cylinderToOutCollar_cylinderChart d W hβ (Ioo_subset_Icc_self hp)) D'.figure
    fun w hw q => openCube_subset_layer (D'.figure_subset_cube.2 w hw q)
  have hout : ∀ x, j₁ (W.outEnd x) = W.outCollar (halfLineMk 1, x) := fun x => by
    show collarTwist W.outCollar σ (W.outCollar (halfLineMk 0, x)) = _
    rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ le_rfl, hσ.apply_zero]
  have hseam : ∀ p ∈ layer, d.collarChart W (fun t => 2 * (1 - t)) p ∈ range (j₁ ∘ W.outEnd) ↔
      p.2.2 = 1 / 2 := fun p hp => by
    constructor
    · rintro ⟨x, hx⟩
      have h := congrArg halfLineCoord
        (Prod.mk.inj (W.injective_outCollar ((hout x).symm.trans hx))).1
      rw [halfLineCoord_mk_of_nonneg zero_le_one, halfLineCoord_mk_of_nonneg
        (by linarith [hp.2])] at h
      linarith
    · intro h
      refine ⟨d.coord (p.1, p.2.1), (hout _).trans ?_⟩
      simp only [collarChart, h]
      norm_num
  obtain ⟨b, hb, hL⟩ := L.isLagrangian
  refine ⟨_, _, hj, ?_, ?_, ?_, b, hb, ?_⟩
  · show (collarGraph L d W two_pos H).support = j₁ '' (collarGraph L d W one_pos D).support ∪
      j₂ '' (cylinderGraph L d hβ D').support
    rw [support_collarGraph, support_collarGraph, support_cylinderGraph]
    have hin : ∀ x, j₂ ((BordismB.cylinder L.surface).inEnd x) = j₁ (W.outEnd x) := fun x =>
      ((hj.eq_iff _ _).2 ⟨x, rfl, rfl⟩).symm
    have hend : ∀ x, j₂ ((BordismB.cylinder L.surface).outEnd x) = W.outEnd x := fun x =>
      cylinderToOutCollar_outCollar W _ (cylinderDiffeomorph L.surface) hβ (fun _ => rfl) _ (by
        rw [halfLineCoord_mk_of_nonneg le_rfl]; norm_num)
    have k₁ : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 → _ := fun p =>
      collarTwist_collarChart d W hσ (p := p)
    have k₂ : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 → _ := fun p =>
      cylinderToOutCollar_cylinderChart d W hβ (p := p)
    have hmid : ∀ a ∈ A.pts, j₁ (W.outEnd (d.coord a.1)) ∈
        d.collarChart W (fun t => 2 * (1 - t)) '' (H.support ∩ openCube) := fun a ha => by
      obtain ⟨b, -, hb⟩ := D.boundary_covered true a ha
      have hp := D.strand_mem_support b.1 (s := level b.2) (by cases b.2 <;> norm_num [level])
      rw [hb] at hp
      refine ⟨_, ⟨hH.support_eq.ge (Or.inl ⟨_, hp, rfl⟩), A.mem_openSquare a ha,
        by norm_num [squeeze, level]⟩, ?_⟩
      rw [hout]
      norm_num [collarChart, squeeze, level]
    refine Subset.antisymm ?_ ?_
    · rintro _ (⟨q, ⟨hq, hqc⟩, rfl⟩ | h)
      · rw [hH.support_eq] at hq
        obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ := hq
        · obtain hpc | ⟨_ | _, a, ha, rfl⟩ := mem_openCube_or_face D hp
          · exact Or.inl ⟨_, Or.inl ⟨p, ⟨hp, hpc⟩, rfl⟩, k₁ p (Ioo_subset_Icc_self hpc.2)⟩
          · exact ha.elim
          · refine Or.inl ⟨_, Or.inr ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, (hout _).trans ?_⟩
            norm_num [collarChart, squeeze, level]
        · obtain hpc | ⟨_ | _, a, ha, rfl⟩ := mem_openCube_or_face D' hp
          · exact Or.inr ⟨_, Or.inl (Or.inl ⟨p, ⟨hp, hpc⟩, rfl⟩), k₂ p (Ioo_subset_Icc_self hpc.2)⟩
          · refine Or.inl ⟨_, Or.inr ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, (hout _).trans ?_⟩
            norm_num [collarChart, squeeze, level]
          · exact absurd hqc.2.2 (by norm_num [squeeze, level])
      · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h
        exact Or.inr ⟨_, Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hend _⟩
    · rintro _ (⟨_, ⟨p, ⟨hp, hpc⟩, rfl⟩ | ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩ |
        ⟨_, (⟨p, ⟨hp, hpc⟩, rfl⟩ | ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩) | ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩)
      · exact Or.inl ⟨_, ⟨hH.support_eq.ge (Or.inl ⟨p, hp, rfl⟩), ((squeeze_mem_openCube_iff false
          (Ioo_subset_Icc_self hpc.2)).2 hpc).1⟩, (k₁ p (Ioo_subset_Icc_self hpc.2)).symm⟩
      · exact Or.inl (hmid a ha)
      · exact Or.inl ⟨_, ⟨hH.support_eq.ge (Or.inr ⟨p, hp, rfl⟩), ((squeeze_mem_openCube_iff true
          (Ioo_subset_Icc_self hpc.2)).2 hpc).1⟩, (k₂ p (Ioo_subset_Icc_self hpc.2)).symm⟩
      · exact Or.inl ((hin _).symm ▸ hmid a ha)
      · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, (hend _).symm⟩
  · show {z ∈ (collarGraph L d W two_pos H).figure.1 | _} =
      (BordismFigure.map j₁ (collarGraph L d W one_pos D).figure).1 ∪
        (BordismFigure.map j₂ (cylinderGraph L d hβ D').figure).1
    rw [figure_collarGraph, figure_collarGraph, figure_cylinderGraph, e₁, e₂]
    ext z
    constructor
    · rintro ⟨⟨w, ⟨hw, hwc⟩, rfl⟩, hz⟩
      have hwl := fun h => hz ((hseam _ (openCube_subset_layer hwc)).2 h)
      refine (hH.1.le hw).imp ?_ ?_ <;> rintro ⟨w₀, hw₀, rfl⟩
      · exact ⟨_, ⟨w₀, ⟨hw₀, (squeeze_mem_openCube_iff false
          (mem_Icc_space_iff.1 (D.figure_subset_cube.1 _ hw₀)).2.2).1 ⟨hwc, hwl⟩⟩, rfl⟩, rfl⟩
      · exact ⟨_, ⟨w₀, ⟨hw₀, (squeeze_mem_openCube_iff true
          (mem_Icc_space_iff.1 (D'.figure_subset_cube.1 _ hw₀)).2.2).1 ⟨hwc, hwl⟩⟩, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨w₀, ⟨hw₀, hc⟩, rfl⟩, rfl⟩ | ⟨_, ⟨w₀, ⟨hw₀, hc⟩, rfl⟩, rfl⟩)
      · have h := (squeeze_mem_openCube_iff false (Ioo_subset_Icc_self hc.2)).2 hc
        exact ⟨⟨_, ⟨hH.1.ge (Or.inl ⟨w₀, hw₀, rfl⟩), h.1⟩, rfl⟩,
          fun hz => h.2 ((hseam _ (openCube_subset_layer h.1)).1 hz)⟩
      · have h := (squeeze_mem_openCube_iff true (Ioo_subset_Icc_self hc.2)).2 hc
        exact ⟨⟨_, ⟨hH.1.ge (Or.inr ⟨w₀, hw₀, rfl⟩), h.1⟩, rfl⟩,
          fun hz => h.2 ((hseam _ (openCube_subset_layer h.1)).1 hz)⟩
  · show (collarGraph L d W two_pos H).figure.2 =
      (BordismFigure.map j₁ (collarGraph L d W one_pos D).figure).2 ∪
        (BordismFigure.map j₂ (cylinderGraph L d hβ D').figure).2
    rw [figure_collarGraph, figure_collarGraph, figure_cylinderGraph, e₁, e₂]
    ext w
    constructor
    · rintro ⟨w₀, hw₀, h⟩
      exact (hH.2.le hw₀).imp (fun h₀ => ⟨w₀, h₀, h⟩) fun h₀ => ⟨w₀, h₀, h⟩
    · rintro (⟨w₀, hw₀, h⟩ | ⟨w₀, hw₀, h⟩)
      exacts [⟨w₀, hH.2.ge (Or.inl hw₀), h⟩, ⟨w₀, hH.2.ge (Or.inr hw₀), h⟩]
  · have hcm : CGP.IsCylinderMap (BordismB.cylinder L.surface)
        (Diffeomorph.refl (𝓡 2) L.surface.carrier ∞) (cylinderDiffeomorph L.surface) :=
      CGP.isCylinderMap_cylinder L.surface
    have hpull : (BordismB.cylinder L.surface).pullLagrangian L.lagrangian = L.lagrangian := by
      rw [hcm.pullLagrangian_eq L.lagrangian]
      rw [show (⟨Diffeomorph.refl (𝓡 2) L.surface.carrier ∞,
          (Diffeomorph.refl (𝓡 2) L.surface.carrier ∞).continuous⟩ :
            C(L.surface.carrier, L.surface.carrier)) = ContinuousMap.id L.surface.carrier from rfl,
        AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id]
    have h₀ : ∀ K, b.maslovIndexB K L.lagrangian
        ((BordismB.cylinder L.surface).pullLagrangian L.lagrangian) = 0 := fun K => by
      rw [hpull]
      exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right b K hL.1
    exact ((congrArg (n + 0 - ·) (h₀ _)).trans (by simp)).symm

end PlaneDisc

end Supplements

end

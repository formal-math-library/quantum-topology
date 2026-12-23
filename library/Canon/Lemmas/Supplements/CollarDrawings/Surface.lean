/-
Ribbon graphs drawn over a disc in a cylinder and in a collar.
-/
import Canon.Lemmas.CGP.CylinderGraph
import Canon.Lemmas.Supplements.CollarDrawings.Charts

/-!
# Drawings over a disc of a surface

The points of a face of the cube, put into an oriented disc of a closed surface, are marked points
of the surface.  A ribbon diagram between two faces is then a ribbon graph in the cylinder over the
surface, and one without lower ends is a ribbon graph in the collar of every bordism that ends on
the surface.

## Main definitions

* `Supplements.PlaneDisc.surface`: the surface with these marked points.
* `Supplements.PlaneDisc.cylinderGraph`, `Supplements.PlaneDisc.collarGraph`: the graphs.
-/

universe v u

open BordismB CategoryTheory DGGPR Filter Function Manifold MonoidalCategory RibbonGraphB Set
open CGP (cylinderPoint planeEuclid)
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements.PlaneDisc

variable {F : ClosedOrientedManifold 2} {C : Type u}

theorem mfderiv_coord_injective (d : PlaneDisc F) (q : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) d.coord q) := by
  obtain ⟨A, hA, -⟩ := d.preserves (planeEuclid q)
  have h := mfderiv_comp q (d.contMDiff.mdifferentiableAt (by simp))
    planeEuclid.differentiableAt.mdifferentiableAt
  intro v w e
  rw [show d.coord = d.toFun ∘ planeEuclid from rfl, h, mfderiv_eq_fderiv,
    planeEuclid.fderiv] at e
  exact planeEuclid.injective (A.injective ((hA _).trans (e.trans (hA _).symm)))

/-- The marked point over a framed point of the plane. -/
def mark (d : PlaneDisc F) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a.2.1 ≠ 0) :
    MarkedPoint C F where
  pt := d.coord a.1
  positive := a.2.2.2
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) d.coord a.1 a.2.1
  vec_ne_zero h := ha (d.mfderiv_coord_injective a.1 (h.trans (map_zero _).symm))
  colour := a.2.2.1

/-- The surface with the points of a face of the cube, put into the disc, as marked points. -/
def surface (L : ExtendedSurface) (d : PlaneDisc L.surface) (B : Boundary C) :
    DecoratedSurface C where
  toExtendedSurface := L
  marks := range fun a : B.pts => d.mark a.1 (B.framing_ne_zero a a.2)
  finite_marks := by
    have := B.finite.to_subtype
    exact finite_range _
  injOn_pt := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ e
    rw [Subtype.ext (B.position_injective a a.2 b b.2 (d.injective_coord e))]

variable (L : ExtendedSurface) (d : PlaneDisc L.surface)

/-- The positions of the marked points. -/
theorem image_pt_marks (B : Boundary C) :
    MarkedPoint.pt '' (surface L d B).marks = d.coord '' (Prod.fst '' B.pts) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a.1, a.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

/-- In the cylinder, with its heights changed so that the collars are straight, the drawing reaches
the marked points of the incoming end. -/
theorem isProductEnd_cylinder_bottom {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a.2.1 ≠ 0) :
    IsProductEnd (BordismB.cylinder L.surface).inCollar layer (d.cylinderChart (invFun β)) false a
      (d.mark a ha) := by
  obtain ⟨hk₁, hk₂, hk₃⟩ := CGP.collarHeight_bottom
  refine ⟨rfl, rfl, d.coord, β ∘ collarProfile, univ, 1, isOpen_univ, mem_univ _, one_pos,
    hβ.contDiff.continuous.comp_continuousOn hk₁,
    fun u hu => ⟨hβ.pos (hk₂ u hu).1, hβ.lt_one (hk₂ u hu).2⟩, ?_, rfl, rfl, fun q _ u hu =>
    ⟨⟨hβ.pos (hk₂ u hu).1, hβ.lt_one (hk₂ u hu).2⟩, ?_⟩⟩
  · have h := (hβ.contDiff.continuous.tendsto (level false)).comp hk₃
    rwa [show β (level false) = level false from hβ.apply_zero] at h
  · rw [CGP.cylinder_inCollar_eq L.surface hu.1.le]
    exact congrArg (fun t => cylinderPoint L.surface t (d.coord q)) (hβ.invFun_apply _)

/-- In the cylinder, with its heights changed so that the collars are straight, the drawing reaches
the marked points of the outgoing end. -/
theorem isProductEnd_cylinder_top {β : ℝ → ℝ} (hβ : IsCylinderReparam β)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a.2.1 ≠ 0) :
    IsProductEnd (BordismB.cylinder L.surface).outCollar layer (d.cylinderChart (invFun β)) true a
      (d.mark a ha) := by
  obtain ⟨hk₁, hk₂, hk₃⟩ := CGP.collarHeight_top
  refine ⟨rfl, rfl, d.coord, β ∘ fun u => 1 - collarProfile u, univ, 1, isOpen_univ, mem_univ _,
    one_pos, hβ.contDiff.continuous.comp_continuousOn hk₁,
    fun u hu => ⟨hβ.pos (hk₂ u hu).1, hβ.lt_one (hk₂ u hu).2⟩, ?_, rfl, rfl, fun q _ u hu =>
    ⟨⟨hβ.pos (hk₂ u hu).1, hβ.lt_one (hk₂ u hu).2⟩, ?_⟩⟩
  · have h := (hβ.contDiff.continuous.tendsto (level true)).comp hk₃
    rwa [show β (level true) = level true from hβ.apply_one] at h
  · rw [CGP.cylinder_outCollar_eq L.surface hu.1.le]
    exact congrArg (fun t => cylinderPoint L.surface t (d.coord q)) (hβ.invFun_apply _)

/-- In a collar the drawing reaches the marked points. -/
theorem isProductEnd_collar {M : ClosedOrientedManifold 2} (W : BordismB M L.surface) {n : ℝ}
    (hn : 0 < n) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a.2.1 ≠ 0) :
    IsProductEnd W.outCollar layer (d.collarChart W fun t => n * (1 - t)) true a (d.mark a ha) := by
  have hk : ∀ u ∈ Ioo 0 n, 1 - u / n ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨by rw [sub_pos, div_lt_one hn]; exact hu.2, by linarith [div_pos hu.1 hn]⟩
  refine ⟨rfl, rfl, d.coord, fun u => 1 - u / n, univ, n, isOpen_univ, mem_univ _, hn,
    by fun_prop, hk, ?_, rfl, rfl, fun q _ u hu => ⟨hk u hu, ?_⟩⟩
  · have h : Tendsto (fun u : ℝ => 1 - u / n) (𝓝 0) (𝓝 (1 - 0 / n)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [zero_div, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · simp only [collarChart, sub_sub_cancel, mul_div_cancel₀ _ hn.ne']

/-- The inverse of a change of heights of the cylinder. -/
theorem _root_.Supplements.invFun_isCylinderReparam {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    ContDiff ℝ ∞ (invFun β) ∧ (∀ t, 0 < deriv (invFun β) t) ∧
      MapsTo (invFun β) (Ioo 0 1) (Ioo 0 1) := by
  have hpos : ∀ t, 0 < deriv (invFun β) t := fun t =>
    MonotoneInterpolation.deriv_invFun_pos hβ.contDiff hβ.deriv_pos (hβ.surjective t)
  have h₀ : invFun β 0 = 0 := by simpa [hβ.apply_zero] using hβ.invFun_apply 0
  have h₁ : invFun β 1 = 1 := by simpa [hβ.apply_one] using hβ.invFun_apply 1
  exact ⟨contDiff_iff_contDiffAt.2 fun t =>
    MonotoneInterpolation.contDiffAt_invFun hβ.contDiff hβ.deriv_pos (hβ.surjective t), hpos,
    fun t ht => ⟨h₀.symm.trans_lt (strictMono_of_deriv_pos hpos ht.1),
      (strictMono_of_deriv_pos hpos ht.2).trans_eq h₁⟩⟩

/-- The chart of the cylinder whose heights are changed so that the collars are straight. -/
theorem isLayerChart_cylinder {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    IsLayerChart (BordismB.cylinder L.surface) (d.cylinderChart (invFun β)) :=
  have h := invFun_isCylinderReparam hβ
  d.isLayerChart_cylinderChart h.1 h.2.1 h.2.2

/-- The chart of the part of a collar down to the depth `n`. -/
theorem isLayerChart_collar {M : ClosedOrientedManifold 2} (W : BordismB M L.surface) {n : ℝ}
    (hn : 0 < n) : IsLayerChart W (d.collarChart W fun t => n * (1 - t)) :=
  d.isLayerChart_collarChart W (by fun_prop)
    (fun t => by
      have h : HasDerivAt (fun t : ℝ => n * (1 - t)) (n * -1) t :=
        ((hasDerivAt_id t).const_sub 1).const_mul n
      rw [h.deriv]
      linarith)
    fun t ht => mul_pos hn (sub_pos.2 ht.2)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- The ribbon graph drawn by a diagram in the cylinder over the surface. -/
def cylinderGraph {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (D : Diagram A B) :
    CobordismGraph (S := surface L d A) (S' := surface L d B) (BordismB.cylinder L.surface) :=
  layerGraph (S := surface L d A) (S' := surface L d B) (isLayerChart_cylinder L d hβ) D
    (fun a ha => ⟨_, ⟨⟨a, ha⟩, rfl⟩, isProductEnd_cylinder_bottom L d hβ a _⟩)
    (fun _ ⟨a, ha⟩ => ⟨a, a.2, ha ▸ isProductEnd_cylinder_bottom L d hβ a.1 _⟩)
    (fun a ha => ⟨_, ⟨⟨a, ha⟩, rfl⟩, isProductEnd_cylinder_top L d hβ a _⟩)
    fun _ ⟨a, ha⟩ => ⟨a, a.2, ha ▸ isProductEnd_cylinder_top L d hβ a.1 _⟩

/-- The ribbon graph drawn by a diagram without lower ends in the collar of a bordism, down to the
depth `n`. -/
def collarGraph (W : BordismB (DecoratedSurface.empty (C := C)).surface L.surface) {n : ℝ}
    (hn : 0 < n) (D : Diagram Boundary.empty B) :
    CobordismGraph (S := DecoratedSurface.empty) (S' := surface L d B) W :=
  layerGraph (S := DecoratedSurface.empty) (S' := surface L d B) (isLayerChart_collar L d W hn) D
    (fun _ ha => ha.elim) (fun _ hp => hp.elim)
    (fun a ha => ⟨_, ⟨⟨a, ha⟩, rfl⟩, isProductEnd_collar L d W hn a _⟩)
    fun _ ⟨a, ha⟩ => ⟨a, a.2, ha ▸ isProductEnd_collar L d W hn a.1 _⟩

/-- The figure of the graph in the cylinder. -/
theorem figure_cylinderGraph {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (D : Diagram A B) :
    (cylinderGraph L d hβ D).figure =
      Figure.image (𝓡∂ (2 + 1)) (d.cylinderChart (invFun β)) (openPart D.figure) :=
  figure_layerGraph ..

/-- The points of the graph in the cylinder. -/
theorem support_cylinderGraph {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (D : Diagram A B) :
    (cylinderGraph L d hβ D).support =
      d.cylinderChart (invFun β) '' (D.support ∩ openCube) ∪
        (BordismB.cylinder L.surface).inEnd '' (d.coord '' (Prod.fst '' A.pts)) ∪
        (BordismB.cylinder L.surface).outEnd '' (d.coord '' (Prod.fst '' B.pts)) := by
  rw [← image_pt_marks L d A, ← image_pt_marks L d B]
  exact support_layerGraph ..

/-- The figure of the graph in the collar. -/
theorem figure_collarGraph (W : BordismB (DecoratedSurface.empty (C := C)).surface L.surface)
    {n : ℝ} (hn : 0 < n) (D : Diagram Boundary.empty B) :
    (collarGraph L d W hn D).figure = Figure.image (𝓡∂ (2 + 1))
      (d.collarChart W fun t => n * (1 - t)) (openPart D.figure) :=
  figure_layerGraph ..

/-- The points of the graph in the collar. -/
theorem support_collarGraph (W : BordismB (DecoratedSurface.empty (C := C)).surface L.surface)
    {n : ℝ} (hn : 0 < n) (D : Diagram Boundary.empty B) :
    (collarGraph L d W hn D).support =
      d.collarChart W (fun t => n * (1 - t)) '' (D.support ∩ openCube) ∪
        W.outEnd '' (d.coord '' (Prod.fst '' B.pts)) := by
  have h : W.inEnd '' (MarkedPoint.pt '' (DecoratedSurface.empty (C := C)).marks) = ∅ :=
    (congrArg _ (image_empty _)).trans (image_empty _)
  exact (support_layerGraph ..).trans (congrArg₂ (· ∪ ·)
    ((congrArg ((_ : Set W.carrier) ∪ ·) h).trans (union_empty _))
    (congrArg (W.outEnd '' ·) (image_pt_marks L d B)))

end Supplements.PlaneDisc

end

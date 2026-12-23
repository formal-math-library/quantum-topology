/-
Skein relations between ribbon graphs with ends on the boundary: a criterion, and the relations
between stacks of three expressions in the slab.
-/
import Canon.Lemmas.Skein.RelativeRibbon.Slab
import Canon.Lemmas.Skein.RelativeRibbon.Closed
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.Analysis.SmoothClamp

/-!
# Skein relations between ribbon graphs with ends in the slab

The relations of the relative skein module (`RibbonSkein.relativeRelations`) are between ribbon
graphs with the same ends which agree outside an oriented coordinate cube of the manifold.  In
the slab `ℝ² × [0, 1]` such a cube cannot reach the two planes; this file constructs one, the
box of the heights between `1 / 2` and `3 / 4`, and shows that the graphs drawn in the slab by
the stacks `A ≫ (D i ≫ B)` of three expressions in elementary graphs, whose ends lie on the two
planes, form an instance of the skein relation in it as soon as `∑ i, c i • F(D i) = 0`.

## Main definitions and results

* `RibbonGraphB.slabCube`: an oriented coordinate cube of the slab, which is the inclusion of
  the slab `RibbonGraphB.slab` of the cube on a neighbourhood of the closed cube.
* `RibbonGraphB.isOrientedCube_slabCube`.
* `RibbonGraphB.isCubeRelation_imageWithin_sup`: a criterion for figures drawn through a map of
  a set with boundary to form an instance of the skein relation.
* `RibbonSkein.isCubeRelation_slab_comp`, `RibbonSkein.sum_smul_mk_slab_comp`: the relations
  between the graphs of the slab drawn by stacks of three expressions.
* `RibbonSkein.slabDiagramGraph D hP hQ`: the graph of the slab drawn by an expression `D`, and
  `RibbonSkein.mk_slabDiagramGraph_comp_eq_smul`, `RibbonSkein.mk_slabDiagramGraph_comp_eq`,
  `RibbonSkein.mk_slabDiagramGraph_comp_eq_add`: a piece of a graph of the slab may be replaced
  by a piece with the same evaluation, and evaluations add and scale.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-! ### A coordinate cube of the slab -/

/-- A smooth increasing function of the line with positive derivative which is `t ↦ 1 / 2 + t / 4`
for `|t| ≤ 3 / 2` and takes all its values strictly between `0` and `1`: the heights of the
coordinate cube of the slab. -/
def slabCubeHeight (t : ℝ) : ℝ :=
  1 / 2 + Classical.choose
    (SmoothReparam.exists_clamp (a := 3 / 2) (b := 2) (by norm_num) (by norm_num)) t / 4

/-- The height function of the coordinate cube of the slab is smooth. -/
theorem contDiff_slabCubeHeight : ContDiff ℝ ∞ slabCubeHeight :=
  contDiff_const.add ((Classical.choose_spec
    (SmoothReparam.exists_clamp (a := 3 / 2) (b := 2) (by norm_num) (by norm_num))).1.div_const 4)

/-- The height function of the coordinate cube of the slab has positive derivative. -/
theorem deriv_slabCubeHeight_pos (t : ℝ) : 0 < deriv slabCubeHeight t := by
  have hs := Classical.choose_spec
    (SmoothReparam.exists_clamp (a := 3 / 2) (b := 2) (by norm_num) (by norm_num))
  have hd := ((hs.1.differentiable (by simp) t).hasDerivAt.div_const 4).const_add (1 / 2)
  have he : deriv slabCubeHeight t = deriv (Classical.choose
      (SmoothReparam.exists_clamp (a := 3 / 2) (b := 2) (by norm_num) (by norm_num))) t / 4 :=
    hd.deriv
  rw [he]
  exact div_pos (hs.2.1 t) (by norm_num)

/-- For `|t| ≤ 3 / 2` the height function of the coordinate cube of the slab is
`1 / 2 + t / 4`. -/
theorem slabCubeHeight_of_abs_le {t : ℝ} (h : |t| ≤ 3 / 2) : slabCubeHeight t = 1 / 2 + t / 4 := by
  unfold slabCubeHeight
  rw [(Classical.choose_spec
    (SmoothReparam.exists_clamp (a := 3 / 2) (b := 2) (by norm_num) (by norm_num))).2.2.1 t h]

/-- The heights of the coordinate cube of the slab lie strictly between `0` and `1`. -/
theorem slabCubeHeight_mem_Ioo (t : ℝ) : slabCubeHeight t ∈ Ioo (0 : ℝ) 1 := by
  have h := abs_lt.1 ((Classical.choose_spec
    (SmoothReparam.exists_clamp (a := 3 / 2) (b := 2) (by norm_num) (by norm_num))).2.2.2 t)
  unfold slabCubeHeight
  constructor <;> linarith [h.1, h.2]

/-- The height function of the coordinate cube of the slab is injective. -/
theorem slabCubeHeight_injective : Function.Injective slabCubeHeight :=
  (strictMono_of_deriv_pos deriv_slabCubeHeight_pos).injective

/-- A coordinate cube of the slab `ℝ² × [0, 1]`: the map of space into the slab which keeps the
first two coordinates and changes the height by `RibbonGraphB.slabCubeHeight`.  On the closed
cube, and near it, it is the inclusion of the slab of the cube of the heights between `1 / 2`
and `3 / 4` (`RibbonGraphB.slab`). -/
def slabCube (p : ℝ × ℝ × ℝ) : SlabSpace :=
  slabClamp (heightMap slabCubeHeight p)

/-- The change of heights of the coordinate cube of the slab has its values in the open slab. -/
theorem heightMap_slabCubeHeight_mem (p : ℝ × ℝ × ℝ) :
    (heightMap slabCubeHeight p).2.2 ∈ Ioo (0 : ℝ) 1 :=
  slabCubeHeight_mem_Ioo p.2.2

/-- Where `|t| ≤ 3 / 2` the change of heights of the coordinate cube of the slab is the map of
space onto the slab of the cube. -/
theorem heightMap_slabCubeHeight_eq_slab {p : ℝ × ℝ × ℝ} (h : |p.2.2| ≤ 3 / 2) :
    heightMap slabCubeHeight p = slab p := by
  rw [slab_apply]
  exact Prod.ext rfl (Prod.ext rfl (slabCubeHeight_of_abs_le h))

/-- A point of the closed cube has a height of absolute value at most `3 / 2`. -/
theorem abs_height_le_of_mem_Icc {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    |p.2.2| ≤ 3 / 2 := by
  have h := (mem_Icc_space_iff.1 hp).2.2
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- On the closed cube the coordinate cube of the slab is the inclusion of the slab of the
cube. -/
theorem slabCube_eq_of_mem_Icc {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    slabCube p = slabClamp (slab p) :=
  congrArg slabClamp (heightMap_slabCubeHeight_eq_slab (abs_height_le_of_mem_Icc hp))

/-- Near a point of the closed cube the change of heights of the coordinate cube of the slab is
the map of space onto the slab of the cube. -/
theorem heightMap_slabCubeHeight_eventuallyEq {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    heightMap slabCubeHeight =ᶠ[𝓝 p] slab := by
  have h := (mem_Icc_space_iff.1 hp).2.2
  have ho : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)} :=
    isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  have hmem : p ∈ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Ioo (-3 / 2 : ℝ) (3 / 2)} := by
    constructor <;> linarith [h.1, h.2]
  filter_upwards [ho.mem_nhds hmem] with q hq
  refine heightMap_slabCubeHeight_eq_slab ?_
  rw [abs_le]
  constructor <;> linarith [hq.1, hq.2]

/-- The differential of the coordinate cube of the slab, read in space, is the derivative of its
change of heights. -/
theorem mfderiv_slabCube (p v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel slabCube p v =
      fderiv ℝ (heightMap slabCubeHeight) p v := by
  have hq := heightMap_slabCubeHeight_mem p
  have hn : {q : ℝ × ℝ × ℝ | q.2.2 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (heightMap slabCubeHeight p) :=
    mem_interior_iff_mem_nhds.1 (mem_interior_slab hq)
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) slabModel slabClamp (heightMap slabCubeHeight p) :=
    (contMDiffOn_slabClamp.contMDiffAt hn).mdifferentiableAt (by simp)
  have hf : DifferentiableAt ℝ (heightMap slabCubeHeight) p :=
    (contDiff_heightMap contDiff_slabCubeHeight).differentiable (by simp) p
  exact (mfderiv_comp_apply_of_eq (g := slabClamp) rfl hg hf v).trans (mfderiv_slabClamp hq _)

/-- The coordinate cube of the slab is an oriented coordinate cube of the slab. -/
theorem isOrientedCube_slabCube : IsOrientedCube slabOrientation slabCube := by
  have hsmooth : ContDiff ℝ ∞ (heightMap slabCubeHeight) :=
    contDiff_heightMap contDiff_slabCubeHeight
  have hmem : ∀ p : ℝ × ℝ × ℝ,
      heightMap slabCubeHeight p ∈ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Icc (0 : ℝ) 1} :=
    fun p => Ioo_subset_Icc_self (heightMap_slabCubeHeight_mem p)
  refine ⟨contMDiffOn_slabClamp.comp_contMDiff hsmooth.contMDiff hmem, fun p => ?_, ?_⟩
  · have hq := heightMap_slabCubeHeight_mem p
    have hn : {q : ℝ × ℝ × ℝ | q.2.2 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (heightMap slabCubeHeight p) :=
      mem_interior_iff_mem_nhds.1 (mem_interior_slab hq)
    refine (preservesAt_slabClamp hq).comp (preservesAt_space_of_det3_pos ?_)
      ((contMDiffOn_slabClamp.contMDiffAt hn).mdifferentiableAt (by simp))
      (hsmooth.contMDiff.mdifferentiableAt (by simp))
    have hd : DifferentiableAt ℝ slabCubeHeight p.2.2 :=
      contDiff_slabCubeHeight.differentiable (by simp) _
    rw [fderiv_heightMap hd, fderiv_heightMap hd, fderiv_heightMap hd]
    simp only [heightLin_apply, det3]
    have := deriv_slabCubeHeight_pos p.2.2
    nlinarith
  · intro p _ q _ h
    exact heightMap_injective slabCubeHeight_injective (injOn_slabClamp (hmem p) (hmem q) h)

variable {V : Type u} [Category.{v} V]

/-- The image in the slab of a figure of the closed cube, moved to the slab of the cube, is its
image under the coordinate cube of the slab. -/
theorem Figure.imageWithin_slabClamp_map_slab {F : Figure V}
    (hF : ∀ z ∈ F.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hF' : ∀ w ∈ F.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab) (F.map slab) =
      Figure.image slabModel slabCube F := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hz1 := hF z hz
    have hs : slab z.1 ∈ (univ : Set (ℝ × ℝ × ℝ)) ∩ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) 1} := by
      refine ⟨mem_univ _, ?_⟩
      have h := (mem_Icc_space_iff.1 hz1).2.2
      rw [slab_apply]
      constructor <;> simp only <;> linarith [h.1, h.2]
    have he : fderiv ℝ (heightMap slabCubeHeight) z.1 = fderiv ℝ slab z.1 :=
      (heightMap_slabCubeHeight_eventuallyEq hz1).fderiv_eq
    refine sigma_tangent_ext (slabCube_eq_of_mem_Icc hz1).symm ?_
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact (mfderivWithin_slabClamp_inter isOpen_univ hs _).trans
        ((mfderiv_slabCube z.1 z.2.1).trans (by rw [he])).symm
    · exact (mfderivWithin_slabClamp_inter isOpen_univ hs _).trans
        ((mfderiv_slabCube z.1 z.2.2.1).trans (by rw [he])).symm
  · have key : ∀ w₀ ∈ F.2, slabClamp ∘ (slab ∘ w₀.1) = slabCube ∘ w₀.1 := fun w₀ hw₀ =>
      funext fun q => (slabCube_eq_of_mem_Icc (hF' w₀ hw₀ q)).symm
    ext w
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, hc, hs⟩
      exact ⟨w₀, hw₀, hc, by rw [← key w₀ hw₀]; exact hs⟩
    · rintro ⟨w₀, hw₀, hc, hs⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, hc, by rw [key w₀ hw₀]; exact hs⟩

/-! ### A criterion for relations through a map of a set with boundary -/

variable [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [MonoidalCategory V] [RightRigidCategory V] [IsManifold I ∞ M] in
/-- The image of a union of two figures of space under a map of a set is the union of the
images. -/
theorem Figure.imageWithin_sup (ψ : ℝ × ℝ × ℝ → M) (S : Set (ℝ × ℝ × ℝ)) (F G : Figure V) :
    Figure.imageWithin I ψ S (F ⊔ G) =
      Figure.imageWithin I ψ S F ⊔ Figure.imageWithin I ψ S G := by
  refine Prod.ext (image_union _ _ _) ?_
  ext w
  constructor
  · rintro ⟨w₀, hw₀ | hw₀, h⟩
    · exact Or.inl ⟨w₀, hw₀, h⟩
    · exact Or.inr ⟨w₀, hw₀, h⟩
  · rintro (⟨w₀, hw₀, h⟩ | ⟨w₀, hw₀, h⟩)
    · exact ⟨w₀, Or.inl hw₀, h⟩
    · exact ⟨w₀, Or.inr hw₀, h⟩

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Relations in a cube, through a map of a set with boundary.**  Let `ψ` be a map of space
into the manifold which is injective on a set `S`, such as an embedding of a part of the closed
slab, and let `σ` map the closed cube into `S`, so that an oriented coordinate cube `β` of the
manifold is `ψ ∘ σ` on the closed cube and draws there the same figures as `ψ` draws through
`σ`.  Let `G` be a figure in `S` which meets the image of `σ` only in points of its ribbons
which, for every `i`, are points of the figure drawn by the expression `D i` through `σ`.  If
the evaluations satisfy `∑ i, c i • F(D i) = 0`, the images under `ψ` of the figures
`G ⊔ σ(D i)` form an instance of the skein relation in the cube `β`. -/
theorem isCubeRelation_imageWithin_sup (hθ : TensorCat.IsRibbon θ) {n : ℕ} {c : Fin n → k}
    {ψ : ℝ × ℝ × ℝ → M} {S : Set (ℝ × ℝ × ℝ)} (hψ : InjOn ψ S)
    {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β)
    (hσ : MapsTo σ (Icc 0 1) S) (hβσ : ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β u = ψ (σ u))
    {G : Figure V} (hG : ∀ z ∈ G.1, z.1 ∈ S) (hG' : ∀ w ∈ G.2, range w.1 ⊆ S)
    {X Y : FreeMonoidalCategory (V × Bool)} {D : Fin n → RibbonDiagramB V X Y}
    (himg : ∀ i, Figure.imageWithin I ψ S ((D i).figure.map σ) = Figure.image I β (D i).figure)
    (hpt : ∀ i, ∀ z ∈ G.1, z.1 ∈ σ '' Icc 0 1 → z ∈ ((D i).figure.map σ).1)
    (hsq : ∀ w ∈ G.2, Disjoint (range w.1) (σ '' Icc 0 1))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    IsCubeRelation θ o c (fun i => Figure.imageWithin I ψ S (G ⊔ (D i).figure.map σ)) β D := by
  have hfig : ∀ i, Figure.imageWithin I ψ S (G ⊔ (D i).figure.map σ) =
      Figure.imageWithin I ψ S G ⊔ Figure.image I β (D i).figure := fun i => by
    rw [Figure.imageWithin_sup, himg]
  have key : ∀ i, ManifoldFigure.part
        (Figure.imageWithin I ψ S G ⊔ Figure.image I β (D i).figure) (β '' Icc 0 1) =
          Figure.image I β (D i).figure ∧
      ManifoldFigure.part
        (Figure.imageWithin I ψ S G ⊔ Figure.image I β (D i).figure) (β '' Icc 0 1)ᶜ =
          ManifoldFigure.part (Figure.imageWithin I ψ S G) (β '' Icc 0 1)ᶜ := by
    intro i
    obtain ⟨Λ, hΛ⟩ := (D i).isDrawn
    have hcube := Λ.figure_subset_cube
    rw [hΛ] at hcube
    refine ManifoldFigure.part_sup ?_ ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.1, hcube.1 z hz, rfl⟩
    · rintro w ⟨w₀, hw₀, -, hs⟩ x hx
      rw [hs.range_eq] at hx
      obtain ⟨q, rfl⟩ := hx
      exact ⟨w₀.1 q, interior_subset (openCube_subset_interior_cube (hcube.2 w₀ hw₀ q)), rfl⟩
    · rintro _ ⟨g, hg, rfl⟩ ⟨u, hu, hug⟩
      have hgu : σ u = g.1 := hψ (hσ hu) (hG g hg) ((hβσ u hu).symm.trans hug)
      rw [← himg i]
      exact ⟨g, hpt i g hg ⟨u, hu, hgu⟩, rfl⟩
    · rintro w ⟨w₀, hw₀, -, hs⟩
      rw [hs.range_eq]
      refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩
      have hqu : σ u = w₀.1 q :=
        hψ (hσ hu) (hG' w₀ hw₀ (mem_range_self q)) ((hβσ u hu).symm.trans huq)
      exact disjoint_left.1 (hsq w₀ hw₀) (mem_range_self q) ⟨u, hu, hqu⟩
  refine ⟨hθ, hβ, fun i j => ?_, fun i => ?_, h⟩
  · simp only [hfig]
    rw [(key i).2, (key j).2]
  · simp only [hfig]
    exact (key i).1

end RibbonGraphB

namespace RibbonSkein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-! ### Graphs of the slab drawn by expressions -/

/-- The ribbon graph of the slab drawn by an expression in elementary graphs whose ends are all
directed upwards: the image of its figure under the inclusion of the slab, with ends on the
bottom plane at the points of the source row and on the top plane at the points of the target
row. -/
def slabDiagramGraph {P Q : FreeMonoidalCategory (V × Bool)} (D : RibbonDiagramB V P Q)
    (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true) :
    RelativeGraph V slabOrientation slabBottom (slabLabels false (RibbonDiagramB.boundary P))
      (slabLabels true (RibbonDiagramB.boundary Q)) :=
  slabGraph (Classical.choose D.isDrawn) hP hQ

/-- The figure of the graph of the slab drawn by an expression is the image of the figure of the
expression. -/
theorem figure_slabDiagramGraph {P Q : FreeMonoidalCategory (V × Bool)}
    (D : RibbonDiagramB V P Q) (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true) :
    (slabDiagramGraph D hP hQ).figure =
      Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab) D.figure :=
  congrArg (Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab))
    (Classical.choose_spec D.isDrawn)

variable {k : Type*} [CommRing k] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}
  {X Y : Set (Σ x : SlabSpace, TangentSpace slabModel x × V)}

/-! ### Relations in the coordinate cube of the slab -/

/-- **Local skein relations in the slab.**  Let `A`, `B` and `D 0, …, D (n - 1)` be expressions
in elementary graphs such that the stacks `A ≫ (D i ≫ B)` are defined, and let `T i` be ribbon
graphs of the slab, with the same ends on the two planes, whose figures are drawn by these
stacks.  If the evaluations of the `D i` satisfy `∑ i, c i • F(D i) = 0`, the graphs form an
instance of the skein relation in the coordinate cube of the slab where the `D i` are drawn:
they agree outside it, where they are drawn by `A` and `B`, and their ribbons cross its bottom
and its top. -/
theorem isCubeRelation_slab_comp (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    {P P' Q' Q : FreeMonoidalCategory (V × Bool)} (A : RibbonDiagramB V P P')
    (B : RibbonDiagramB V Q' Q) (D : Fin n → RibbonDiagramB V P' Q')
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0)
    (T : Fin n → RelativeGraph V slabOrientation slabBottom X Y)
    (hT : ∀ i, (T i).figure = Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab)
      (A.comp ((D i).comp B)).figure) :
    IsCubeRelation θ slabOrientation c (fun i => (T i).figure) slabCube D := by
  obtain ⟨hG, hG', hpt, hsq⟩ := RibbonDiagramB.stack_outer A B
  have hS : ∀ p : ℝ × ℝ × ℝ, p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
      p ∈ (univ : Set (ℝ × ℝ × ℝ)) ∩ closedSlab := fun p hp =>
    ⟨mem_univ _, (mem_Icc_space_iff.1 hp).2.2⟩
  have key := isCubeRelation_imageWithin_sup (I := slabModel) hθ (c := c) (D := D)
    (ψ := slabClamp) (S := univ ∩ closedSlab) (σ := slab)
    (injOn_slabClamp.mono inter_subset_right) isOrientedCube_slabCube
    (fun p hp => hS _ (squeeze_mem_Icc true (squeeze_mem_Icc false hp)))
    (fun u hu => slabCube_eq_of_mem_Icc hu)
    (G := A.figure.map (squeeze false) ⊔ (B.figure.map (squeeze true)).map (squeeze true))
    (fun z hz => hS _ (hG z hz)) (fun w hw x hx => hS _ (hG' w hw hx))
    (fun i => ?_) (fun i => hpt (D i)) hsq h
  · have hfig : ∀ i, (T i).figure = Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab)
        ((A.figure.map (squeeze false) ⊔ (B.figure.map (squeeze true)).map (squeeze true)) ⊔
          (D i).figure.map slab) := fun i => by
      rw [hT i, RibbonDiagramB.figure_comp_comp]
    exact ⟨hθ, key.2.1, fun i j => by simpa only [hfig] using key.2.2.1 i j,
      fun i => by simpa only [hfig] using key.2.2.2.1 i, key.2.2.2.2⟩
  · obtain ⟨Λ, hΛ⟩ := (D i).isDrawn
    have hcube := Λ.figure_subset_cube
    rw [hΛ] at hcube
    exact Figure.imageWithin_slabClamp_map_slab hcube.1 fun w hw q =>
      interior_subset (openCube_subset_interior_cube (hcube.2 w hw q))

/-- The classes in the relative skein module of the slab of the graphs drawn by the stacks
`A ≫ (D i ≫ B)` satisfy every linear relation that the evaluations of the middle expressions
`D i` satisfy. -/
theorem sum_smul_mk_slab_comp (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    {P P' Q' Q : FreeMonoidalCategory (V × Bool)} (A : RibbonDiagramB V P P')
    (B : RibbonDiagramB V Q' Q) (D : Fin n → RibbonDiagramB V P' Q')
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0)
    (T : Fin n → RelativeGraph V slabOrientation slabBottom X Y)
    (hT : ∀ i, (T i).figure = Figure.imageWithin slabModel slabClamp (univ ∩ closedSlab)
      (A.comp ((D i).comp B)).figure) :
    ∑ i, c i • relativeSkeinModule.mk k θ (T i) = 0 :=
  relativeSkeinModule.sum_smul_mk_eq_zero (isCubeRelation_slab_comp hθ c A B D h T hT)

/-! ### Relations between the graphs drawn by expressions -/

variable {P P' Q' Q : FreeMonoidalCategory (V × Bool)}

/-- The classes in the relative skein module of the slab of the graphs drawn by the stacks
`A ≫ (D i ≫ B)`, with ends on the two planes, satisfy every linear relation that the
evaluations of the middle expressions `D i` satisfy. -/
theorem sum_smul_mk_slabDiagramGraph_comp (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    (A : RibbonDiagramB V P P') (B : RibbonDiagramB V Q' Q) (D : Fin n → RibbonDiagramB V P' Q')
    (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp ((D i).comp B)) hP hQ) = 0 :=
  sum_smul_mk_slab_comp hθ c A B D h _ fun _ => figure_slabDiagramGraph _ hP hQ

/-- If the evaluation of an expression `D` is a multiple of the evaluation of an expression
`D'` between the same rows, the class in the relative skein module of the slab of the graph
drawn by a stack `A ≫ (D ≫ B)` is the same multiple of the class of the graph drawn by
`A ≫ (D' ≫ B)`. -/
theorem mk_slabDiagramGraph_comp_eq_smul (hθ : TensorCat.IsRibbon θ)
    (A : RibbonDiagramB V P P') (B : RibbonDiagramB V Q' Q) {D D' : RibbonDiagramB V P' Q'}
    (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true) (a : k)
    (h : RibbonDiagramB.eval θ D = a • RibbonDiagramB.eval θ D') :
    relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp (D.comp B)) hP hQ) =
      a • relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp (D'.comp B)) hP hQ) := by
  have key := sum_smul_mk_slabDiagramGraph_comp hθ ![1, -a] A B ![D, D'] hP hQ
    (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, h]
      exact add_neg_cancel _)
  rw [Fin.sum_univ_two] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul] at key
  exact add_neg_eq_zero.1 key

/-- Expressions with the same evaluation may be exchanged inside a graph of the slab without
changing its class in the relative skein module. -/
theorem mk_slabDiagramGraph_comp_eq (hθ : TensorCat.IsRibbon θ)
    (A : RibbonDiagramB V P P') (B : RibbonDiagramB V Q' Q) {D D' : RibbonDiagramB V P' Q'}
    (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true)
    (h : RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D') :
    relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp (D.comp B)) hP hQ) =
      relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp (D'.comp B)) hP hQ) := by
  have h' : RibbonDiagramB.eval θ D = (1 : k) • RibbonDiagramB.eval θ D' := by rw [one_smul, h]
  have key := mk_slabDiagramGraph_comp_eq_smul hθ A B hP hQ (1 : k) h'
  rwa [one_smul] at key

/-- If the evaluation of an expression `D` is the sum of the evaluations of two expressions
`D₁` and `D₂` between the same rows, the class in the relative skein module of the slab of the
graph drawn by a stack `A ≫ (D ≫ B)` is the sum of the classes of the graphs drawn by
`A ≫ (D₁ ≫ B)` and `A ≫ (D₂ ≫ B)`. -/
theorem mk_slabDiagramGraph_comp_eq_add (hθ : TensorCat.IsRibbon θ)
    (A : RibbonDiagramB V P P') (B : RibbonDiagramB V Q' Q) {D D₁ D₂ : RibbonDiagramB V P' Q'}
    (hP : ∀ a ∈ (RibbonDiagramB.boundary P).pts, a.2.2.2 = true)
    (hQ : ∀ a ∈ (RibbonDiagramB.boundary Q).pts, a.2.2.2 = true)
    (h : RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D₁ + RibbonDiagramB.eval θ D₂) :
    relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp (D.comp B)) hP hQ) =
      relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp (D₁.comp B)) hP hQ) +
        relativeSkeinModule.mk k θ (slabDiagramGraph (A.comp (D₂.comp B)) hP hQ) := by
  have key := sum_smul_mk_slabDiagramGraph_comp hθ (![1, -1, -1] : Fin 3 → k) A B ![D, D₁, D₂]
    hP hQ
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, one_smul, neg_smul, h]
      abel)
  rw [Fin.sum_univ_three] at key
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_smul, neg_smul] at key
  rw [← sub_eq_zero, ← key]
  abel

end RibbonSkein

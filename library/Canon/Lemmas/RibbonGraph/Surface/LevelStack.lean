/-
Stacks of level-preserving images of diagrams over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.CylinderMap
import Canon.Lemmas.RibbonGraph.Surface.EndCollar

/-!
# Stacks of level-preserving images

The strands traced by a smooth family `f` on the points of a boundary are the image of the
vertical ribbons under `(p, h) ↦ (f (c h) p, h)`. Two such images stack to a third, and near
its bottom and near its top every diagram consists of vertical ribbons, so the image of a
diagram under one embedding, stacked on traced strands, is again the image of the diagram under
one level-preserving map.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.segments`: vertical ribbons over a boundary at given heights.

## Main statements

* `RibbonGraphB.SurfaceDiagram.isStack_mapLevel_verticals`: strands on strands.
* `RibbonGraphB.SurfaceDiagram.exists_isStack_mapLevel_top`,
  `RibbonGraphB.SurfaceDiagram.exists_isStack_mapLevel_bottom`: strands above and below the
  image of a diagram.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {C : Type u} [Category.{v} C]

/-- The part at the heights in `I` of the vertical ribbons over a boundary. -/
def SurfaceBoundary.segments {U : Opens M} (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (I : Set ℝ) :
    SurfaceFigure M C :=
  ({z | ∃ a ∈ X.pts, ∃ t ∈ I, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((a.1.proj, t), (0, 0, x * outward a.2.2),
      (y * (a.1.snd : ℝ × ℝ).1, y * (a.1.snd : ℝ × ℝ).2, w), a.2.1)}, ∅)

/-- The vertical ribbons over a boundary are its segments at all heights in `[0, 1]`. -/
theorem SurfaceBoundary.cylinder_eq_segments {U : Opens M}
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : X.cylinder = X.segments (Icc 0 1) :=
  rfl

/-- Segments at the heights of a union are the union of the segments. -/
theorem SurfaceBoundary.segments_union {U : Opens M} (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (I J : Set ℝ) : X.segments (I ∪ J) = X.segments I ⊔ X.segments J := by
  refine Prod.ext ?_ (union_empty (∅ : Set ((unitSquare → M × ℝ) × Arrow C))).symm
  ext z
  simp only [SurfaceBoundary.segments, Prod.sup_def, Set.sup_eq_union, mem_union, mem_ofPred_eq,
    or_and_right, exists_or, and_or_left]

/-- The image of a union of figures is the union of the images. -/
theorem SurfaceFigure.across_sup (Θ : M × ℝ → N × ℝ) (T T' : SurfaceFigure M C) :
    (T ⊔ T').across Θ = T.across Θ ⊔ T'.across Θ :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

/-- The image of a union of a family of figures is the union of the images. -/
theorem SurfaceFigure.across_iSup {ι : Sort*} (Θ : M × ℝ → N × ℝ) (T : ι → SurfaceFigure M C) :
    (⨆ i, T i).across Θ = ⨆ i, (T i).across Θ :=
  Prod.ext (by simp only [SurfaceFigure.across, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion])
    (by simp only [SurfaceFigure.across, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion])

/-- The image of a union of figures under a map of `M × ℝ` is the union of the images. -/
theorem SurfaceFigure.mapSpace_sup (Θ : M × ℝ → M × ℝ) (T T' : SurfaceFigure M C) :
    (T ⊔ T').mapSpace Θ = T.mapSpace Θ ⊔ T'.mapSpace Θ :=
  T.across_sup Θ T'

/-- A change of heights `(p, h) ↦ (p, φ h)` multiplies the vertical component by the derivative
of `φ`. -/
theorem spaceMapCLM_height {φ : ℝ → ℝ} {q : M × ℝ} (hφ : DifferentiableAt ℝ φ q.2)
    (v : ℝ × ℝ × ℝ) :
    spaceMapCLM (fun y : M × ℝ => (y.1, φ y.2)) q v = (v.1, v.2.1, deriv φ q.2 * v.2.2) := by
  have h1 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y : M × ℝ => y.1) q =
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
    (hasMFDerivAt_fst q).mfderiv
  have h2 := HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) q
    hφ.hasDerivAt.hasFDerivAt.hasMFDerivAt (hasMFDerivAt_snd q)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg (fun L => (L ((v.1, v.2.1), v.2.2) : ℝ × ℝ).1) h1 :)
  · exact (congrArg (fun L => (L ((v.1, v.2.1), v.2.2) : ℝ × ℝ).2) h1 :)
  · show (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (φ ∘ Prod.snd) q
      ((v.1, v.2.1), v.2.2) : ℝ) = _
    rw [h2.mfderiv]
    show v.2.2 • deriv φ q.2 = _
    rw [smul_eq_mul, mul_comm]

/-- A change of heights with positive derivative carries segments to segments. -/
theorem SurfaceBoundary.segments_across_height {U : Opens M}
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {I : Set ℝ}
    (hpos : ∀ t ∈ I, 0 < deriv φ t) :
    (X.segments I).across (fun y : M × ℝ => (y.1, φ y.2)) = X.segments (φ '' I) := by
  refine Prod.ext ?_ (image_empty _)
  ext z
  simp only [SurfaceFigure.across, SurfaceBoundary.segments, mem_image, mem_ofPred_eq,
    spaceMapCLM_height (hφ _)]
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    refine ⟨a, ha, φ t, ⟨t, ht, rfl⟩, deriv φ t * x, mul_pos (hpos t ht) hx, y, hy,
      deriv φ t * w, ?_⟩
    simp only [mul_assoc]
  · rintro ⟨a, ha, _, ⟨t, ht, rfl⟩, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨a, ha, t, ht, x / deriv φ t, div_pos hx (hpos t ht), y, hy, w / deriv φ t, rfl⟩,
      ?_⟩
    have hne := (hpos t ht).ne'
    simp only [← mul_assoc, mul_div_cancel₀ _ hne]

/-- Where the time is a function of the height, the image of segments is the image, with the
height unchanged, of the segments at the new heights. -/
theorem SurfaceBoundary.segments_across_levelMap [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {U : Opens M}
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {f : ℝ → M → N} {c φ γ : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => f z.1 z.2))
    (hφ : ContDiff ℝ ∞ φ) (hγ : ContDiff ℝ ∞ γ) {I : Set ℝ} (hpos : ∀ t ∈ I, 0 < deriv φ t)
    (hc : ∀ t ∈ I, c =ᶠ[𝓝 t] γ ∘ φ) :
    (X.segments I).across (levelMap f c φ) =
      (X.segments (φ '' I)).across (levelMap f γ id) := by
  rw [← X.segments_across_height (hφ.differentiable (by simp)) hpos,
    SurfaceFigure.across_comp (Θ := fun y : M × ℝ => (y.1, φ y.2)) _
      (fun z _ => (contMDiff_levelMap hf hγ contDiff_id).mdifferentiableAt (by simp))
      (fun z _ => (contMDiff_fst.prodMk (hφ.contMDiff.comp contMDiff_snd)).mdifferentiableAt
        (by simp))]
  refine SurfaceFigure.across_congr _ ?_ (fun w hw => (notMem_empty w hw).elim)
  rintro _ ⟨a, -, t, ht, x, -, y, -, w, rfl⟩
  refine ((continuousAt_snd.tendsto (x := ((a.1.proj, t) : M × ℝ))).eventually (hc t ht)).mono
    fun q hq => ?_
  have hq' : c q.2 = γ (φ q.2) := hq
  simp [levelMap, hq']

/-- The map that moves every level by one embedding is the product with the identity of the
line. -/
theorem SurfaceFigure.map_eq_across {f : ℝ → M → N} {t : ℝ} (T : SurfaceFigure M C)
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f t) p) :
    T.map (f t) = T.across (levelMap f (fun _ => t) id) := by
  have key : ∀ (q : M × ℝ) (v : ℝ × ℝ × ℝ),
      spaceMapCLM (levelMap f (fun _ => t) id) q v = mapDeriv (f t) q.1 v := by
    intro q v
    have h := hasMFDerivAt_map_prod (hf q.1)
    rw [spaceMapCLM_eq_mfderiv (Θ := levelMap f (fun _ => t) id) h.mdifferentiableAt]
    show ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun y : M × ℝ => (f t y.1, y.2)) q _) = _
    rw [h.mfderiv]
    rfl
  refine Prod.ext ?_ rfl
  refine image_congr fun z _ => ?_
  rw [key, key]
  rfl

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N]
  {U : Opens M} {V : Opens N} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {f : ℝ → M → N} {c φ : ℝ → ℝ} {t₀ t₁ t₂ : ℝ}

namespace SurfaceDiagram

/-- The retraction of an image to a half is the image under the retracted map. -/
theorem figure_mapLevel_squeeze (S : SurfaceDiagram U A B) (hf : IsEmbeddingIsotopy f U V)
    (hL : IsLevelChange c φ t₀ t₁) (top : Bool) :
    (S.mapLevel hf hL).figure.mapSpace (surfaceSqueeze top) =
      S.figure.across (levelMap f c fun h => (level top + φ h) / 2) := by
  have hsq : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (surfaceSqueeze top : N × ℝ → N × ℝ) :=
    contMDiff_fst.prodMk ((contMDiff_const.add contMDiff_snd).div_const 2)
  rw [figure_mapLevel, ← SurfaceFigure.across_eq_mapSpace,
    SurfaceFigure.across_comp _ (fun z _ => hsq.mdifferentiableAt (by simp))
      (fun z _ => (contMDiff_levelMap hf.contMDiff hL.contDiff_time
        hL.contDiff_height).mdifferentiableAt (by simp))]
  rfl

/-- Traced strands, moved further: the image of vertical ribbons retracted to a half is the
image of segments. -/
theorem figure_mapLevel_verticals_squeeze (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (hf : IsEmbeddingIsotopy f U V) {a γ : ℝ → ℝ} (ha : IsLevelChange a id t₀ t₁)
    (hγ : ContDiff ℝ ∞ γ) (top : Bool)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, a =ᶠ[𝓝 s] fun u => γ ((level top + u) / 2)) :
    ((verticals X).mapLevel hf ha).figure.mapSpace (surfaceSqueeze top) =
      (X.segments (Icc (level top / 2) ((level top + 1) / 2))).across (levelMap f γ id) := by
  have hd : ∀ s, deriv (fun u : ℝ => (level top + u) / 2) s = 1 / 2 := fun s => by simp
  rw [figure_mapLevel_squeeze, isVertical_verticals X, X.cylinder_eq_segments,
    X.segments_across_levelMap hf.contMDiff
      ((contDiff_const.add contDiff_id).div_const 2) hγ
      (fun s _ => by
        show 0 < deriv (fun u : ℝ => (level top + u) / 2) s
        rw [hd]
        norm_num)
      (fun s hs => h s hs)]
  congr 2
  show (fun u : ℝ => (level top + id u) / 2) '' Icc 0 1 = _
  rw [ContinuousOn.image_Icc_of_monotoneOn zero_le_one (by fun_prop)
    (Monotone.monotoneOn (fun u v huv => by simp only [id]; linarith) _)]
  simp

/-- **Strands on strands.** If the time `γ` runs through `a` in the lower half and through `b`
in the upper half, the strands of `γ` are a stack of those of `a` below those of `b`. -/
theorem isStack_mapLevel_verticals (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (hf : IsEmbeddingIsotopy f U V) {a b γ : ℝ → ℝ} (ha : IsLevelChange a id t₀ t₁)
    (hb : IsLevelChange b id t₁ t₂) (hγ : IsLevelChange γ id t₀ t₂)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) 1, a =ᶠ[𝓝 s] fun u => γ (u / 2))
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, b =ᶠ[𝓝 s] fun u => γ ((1 + u) / 2)) :
    ((verticals X).mapLevel hf ha).IsStack ((verticals X).mapLevel hf hb)
      ((verticals X).mapLevel hf hγ) := by
  have key : ((verticals X).mapLevel hf hγ).figure =
      ((verticals X).mapLevel hf ha).figure.mapSpace (surfaceSqueeze false) ⊔
        ((verticals X).mapLevel hf hb).figure.mapSpace (surfaceSqueeze true) := by
    rw [figure_mapLevel_verticals_squeeze X hf ha hγ.contDiff_time false
        (by simpa [level] using h₁),
      figure_mapLevel_verticals_squeeze X hf hb hγ.contDiff_time true
        (by simpa [level] using h₂),
      ← SurfaceFigure.across_sup, ← X.segments_union, figure_mapLevel, isVertical_verticals X]
    congr 2
    rw [X.cylinder_eq_segments]
    congr 1
    simp only [level, Bool.false_eq_true, if_false, if_true, zero_div, zero_add]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

/-- Away from the heights at which it is vertical over its top, a diagram is a part of its
figure; the rest are segments. -/
theorem figure_eq_sup_segments_top (S : SurfaceDiagram U A B) {ε : ℝ} (hε1 : ε < 1)
    (htop : ∀ z, |z.1.2 - level true| ≤ ε → (z ∈ S.figure.1 ↔ z ∈ B.cylinder.1)) :
    S.figure = ({z | z ∈ S.figure.1 ∧ z.1.2 < 1 - ε}, S.figure.2) ⊔
      B.segments (Icc (1 - ε) 1) := by
  refine Prod.ext ?_ (union_empty _).symm
  ext z
  simp only [Prod.sup_def, Set.sup_eq_union, mem_union, mem_ofPred_eq]
  constructor
  · intro hz
    by_cases h : z.1.2 < 1 - ε
    · exact Or.inl ⟨hz, h⟩
    · have h1 := (S.snd_mem_Icc_of_mem_support (S.fst_mem_support_of_mem_figure hz)).2
      obtain ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ := (htop z (by
        simp only [level, if_true]
        rw [abs_le]
        constructor <;> linarith [not_lt.1 h])).1 hz
      exact Or.inr ⟨a, ha, t, ⟨not_lt.1 h, ht.2⟩, x, hx, y, hy, w, rfl⟩
  · rintro (⟨hz, -⟩ | ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩)
    · exact hz
    · refine (htop _ ?_).2 ⟨a, ha, t, ⟨by linarith [ht.1], ht.2⟩, x, hx, y, hy, w, rfl⟩
      simp only [level, if_true]
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]

/-- Away from the heights at which it is vertical over its bottom, a diagram is a part of its
figure; the rest are segments. -/
theorem figure_eq_sup_segments_bottom (S : SurfaceDiagram U A B) {ε : ℝ} (hε1 : ε < 1)
    (hbot : ∀ z, |z.1.2 - level false| ≤ ε → (z ∈ S.figure.1 ↔ z ∈ A.cylinder.1)) :
    S.figure = ({z | z ∈ S.figure.1 ∧ ε < z.1.2}, S.figure.2) ⊔ A.segments (Icc 0 ε) := by
  refine Prod.ext ?_ (union_empty _).symm
  ext z
  simp only [Prod.sup_def, Set.sup_eq_union, mem_union, mem_ofPred_eq]
  constructor
  · intro hz
    by_cases h : ε < z.1.2
    · exact Or.inl ⟨hz, h⟩
    · have h1 := (S.snd_mem_Icc_of_mem_support (S.fst_mem_support_of_mem_figure hz)).1
      obtain ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ := (hbot z (by
        simp only [level, Bool.false_eq_true, if_false, sub_zero]
        rw [abs_of_nonneg h1]
        exact not_lt.1 h)).1 hz
      exact Or.inr ⟨a, ha, t, ⟨ht.1, not_lt.1 h⟩, x, hx, y, hy, w, rfl⟩
  · rintro (⟨hz, -⟩ | ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩)
    · exact hz
    · refine (hbot _ ?_).2 ⟨a, ha, t, ⟨ht.1, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩
      simp only [level, Bool.false_eq_true, if_false, sub_zero]
      rw [abs_of_nonneg ht.1]
      exact ht.2

end SurfaceDiagram

/-- The height that is `h / 2` up to `a` and is bent to `(1 + h) / 2` from `a + b` on. -/
def bendHeight (a b : ℝ) (h : ℝ) : ℝ :=
  h / 2 + Real.smoothTransition ((h - a) / b) / 2

/-- The bent height is smooth. -/
theorem contDiff_bendHeight (a b : ℝ) : ContDiff ℝ ∞ (bendHeight a b) :=
  (contDiff_id.div_const 2).add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const b)).div_const
      2)

/-- The bent height increases. -/
theorem deriv_bendHeight_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (h : ℝ) :
    0 < deriv (bendHeight a b) h := by
  have hm : Monotone fun u => Real.smoothTransition ((u - a) / b) / 2 := fun u v huv =>
    div_le_div_of_nonneg_right (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hb.le)) two_pos.le
  have hd : DifferentiableAt ℝ (fun u => Real.smoothTransition ((u - a) / b) / 2) h :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _ |>.comp h
      ((differentiableAt_id.sub_const a).div_const b)).div_const 2
  unfold bendHeight
  rw [deriv_fun_add (differentiableAt_fun_id.div_const 2) hd]
  have h1 : deriv (fun u : ℝ => u / 2) h = 1 / 2 := by simp
  show 0 < deriv (fun u : ℝ => u / 2) h + _
  rw [h1]
  exact add_pos_of_pos_of_nonneg (by norm_num) hm.deriv_nonneg

/-- Up to `a` the bent height is `h / 2`. -/
theorem bendHeight_of_le {a b h : ℝ} (hb : 0 < b) (hh : h ≤ a) : bendHeight a b h = h / 2 := by
  rw [bendHeight, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)]
  ring

/-- From `a + b` on the bent height is `(1 + h) / 2`. -/
theorem bendHeight_of_ge {a b h : ℝ} (hb : 0 < b) (hh : a + b ≤ h) :
    bendHeight a b h = (1 + h) / 2 := by
  rw [bendHeight, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hb).2 (by linarith))]
  ring

namespace SurfaceDiagram

open SkeinCat in
/-- **Strands above the image of a diagram.** The image of a diagram under the embedding at the
time `0`, with the strands from the time `0` to the time `1` over its top, is the image of the
diagram under a level-preserving map with the same ends. -/
theorem exists_isStack_mapLevel_top (S : SurfaceDiagram U A B) (hf : IsEmbeddingIsotopy f U V)
    (h0 : IsLevelChange (fun _ => (0 : ℝ)) id 0 0) :
    ∃ (c φ : ℝ → ℝ) (hL : IsLevelChange c φ 0 1), φ =ᶠ[𝓝 0] (fun h => h / 2) ∧
      φ =ᶠ[𝓝 1] (fun h => (1 + h) / 2) ∧
      (S.mapLevel hf h0).IsStack ((verticals B).mapLevel hf isLevelChange_time)
        (S.mapLevel hf hL) := by
  obtain ⟨ε, hε, hε2, hend, hpl⟩ := S.exists_end_collar
  set φ := bendHeight (1 - ε) (ε / 2) with hφ
  set γ : ℝ → ℝ := fun u => traced.time (2 * u - 1) with hγ
  have hγs : ContDiff ℝ ∞ γ :=
    traced.contDiff_time.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hb : 0 < ε / 2 := half_pos hε
  have hlow : ∀ h : ℝ, h ≤ 1 - ε → γ (φ h) = 0 ∧ φ h = h / 2 := fun h hh => by
    refine ⟨?_, bendHeight_of_le hb hh⟩
    show traced.time _ = 0
    rw [hφ, bendHeight_of_le hb hh]
    exact traced.time_of_le (by linarith)
  have hhigh : ∀ h : ℝ, 1 - ε / 2 ≤ h → γ (φ h) = traced.time h ∧ φ h = (1 + h) / 2 := fun h hh => by
    have e : φ h = (1 + h) / 2 := bendHeight_of_ge hb (by linarith)
    refine ⟨?_, e⟩
    show traced.time (2 * φ h - 1) = traced.time h
    rw [e, show 2 * ((1 + h) / 2) - 1 = h by ring]
  have hL : IsLevelChange (γ ∘ φ) φ 0 1 :=
    { contDiff_time := hγs.comp (contDiff_bendHeight _ _)
      contDiff_height := contDiff_bendHeight _ _
      time_mem := fun h => traced.time_mem_Icc _
      deriv_height_pos := deriv_bendHeight_pos _ hb
      height_zero := by rw [(hlow 0 (by linarith)).2]; norm_num
      height_one := by rw [(hhigh 1 (by linarith)).2]; norm_num
      time_bottom := (eventually_le_nhds (show (0 : ℝ) < 1 - ε by linarith)).mono
        fun h hh => (hlow h hh).1
      time_top := (eventually_ge_nhds (show max (1 - ε / 2) (2 / 3) < (1 : ℝ) from
        max_lt (by linarith) (by norm_num))).mono fun h hh => by
          show γ (φ h) = 1
          rw [(hhigh h ((le_max_left _ _).trans hh)).1]
          exact traced.time_of_ge ((le_max_right _ _).trans hh) }
  refine ⟨γ ∘ φ, φ, hL, (eventually_le_nhds (show (0 : ℝ) < 1 - ε by linarith)).mono
      fun h hh => (hlow h hh).2,
    (eventually_ge_nhds (show 1 - ε / 2 < (1 : ℝ) by linarith)).mono fun h hh => (hhigh h hh).2,
    ?_⟩
  have hsplit := S.figure_eq_sup_segments_top (by linarith) fun z hz => hend true z hz
  -- the body of the diagram moves as in the lower half
  have hbody : SurfaceFigure.across (levelMap f (γ ∘ φ) φ)
        ({z | z ∈ S.figure.1 ∧ z.1.2 < 1 - ε}, S.figure.2) =
      SurfaceFigure.across (levelMap f (fun _ => (0 : ℝ)) fun h => (level false + id h) / 2)
        ({z | z ∈ S.figure.1 ∧ z.1.2 < 1 - ε}, S.figure.2) := by
    have heq : ∀ h : ℝ, h ≤ 1 - ε →
        γ (φ h) = 0 ∧ φ h = (level false + id h) / 2 := fun h hh => by
      refine ⟨(hlow h hh).1, ?_⟩
      rw [(hlow h hh).2]
      simp [level]
    refine SurfaceFigure.across_congr _ (fun z hz => ?_) fun w hw q => ?_
    · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz.2] with y hy
      exact Prod.ext (congrArg (fun t => f t y.1) (heq y.2 hy.le).1) (heq y.2 hy.le).2
    · exact Prod.ext (congrArg (fun t => f t (w.1 q).1) (heq _ (hpl w hw q).2.le).1)
        (heq _ (hpl w hw q).2.le).2
  -- the segments at the top, in the lower half and in the image
  have hseg₀ : (B.segments (Icc (1 - ε) 1)).across
      (levelMap f (fun _ => (0 : ℝ)) fun h => (level false + id h) / 2) =
      (B.segments (Icc ((1 - ε) / 2) (1 / 2))).across (levelMap f γ id) := by
    rw [B.segments_across_levelMap hf.contMDiff ((contDiff_const.add contDiff_id).div_const 2)
      hγs (fun t _ => by simp [level]) (fun t ht => ?_)]
    · congr 2
      rw [ContinuousOn.image_Icc_of_monotoneOn (by linarith) (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by simp only [id]; linarith) _)]
      simp [level]
    · refine (eventually_lt_nhds (show t < 4 / 3 by linarith [ht.2])).mono fun u hu => ?_
      show (0 : ℝ) = traced.time (2 * ((level false + id u) / 2) - 1)
      rw [traced.time_of_le (by simp [level]; linarith)]
  have hseg₁ : (B.segments (Icc (1 - ε) 1)).across (levelMap f (γ ∘ φ) φ) =
      (B.segments (Icc ((1 - ε) / 2) 1)).across (levelMap f γ id) := by
    rw [B.segments_across_levelMap hf.contMDiff hL.contDiff_height hγs
      (fun t _ => hL.deriv_height_pos t) (fun t _ => Filter.Eventually.of_forall fun _ => rfl),
      ContinuousOn.image_Icc_of_monotoneOn (by linarith) hL.contDiff_height.continuous.continuousOn
        (hL.strictMono_height.monotone.monotoneOn _), (hlow _ le_rfl).2, hL.height_one]
  have key : (S.mapLevel hf hL).figure =
      (S.mapLevel hf h0).figure.mapSpace (surfaceSqueeze false) ⊔
        ((verticals B).mapLevel hf isLevelChange_time).figure.mapSpace (surfaceSqueeze true) := by
    rw [figure_mapLevel_verticals_squeeze B hf isLevelChange_time hγs true
        (fun s _ => Filter.Eventually.of_forall fun u => by
          simp only [hγ, level, if_true]
          congr 1
          ring),
      figure_mapLevel_squeeze, figure_mapLevel, hsplit, SurfaceFigure.across_sup,
      SurfaceFigure.across_sup, hbody, hseg₀, hseg₁, sup_assoc, ← SurfaceFigure.across_sup,
      ← B.segments_union]
    simp only [level, if_true]
    rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num,
      Icc_union_Icc_eq_Icc (by linarith) (by norm_num)]
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

open SkeinCat in
/-- **Strands below the image of a diagram.** The image of a diagram under the embedding at the
time `1`, on the strands from the time `0` to the time `1` over its bottom, is the image of the
diagram under a level-preserving map with the same ends. -/
theorem exists_isStack_mapLevel_bottom (S : SurfaceDiagram U A B) (hf : IsEmbeddingIsotopy f U V)
    (h1 : IsLevelChange (fun _ => (1 : ℝ)) id 1 1) :
    ∃ (c φ : ℝ → ℝ) (hL : IsLevelChange c φ 0 1), φ =ᶠ[𝓝 0] (fun h => h / 2) ∧
      φ =ᶠ[𝓝 1] (fun h => (1 + h) / 2) ∧
      ((verticals A).mapLevel hf isLevelChange_time).IsStack (S.mapLevel hf h1)
        (S.mapLevel hf hL) := by
  obtain ⟨ε, hε, hε2, hend, hpl⟩ := S.exists_end_collar
  set φ := bendHeight (ε / 2) (ε / 2) with hφ
  set γ : ℝ → ℝ := fun u => traced.time (2 * u) with hγ
  have hγs : ContDiff ℝ ∞ γ := traced.contDiff_time.comp (contDiff_const.mul contDiff_id)
  have hb : 0 < ε / 2 := half_pos hε
  have hlow : ∀ h : ℝ, h ≤ ε / 2 → γ (φ h) = traced.time h ∧ φ h = h / 2 := fun h hh => by
    have e : φ h = h / 2 := bendHeight_of_le hb hh
    refine ⟨?_, e⟩
    show traced.time (2 * φ h) = traced.time h
    rw [e, show 2 * (h / 2) = h by ring]
  have hhigh : ∀ h : ℝ, ε ≤ h → γ (φ h) = 1 ∧ φ h = (1 + h) / 2 := fun h hh => by
    have e : φ h = (1 + h) / 2 := bendHeight_of_ge hb (by linarith)
    exact ⟨by rw [hγ, e]; exact traced.time_of_ge (by linarith), e⟩
  have hL : IsLevelChange (γ ∘ φ) φ 0 1 :=
    { contDiff_time := hγs.comp (contDiff_bendHeight _ _)
      contDiff_height := contDiff_bendHeight _ _
      time_mem := fun h => traced.time_mem_Icc _
      deriv_height_pos := deriv_bendHeight_pos _ hb
      height_zero := by rw [(hlow 0 (by linarith)).2]; norm_num
      height_one := by rw [(hhigh 1 (by linarith)).2]; norm_num
      time_bottom := (eventually_le_nhds (show (0 : ℝ) < min (ε / 2) (1 / 3) from
        lt_min (by linarith) (by norm_num))).mono fun h hh => by
          show γ (φ h) = 0
          rw [(hlow h (hh.trans (min_le_left _ _))).1]
          exact traced.time_of_le (hh.trans (min_le_right _ _))
      time_top := (eventually_ge_nhds (show ε < (1 : ℝ) by linarith)).mono
        fun h hh => (hhigh h hh).1 }
  refine ⟨γ ∘ φ, φ, hL, (eventually_le_nhds (show (0 : ℝ) < ε / 2 from hb)).mono
      fun h hh => (hlow h hh).2,
    (eventually_ge_nhds (show ε < (1 : ℝ) by linarith)).mono fun h hh => (hhigh h hh).2, ?_⟩
  have hsplit := S.figure_eq_sup_segments_bottom (by linarith) fun z hz => hend false z hz
  -- the body of the diagram moves as in the upper half
  have hbody : SurfaceFigure.across (levelMap f (γ ∘ φ) φ)
        ({z | z ∈ S.figure.1 ∧ ε < z.1.2}, S.figure.2) =
      SurfaceFigure.across (levelMap f (fun _ => (1 : ℝ)) fun h => (level true + id h) / 2)
        ({z | z ∈ S.figure.1 ∧ ε < z.1.2}, S.figure.2) := by
    have heq : ∀ h : ℝ, ε ≤ h → γ (φ h) = 1 ∧ φ h = (level true + id h) / 2 := fun h hh => by
      refine ⟨(hhigh h hh).1, ?_⟩
      rw [(hhigh h hh).2]
      simp [level]
    refine SurfaceFigure.across_congr _ (fun z hz => ?_) fun w hw q => ?_
    · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz.2] with y hy
      exact Prod.ext (congrArg (fun t => f t y.1) (heq y.2 hy.le).1) (heq y.2 hy.le).2
    · exact Prod.ext (congrArg (fun t => f t (w.1 q).1) (heq _ (hpl w hw q).1.le).1)
        (heq _ (hpl w hw q).1.le).2
  -- the segments at the bottom, in the upper half and in the image
  have hseg₀ : (A.segments (Icc 0 ε)).across
      (levelMap f (fun _ => (1 : ℝ)) fun h => (level true + id h) / 2) =
      (A.segments (Icc (1 / 2) ((1 + ε) / 2))).across (levelMap f γ id) := by
    rw [A.segments_across_levelMap hf.contMDiff ((contDiff_const.add contDiff_id).div_const 2)
      hγs (fun t _ => by simp [level]) (fun t ht => ?_)]
    · congr 2
      rw [ContinuousOn.image_Icc_of_monotoneOn hε.le (by fun_prop)
        (Monotone.monotoneOn (fun u v huv => by simp only [id]; linarith) _)]
      simp [level]
    · refine (eventually_gt_nhds (show -(1 / 3) < t by linarith [ht.1])).mono fun u hu => ?_
      show (1 : ℝ) = traced.time (2 * ((level true + id u) / 2))
      rw [traced.time_of_ge (by simp [level]; linarith)]
  have hseg₁ : (A.segments (Icc 0 ε)).across (levelMap f (γ ∘ φ) φ) =
      (A.segments (Icc 0 ((1 + ε) / 2))).across (levelMap f γ id) := by
    rw [A.segments_across_levelMap hf.contMDiff hL.contDiff_height hγs
      (fun t _ => hL.deriv_height_pos t) (fun t _ => Filter.Eventually.of_forall fun _ => rfl),
      ContinuousOn.image_Icc_of_monotoneOn hε.le hL.contDiff_height.continuous.continuousOn
        (hL.strictMono_height.monotone.monotoneOn _), hL.height_zero, (hhigh ε le_rfl).2]
  have key : (S.mapLevel hf hL).figure =
      ((verticals A).mapLevel hf isLevelChange_time).figure.mapSpace (surfaceSqueeze false) ⊔
        (S.mapLevel hf h1).figure.mapSpace (surfaceSqueeze true) := by
    rw [figure_mapLevel_verticals_squeeze A hf isLevelChange_time hγs false
        (fun s _ => Filter.Eventually.of_forall fun u => by
          simp only [hγ, level, Bool.false_eq_true, if_false]
          congr 1
          ring),
      figure_mapLevel_squeeze, figure_mapLevel, hsplit, SurfaceFigure.across_sup,
      SurfaceFigure.across_sup, hbody, hseg₀, hseg₁, sup_left_comm, ← SurfaceFigure.across_sup,
      ← A.segments_union]
    simp only [level, Bool.false_eq_true, if_false, zero_div, zero_add]
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by linarith)]
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

end SurfaceDiagram

end RibbonGraphB

end

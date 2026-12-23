/-
A diagram over a surface cut at a straight level is isomorphic to the stack of its two parts.
-/
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Heights
import Canon.Lemmas.RibbonGraph.Surface.Locality.Section
import Canon.Lemmas.RibbonGraph.Surface.FigureImage

/-!
# Cutting a diagram at a straight level

If a diagram consists of a diagram stretched to the heights up to `β` and of a second one
stretched to the heights above, it is isomorphic to a stack of the two: a change of heights
moves `β` to `1 / 2`. So the piece of a diagram between two straight levels is isomorphic to a
stack of the pieces at a straight level between them, over every open subset that contains it.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isStack_isomorphic`: the change of heights.
* `RibbonGraphB.SurfaceDiagram.IsSlab.exists_diagram`: a piece over a smaller open subset.
* `RibbonGraphB.SurfaceDiagram.exists_isStack_of_slabPart`: the pieces stack.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The stretching of a slab is a change of heights. -/
theorem slabMap_eq_surfaceHeightMap (a b : ℝ) :
    (slabMap a b : M × ℝ → M × ℝ) = surfaceHeightMap fun t => (t - a) / (b - a) :=
  rfl

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The part of a figure in a union of two sets is the union of the parts. -/
theorem SurfaceFigure.inside_union (T : SurfaceFigure M C) (K L : Set (M × ℝ)) :
    T.inside (K ∪ L) = T.inside K ⊔ T.inside L := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [SurfaceFigure.inside, Prod.sup_def, Set.sup_eq_union, mem_union, mem_ofPred_eq,
      and_or_left]
  · simp only [SurfaceFigure.inside, Prod.sup_def, Set.sup_eq_union, mem_union, mem_ofPred_eq,
      inter_union_distrib_left, union_nonempty, and_or_left]

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U W : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

/-- **Cutting by a change of heights.** A diagram made of a diagram at the heights up to `β` and
another at the heights from `β` on is isomorphic to a stack of the two. -/
theorem exists_isStack_isomorphic [T2Space M] {D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T₀ : SurfaceDiagram U A B) (T₁ : SurfaceDiagram U B D) (T : SurfaceDiagram U A D) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1)
    (h : T.figure = T₀.figure.mapSpace (surfaceHeightMap fun t => β * t) ⊔
      T₁.figure.mapSpace (surfaceHeightMap fun t => β + (1 - β) * t)) :
    ∃ E : SurfaceDiagram U A D, T₀.IsStack T₁ E ∧ T.SpaceIsotopic E := by
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨d₀, hd₀, hd₀', hT₀⟩ := T₀.exists_collar_mapSpace_congr
  obtain ⟨d₁, hd₁, hd₁', hT₁⟩ := T₁.exists_collar_mapSpace_congr
  have haff : ∀ m c : ℝ, 0 < m → ContDiff ℝ ∞ (fun t : ℝ => m * t + c) ∧
      ∀ x, 0 < deriv (fun t : ℝ => m * t + c) x := fun m c hm =>
    ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun x => by simpa using hm⟩
  obtain ⟨hidS, hidP⟩ := haff 1 0 one_pos
  obtain ⟨hlS, hlP⟩ := haff (1 / (2 * β)) 0 (by positivity)
  obtain ⟨htS, htP⟩ := haff 1 (1 / 2 - β) one_pos
  have h2 : 0 < 1 / (2 * (1 - β)) := div_pos one_pos (by linarith)
  obtain ⟨huS, huP⟩ := haff _ ((1 - 2 * β) / (2 * (1 - β))) h2
  have hm : 0 < 1 - β := sub_pos.2 hβ1
  have hu : ∀ t, 1 / (2 * (1 - β)) * t + (1 - 2 * β) / (2 * (1 - β)) =
      (1 + (t - β) / (1 - β)) / 2 := fun t => by field_simp; ring
  -- the four gluings
  obtain ⟨g₁, hg₁S, hg₁P, hg₁l, hg₁r⟩ := exists_smooth_increasing_glue hidS hlS hidP hlP
    (show β * d₀ / 2 < β * d₀ by nlinarith) (by
      have e : 1 / (2 * β) * (β * d₀) = d₀ / 2 := by field_simp
      rw [e]; nlinarith)
  obtain ⟨g₂, hg₂S, hg₂P, hg₂l, hg₂r⟩ := exists_smooth_increasing_glue hg₁S htS hg₁P htP
    (show β * (1 - d₀) < β by nlinarith) (by
      have e : 1 / (2 * β) * (β * (1 - d₀)) = (1 - d₀) / 2 := by field_simp
      rw [hg₁r _ (by nlinarith), e]; linarith)
  obtain ⟨g₃, hg₃S, hg₃P, hg₃l, hg₃r⟩ := exists_smooth_increasing_glue hg₂S huS hg₂P huP
    (show β < β + (1 - β) * d₁ by nlinarith) (by
      rw [hg₂r _ le_rfl, hu, show (β + (1 - β) * d₁ - β) / (1 - β) = d₁ by field_simp; ring]
      linarith)
  obtain ⟨φ, hφS, hφP, hφl, hφr⟩ := exists_smooth_increasing_glue hg₃S hidS hg₃P hidP
    (show β + (1 - β) * (1 - d₁) < 1 - (1 - β) * d₁ / 2 by nlinarith) (by
      rw [hg₃r _ (by nlinarith), hu,
        show (β + (1 - β) * (1 - d₁) - β) / (1 - β) = 1 - d₁ by field_simp; ring]
      nlinarith)
  have hlow : ∀ t ≤ β, φ t = g₂ t := fun t ht => by rw [hφl t (by nlinarith), hg₃l t ht]
  have hφmid : φ β = 1 / 2 := by rw [hlow β le_rfl, hg₂r β le_rfl]; ring
  have hφ0 : ∀ᶠ t in 𝓝 (0 : ℝ), φ t = t := by
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < β * d₀ / 2 by positivity)] with t ht
    rw [hlow t (by nlinarith), hg₂l t (by nlinarith), hg₁l t ht.le]
    ring
  have hφ1 : ∀ᶠ t in 𝓝 (1 : ℝ), φ t = t := by
    filter_upwards [eventually_gt_nhds (show 1 - (1 - β) * d₁ / 2 < (1 : ℝ) by nlinarith)]
      with t ht
    rw [hφr t ht.le]
    ring
  obtain ⟨E, hE, hfig⟩ := T.exists_isomorphic_surfaceHeightMap hφS hφP hφ0 hφ1
  have hc₀ : ContDiff ℝ ∞ (fun t : ℝ => β * t) := contDiff_const.mul contDiff_id
  have hc₁ : ContDiff ℝ ∞ (fun t : ℝ => β + (1 - β) * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd : ∀ (m c x : ℝ), 0 < m → 0 < deriv (fun t => φ (c + m * t)) x := fun m c x hm => by
    have e : HasDerivAt (fun t : ℝ => c + m * t) m x := by
      simpa using ((hasDerivAt_id x).const_mul m).const_add c
    rw [show (fun t => φ (c + m * t)) = φ ∘ fun t => c + m * t from rfl,
      ((hφS.differentiable (by simp) _).hasDerivAt.comp x e).deriv]
    exact mul_pos (hφP _) hm
  have e₀ : T₀.figure.mapSpace (surfaceHeightMap (φ ∘ fun t => β * t)) =
      T₀.figure.mapSpace (surfaceSqueeze false) :=
    hT₀ _ (fun t => (level false + t) / 2) (hφS.comp hc₀)
      ((contDiff_const.add contDiff_id).div_const 2)
      (fun x => by simpa [Function.comp_def] using hd β 0 x hβ0) (fun x => by simp)
      (by simp [hφ0.self_of_nhds, level]) (by simp [hφmid, level]) fun t ht => by
        show φ (β * t) = (level false + t) / 2
        rw [hlow _ (by nlinarith [ht.2]), hg₂l _ (by nlinarith [ht.2]),
          hg₁r _ (by nlinarith [ht.1])]
        simp [level]
        field_simp
  have e₁ : T₁.figure.mapSpace (surfaceHeightMap (φ ∘ fun t => β + (1 - β) * t)) =
      T₁.figure.mapSpace (surfaceSqueeze true) :=
    hT₁ _ (fun t => (level true + t) / 2) (hφS.comp hc₁)
      ((contDiff_const.add contDiff_id).div_const 2)
      (fun x => hd _ β x hm) (fun x => by simp)
      (by simp [hφmid, level]) (by simp [hφ1.self_of_nhds, level]) fun t ht => by
        show φ (β + (1 - β) * t) = (level true + t) / 2
        rw [hφl _ (by nlinarith [ht.2]), hg₃r _ (by nlinarith [ht.1]), hu]
        simp [level]
        field_simp
  have key : E.figure = T₀.figure.mapSpace (surfaceSqueeze false) ⊔
      T₁.figure.mapSpace (surfaceSqueeze true) := by
    rw [hfig, h, SurfaceFigure.mapSpace_sup, SurfaceFigure.mapSpace_surfaceHeightMap_comp _ hc₀ hφS,
      SurfaceFigure.mapSpace_surfaceHeightMap_comp _ hc₁ hφS, e₀, e₁]
  exact ⟨E, ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩, hE⟩

variable {S : SurfaceDiagram U A B} {a b c : ℝ}

/-- The points of the piece in a slab come from points of the diagram in the slab. -/
theorem IsSlab.exists_of_mem_support_slab (h : S.IsSlab a b) {p : M × ℝ}
    (hp : p ∈ (S.slab h).support) : ∃ x ∈ S.support, x.2 ∈ Icc a b ∧ p = slabMap a b x := by
  rw [support_eq_figure, figure_slab] at hp
  rcases hp with ⟨_, ⟨z, ⟨hz, hin⟩, rfl⟩, rfl⟩ | hp
  · exact ⟨z.1, S.fst_mem_support_of_mem_figure hz, hin.2, rfl⟩
  · obtain ⟨_, ⟨w, ⟨hw, _, ⟨q₀, rfl⟩, hin⟩, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hp
    obtain ⟨c, rfl⟩ := hw
    refine ⟨_, S.apply_mem_support_of_mem_figure (w := _) ⟨c, rfl⟩ q, ?_, rfl⟩
    exact Ioo_subset_Icc_self
      (plaque_mem_slab h.bottom.toIsRegularLevel h.top.toIsRegularLevel q₀.2 hin.2 q.2)

/-- The piece of a diagram in a slab, over an open subset that contains it, between any two
boundaries with the points of its levels. -/
theorem IsSlab.exists_diagram (h : S.IsSlab a b)
    (hW : ∀ x ∈ S.support, x.2 ∈ Icc a b → x.1 ∈ W) (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C)
    (hX : X.pts = (S.levelBoundary h.bottom).pts) (hY : Y.pts = (S.levelBoundary h.top).pts) :
    ∃ T : SurfaceDiagram W X Y, T.figure = S.figure.slabPart a b := by
  obtain ⟨T, hT⟩ := (S.slab h).exists_figure_eq_of_pts X Y hX hY fun p hp => by
    obtain ⟨x, hx, hxh, rfl⟩ := h.exists_of_mem_support_slab hp
    exact hW x hx hxh
  exact ⟨T, hT.trans (figure_slab h)⟩

/-- **The pieces of a slab stack.** Over any open subset, the piece between two levels is
isomorphic to a stack of the pieces below and above a level between them. -/
theorem exists_isStack_of_slabPart [T2Space M] (hab : a < b) (hbc : b < c)
    {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} {T₀ : SurfaceDiagram W X Y}
    {T₁ : SurfaceDiagram W Y Z} {T : SurfaceDiagram W X Z}
    (h₀ : T₀.figure = S.figure.slabPart a b) (h₁ : T₁.figure = S.figure.slabPart b c)
    (h : T.figure = S.figure.slabPart a c) :
    ∃ E : SurfaceDiagram W X Z, T₀.IsStack T₁ E ∧ T.SpaceIsotopic E := by
  have hac : 0 < c - a := by linarith
  refine exists_isStack_isomorphic T₀ T₁ T
    (β := (b - a) / (c - a)) ⟨div_pos (sub_pos.2 hab) hac, (div_lt_one hac).2 (by linarith)⟩ ?_
  have hlin : ∀ l r : ℝ, ContDiff ℝ ∞ fun t : ℝ => (t - l) / (r - l) := fun l r =>
    (contDiff_id.sub contDiff_const).div_const _
  rw [h₀, h₁, h]
  unfold SurfaceFigure.slabPart
  simp only [slabMap_eq_surfaceHeightMap]
  have hc₀ : ContDiff ℝ ∞ fun t : ℝ => (b - a) / (c - a) * t := by fun_prop
  have hc₁ : ContDiff ℝ ∞ fun t : ℝ => (b - a) / (c - a) + (1 - (b - a) / (c - a)) * t := by
    fun_prop
  rw [SurfaceFigure.mapSpace_surfaceHeightMap_comp _ (hlin a b) hc₀,
    SurfaceFigure.mapSpace_surfaceHeightMap_comp _ (hlin b c) hc₁]
  have hab' : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hbc' : c - b ≠ 0 := (sub_pos.2 hbc).ne'
  have e₀ : ((fun t => (b - a) / (c - a) * t) ∘ fun t => (t - a) / (b - a)) =
      fun t => (t - a) / (c - a) := funext fun t => by
    simp only [comp_apply]
    field_simp
  have e₁ : ((fun t => (b - a) / (c - a) + (1 - (b - a) / (c - a)) * t) ∘
      fun t => (t - b) / (c - b)) = fun t => (t - a) / (c - a) := funext fun t => by
    simp only [comp_apply]
    field_simp
    ring
  rw [e₀, e₁, ← SurfaceFigure.mapSpace_sup, ← SurfaceFigure.inside_union, ← prod_union,
    Icc_union_Icc_eq_Icc hab.le hbc.le]

end SurfaceDiagram

end RibbonGraphB

end

/-
Sections of figures at levels and slabs of figures, for the locality of skein categories in
Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Slab

/-!
# Sections and slabs of figures

A boundary is the section of a figure at a height when the figure consists, at that height, of
the points of the boundary, with vertical tangents. The slab of a figure between two heights is
its part there, stretched to the heights from `0` to `1`. A diagram with the figure of a slab has
as bottom and top the sections at the two heights, up to positive factors of the framings, and
the slabs of a stack are the slabs of its halves.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.IsSection`
* `RibbonGraphB.SurfaceFigure.slabPart`

## Main statements

* `RibbonGraphB.SurfaceDiagram.isSection_of_figure_eq_slabPart`
* `RibbonGraphB.SurfaceDiagram.IsStack.slabPart_eq`
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M] {U U' : Opens M}

/-- The boundary `X` is the section of the figure `T` at the height `t`. -/
def SurfaceBoundary.IsSection (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (T : SurfaceFigure M C)
    (t : ℝ) : Prop :=
  {z | z ∈ T.1 ∧ z.1.2 = t} = (X.segments {t}).1

/-- The part of a figure between the heights `a` and `b`, stretched to the heights from `0` to
`1`. -/
def SurfaceFigure.slabPart (a b : ℝ) (T : SurfaceFigure M C) : SurfaceFigure M C :=
  (T.inside ((univ : Set M) ×ˢ Icc a b)).mapSpace (slabMap a b)

/-- The segments at the heights in `I` are the parts there of every larger family of segments. -/
theorem SurfaceBoundary.mem_segments_iff (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {I J : Set ℝ}
    (hIJ : I ⊆ J) {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (X.segments I).1 ↔ z ∈ (X.segments J).1 ∧ z.1.2 ∈ I := by
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨⟨a, ha, t, hIJ ht, x, hx, y, hy, w, rfl⟩, ht⟩
  · rintro ⟨⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩, ht⟩
    exact ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩

/-- Boundaries with the same segments at one height have the same cylinder. -/
theorem SurfaceBoundary.cylinder_eq_of_segments_eq {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {X' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U' C} {t : ℝ}
    (h : (X.segments {t}).1 = (X'.segments {t}).1) : X.cylinder = X'.cylinder := by
  have key : ∀ {V V' : Opens M} {Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
      {Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V' C}, (Y.segments {t}).1 = (Y'.segments {t}).1 →
      Y.cylinder.1 ⊆ Y'.cylinder.1 := by
    rintro V V' Y Y' h _ ⟨a, ha, s, hs, x, hx, y, hy, w, rfl⟩
    have hz : (((a.1.proj, t), (0, 0, x * outward a.2.2),
        (y * (a.1.snd : ℝ × ℝ).1, y * (a.1.snd : ℝ × ℝ).2, w), a.2.1) :
          (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) ∈ (Y.segments {t}).1 :=
      ⟨a, ha, t, rfl, x, hx, y, hy, w, rfl⟩
    rw [h] at hz
    obtain ⟨a', ha', t', -, x', hx', y', hy', w', e⟩ := hz
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨hp, -⟩, e2, e3, e4⟩ := e
    refine ⟨a', ha', s, hs, x', hx', y', hy', w', ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨⟨hp, trivial⟩, e2, e3, e4⟩
  exact Prod.ext (Subset.antisymm (key h) (key h.symm)) rfl

/-- Two sections of one figure at one height have the same cylinder. -/
theorem SurfaceBoundary.IsSection.cylinder_eq {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {X' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U' C} {T : SurfaceFigure M C} {t : ℝ}
    (h : X.IsSection T t) (h' : X'.IsSection T t) : X.cylinder = X'.cylinder :=
  SurfaceBoundary.cylinder_eq_of_segments_eq (Eq.trans (Eq.symm h) h')

/-- A section at an end of a slab is the section of the figure at that height. -/
theorem SurfaceBoundary.IsSection.of_slabPart {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {T : SurfaceFigure M C} {a b : ℝ} (hab : a < b) (top : Bool)
    (h : X.IsSection (T.slabPart a b) (level top)) :
    X.IsSection T (if top then b else a) := by
  have hpos : 0 < b - a := sub_pos.2 hab
  set c : ℝ := if top then b else a with hc
  have hφ : Differentiable ℝ fun t : ℝ => (t - a) / (b - a) := by fun_prop
  have hd : ∀ t, deriv (fun t : ℝ => (t - a) / (b - a)) t = (b - a)⁻¹ := fun t => by
    simp [div_eq_mul_inv]
  have himg : (fun t : ℝ => (t - a) / (b - a)) '' {c} = {level top} := by
    cases top <;> simp [hc, level, hpos.ne']
  have hs : (X.segments {c}).mapSpace (slabMap a b) = X.segments {level top} := by
    rw [← himg]
    exact X.segments_across_height hφ fun t _ => by rw [hd]; exact inv_pos.2 hpos
  have hg : Injective fun z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      ((slabMap a b z.1, spaceMapDeriv (slabMap a b) z.1 z.2.1,
        spaceMapDeriv (slabMap a b) z.1 z.2.2.1, z.2.2.2) :
          (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) := by
    intro z z' e
    simp only [Prod.mk.injEq, spaceMapDeriv_slabMap] at e
    exact Prod.ext (slabMap_injective hab e.1) (Prod.ext (slabDeriv_injective hab e.2.1)
      (Prod.ext (slabDeriv_injective hab e.2.2.1) e.2.2.2))
  have hlev : ∀ t : ℝ, (t - a) / (b - a) = level top ↔ t = c := by
    intro t
    rw [div_eq_iff hpos.ne']
    cases top <;> simp [hc, level, sub_eq_zero]
  refine image_injective.2 hg ?_
  refine Eq.trans ?_ (h.trans (congrArg Prod.fst hs).symm)
  ext z
  simp only [SurfaceFigure.slabPart, SurfaceFigure.inside, SurfaceFigure.mapSpace, mem_image,
    mem_ofPred_eq, mem_prod, mem_univ, true_and]
  constructor
  · rintro ⟨w, ⟨hw, hwc⟩, rfl⟩
    refine ⟨⟨w, ⟨hw, ?_⟩, rfl⟩, (hlev _).2 hwc⟩
    rw [hwc, hc]
    cases top <;> simp [hab.le]
  · rintro ⟨⟨w, ⟨hw, -⟩, rfl⟩, hzl⟩
    exact ⟨w, ⟨hw, (hlev _).1 hzl⟩, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

/-- The bottom and the top of a diagram are the sections of its figure at `0` and `1`. -/
theorem isSection_level (S : SurfaceDiagram U A B) (top : Bool) :
    (if top then B else A).IsSection S.figure (level top) := by
  obtain ⟨δ, hδ, -, hcol, -⟩ := S.exists_end_collar
  ext z
  rw [mem_ofPred_eq, SurfaceBoundary.mem_segments_iff _ (singleton_subset_iff.2
    (level_mem_Icc top)), mem_singleton_iff]
  refine and_congr_left fun hz => ?_
  exact hcol top z (by rw [hz, sub_self, abs_zero]; exact hδ.le)

/-- A diagram with the figure of a slab has the sections at the levels as bottom and top. -/
theorem isSection_of_figure_eq_slabPart (T : SurfaceDiagram U A B) {Φ : SurfaceFigure M C}
    {a b : ℝ} (hab : a < b) (h : T.figure = Φ.slabPart a b) :
    A.IsSection Φ a ∧ B.IsSection Φ b :=
  ⟨SurfaceBoundary.IsSection.of_slabPart hab false (h ▸ T.isSection_level false),
    SurfaceBoundary.IsSection.of_slabPart hab true (h ▸ T.isSection_level true)⟩

/-- The whole slab of a diagram is the diagram. -/
theorem slabPart_figure (S : SurfaceDiagram U A B) : S.figure.slabPart 0 1 = S.figure := by
  have hid : (slabMap 0 1 : M × ℝ → M × ℝ) = id := funext fun q => by simp [slabMap]
  have hin : S.figure.inside ((univ : Set M) ×ˢ Icc (0 : ℝ) 1) = S.figure := by
    refine Prod.ext (sep_eq_self_iff_mem_true.2 fun z hz => ?_)
      (sep_eq_self_iff_mem_true.2 fun w hw => ?_)
    · exact ⟨mem_univ _, S.snd_mem_Icc_of_mem_support (S.fst_mem_support_of_mem_figure hz)⟩
    · exact ⟨_, ⟨⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩, rfl⟩,
        mem_univ _, S.snd_mem_Icc_of_mem_support (S.apply_mem_support_of_mem_figure hw _)⟩
  rw [SurfaceFigure.slabPart, hin, hid]
  exact SurfaceFigure.mapSpace_id _

/-- The slabs of a stack are the slabs of its halves. -/
theorem IsStack.slabPart_eq {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D}
    {H : SurfaceDiagram U A D} (hH : F.IsStack G H) (top : Bool) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    H.figure.slabPart ((level top + a) / 2) ((level top + b) / 2) =
      if top then G.figure.slabPart a b else F.figure.slabPart a b := by
  set a' := (level top + a) / 2 with ha'
  set b' := (level top + b) / 2 with hb'
  have hd : ∀ (t : Bool) (v : ℝ × ℝ × ℝ) (q : M × ℝ),
      spaceMapDeriv (surfaceSqueeze t) q v = (v.1, v.2.1, 2⁻¹ * v.2.2) := by
    intro t v q
    have h2 : deriv (fun s : ℝ => (level t + s) / 2) q.2 = 2⁻¹ := by simp [div_eq_mul_inv]
    refine (spaceMapCLM_height (φ := fun s : ℝ => (level t + s) / 2) (by fun_prop) v).trans ?_
    rw [h2]
  have hcomp : slabMap (M := M) a' b' ∘ surfaceSqueeze top = slabMap a b := by
    funext q
    simp only [comp_apply, slabMap, surfaceSqueeze, ha', hb']
    refine Prod.ext rfl ?_
    field_simp
    ring
  have hdc : ∀ (v : ℝ × ℝ × ℝ) (q q' q'' : M × ℝ), spaceMapDeriv (slabMap a' b') q'
      (spaceMapDeriv (surfaceSqueeze top) q v) = spaceMapDeriv (slabMap a b) q'' v := by
    intro v q q' q''
    rw [spaceMapDeriv_slabMap, spaceMapDeriv_slabMap, hd, slabDeriv_apply, slabDeriv_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [ha', hb']
    field_simp
    ring
  -- the diagram of the half, and the segments of the middle
  have hmid : ∀ t : Bool, B.IsSection (if t then G.figure else F.figure) (level !t) := by
    intro t
    cases t
    · exact F.isSection_level true
    · exact G.isSection_level false
  have hrange : ∀ t : Bool, ∀ z ∈ (if t then G.figure else F.figure).1,
      z.1.2 ∈ Icc (0 : ℝ) 1 := by
    intro t z hz
    cases t
    · exact F.snd_mem_Icc_of_mem_support (F.fst_mem_support_of_mem_figure hz)
    · exact G.snd_mem_Icc_of_mem_support (G.fst_mem_support_of_mem_figure hz)
  have hplaque : ∀ t : Bool, ∀ w ∈ (if t then G.figure else F.figure).2, ∀ q,
      (w.1 q).2 ∈ Ioo (0 : ℝ) 1 := by
    intro t w hw q
    cases t <;> obtain ⟨c, rfl⟩ := hw
    · exact (F.plaque_mem c q q.2).2
    · exact (G.plaque_mem c q q.2).2
  have hsq : ∀ t : Bool, (B.segments {level !t}).mapSpace (surfaceSqueeze t) =
      B.segments {(1 : ℝ) / 2} := by
    intro t
    have himg : (fun s : ℝ => (level t + s) / 2) '' {level !t} = {(1 : ℝ) / 2} := by
      cases t <;> simp [level]
    rw [← himg]
    exact B.segments_across_height (φ := fun s : ℝ => (level t + s) / 2) (by fun_prop)
      fun s _ => by simp [div_eq_mul_inv]
  have hH1 : ∀ z, z ∈ H.figure.1 ↔ ∃ t : Bool, ∃ w ∈ (if t then G.figure else F.figure).1,
      z = (surfaceSqueeze t w.1, spaceMapDeriv (surfaceSqueeze t) w.1 w.2.1,
        spaceMapDeriv (surfaceSqueeze t) w.1 w.2.2.1, w.2.2.2) := by
    intro z
    rw [hH.1]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [⟨false, w, hw, rfl⟩, ⟨true, w, hw, rfl⟩]
    · rintro ⟨t, w, hw, rfl⟩
      cases t
      exacts [Or.inl ⟨w, hw, rfl⟩, Or.inr ⟨w, hw, rfl⟩]
  have hout : ∀ t : Bool, ∀ h ∈ Icc (0 : ℝ) 1, (level t + h) / 2 ∈ Icc a' b' → t ≠ top →
      h = level (!t) ∧ (level t + h) / 2 = 1 / 2 := by
    intro t h hh hm hne
    cases t <;> cases top <;> simp [level, ha', hb'] at hne hm hh ⊢ <;> constructor <;> linarith
  have key : H.figure.slabPart a' b' = (if top then G.figure else F.figure).slabPart a b := by
    refine Prod.ext ?_ ?_
    · ext z
      simp only [SurfaceFigure.slabPart, SurfaceFigure.mapSpace, SurfaceFigure.inside, mem_image,
        mem_ofPred_eq, mem_prod, mem_univ, true_and]
      constructor
      · rintro ⟨z₀, ⟨hz₀, hz₀I⟩, rfl⟩
        obtain ⟨t, w, hw, rfl⟩ := (hH1 z₀).1 hz₀
        have hw' : ∃ w' ∈ (if top then G.figure else F.figure).1, (surfaceSqueeze top w'.1,
            spaceMapDeriv (surfaceSqueeze top) w'.1 w'.2.1,
            spaceMapDeriv (surfaceSqueeze top) w'.1 w'.2.2.1, w'.2.2.2) =
              (surfaceSqueeze t w.1, spaceMapDeriv (surfaceSqueeze t) w.1 w.2.1,
                spaceMapDeriv (surfaceSqueeze t) w.1 w.2.2.1, w.2.2.2) := by
          rcases eq_or_ne t top with rfl | hne
          · exact ⟨w, hw, rfl⟩
          obtain ⟨hwt, hhalf⟩ := hout t w.1.2 (hrange t w hw) hz₀I hne
          have h1 := ((hmid t).subset ⟨hw, hwt⟩ :)
          have h2 := ((hsq t).trans (hsq top).symm).le.1 ⟨w, h1, rfl⟩
          obtain ⟨w', hw', e⟩ := h2
          exact ⟨w', ((hmid top).symm.subset hw').1, e⟩
        obtain ⟨w', hw', e⟩ := hw'
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3, e4⟩ := e
        refine ⟨w', ⟨hw', ?_⟩, ?_⟩
        · rw [← e1] at hz₀I
          simp only [surfaceSqueeze, ha', hb', mem_Icc] at hz₀I ⊢
          constructor <;> linarith [hz₀I.1, hz₀I.2]
        · rw [← e1, ← e2, ← e3, ← e4, hdc _ _ _ w'.1, hdc _ _ _ w'.1]
          exact Prod.ext (congrFun hcomp w'.1).symm rfl
      · rintro ⟨w, ⟨hw, hwI⟩, rfl⟩
        refine ⟨_, ⟨(hH1 _).2 ⟨top, w, hw, rfl⟩, ?_⟩, ?_⟩
        · simp only [surfaceSqueeze, ha', hb', mem_Icc] at hwI ⊢
          constructor <;> linarith [hwI.1, hwI.2]
        · rw [hdc _ _ _ w.1, hdc _ _ _ w.1]
          exact Prod.ext (congrFun hcomp w.1) rfl
    · ext z
      simp only [SurfaceFigure.slabPart, SurfaceFigure.mapSpace, SurfaceFigure.inside, mem_image,
        mem_ofPred_eq, hH.2, mem_union]
      constructor
      · rintro ⟨z₀, ⟨hz₀, _, ⟨q, rfl⟩, -, hq⟩, rfl⟩
        obtain ⟨t, w, hw, rfl⟩ : ∃ t : Bool, ∃ w ∈ (if t then G.figure else F.figure).2,
            (surfaceSqueeze t ∘ w.1, w.2) = z₀ := by
          rcases hz₀ with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          exacts [⟨false, w, hw, rfl⟩, ⟨true, w, hw, rfl⟩]
        obtain rfl : t = top := by
          by_contra hne
          obtain ⟨hwt, -⟩ := hout t _ (Ioo_subset_Icc_self (hplaque t w hw q)) hq hne
          exact level_notMem_openUnit (!t) (hwt ▸ hplaque t w hw q)
        refine ⟨w, ⟨hw, _, ⟨q, rfl⟩, mem_univ _, ?_⟩, ?_⟩
        · simp only [surfaceSqueeze, comp_apply, ha', hb', mem_Icc] at hq ⊢
          constructor <;> linarith [hq.1, hq.2]
        · exact Prod.ext (by rw [← comp_assoc, hcomp]) rfl
      · rintro ⟨w, ⟨hw, _, ⟨q, rfl⟩, -, hq⟩, rfl⟩
        refine ⟨(surfaceSqueeze top ∘ w.1, w.2), ⟨?_, _, ⟨q, rfl⟩, mem_univ _, ?_⟩, ?_⟩
        · cases top
          exacts [Or.inl ⟨w, hw, rfl⟩, Or.inr ⟨w, hw, rfl⟩]
        · simp only [surfaceSqueeze, comp_apply, ha', hb', mem_Icc] at hq ⊢
          constructor <;> linarith [hq.1, hq.2]
        · exact Prod.ext (by rw [← comp_assoc, hcomp]) rfl
  cases top <;> exact key

end SurfaceDiagram

end RibbonGraphB

end

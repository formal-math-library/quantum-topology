/-
Ribbon diagrams of framed curves in the slab.
-/
import Canon.Lemmas.RibbonTangleFunctor.Chart
import Canon.RibbonGraph.Diagram

/-!
# Ribbon diagrams of framed curves in the slab

Curves in the slab with normal vectors along them, ending at the slots of a ribbon tangle, are
carried by a chart to a ribbon diagram without coupons.

## Main definitions

* `RibbonTangle.IsFramedStrands`: curves with normal vectors, with the ends of a ribbon tangle.
* `RibbonTangle.diagram`: the ribbon diagram of such curves in a chart.
-/

open Set Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u} (T : RibbonTangle V)

/-- The curves `γ` with the vectors `ν` along them are framed strands with the ends of the ribbon
tangle `T`: one embedded curve for each component of `T`, between the levels except for the ends of
the bands, which are vertical and framed in the direction away from the front. -/
structure IsFramedStrands (γ ν : Fin T.bands ⊕ Fin T.annuli → ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff_curve : ∀ c, ContDiff ℝ ∞ (γ c)
  contDiff_normal : ∀ c, ContDiff ℝ ∞ (ν c)
  periodic : ∀ j, Function.Periodic (γ (.inr j)) 1 ∧ Function.Periodic (ν (.inr j)) 1
  independent : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ c) t, ν c t]
  injective : ∀ c c', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ c t = γ c' t' →
    c = c' ∧ (t = t' ∨ c.isRight = true ∧ |t - t'| = 1)
  height : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
    (γ c t).2.2 ∈ Ioo (0 : ℝ) 1 ∨ c.isLeft = true ∧ ∃ e, t = level e
  ends : ∀ b e, (γ (.inl b) (level e)).2.2 = level (T.endTop b e) ∧
    ∀ᶠ t in 𝓝[Icc 0 1] level e, (γ (.inl b) t).1 = edgeEnd (T.endSlot b e) (T.endUp b e) ∧
      (γ (.inl b) t).2.1 = 0 ∧ ν (.inl b) t = (0, -1, 0)

/-- The component of a ribbon of the diagram. -/
def comp (r : Fin (T.bands + T.annuli)) : Fin T.bands ⊕ Fin T.annuli := finSumFinEquiv.symm r

/-- The ribbon graph of a ribbon tangle: one ribbon for each band and each annulus, and no
coupons. -/
def ribbonGraph : RibbonGraphB where
  ribbons := T.bands + T.annuli
  coupons := 0
  dir _ := false
  annular r := (T.comp r).isRight
  legs c := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

/-- An end of a ribbon of the ribbon graph is free exactly if the ribbon is a band. -/
theorem isFree_iff {b : Fin (T.bands + T.annuli) × Bool} :
    T.ribbonGraph.IsFree b ↔ (T.comp b.1).isRight = false :=
  ⟨fun h => h.1, fun h => ⟨h, fun c => c.elim0⟩⟩

/-- The entry of a row at the end of a band. -/
theorem end_entry (b : Fin T.bands) (e : Bool) :
    ∃ hk : T.endSlot b e < (if T.endTop b e then T.target else T.source).length,
      (if T.endTop b e then T.target else T.source)[T.endSlot b e] =
        (T.label (.inl b), T.endUp b e) := by
  have h := T.slot_spec b e
  unfold endSlot endTop endUp
  rcases hk : T.slot (b, e) with k | k <;> rw [hk] at h
  · exact ⟨k.2, h.1⟩
  · exact ⟨k.2, h.1⟩

/-- A band points downwards at an end exactly if it starts there on the top level or finishes there
on the bottom level. -/
theorem endUp_eq (b : Fin T.bands) (e : Bool) :
    (!T.endUp b e) = ((e == false) == T.endTop b e) := by
  unfold endTop endUp
  rcases hk : T.slot (b, e) with k | k <;> cases e <;> rfl

/-- Every slot is the slot of an end of a band. -/
theorem exists_end (top : Bool) (k : Fin (if top then T.target else T.source).length) :
    ∃ b e, T.endTop b e = top ∧ T.endSlot b e = k := by
  cases top
  · obtain ⟨⟨b, e⟩, h⟩ := T.slot.surjective (.inl k)
    exact ⟨b, e, by simp [endTop, h], by simp [endSlot, h]⟩
  · obtain ⟨⟨b, e⟩, h⟩ := T.slot.surjective (.inr k)
    exact ⟨b, e, by simp [endTop, h], by simp [endSlot, h]⟩

section Chart

variable {T} {A B : Boundary V} {u : ℝ × ℝ → ℝ} (hu : IsChart T.source T.target A B u)
include hu

/-- A chart reads the boundary at each of the two levels. -/
theorem IsChart.level (top : Bool) : IsLevelChart (if top then T.target else T.source)
    (if top then B else A) top u := by
  cases top
  · exact hu.bottom
  · exact hu.top

/-- A chart carries the end of the edge of a band to a point of a boundary. -/
theorem IsChart.exists_point (b : Fin T.bands) (e : Bool) : ∃ y : ℝ,
    ((1 / 2, y), (1, 0), T.label (.inl b), !T.endUp b e) ∈ (if T.endTop b e then B else A).pts ∧
      ∀ᶠ z in 𝓝 (RibbonGraphB.level (T.endTop b e)),
        u (edgeEnd (T.endSlot b e) (T.endUp b e), z) = y := by
  obtain ⟨y, hy, h⟩ := hu.level (T.endTop b e)
  obtain ⟨hk, he⟩ := T.end_entry b e
  refine ⟨y ⟨_, hk⟩, ?_, ?_⟩
  · rw [hy]
    exact ⟨⟨_, hk⟩, by simp only [Fin.getElem_fin, he]⟩
  · have h1 := h ⟨_, hk⟩
    simpa only [Fin.getElem_fin, he] using h1

/-- Every point of a boundary is the image of the end of the edge of a band. -/
theorem IsChart.exists_end_of_point {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}
    (ha : a ∈ (if top then B else A).pts) : ∃ b e, T.endTop b e = top ∧
      a.1 = (1 / 2, u (edgeEnd (T.endSlot b e) (T.endUp b e), RibbonGraphB.level top)) := by
  obtain ⟨y, hy, h⟩ := hu.level top
  rw [hy] at ha
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨b, e, rfl, hk⟩ := T.exists_end top k
  obtain ⟨hk', he⟩ := T.end_entry b e
  refine ⟨b, e, rfl, ?_⟩
  have h1 := (h k).self_of_nhds
  simp only [Fin.getElem_fin, ← hk, he] at h1
  simp only [h1]

end Chart

section Diagram

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {A B : Boundary V}
  {u : ℝ × ℝ → ℝ} {γ ν : Fin T.bands ⊕ Fin T.annuli → ℝ → ℝ × ℝ × ℝ}

/-- The colours of the ribbons of the ribbon graph of a ribbon tangle. -/
def ribbonColouring : T.ribbonGraph.Colouring V := ⟨fun r => T.label (T.comp r), fun c => c.elim0⟩

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
variable {T} in
/-- Near an end the strands are carried to a vertical curve with the framing of the boundary. -/
theorem IsFramedStrands.isVerticalEnd (h : T.IsFramedStrands γ ν)
    (hu : IsChart T.source T.target A B u) (b : Fin T.bands) (e : Bool) {y : ℝ}
    (hy : ∀ᶠ z in 𝓝 (level (T.endTop b e)), u (edgeEnd (T.endSlot b e) (T.endUp b e), z) = y) :
    IsVerticalEnd (fun t => slabMap u (γ (.inl b) t))
      (fun t => fderiv ℝ (slabMap u) (γ (.inl b) t) (ν (.inl b) t)) e (T.endTop b e) (1 / 2, y)
      (1, 0) := by
  have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  obtain ⟨h1, h2⟩ := h.ends b e
  have h3 : ∀ᶠ t in 𝓝[Icc 0 1] level e, slabMap u (γ (.inl b) t) =
      (1 / 2, y, (γ (.inl b) t).2.2) ∧
        fderiv ℝ (slabMap u) (γ (.inl b) t) (ν (.inl b) t) = (1, 0, 0) := by
    have h4 : Filter.Tendsto (fun t => (γ (.inl b) t).2.2) (𝓝[Icc 0 1] level e)
        (𝓝 (level (T.endTop b e))) := by
      rw [← h1]
      exact ((h.contDiff_curve (.inl b)).continuous.snd.snd.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [h2, h4.eventually hy] with t ⟨h5, h6, h7⟩ h8
    refine ⟨?_, ?_⟩
    · rw [slabMap, h5, h6, h8, slabDepth_zero]
    · rw [h7, fderiv_slabMap hu.contDiff, h6]
      exact Prod.ext (by simp) (Prod.ext (map_zero _) rfl)
  have h5 := h3.self_of_nhdsWithin he
  refine ⟨h5.1.trans (by rw [h1]), h5.2, ?_⟩
  filter_upwards [h3] with t ht
  simp only [ht.1, ht.2, h5.2, and_self]

/-- **The ribbon diagram of framed strands** with the ends of a ribbon tangle, in a chart of the
slab. -/
def diagram (hu : IsChart T.source T.target A B u) (h : T.IsFramedStrands γ ν) : Diagram A B where
  graph := T.ribbonGraph
  colouring := T.ribbonColouring
  strand r t := slabMap u (γ (T.comp r) t)
  framing r t := fderiv ℝ (slabMap u) (γ (T.comp r) t) (ν (T.comp r) t)
  plaque c := c.elim0
  boundary_covered := by
    intro top a ha
    obtain ⟨b, e, rfl, h1⟩ := hu.exists_end_of_point ha
    refine ⟨(finSumFinEquiv (.inl b), e), T.isFree_iff.2 (by simp [comp]), ?_⟩
    obtain ⟨y, -, hy⟩ := hu.exists_point b e
    have h2 := (h.isVerticalEnd hu b e hy).1
    simp only [comp, Equiv.symm_apply_apply] at h2 ⊢
    rw [h2, h1, hy.self_of_nhds]
  plaque_upward c := c.elim0
  strand_contDiff r := (contDiff_slabMap hu.contDiff).comp (h.contDiff_curve _)
  framing_contDiff r := (((contDiff_slabMap hu.contDiff).fderiv_right (m := ∞) (by simp)).comp
    (h.contDiff_curve _)).clm_apply (h.contDiff_normal _)
  plaque_contDiff c := c.elim0
  framing_independent r t ht := by
    have h1 : deriv (fun t => slabMap u (γ (T.comp r) t)) t =
        fderiv ℝ (slabMap u) (γ (T.comp r) t) (deriv (γ (T.comp r)) t) :=
      ((((contDiff_slabMap hu.contDiff).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
        (((h.contDiff_curve _).differentiable (by simp)) t).hasDerivAt).deriv
    rw [h1]
    exact linearIndependent_pair_map (hu.injective_fderiv_slabMap _) (h.independent _ t ht)
  plaque_immersion c := c.elim0
  annular_periodic r hr := by
    obtain ⟨j, hj⟩ : ∃ j, T.comp r = .inr j := Sum.isRight_iff.1 hr
    rw [hj]
    exact ⟨fun t => by simp only [(h.periodic j).1 t],
      fun t => by simp only [(h.periodic j).1 t, (h.periodic j).2 t]⟩
  strand_injective r r' t t' ht ht' he := by
    obtain ⟨h1, h2⟩ := h.injective _ _ t ht t' ht' (hu.slabMap_injective he)
    exact ⟨finSumFinEquiv.symm.injective h1, h2⟩
  plaque_injective c := c.elim0
  strand_plaque _ c := c.elim0
  legs_attached c := c.elim0
  strand_mem_openCube r t ht hf := by
    refine hu.slabMap_mem ((h.height (T.comp r) t ht).resolve_right ?_)
    rintro ⟨h1, e, rfl⟩
    exact hf e (T.isFree_iff.2 (by simpa using h1)) rfl
  plaque_mem_openCube c := c.elim0
  free_end := by
    rintro ⟨r, e⟩ hb
    obtain ⟨b, hb⟩ : ∃ b, T.comp r = .inl b :=
      Sum.isLeft_iff.1 (by simpa using T.isFree_iff.1 hb)
    obtain ⟨y, hy, hy'⟩ := hu.exists_point b e
    refine ⟨T.endTop b e, _, hy, by simp only [ribbonColouring, hb], T.endUp_eq b e, ?_⟩
    simp only [hb]
    exact h.isVerticalEnd hu b e hy'

end Diagram

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

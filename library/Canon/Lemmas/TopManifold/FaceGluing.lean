/-
Charts of the ball with prescribed values on the sphere, and charts glued along a common face.
-/
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.Lemmas.TopManifold.HalfSpaceChart
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Gluing boundary charts along faces

A boundary chart of a surface in the closed unit ball of `ℝ⁴` can be changed, without touching
its normal coordinate, so that it takes prescribed values on the unit sphere.  Two charts of two
closed pieces that take the same values on the common face glue to a chart of their union.

## Main results

* `TopManifold.halfSplit`, `TopManifold.fullSplit`: the coordinate of index `0` split off.
* `TopManifold.exists_glued_openPartialHomeomorph`,
  `TopManifold.exists_glued_openPartialHomeomorph_of_eqOn`: gluing along a face.
* `TopManifold.exists_chart_of_face`: prescribed values on the sphere.

This file contains lemmas and auxiliary definitions for them only.
-/

open Set Metric Topology
open scoped NNReal

noncomputable section

namespace TopManifold

/-- The plane of the first coordinate in `ℝ³`, read as a predicate. -/
def OnAxis (u : Fin 3 → ℝ) : Prop := u 1 = 0 ∧ u 2 = 0

/-- `ℝ⁴` with the coordinate of index `0` split off. -/
def fullSplit : EuclideanSpace ℝ (Fin 4) ≃ₜ ℝ × (Fin 3 → ℝ) where
  toFun y := (y 0, fun i => y i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.1 p.2)
  left_inv y := PiLp.ext fun i => Fin.cases (by simp) (by simp) i
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    Fin.cases (by simpa using continuous_fst)
      (fun j => by simpa [Function.comp_def] using (continuous_apply j).comp continuous_snd) i)

/-- The closed half-space of `ℝ⁴` with the coordinate of index `0` split off. -/
def halfSplit : EuclideanHalfSpace 4 ≃ₜ ℝ≥0 × (Fin 3 → ℝ) where
  toFun y := (⟨(fullSplit y.1).1, y.2⟩, (fullSplit y.1).2)
  invFun p := ⟨fullSplit.symm ((p.1 : ℝ), p.2), by
    show (0 : ℝ) ≤ WithLp.ofLp (fullSplit.symm ((p.1 : ℝ), p.2)) 0
    exact le_of_le_of_eq p.1.2 (by simp [fullSplit])⟩
  left_inv y := Subtype.ext (fullSplit.symm_apply_apply y.1)
  right_inv p := Prod.ext (Subtype.ext (by simp [fullSplit])) (by simp [fullSplit])
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The model plane in split coordinates. -/
theorem mem_coordPlane_iff_onAxis (y : EuclideanSpace ℝ (Fin 4)) :
    y ∈ coordPlane 4 2 ↔ OnAxis (fullSplit y).2 :=
  ⟨fun h => ⟨h 2 le_rfl, h 3 (by decide)⟩, fun h i hi => by
    fin_cases i <;> simp at hi <;> first | exact h.1 | exact h.2⟩

section Glue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A₁ A₂ : Set X} {B₁ B₂ : Set Y}

/-- **Gluing along a face.**  Two charts of two closed pieces with the same domain on the common
face and the same values there, that respect the pieces, glue to one chart. -/
theorem exists_glued_openPartialHomeomorph [Nonempty X] [Nonempty Y]
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hA : A₁ ∪ A₂ = univ)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB : B₁ ∪ B₂ = univ)
    (p₁ : OpenPartialHomeomorph A₁ B₁) (p₂ : OpenPartialHomeomorph A₂ B₂)
    (hsrc : ∀ (a : A₁) (b : A₂), a.1 = b.1 → (a ∈ p₁.source ↔ b ∈ p₂.source))
    (hval : ∀ (a : A₁) (b : A₂), a.1 = b.1 → a ∈ p₁.source → (p₁ a).1 = (p₂ b).1)
    (h₁ : ∀ a ∈ p₁.source, (p₁ a).1 ∈ B₂ → a.1 ∈ A₂)
    (h₂ : ∀ b ∈ p₂.source, (p₂ b).1 ∈ B₁ → b.1 ∈ A₁) :
    ∃ Φ : OpenPartialHomeomorph X Y,
      Φ.source = Subtype.val '' p₁.source ∪ Subtype.val '' p₂.source ∧
      (∀ a ∈ p₁.source, Φ a.1 = (p₁ a).1) ∧ ∀ b ∈ p₂.source, Φ b.1 = (p₂ b).1 := by
  classical
  set U : Set X := Subtype.val '' p₁.source ∪ Subtype.val '' p₂.source with hU
  set V : Set Y := Subtype.val '' p₁.target ∪ Subtype.val '' p₂.target with hV
  set f : X → Y := fun x =>
    if h : x ∈ A₁ then (p₁ ⟨x, h⟩).1
    else (p₂ ⟨x, ((hA.symm ▸ mem_univ x : x ∈ A₁ ∪ A₂)).resolve_left h⟩).1 with hf
  set g : Y → X := fun y =>
    if h : y ∈ B₁ then (p₁.symm ⟨y, h⟩).1
    else (p₂.symm ⟨y, ((hB.symm ▸ mem_univ y : y ∈ B₁ ∪ B₂)).resolve_left h⟩).1 with hg
  have f₁ : ∀ a ∈ p₁.source, f a.1 = (p₁ a).1 := fun a _ => by simp [hf, a.2]
  have f₂ : ∀ b ∈ p₂.source, f b.1 = (p₂ b).1 := fun b hb => by
    by_cases h : b.1 ∈ A₁
    · simp only [hf, dif_pos h]
      exact hval ⟨b.1, h⟩ b rfl ((hsrc ⟨b.1, h⟩ b rfl).2 hb)
    · simp [hf, h]
  have hV₁ : ∀ y : B₁, y.1 ∈ V → y ∈ p₁.target := fun y hy => by
    rcases hy with ⟨y', hy', he⟩ | ⟨z, hz, he⟩
    · exact Subtype.ext he ▸ hy'
    · have hm : (p₂ (p₂.symm z)).1 ∈ B₁ := by rw [p₂.right_inv hz, he]; exact y.2
      have ha := h₂ _ (p₂.map_target hz) hm
      have has := (hsrc ⟨_, ha⟩ _ rfl).2 (p₂.map_target hz)
      have hv := hval ⟨_, ha⟩ _ rfl has
      rw [p₂.right_inv hz, he] at hv
      exact Subtype.ext hv ▸ p₁.map_source has
  have hV₂ : ∀ y : B₂, y.1 ∈ V → y ∈ p₂.target := fun y hy => by
    rcases hy with ⟨z, hz, he⟩ | ⟨y', hy', he⟩
    · have hm : (p₁ (p₁.symm z)).1 ∈ B₂ := by rw [p₁.right_inv hz, he]; exact y.2
      have hb := h₁ _ (p₁.map_target hz) hm
      have hv := hval _ ⟨_, hb⟩ rfl (p₁.map_target hz)
      rw [p₁.right_inv hz, he] at hv
      exact Subtype.ext hv.symm ▸
        p₂.map_source ((hsrc _ ⟨_, hb⟩ rfl).1 (p₁.map_target hz))
    · exact Subtype.ext he ▸ hy'
  have g₁ : ∀ y ∈ p₁.target, g y.1 = (p₁.symm y).1 := fun y _ => by simp [hg, y.2]
  have g₂ : ∀ y ∈ p₂.target, g y.1 = (p₂.symm y).1 := fun y hy => by
    by_cases h : y.1 ∈ B₁
    · simp only [hg, dif_pos h]
      have ht := hV₁ ⟨y.1, h⟩ (Or.inr ⟨y, hy, rfl⟩)
      have hb : (p₁.symm ⟨y.1, h⟩).1 ∈ A₂ := h₁ _ (p₁.map_target ht) (by
        rw [p₁.right_inv ht]; exact y.2)
      have hv := hval _ ⟨_, hb⟩ rfl (p₁.map_target ht)
      rw [p₁.right_inv ht] at hv
      have hbs := (hsrc _ ⟨_, hb⟩ rfl).1 (p₁.map_target ht)
      exact congrArg Subtype.val
        ((p₂.left_inv hbs).symm.trans (congrArg p₂.symm (Subtype.ext hv.symm)))
    · simp [hg, h]
  have hUo : IsOpen U := by
    have : U = (Subtype.val '' p₁.sourceᶜ ∪ Subtype.val '' p₂.sourceᶜ)ᶜ := by
      ext x
      simp only [hU, mem_union, mem_compl_iff, not_or]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ⟨fun ⟨a', ha', e⟩ => ha' (Subtype.ext e ▸ ha),
            fun ⟨b, hb, e⟩ => hb ((hsrc a b e.symm).1 ha)⟩
        · exact ⟨fun ⟨a, ha, e⟩ => ha ((hsrc a b e).2 hb),
            fun ⟨b', hb', e⟩ => hb' (Subtype.ext e ▸ hb)⟩
      · rintro ⟨h, h'⟩
        rcases (hA.symm ▸ mem_univ x : x ∈ A₁ ∪ A₂) with hx | hx
        · exact Or.inl ⟨⟨x, hx⟩, by_contra fun hn => h ⟨_, hn, rfl⟩, rfl⟩
        · exact Or.inr ⟨⟨x, hx⟩, by_contra fun hn => h' ⟨_, hn, rfl⟩, rfl⟩
    rw [this]
    exact ((hA₁.isClosedEmbedding_subtypeVal.isClosedMap _ p₁.open_source.isClosed_compl).union
      (hA₂.isClosedEmbedding_subtypeVal.isClosedMap _ p₂.open_source.isClosed_compl)).isOpen_compl
  have hVo : IsOpen V := by
    have : V = (Subtype.val '' p₁.targetᶜ ∪ Subtype.val '' p₂.targetᶜ)ᶜ := by
      ext y
      simp only [mem_compl_iff, mem_union, not_or]
      constructor
      · intro hy
        exact ⟨fun ⟨a, ha, e⟩ => ha (hV₁ a (e.symm ▸ hy)),
          fun ⟨b, hb, e⟩ => hb (hV₂ b (e.symm ▸ hy))⟩
      · rintro ⟨h, h'⟩
        rcases (hB.symm ▸ mem_univ y : y ∈ B₁ ∪ B₂) with hy | hy
        · exact Or.inl ⟨⟨y, hy⟩, by_contra fun hn => h ⟨_, hn, rfl⟩, rfl⟩
        · exact Or.inr ⟨⟨y, hy⟩, by_contra fun hn => h' ⟨_, hn, rfl⟩, rfl⟩
    rw [this]
    exact ((hB₁.isClosedEmbedding_subtypeVal.isClosedMap _ p₁.open_target.isClosed_compl).union
      (hB₂.isClosedEmbedding_subtypeVal.isClosedMap _ p₂.open_target.isClosed_compl)).isOpen_compl
  have hfc : ContinuousOn f U := by
    intro x hx
    have hc₁ : ContinuousWithinAt f (U ∩ A₁) x := by
      by_cases h : x ∈ A₁
      · have hs : (⟨x, h⟩ : A₁) ∈ p₁.source := by
          rcases hx with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
          · exact (Subtype.ext e : a = ⟨x, h⟩) ▸ ha
          · exact (hsrc ⟨x, h⟩ b e.symm).2 hb
        refine ContinuousWithinAt.mono ?_ inter_subset_right
        rw [continuousWithinAt_iff_continuousAt_domRestrict _ h]
        exact ((continuous_subtype_val.continuousAt.comp (p₁.continuousAt hs))).congr
          (Filter.Eventually.of_forall fun a => by simp [hf, a.2])
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hA₁.closure_subset_iff.2 inter_subset_right hc)
    have hc₂ : ContinuousWithinAt f (U ∩ A₂) x := by
      by_cases h : x ∈ A₂
      · have hs : (⟨x, h⟩ : A₂) ∈ p₂.source := by
          rcases hx with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
          · exact (hsrc a ⟨x, h⟩ e).1 ha
          · exact (Subtype.ext e : b = ⟨x, h⟩) ▸ hb
        refine ContinuousWithinAt.mono ?_ inter_subset_right
        rw [continuousWithinAt_iff_continuousAt_domRestrict _ h]
        exact ((continuous_subtype_val.continuousAt.comp (p₂.continuousAt hs))).congr
          (Filter.eventually_of_mem (p₂.open_source.mem_nhds hs) fun b hb => (f₂ b hb).symm)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hA₂.closure_subset_iff.2 inter_subset_right hc)
    have := hc₁.union hc₂
    rwa [← inter_union_distrib_left, hA, inter_univ] at this
  have hgc : ContinuousOn g V := by
    intro y hy
    have hc₁ : ContinuousWithinAt g (V ∩ B₁) y := by
      by_cases h : y ∈ B₁
      · refine ContinuousWithinAt.mono ?_ inter_subset_right
        rw [continuousWithinAt_iff_continuousAt_domRestrict _ h]
        exact ((continuous_subtype_val.continuousAt.comp
          (p₁.symm.continuousAt (hV₁ ⟨y, h⟩ hy)))).congr
          (Filter.Eventually.of_forall fun a => by simp [hg, a.2])
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hB₁.closure_subset_iff.2 inter_subset_right hc)
    have hc₂ : ContinuousWithinAt g (V ∩ B₂) y := by
      by_cases h : y ∈ B₂
      · refine ContinuousWithinAt.mono ?_ inter_subset_right
        rw [continuousWithinAt_iff_continuousAt_domRestrict _ h]
        exact ((continuous_subtype_val.continuousAt.comp
          (p₂.symm.continuousAt (hV₂ ⟨y, h⟩ hy)))).congr
          (Filter.eventually_of_mem (p₂.open_target.mem_nhds (hV₂ ⟨y, h⟩ hy))
            fun b hb => (g₂ b hb).symm)
      · exact continuousWithinAt_of_notMem_closure fun hc =>
          h (hB₂.closure_subset_iff.2 inter_subset_right hc)
    have := hc₁.union hc₂
    rwa [← inter_union_distrib_left, hB, inter_univ] at this
  refine ⟨{ toFun := f
            invFun := g
            source := U
            target := V
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := hUo
            open_target := hVo
            continuousOn_toFun := hfc
            continuousOn_invFun := hgc }, rfl, f₁, f₂⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [f₁ a ha]; exact Or.inl ⟨_, p₁.map_source ha, rfl⟩
    · rw [f₂ b hb]; exact Or.inr ⟨_, p₂.map_source hb, rfl⟩
  · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [g₁ y hy]; exact Or.inl ⟨_, p₁.map_target hy, rfl⟩
    · rw [g₂ y hy]; exact Or.inr ⟨_, p₂.map_target hy, rfl⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · rw [f₁ a ha, g₁ _ (p₁.map_source ha), p₁.left_inv ha]
    · rw [f₂ b hb, g₂ _ (p₂.map_source hb), p₂.left_inv hb]
  · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [g₁ y hy, f₁ _ (p₁.map_target hy), p₁.right_inv hy]
    · rw [g₂ y hy, f₂ _ (p₂.map_target hy), p₂.right_inv hy]

/-- Two charts of two closed pieces with the same values on the common part of their domains glue
to a chart, defined where each of them is. -/
theorem exists_glued_openPartialHomeomorph_of_eqOn [Nonempty X] [Nonempty Y]
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂) (hA : A₁ ∪ A₂ = univ)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (hB : B₁ ∪ B₂ = univ)
    (p₁ : OpenPartialHomeomorph A₁ B₁) (p₂ : OpenPartialHomeomorph A₂ B₂)
    (hval : ∀ (a : A₁) (b : A₂), a.1 = b.1 → a ∈ p₁.source → b ∈ p₂.source →
      (p₁ a).1 = (p₂ b).1)
    (h₁ : ∀ a ∈ p₁.source, (p₁ a).1 ∈ B₂ → a.1 ∈ A₂)
    (h₂ : ∀ b ∈ p₂.source, (p₂ b).1 ∈ B₁ → b.1 ∈ A₁) :
    ∃ Φ : OpenPartialHomeomorph X Y,
      (∀ x, x ∈ Φ.source ↔ (∀ h : x ∈ A₁, (⟨x, h⟩ : A₁) ∈ p₁.source) ∧
        ∀ h : x ∈ A₂, (⟨x, h⟩ : A₂) ∈ p₂.source) ∧
      (∀ (a : A₁), a.1 ∈ Φ.source → Φ a.1 = (p₁ a).1) ∧
        ∀ (b : A₂), b.1 ∈ Φ.source → Φ b.1 = (p₂ b).1 := by
  set O₁ : Set A₁ := (Subtype.val ⁻¹' (Subtype.val '' p₂.sourceᶜ))ᶜ
  set O₂ : Set A₂ := (Subtype.val ⁻¹' (Subtype.val '' p₁.sourceᶜ))ᶜ
  have hO₁ : IsOpen O₁ := ((hA₂.isClosedEmbedding_subtypeVal.isClosedMap _
    p₂.open_source.isClosed_compl).preimage continuous_subtype_val).isOpen_compl
  have hO₂ : IsOpen O₂ := ((hA₁.isClosedEmbedding_subtypeVal.isClosedMap _
    p₁.open_source.isClosed_compl).preimage continuous_subtype_val).isOpen_compl
  have m₁ : ∀ a : A₁, a ∈ O₁ ↔ ∀ h : a.1 ∈ A₂, (⟨a.1, h⟩ : A₂) ∈ p₂.source := fun a =>
    ⟨fun ha h => by_contra fun hn => ha ⟨_, hn, rfl⟩,
      fun hall ⟨b, hb, e⟩ => hb ((Subtype.ext e : b = ⟨a.1, e ▸ b.2⟩) ▸ hall _)⟩
  have m₂ : ∀ b : A₂, b ∈ O₂ ↔ ∀ h : b.1 ∈ A₁, (⟨b.1, h⟩ : A₁) ∈ p₁.source := fun b =>
    ⟨fun hb h => by_contra fun hn => hb ⟨_, hn, rfl⟩,
      fun hall ⟨a, ha, e⟩ => ha ((Subtype.ext e : a = ⟨b.1, e ▸ a.2⟩) ▸ hall _)⟩
  obtain ⟨Φ, hs, hΦ₁, hΦ₂⟩ := exists_glued_openPartialHomeomorph hA₁ hA₂ hA hB₁ hB₂ hB
    (p₁.restrOpen O₁ hO₁) (p₂.restrOpen O₂ hO₂)
    (fun a b e => by
      have ea : (⟨b.1, e ▸ a.2⟩ : A₁) = a := Subtype.ext e.symm
      have eb : (⟨a.1, e.symm ▸ b.2⟩ : A₂) = b := Subtype.ext e
      constructor
      · intro ha
        exact ⟨eb ▸ (m₁ a).1 ha.2 _, (m₂ b).2 fun _ => ea.symm ▸ ha.1⟩
      · intro hb
        exact ⟨ea ▸ (m₂ b).1 hb.2 _, (m₁ a).2 fun _ => eb.symm ▸ hb.1⟩)
    (fun a b e ha => hval a b e ha.1
      ((Subtype.ext e : (⟨a.1, e.symm ▸ b.2⟩ : A₂) = b) ▸ (m₁ a).1 ha.2 _))
    (fun a ha => h₁ a ha.1) (fun b hb => h₂ b hb.1)
  have hiff : ∀ x, x ∈ Φ.source ↔ (∀ h : x ∈ A₁, (⟨x, h⟩ : A₁) ∈ p₁.source) ∧
      ∀ h : x ∈ A₂, (⟨x, h⟩ : A₂) ∈ p₂.source := fun x => by
    rw [hs]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨fun _ => ha.1, (m₁ a).1 ha.2⟩
      · exact ⟨(m₂ b).1 hb.2, fun _ => hb.1⟩
    · rintro ⟨h, h'⟩
      rcases (hA.symm ▸ mem_univ x : x ∈ A₁ ∪ A₂) with hx | hx
      · exact Or.inl ⟨⟨x, hx⟩, ⟨h hx, (m₁ _).2 h'⟩, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, ⟨h' hx, (m₂ _).2 h⟩, rfl⟩
  exact ⟨Φ, hiff, fun a ha => hΦ₁ a ⟨((hiff _).1 ha).1 a.2, (m₁ a).2 ((hiff _).1 ha).2⟩,
    fun b hb => hΦ₂ b ⟨((hiff _).1 hb).2 b.2, (m₂ b).2 ((hiff _).1 hb).1⟩⟩

end Glue

/-- **Prescribed values on the sphere.**  Near a boundary point of a surface of the closed ball
there is a chart that flattens the surface and takes the values of a given chart `χ` of the
sphere on it, if `χ` flattens the boundary of the surface. -/
theorem exists_chart_of_face {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : HasBoundaryChartAt 4 2 D (inclusion sphere_subset_closedBall q))
    (χ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Fin 3 → ℝ))
    (hχq : q ∈ χ.source)
    (hχ : ∀ s ∈ χ.source, inclusion sphere_subset_closedBall s ∈ D ↔ OnAxis (χ s)) :
    ∃ e : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ℝ≥0 × (Fin 3 → ℝ)),
      inclusion sphere_subset_closedBall q ∈ e.source ∧
      (∀ x ∈ e.source, x ∈ D ↔ OnAxis (e x).2) ∧
      (∀ x ∈ e.source, (e x).1 = 0 ↔ ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1) ∧
      ∀ s, inclusion sphere_subset_closedBall s ∈ e.source →
        s ∈ χ.source ∧ e (inclusion sphere_subset_closedBall s) = (0, χ s) := by
  classical
  obtain ⟨-, Φ₀, hqs, hq0, hD⟩ := hq
  set Φ := Φ₀.transHomeomorph halfSplit
  have hD' : ∀ x ∈ Φ.source, x ∈ D ↔ OnAxis (Φ x).2 := fun x hx => by
    show x ∈ D ↔ OnAxis (fullSplit (Φ₀ x).1).2
    rw [← mem_coordPlane_iff_onAxis]
    constructor
    · exact fun h => ((Set.ext_iff.1 hD _).1 ⟨x, ⟨hx, h⟩, rfl⟩).2
    · intro h
      obtain ⟨x', ⟨hx', hx'D⟩, he⟩ := (Set.ext_iff.1 hD _).2 ⟨Φ₀.map_source hx, h⟩
      rwa [← Φ₀.injOn hx' hx he]
  have hface : ∀ x ∈ Φ.source, (Φ x).1 = 0 ↔ ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun x hx => by
    have h := mem_boundary_iff_of_mem_source Φ₀ hx
    rw [boundary_closedBall] at h
    exact ⟨fun e => h.2 (congrArg NNReal.toReal e), fun e => NNReal.eq (h.1 e)⟩
  set ι := inclusion (sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (ε := 1))
  have hι : Continuous ι := continuous_inclusion _
  set back : (Fin 3 → ℝ) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    if h : ‖((Φ.symm (0, u)) : EuclideanSpace ℝ (Fin 4))‖ = 1
    then ⟨_, mem_sphere_zero_iff_norm.2 h⟩ else q with hback
  have hbackι : ∀ u, (0, u) ∈ Φ.target → ι (back u) = Φ.symm (0, u) := fun u hu => by
    have h := (hface _ (Φ.map_target hu)).1 (by rw [Φ.right_inv hu])
    simp only [hback, dif_pos h]
    rfl
  let φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Fin 3 → ℝ) :=
    { toFun := fun s => (Φ (ι s)).2
      invFun := back
      source := ι ⁻¹' Φ.source
      target := (fun u => ((0 : ℝ≥0), u)) ⁻¹' Φ.target
      map_source' := fun s hs => by
        have h : Φ (ι s) = (0, (Φ (ι s)).2) :=
          Prod.ext ((hface _ hs).2 (mem_sphere_zero_iff_norm.1 s.2)) rfl
        show (0, (Φ (ι s)).2) ∈ Φ.target
        exact h ▸ Φ.map_source hs
      map_target' := fun u hu => by
        show ι (back u) ∈ Φ.source
        exact (hbackι u hu).symm ▸ Φ.map_target hu
      left_inv' := fun s hs => by
        have h : Φ (ι s) = (0, (Φ (ι s)).2) :=
          Prod.ext ((hface _ hs).2 (mem_sphere_zero_iff_norm.1 s.2)) rfl
        have ht : (0, (Φ (ι s)).2) ∈ Φ.target := h ▸ Φ.map_source hs
        refine inclusion_injective sphere_subset_closedBall ?_
        show ι (back _) = ι s
        rw [hbackι _ ht, ← h, Φ.left_inv hs]
      right_inv' := fun u hu => by
        show (Φ (ι (back u))).2 = u
        rw [hbackι u hu, Φ.right_inv hu]
      open_source := Φ.open_source.preimage hι
      open_target := Φ.open_target.preimage (by fun_prop)
      continuousOn_toFun :=
        continuous_snd.comp_continuousOn (Φ.continuousOn.comp hι.continuousOn fun s hs => hs)
      continuousOn_invFun := by
        rw [(IsEmbedding.inclusion
          (sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4)))
            (ε := 1))).isInducing.continuousOn_iff]
        have hc : ContinuousOn (fun u => Φ.symm (0, u)) ((fun u => ((0 : ℝ≥0), u)) ⁻¹' Φ.target) :=
          Φ.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) fun u hu => hu
        exact hc.congr fun u hu => hbackι u hu }
  set τ := φ.symm.trans χ
  set e := Φ.trans ((OpenPartialHomeomorph.refl ℝ≥0).prod τ) with he
  have hes : ∀ x ∈ e.source, x ∈ Φ.source ∧ (Φ x).2 ∈ φ.target ∧ back (Φ x).2 ∈ χ.source :=
    fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩
  refine ⟨e, ⟨hqs, trivial, ?_⟩, fun x hx => ?_, fun x hx => hface x (hes x hx).1,
    fun s hs => ?_⟩
  · have hqι : Φ (ι q) = (0, (Φ (ι q)).2) :=
      Prod.ext ((hface _ hqs).2 (mem_sphere_zero_iff_norm.1 q.2)) rfl
    have ht : (Φ (ι q)).2 ∈ φ.target := φ.map_source hqs
    refine ⟨ht, ?_⟩
    show φ.symm (φ q) ∈ χ.source
    rwa [φ.left_inv hqs]
  · obtain ⟨hxs, ht, hb⟩ := hes x hx
    rw [hD' x hxs]
    show _ ↔ OnAxis (χ (back (Φ x).2))
    have hu : (0, (Φ x).2) ∈ Φ.target := ht
    have hs' : ι (back (Φ x).2) ∈ Φ.source := (hbackι _ hu).symm ▸ Φ.map_target hu
    rw [← hχ _ hb, hD' _ hs', hbackι _ hu, Φ.right_inv hu]
  · obtain ⟨hss, -, hb⟩ := hes _ hs
    have hsφ : φ.symm (φ s) = s := φ.left_inv hss
    refine ⟨hsφ ▸ hb, Prod.ext ((hface _ hss).2 (mem_sphere_zero_iff_norm.1 s.2)) ?_⟩
    show χ (φ.symm (φ s)) = χ s
    rw [hsφ]

end TopManifold

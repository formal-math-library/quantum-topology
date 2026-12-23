/-
The core of an embedded annulus is determined up to homotopy and reversal.
-/
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Cores of an embedded annulus

The closed annulus is `Circle × [-1, 1]` and its core is the circle `z ↦ (z, 0)`.  If two
injective continuous maps of the annulus into a Hausdorff space have the same image, then their
cores are homotopic as maps of the circle, possibly after reversing one of them.  So an embedded
annulus, given only as a set, determines its core curve up to free homotopy and orientation.

## Main definitions and results

* `Circle.invMap`: inversion `z ↦ z⁻¹` of the circle, which reverses loops.
* `Circle.homotopic_of_degree_eq`: self-maps of the circle with the same degree are homotopic.
* `AnnulusCore.core`, `AnnulusCore.proj`: the core of the annulus and the projection to the circle.
* `AnnulusCore.homotopic_or_homotopic_inv`: the statement above.
-/

open unitInterval

namespace Circle

/-- Inversion of the circle, `z ↦ z⁻¹`, as a continuous map.  Composing a loop with it reverses
the loop. -/
noncomputable def invMap : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩

@[simp]
theorem invMap_apply (z : Circle) : invMap z = z⁻¹ := rfl

/-- Two continuous self-maps of the circle with the same degree are homotopic. -/
theorem homotopic_of_degree_eq {f g : C(Circle, Circle)} (h : degree f = degree g) :
    f.Homotopic g := by
  have hq : degree ⟨fun z => f z ^ (1 : ℤ) * g z ^ (-1 : ℤ),
      ((continuous_zpow 1).comp f.continuous).mul ((continuous_zpow (-1)).comp g.continuous)⟩ =
      0 := by
    rw [degree_zpow_mul_zpow, h]
    ring
  obtain ⟨φ, hφ⟩ := exists_eq_exp_comp_of_degree_eq_zero hq
  have hφ' : ∀ z, f z = g z * Circle.exp (φ z) := fun z => by
    rw [← hφ z]
    simp
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => g p.2 * Circle.exp (p.1 * φ p.2), ?_⟩,
    fun z => ?_, fun z => ?_⟩⟩
  · fun_prop
  · simp
  · simp [hφ']

end Circle

namespace AnnulusCore

/-- The core of the annulus `Circle × [-1, 1]`: the circle `z ↦ (z, 0)`. -/
noncomputable def core : C(Circle, Circle × Set.Icc (-1 : ℝ) 1) :=
  ⟨fun z => (z, ⟨0, by norm_num⟩), by fun_prop⟩

/-- The projection of the annulus `Circle × [-1, 1]` to the circle. -/
noncomputable def proj : C(Circle × Set.Icc (-1 : ℝ) 1, Circle) := ContinuousMap.fst

@[simp]
theorem core_apply (z : Circle) : core z = (z, ⟨0, by norm_num⟩) := rfl

@[simp]
theorem proj_apply (p : Circle × Set.Icc (-1 : ℝ) 1) : proj p = p.1 := rfl

/-- Projecting the core gives the identity of the circle. -/
theorem proj_comp_core : proj.comp core = ContinuousMap.id Circle := rfl

/-- The annulus retracts onto its core: the map `(z, t) ↦ (z, 0)` is homotopic to the
identity. -/
theorem core_comp_proj_homotopic :
    (core.comp proj).Homotopic (ContinuousMap.id (Circle × Set.Icc (-1 : ℝ) 1)) := by
  refine ⟨⟨⟨fun p => (p.2.1, ⟨(p.1 : ℝ) * (p.2.2 : ℝ), ?_⟩), ?_⟩, fun p => ?_, fun p => ?_⟩⟩
  · have h1 := p.1.2
    have h2 := p.2.2.2
    constructor
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
  · fun_prop
  · simp [core, proj]
  · simp

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- For two injective continuous maps of the annulus with the same image, the second followed by
the inverse of the first is a continuous self-map of the annulus. -/
theorem exists_transition (β β' : C(Circle × Set.Icc (-1 : ℝ) 1, X))
    (hβ' : Function.Injective β') (hr : Set.range β ⊆ Set.range β') :
    ∃ h : C(Circle × Set.Icc (-1 : ℝ) 1, Circle × Set.Icc (-1 : ℝ) 1), ∀ a, β' (h a) = β a := by
  have hemb : Topology.IsEmbedding β' := (β'.continuous.isClosedEmbedding hβ').isEmbedding
  let e := hemb.toHomeomorph
  have hmem : ∀ a, β a ∈ Set.range β' := fun a => hr (Set.mem_range_self a)
  refine ⟨⟨fun a => e.symm ⟨β a, hmem a⟩, ?_⟩, fun a => ?_⟩
  · exact e.symm.continuous.comp (β.continuous.subtype_mk hmem)
  · have := e.apply_symm_apply ⟨β a, hmem a⟩
    exact congrArg Subtype.val this

/-- **The core of an embedded annulus is determined up to homotopy and reversal.**  If two
injective continuous maps `β`, `β'` of the annulus `Circle × [-1, 1]` into a Hausdorff space have
the same image, then the core of `β` is homotopic either to the core of `β'` or to the core of
`β'` run backwards. -/
theorem homotopic_or_homotopic_inv (β β' : C(Circle × Set.Icc (-1 : ℝ) 1, X))
    (hβ : Function.Injective β) (hβ' : Function.Injective β')
    (hr : Set.range β = Set.range β') :
    (β.comp core).Homotopic (β'.comp core) ∨
      (β.comp core).Homotopic ((β'.comp core).comp Circle.invMap) := by
  obtain ⟨h, hh⟩ := exists_transition β β' hβ' hr.le
  obtain ⟨h', hh'⟩ := exists_transition β' β hβ hr.ge
  have hh'h : h'.comp h = ContinuousMap.id _ := by
    ext1 a
    apply hβ
    simp [hh', hh]
  -- the two circle maps induced on the cores
  set u : C(Circle, Circle) := proj.comp (h.comp core) with hu
  set u' : C(Circle, Circle) := proj.comp (h'.comp core) with hu'
  have h1 : (u'.comp u).Homotopic (ContinuousMap.id Circle) := by
    have e1 : u'.comp u = (proj.comp h').comp ((core.comp proj).comp (h.comp core)) := rfl
    have e2 : ContinuousMap.id Circle =
        (proj.comp h').comp ((ContinuousMap.id _).comp (h.comp core)) := by
      rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc h',
        hh'h, ContinuousMap.id_comp, proj_comp_core]
    rw [e1, e2]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _)
      (ContinuousMap.Homotopic.comp core_comp_proj_homotopic (ContinuousMap.Homotopic.refl _))
  have hdeg : Circle.degree u' * Circle.degree u = 1 := by
    rw [← Circle.degree_comp, Circle.degree_eq_of_homotopic h1, Circle.degree_id]
  -- the core of `β` is the core of `β'` followed by `u`, up to homotopy
  have h2 : (h.comp core).Homotopic (core.comp u) := by
    have e1 : h.comp core = (ContinuousMap.id _).comp (h.comp core) := by
      rw [ContinuousMap.id_comp]
    have e2 : core.comp u = (core.comp proj).comp (h.comp core) := rfl
    rw [e1, e2]
    exact ContinuousMap.Homotopic.comp core_comp_proj_homotopic.symm
      (ContinuousMap.Homotopic.refl _)
  have h3 : β.comp core = β'.comp (h.comp core) := by
    ext1 z
    simp [hh]
  have h4 : (β.comp core).Homotopic ((β'.comp core).comp u) := by
    rw [h3, ContinuousMap.comp_assoc]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdeg with hd | hd
  · left
    have h5 : u.Homotopic (ContinuousMap.id Circle) :=
      Circle.homotopic_of_degree_eq (by rw [hd.2, Circle.degree_id])
    have := h4.trans (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h5)
    rwa [ContinuousMap.comp_id] at this
  · right
    have h5 : u.Homotopic Circle.invMap := by
      refine Circle.homotopic_of_degree_eq ?_
      have : Circle.invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
        ext1 z
        simp
      rw [hd.2, this, Circle.degree_zpow]
    exact h4.trans (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) h5)

end AnnulusCore

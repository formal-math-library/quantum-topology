/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Basic

/-!
# Restriction and refinement of cocycles with values in the circle

Cocycles and coboundaries restrict along continuous maps and to refinements of the cover.  In
degree one a cocycle is a coboundary as soon as it is one on a refinement; in degree two the
restrictions along two refining maps of indices differ by an explicit coboundary.

## Main results

* `AngleCocycle.IsCocycle₁.restrict`, `AngleCocycle.IsCocycle₂.restrict`: restriction.
* `AngleCocycle.isTrivial₁_of_refine`: descent from a refinement in degree one.
* `AngleCocycle.isTrivial₂_change_refine`: change of the refining map in degree two.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

variable {ι ι' X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {U : ι → Set X}
  {U' : ι' → Set X'} {j : X' → X} {π : ι' → ι}

/-- Restriction of a cocycle in degree one along a continuous map and a map of indices. -/
theorem IsCocycle₁.restrict {z : ι → ι → X → UnitAddCircle} (hz : IsCocycle₁ U z)
    (hj : Continuous j) (hπ : ∀ a, U' a ⊆ j ⁻¹' U (π a)) :
    IsCocycle₁ U' fun a b x => z (π a) (π b) (j x) :=
  ⟨fun a b => (hz.1 _ _).comp hj.continuousOn fun _ hx => ⟨hπ a hx.1, hπ b hx.2⟩,
    fun a b d _ hx => hz.2 _ _ _ _ ⟨⟨hπ a hx.1.1, hπ b hx.1.2⟩, hπ d hx.2⟩⟩

/-- Restriction of a coboundary in degree one. -/
theorem IsTrivial₁.restrict {z : ι → ι → X → UnitAddCircle} (hz : IsTrivial₁ U z)
    (hj : Continuous j) (hπ : ∀ a, U' a ⊆ j ⁻¹' U (π a)) :
    IsTrivial₁ U' fun a b x => z (π a) (π b) (j x) := by
  obtain ⟨f, hf, hfz⟩ := hz
  exact ⟨fun a x => f (π a) (j x), fun a => (hf _).comp hj.continuousOn fun _ hx => hπ a hx,
    fun a b _ hx => hfz _ _ _ ⟨hπ a hx.1, hπ b hx.2⟩⟩

/-- Restriction of a cocycle in degree two along a continuous map and a map of indices. -/
theorem IsCocycle₂.restrict {c : ι → ι → ι → X → UnitAddCircle} (hc : IsCocycle₂ U c)
    (hj : Continuous j) (hπ : ∀ a, U' a ⊆ j ⁻¹' U (π a)) :
    IsCocycle₂ U' fun a b d x => c (π a) (π b) (π d) (j x) :=
  ⟨fun a b d => (hc.1 _ _ _).comp hj.continuousOn fun _ hx =>
      ⟨⟨hπ a hx.1.1, hπ b hx.1.2⟩, hπ d hx.2⟩,
    fun a b d e _ hx => hc.2 _ _ _ _ _
      ⟨⟨⟨hπ a hx.1.1.1, hπ b hx.1.1.2⟩, hπ d hx.1.2⟩, hπ e hx.2⟩⟩

/-- Restriction of a coboundary in degree two. -/
theorem IsTrivial₂.restrict {c : ι → ι → ι → X → UnitAddCircle} (hc : IsTrivial₂ U c)
    (hj : Continuous j) (hπ : ∀ a, U' a ⊆ j ⁻¹' U (π a)) :
    IsTrivial₂ U' fun a b d x => c (π a) (π b) (π d) (j x) := by
  obtain ⟨f, hf, hfc⟩ := hc
  exact ⟨fun a b x => f (π a) (π b) (j x), fun a b => (hf _ _).comp hj.continuousOn fun _ hx =>
      ⟨hπ a hx.1, hπ b hx.2⟩,
    fun a b d _ hx => hfc _ _ _ _ ⟨⟨hπ a hx.1.1, hπ b hx.1.2⟩, hπ d hx.2⟩⟩

/-- **Descent in degree one.** A cocycle that is a coboundary on a refinement is one. -/
theorem isTrivial₁_of_refine {κ : Type*} {A : κ → Set X} (hU : ∀ a, IsOpen (U a))
    (hA : ∀ k, IsOpen (A k)) (hAcov : ∀ x, ∃ k, x ∈ A k) {π : κ → ι} (hπ : ∀ k, A k ⊆ U (π k))
    {z : ι → ι → X → UnitAddCircle} (hz : IsCocycle₁ U z)
    (h : IsTrivial₁ A fun k l x => z (π k) (π l) x) : IsTrivial₁ U z := by
  obtain ⟨f, hf, hfz⟩ := h
  choose k hk using hAcov
  have hself : ∀ a, ∀ x ∈ U a, z a a x = 0 := fun a x hx => by
    simpa using hz.2 a a a x ⟨⟨hx, hx⟩, hx⟩
  have key : ∀ a l, ∀ x ∈ U a ∩ A l, f (k x) x + z (π (k x)) a x = f l x + z (π l) a x := by
    intro a l x hx
    have h1 := hfz (k x) l x ⟨hk x, hx.2⟩
    have h2 := hz.2 (π (k x)) (π l) a x ⟨⟨hπ _ (hk x), hπ l hx.2⟩, hx.1⟩
    dsimp only at h1
    rw [← h2, h1]
    abel
  refine ⟨fun a x => f (k x) x + z (π (k x)) a x, fun a => (hU a).continuousOn_iff.2
    fun x hx => ?_, fun a b x hx => ?_⟩
  · have ho : IsOpen (U a ∩ A (k x)) := (hU a).inter (hA _)
    refine (((hf (k x)).continuousAt ((hA _).mem_nhds (hk x))).add
      (ContinuousOn.continuousAt (s := U (π (k x)) ∩ U a) (hz.1 _ _)
        (((hU _).inter (hU a)).mem_nhds ⟨hπ _ (hk x), hx⟩))).congr ?_
    filter_upwards [ho.mem_nhds ⟨hx, hk x⟩] with y hy
    exact (key a (k x) y hy).symm
  · dsimp only
    rw [← hz.2 (π (k x)) a b x ⟨⟨hπ _ (hk x), hx.1⟩, hx.2⟩]
    abel

/-- **The pullbacks of a cocycle by two maps of indices differ by a coboundary.** -/
theorem isTrivial₂_sub_refine {π' : ι' → ι} {c : ι → ι → ι → X → UnitAddCircle}
    (hc : IsCocycle₂ U c) (hj : Continuous j) (hπ : ∀ a, U' a ⊆ j ⁻¹' U (π a))
    (hπ' : ∀ a, U' a ⊆ j ⁻¹' U (π' a)) :
    IsTrivial₂ U' fun a b d x =>
      c (π a) (π b) (π d) (j x) - c (π' a) (π' b) (π' d) (j x) := by
  refine ⟨fun a b x => c (π' a) (π a) (π b) (j x) - c (π' a) (π' b) (π b) (j x), fun a b =>
    (((hc.1 _ _ _).comp hj.continuousOn fun _ hx =>
          ⟨⟨hπ' a hx.1, hπ a hx.1⟩, hπ b hx.2⟩).sub
        ((hc.1 _ _ _).comp hj.continuousOn fun _ hx =>
          ⟨⟨hπ' a hx.1, hπ' b hx.2⟩, hπ b hx.2⟩)), fun a b d x hx => ?_⟩
  obtain ⟨⟨ha, hb⟩, hd⟩ := hx
  have e1 := hc.2 (π' a) (π' b) (π' d) (π d) (j x) ⟨⟨⟨hπ' a ha, hπ' b hb⟩, hπ' d hd⟩, hπ d hd⟩
  have e2 := hc.2 (π' a) (π' b) (π b) (π d) (j x) ⟨⟨⟨hπ' a ha, hπ' b hb⟩, hπ b hb⟩, hπ d hd⟩
  have e3 := hc.2 (π' a) (π a) (π b) (π d) (j x) ⟨⟨⟨hπ' a ha, hπ a ha⟩, hπ b hb⟩, hπ d hd⟩
  dsimp only
  rw [← sub_eq_zero]
  linear_combination (norm := abel) e1 - e2 + e3

/-- **Two refining maps in degree two.** If the restriction along one map of indices is a
coboundary, so is that along the other. -/
theorem isTrivial₂_change_refine {π' : ι' → ι} {c : ι → ι → ι → X → UnitAddCircle}
    (hc : IsCocycle₂ U c) (hj : Continuous j) (hπ : ∀ a, U' a ⊆ j ⁻¹' U (π a))
    (hπ' : ∀ a, U' a ⊆ j ⁻¹' U (π' a))
    (h : IsTrivial₂ U' fun a b d x => c (π' a) (π' b) (π' d) (j x)) :
    IsTrivial₂ U' fun a b d x => c (π a) (π b) (π d) (j x) := by
  obtain ⟨f, hf, hfc⟩ := h
  obtain ⟨g, hg, hgc⟩ := isTrivial₂_sub_refine hc hj hπ hπ'
  refine ⟨fun a b x => f a b x + g a b x, fun a b => (hf a b).add (hg a b), fun a b d x hx => ?_⟩
  have e0 := hfc a b d x hx
  have e1 := hgc a b d x hx
  dsimp only at e0 e1 ⊢
  linear_combination (norm := abel) e0 + e1

end AngleCocycle

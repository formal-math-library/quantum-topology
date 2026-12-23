/-
Connectedness of tagged flips.
-/
import Canon.Lemmas.MarkedSurface.ArcSystem.Flip
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Connectedness of tagged flips

Suppose that triangulations are connected by flips and that every puncture is enclosed by a loop
of some triangulation.  Changing all tags at a puncture fixes a tagged triangulation in which it is
enclosed, so tagged triangulations are connected by flips as well.

* `ArcSystem.IsFlipStep`, `ArcSystem.IsTaggedFlipStep`.
* `ArcSystem.reflTransGen_isTaggedFlipStep`.
-/

open Set Relation

namespace MarkedSurface.ArcSystem

variable {A V : Type*} {S : ArcSystem A V}

variable (S) in
/-- One arc of a triangulation is replaced. -/
def IsFlipStep (X Y : Set A) : Prop :=
  S.IsTriangulation X ∧ S.IsTriangulation Y ∧
    ∃ x ∈ X, ∃ y, y ∉ X ∧ Y = insert y (X \ {x})

variable (S) in
/-- One tagged arc of a tagged triangulation is replaced. -/
def IsTaggedFlipStep (T U : Set S.Tagged) : Prop :=
  S.IsTaggedTriangulation T ∧ S.IsTaggedTriangulation U ∧
    ∃ α ∈ T, ∃ β, β ∉ T ∧ U = insert β (T \ {α})

/-- Changing the tags at the puncture of a loop fixes the tagged triangulation. -/
theorem IsTriangulation.toggle_singleton_image_tag {X : Set A} (hX : S.IsTriangulation X)
    {l a : A} {b : V} (hl : S.IsLoop l a b) (hlX : l ∈ X) :
    Tagged.toggle {b} '' (S.tag '' X) = S.tag '' X := by
  obtain ⟨h1, h2⟩ := toggle_singleton_tag_loop hl
  refine Subset.antisymm ?_ fun α hα => ⟨α.toggle {b}, ?_, α.toggle_self _⟩
  · rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    by_cases hca : c = a
    · exact hca ▸ h2 ▸ mem_image_of_mem _ hlX
    by_cases hcl : c = l
    · exact hcl ▸ h1 ▸ mem_image_of_mem _ (hX.enclosed hl hlX).1
    exact (hX.toggle_singleton_tag hl hlX hc hca hcl).symm ▸ mem_image_of_mem _ hc
  · obtain ⟨c, hc, rfl⟩ := hα
    by_cases hca : c = a
    · exact hca ▸ h2.symm ▸ mem_image_of_mem _ hlX
    by_cases hcl : c = l
    · exact hcl ▸ h1.symm ▸ mem_image_of_mem _ (hX.enclosed hl hlX).1
    exact (hX.toggle_singleton_tag hl hlX hc hca hcl).symm ▸ mem_image_of_mem _ hc

/-- A flip gives a tagged flip, with any change of tags. -/
theorem IsFlipStep.toggle_image_tag {X Y : Set A} (h : S.IsFlipStep X Y) (σ : Set V) :
    S.IsTaggedFlipStep (Tagged.toggle σ '' (S.tag '' X)) (Tagged.toggle σ '' (S.tag '' Y)) := by
  obtain ⟨hX, hY, x, hx, y, hy, rfl⟩ := h
  refine ⟨hX.image_tag.image_toggle σ, hY.image_tag.image_toggle σ, _,
    mem_image_of_mem _ (mem_image_of_mem _ hx), (S.tag y).toggle σ, ?_, ?_⟩
  · rw [(Tagged.toggle_injective σ).mem_set_image, tag_injective.mem_set_image]
    exact hy
  · rw [image_insert_eq, image_insert_eq, image_sdiff tag_injective,
      image_sdiff (Tagged.toggle_injective σ), image_singleton, image_singleton]

/-- Tagged flips connect all tagged triangulations when flips connect all triangulations and
every puncture is enclosed in some triangulation. -/
theorem reflTransGen_isTaggedFlipStep (hfin : {q | S.puncture q}.Finite)
    (hconn : ∀ X Y, S.IsTriangulation X → S.IsTriangulation Y →
      ReflTransGen S.IsFlipStep X Y)
    (henc : ∀ q a, S.puncture q → q ∈ S.ends a →
      ∃ X, S.IsTriangulation X ∧ ∃ l ∈ X, ∃ a', S.IsLoop l a' q)
    {T U : Set S.Tagged} (hT : S.IsTaggedTriangulation T) (hU : S.IsTaggedTriangulation U) :
    ReflTransGen S.IsTaggedFlipStep T U := by
  have lift : ∀ (σ : Set V) X Y, S.IsTriangulation X → S.IsTriangulation Y →
      ReflTransGen S.IsTaggedFlipStep (Tagged.toggle σ '' (S.tag '' X))
        (Tagged.toggle σ '' (S.tag '' Y)) := fun σ X Y hX hY =>
    (hconn X Y hX hY).lift (fun Z => Tagged.toggle σ '' (S.tag '' Z))
      fun _ _ h => h.toggle_image_tag σ
  have comp : ∀ (σ τ : Set V) (W : Set S.Tagged),
      Tagged.toggle τ '' (Tagged.toggle σ '' W) = Tagged.toggle (symmDiff σ τ) '' W :=
    fun σ τ W => by rw [image_image]; simp only [Tagged.toggle_toggle]
  -- changing the tags at a finite set of punctures does not leave the component
  have change : ∀ τ : Finset V, (∀ q ∈ τ, S.puncture q ∧ ∃ a, q ∈ S.ends a) →
      ∀ (σ : Set V) X Y, S.IsTriangulation X → S.IsTriangulation Y →
        ReflTransGen S.IsTaggedFlipStep (Tagged.toggle σ '' (S.tag '' X))
          (Tagged.toggle (symmDiff σ (τ : Set V)) '' (S.tag '' Y)) := by
    intro τ hτ
    induction τ using Finset.cons_induction with
    | empty =>
      intro σ X Y hX hY
      rw [Finset.coe_empty, ← Set.bot_eq_empty, symmDiff_bot]
      exact lift σ X Y hX hY
    | cons q τ hq ih =>
      intro σ X Y hX hY
      obtain ⟨hqP, a, hqa⟩ := hτ q (Finset.mem_cons_self q τ)
      obtain ⟨Z, hZ, l, hlZ, a', hl⟩ := henc q a hqP hqa
      have h1 := ih (fun r hr => hτ r (Finset.mem_cons_of_mem hr)) σ X Z hX hZ
      refine h1.trans ?_
      have h2 : Tagged.toggle (symmDiff σ (τ : Set V)) '' (S.tag '' Z) =
          Tagged.toggle (symmDiff σ ((Finset.cons q τ hq : Finset V) : Set V)) ''
            (S.tag '' Z) := by
        conv_lhs => rw [← hZ.toggle_singleton_image_tag hl hlZ]
        rw [comp]
        congr 2
        ext r
        simp only [mem_symmDiff, mem_singleton_iff, Finset.coe_cons, mem_insert_iff, Finset.mem_coe]
        by_cases hrq : r = q
        · subst hrq
          simp [hq]
        · simp [hrq]
      rw [h2]
      exact lift _ Z Y hZ hY
  obtain ⟨X, hX, hTX⟩ := hT.exists_toggle_image_tag
  obtain ⟨Y, hY, hUY⟩ := hU.exists_toggle_image_tag
  have hT' : T = Tagged.toggle (S.unanimous T) '' (S.tag '' X) := by
    rw [← hTX, comp, symmDiff_self]
    simp
  have hU' : U = Tagged.toggle (S.unanimous U) '' (S.tag '' Y) := by
    rw [← hUY, comp, symmDiff_self]
    simp
  have hsub : ∀ (W : Set S.Tagged), S.unanimous W ⊆
      {q | S.puncture q ∧ ∃ a, q ∈ S.ends a} := by
    rintro W q ⟨⟨α, -, hq⟩, -⟩
    exact ⟨(α.notched_subset hq).2, α.arc, (α.notched_subset hq).1⟩
  have hd : symmDiff (S.unanimous T) (S.unanimous U) ⊆
      {q | S.puncture q ∧ ∃ a, q ∈ S.ends a} := fun q hq =>
    hq.elim (fun h => hsub T h.1) (fun h => hsub U h.1)
  have := change (hfin.subset fun q hq => (hd hq).1).toFinset
    (fun q hq => hd (by simpa using hq)) (S.unanimous T) X Y hX hY
  rw [Finite.coe_toFinset, symmDiff_symmDiff_cancel_left, ← hT', ← hU'] at this
  exact this

end MarkedSurface.ArcSystem

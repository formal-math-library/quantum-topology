/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.ArcWeights
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# Weights and tile coefficients in self-folded triangles

In an ideal triangulation of a bordered surface a loop that cuts out a once-punctured monogon
encloses exactly one arc, the radius of a self-folded triangle, and no other loop encloses this
radius.

## Main results

* `MarkedSurface.IsBordered.enclosedLabels_eq`: the arcs enclosed by the arcs of an ideal
  triangulation.
* `MarkedSurface.IsBordered.arcWeight_eq`: the weights of the arcs of an ideal triangulation.
* `MarkedSurface.IsBordered.arcCoefficient_eq`: the coefficients of its tiles.
-/

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

universe u

/-- A triangulation that contains a loop around an arc contains the arc. -/
theorem ArcSystem.IsTriangulation.mem_of_isLoop {A V : Type*} {S : ArcSystem A V} {X : Set A}
    (hX : S.IsTriangulation X) {l a : A} {b : V} (hl : l ∈ X) (h : S.IsLoop l a b) : a ∈ X := by
  refine hX.2 a fun c hc => ?_
  rcases eq_or_ne c a with rfl | hne
  · exact S.compatible_refl c
  · refine S.compatible_symm ((S.compatible_loop_iff h hne).1 ?_).1
    rcases eq_or_ne c l with rfl | hcl
    · exact S.compatible_refl c
    · exact hX.1 hc hl hcl

/-- Compatible loops around one arc are equal. -/
theorem ArcSystem.eq_of_isLoop_of_compatible {A V : Type*} {S : ArcSystem A V} {l l' a : A}
    {b b' : V} (h : S.IsLoop l a b) (h' : S.IsLoop l' a b') (hc : S.Compatible l' l) : l = l' := by
  obtain ⟨-, p, -, ha, hl⟩ := S.ends_of_isLoop h'
  have hb := ((S.compatible_loop_iff h (S.ne_of_isLoop h')).1 hc).2
  have hm := S.mem_ends_of_isLoop h
  rw [hl, mem_singleton_iff] at hb
  rw [ha, mem_insert_iff, mem_singleton_iff, or_iff_right hb] at hm
  exact S.isLoop_unique h (hm ▸ h')

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}
  {ι : Type*} [Fintype ι] {T : ι → Arc (𝓡∂ 2) M}

/-- An arc encloses those that lie in a once-punctured monogon it cuts out. -/
theorem mem_enclosedLabels {i r : ι} :
    r ∈ enclosedLabels T i ↔ ∃ p, (T i).IsEnclosingLoop (T r) p := by
  simp [enclosedLabels]

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Self-folded triangles**: in an ideal triangulation of a bordered surface an arc encloses
exactly one arc if it cuts out a once-punctured monogon, and no arc otherwise. No two arcs enclose
the same one. -/
theorem IsBordered.enclosedLabels_eq (hS : IsBordered o M) (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) (i : ι) :
    ((T i).CutsOutOncePuncturedMonogon → ∃ r, enclosedLabels T i = {r}) ∧
      (¬ (T i).CutsOutOncePuncturedMonogon → enclosedLabels T i = ∅) ∧
      ∀ r ∈ enclosedLabels T i, ∀ j, r ∈ enclosedLabels T j → j = i := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hT
    rwa [← range_comp] at h
  have hYi : Function.Injective fun i => arcOrbit L (T i) := (arcOrbit_injective L).comp hinj
  simp only [mem_enclosedLabels_iff L T, forall_exists_index, Finset.eq_empty_iff_forall_notMem,
    cutsOutOncePuncturedMonogon_iff L]
  refine ⟨fun a q h => ?_, fun h r ⟨q, h'⟩ => h ⟨_, q, h'⟩, fun r q h j q' h' => hYi ?_⟩
  · obtain ⟨r, rfl⟩ := hY.mem_of_isLoop ⟨i, rfl⟩ h
    refine ⟨r, Finset.ext fun j => ?_⟩
    rw [mem_enclosedLabels_iff L T, Finset.mem_singleton]
    refine ⟨fun ⟨q', h'⟩ => hYi ((L.arcSystem hι).eq_of_isLoop h' h).1, ?_⟩
    rintro rfl
    exact ⟨q, h⟩
  · refine ArcSystem.eq_of_isLoop_of_compatible (S := L.arcSystem hι) h' h ?_
    rcases eq_or_ne i j with rfl | hij
    · exact (L.arcSystem hι).compatible_refl _
    · exact hY.1 ⟨i, rfl⟩ ⟨j, rfl⟩ (hYi.ne hij)

/-- **The weights of the arcs of an ideal triangulation**: the loop of a self-folded triangle with
the radius `T r` weighs `x r * x i`, where `x i` is the variable of the radius notched at the
puncture; an arc that cuts out no once-punctured monogon weighs its variable. -/
theorem IsBordered.arcWeight_eq (hS : IsBordered o M) (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) {R : Type*} [CommMonoid R] (x : ι → R) (i : ι) :
    (∀ r p, (T i).IsEnclosingLoop (T r) p → arcWeight T x i = x r * x i) ∧
      (¬ (T i).CutsOutOncePuncturedMonogon → arcWeight T x i = x i) := by
  obtain ⟨h₁, h₀, -⟩ := hS.enclosedLabels_eq hinj hT i
  refine ⟨fun r p h => ?_, fun h => by rw [arcWeight, h₀ h, Finset.prod_empty, mul_one]⟩
  have hr := mem_enclosedLabels.2 ⟨p, h⟩
  obtain ⟨s, hs⟩ := h₁ (by_contra fun hc => by simp [h₀ hc] at hr)
  obtain rfl := Finset.mem_singleton.1 (hs ▸ hr)
  rw [arcWeight, hs, Finset.prod_singleton, mul_comm]

/-- **The coefficients of the tiles of an ideal triangulation**: a radius `T i` of a self-folded
triangle with the loop `T l` has the coefficient `y i / y l`, where `y l` belongs to the radius
notched at the puncture; an arc that no loop encloses has its own, and so has every loop. -/
theorem IsBordered.arcCoefficient_eq (hS : IsBordered o M) (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (range T)) [DecidableEq ι] {G : Type*} [CommGroup G] (y : ι → G)
    (i : ι) : (∀ l p, (T l).IsEnclosingLoop (T i) p → arcCoefficient T y i = y i / y l) ∧
      ((∀ l p, ¬ (T l).IsEnclosingLoop (T i) p) → arcCoefficient T y i = y i) ∧
      ∀ r p, (T i).IsEnclosingLoop (T r) p → arcCoefficient T y i = y i := by
  have h₀ (h : ∀ l p, ¬ (T l).IsEnclosingLoop (T i) p) : arcCoefficient T y i = y i := by
    rw [arcCoefficient, Finset.filter_false_of_mem fun l _ hl => ?_, Finset.prod_empty, div_one]
    obtain ⟨p, hp⟩ := mem_enclosedLabels.1 hl
    exact h l p hp
  refine ⟨fun l p h => ?_, h₀, fun r p h => h₀ fun l q h' => ?_⟩
  · have hl := mem_enclosedLabels.2 ⟨p, h⟩
    rw [arcCoefficient, show Finset.univ.filter (fun l => i ∈ enclosedLabels T l) = {l} from
      Finset.ext fun j => ?_, Finset.prod_singleton]
    rw [Finset.mem_filter_univ, Finset.mem_singleton]
    exact ⟨(hS.enclosedLabels_eq hinj hT l).2.2 i hl j, fun e => e ▸ hl⟩
  · obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
    have := L.isFareyAction
    have hι := hS.hasEnoughEdges L
    obtain ⟨a, ha⟩ := (mem_enclosedLabels_iff L T _ _).1 (mem_enclosedLabels.2 ⟨_, h⟩)
    obtain ⟨b, hb⟩ := (mem_enclosedLabels_iff L T _ _).1 (mem_enclosedLabels.2 ⟨_, h'⟩)
    exact (L.arcSystem hι).not_isLoop_of_isLoop hb _ _ ha

end MarkedSurface

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerNontrivial
import Canon.Lemmas.Skein.MullerBasisProof.Class.Heights
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.SimpleDiagram

/-!
# Diagrams of vertical bands over systems of curves and arcs

The vertical bands over a system of disjoint closed curves and arcs lie over the union of the
curves and arcs, meet every vertical line in an interval and, when all states are `+`, have no
end with the state `-`.  A simple diagram stays simple when a disjoint arc which is not trivial
is added to it.

## Main statements

* `Skein.IsSimpleDiagram.union_arc`: one more arc.
* `Skein.image_fst_bandSystemSet_verticalBand`: the diagram of the bands.
* `Skein.IsLoopArcSystem.ordConnected_fibre_bandSystemSet`: the fibres of the bands.
-/

open scoped Manifold ContDiff unitInterval
open Set Function

noncomputable section

namespace Skein

/-- In a union of two disjoint closed sets the component of a point of the first is its
component in the first. -/
theorem connectedComponentIn_union_of_mem {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  have hsub : connectedComponentIn (A ∪ B) x ⊆ A ∪ B := connectedComponentIn_subset _ _
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (Or.inl hx)) fun y hy => ?_
  rcases hsub hy with h | h
  · exact h
  · obtain ⟨z, -, hzA, hzB⟩ := (isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn)
      A B hA hB hsub ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩ ⟨y, hy, h⟩
    exact absurd hzB (disjoint_left.1 hAB hzA)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **One more arc.**  A closed simple diagram together with a disjoint embedded arc which meets
the boundary exactly at its ends and is not trivial is a simple diagram. -/
theorem IsSimpleDiagram.union_arc [T2Space S] {K : Set S} (hK : IsSimpleDiagram (𝓡∂ 2) K)
    (hKc : IsClosed K) {g : ℝ → S} (hg : ContinuousOn g (Icc 0 1)) (hinj : InjOn g (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (g t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1))
    (hd : Disjoint K (g '' Icc 0 1)) (htriv : ¬ IsTrivialArc (𝓡∂ 2) (g '' Icc 0 1)) :
    IsSimpleDiagram (𝓡∂ 2) (K ∪ g '' Icc 0 1) := by
  set G := g '' Icc (0 : ℝ) 1 with hG
  have hGc : IsClosed G := (isCompact_Icc.image_of_continuousOn hg).isClosed
  refine ⟨?_, fun x => ?_⟩
  · have hrange : range (fun t : I => g t) = G := by
      rw [hG, image_eq_range]
    have hGm : Surface.IsRelMulticurve (𝓡∂ 2) (G ∩ (𝓡∂ 2).boundary S) G := by
      refine ⟨0, 1, Fin.elim0, fun _ t => g t, fun i => i.elim0, fun _ => ⟨?_, fun t => ?_⟩,
        fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0,
        ?_, ?_⟩
      · exact (Continuous.isClosedEmbedding hg.domRestrict
          fun s t e => Subtype.ext (hinj s.2 t.2 e)).isEmbedding
      · refine (hb t t.2).trans (or_congr ?_ ?_) <;>
          exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      · simp only [iUnion_const, iUnion_of_empty, empty_union, hrange]
      · ext y
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hy⟩
          rcases (hb t ht).1 hy with rfl | rfl
          exacts [⟨0, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩]
        · rintro ⟨-, rfl | rfl⟩
          · exact ⟨⟨0, by simp, rfl⟩, (hb 0 (by simp)).2 (Or.inl rfl)⟩
          · exact ⟨⟨1, by simp, rfl⟩, (hb 1 (by simp)).2 (Or.inr rfl)⟩
    rw [union_inter_distrib_right]
    exact Surface.IsRelMulticurve.union hK.1 hGm hd
  · intro hx
    by_cases hxK : x ∈ K
    · rw [connectedComponentIn_union_of_mem hKc hGc hd hxK] at hx
      exact hK.2 x hx
    by_cases hxG : x ∈ G
    · rw [union_comm, connectedComponentIn_union_of_mem hGc hKc hd.symm hxG,
        (isPreconnected_Icc.image g hg).connectedComponentIn hxG] at hx
      exact htriv hx
    · rw [connectedComponentIn_eq_empty fun h => h.elim hxK hxG] at hx
      obtain ⟨ψ, -, -, -, hψ⟩ := hx
      exact notMem_empty _ (hψ.subset
        (mem_image_of_mem ψ (halfPlanePt_mem_cornerCurve (Or.inr rfl))))

variable {n m : ℕ} {δ : Fin n → ℝ → S} {α : Fin m → ℝ → S}
  {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The bands lie over the union of the curves and arcs. -/
theorem image_fst_bandSystemSet_verticalBand :
    Prod.fst '' bandSystemSet (fun i => verticalBand (δ i) (ζ i) ρ)
        (fun j => verticalBand (α j) (η j) ρ) =
      (⋃ i, range (δ i)) ∪ ⋃ j, α j '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨p, ⟨i, s, t, -, rfl⟩ | hp, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨j, q.1, hq.1, rfl⟩)
  · rintro (hz | hz)
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, Or.inl ⟨i, s, 0, by norm_num, rfl⟩, rfl⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num⟩, rfl⟩), rfl⟩

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Bands with all states `+` have no end with the state `-`. -/
theorem bandEnds_one_neg_one (a : Fin m → ℝ × ℝ → S × ℝ) :
    bandEnds a (fun _ _ => (1 : ℤˣ)) (-1) = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, _, h⟩ =>
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    h.elim (fun h => hne h.1) fun h => hne h.1

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The bands meet every vertical line in an interval. -/
theorem IsLoopArcSystem.ordConnected_fibre_bandSystemSet (hS : IsLoopArcSystem δ α) (hρ : 0 < ρ)
    (hζ : ∀ i, Periodic (ζ i) 1) (z : S) :
    {h : ℝ | (z, h) ∈ bandSystemSet (fun i => verticalBand (δ i) (ζ i) ρ)
      (fun j => verticalBand (α j) (η j) ρ)}.OrdConnected := by
  -- a point of an interval of heights over one parameter
  have key : ∀ {a h₁ h₂ h t₁ t₂ : ℝ}, t₁ ∈ Icc (-1 : ℝ) 1 → t₂ ∈ Icc (-1 : ℝ) 1 →
      h₁ = a + ρ * t₁ → h₂ = a + ρ * t₂ → h ∈ Icc h₁ h₂ →
      (h - a) / ρ ∈ Icc (-1 : ℝ) 1 ∧ a + ρ * ((h - a) / ρ) = h := by
    intro a h₁ h₂ h t₁ t₂ ht₁ ht₂ e₁ e₂ hh
    refine ⟨⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [le_div_iff₀ hρ]
      nlinarith [hh.1, ht₁.1]
    · rw [div_le_iff₀ hρ]
      nlinarith [hh.2, ht₂.2]
  refine ⟨?_⟩
  rintro h₁ (⟨i, s, t₁, ht₁, e₁⟩ | hp₁) h₂ (⟨i', s', t₂, ht₂, e₂⟩ | hp₂) h hh
  · simp only [verticalBand_apply, Prod.ext_iff] at e₁ e₂
    obtain ⟨rfl, k, rfl⟩ := hS.isCurveSystem.eq_imp i i' s s' (e₁.1.trans e₂.1.symm)
    have hk : ζ i (s + k) = ζ i s := by simpa using (hζ i).int_mul k s
    obtain ⟨hm, he⟩ := key (abs_le.1 ht₁) (abs_le.1 ht₂) e₁.2.symm (hk ▸ e₂.2.symm) hh
    exact Or.inl ⟨i, s, _, abs_le.2 hm, Prod.ext e₁.1 he⟩
  · obtain ⟨j, q, hq, e₂⟩ := mem_iUnion.1 hp₂
    exact absurd ((congrArg Prod.fst e₂).trans (congrArg Prod.fst e₁).symm)
      (hS.ne_curve j i s q.1 hq.1)
  · obtain ⟨j, q, hq, e₁⟩ := mem_iUnion.1 hp₁
    exact absurd ((congrArg Prod.fst e₁).trans (congrArg Prod.fst e₂).symm)
      (hS.ne_curve j i' s' q.1 hq.1)
  · obtain ⟨j, q, hq, e₁⟩ := mem_iUnion.1 hp₁
    obtain ⟨j', q', hq', e₂⟩ := mem_iUnion.1 hp₂
    simp only [verticalBand_apply, Prod.ext_iff] at e₁ e₂
    obtain ⟨rfl, hqq⟩ := hS.eq_imp j j' q.1 hq.1 q'.1 hq'.1 (e₁.1.trans e₂.1.symm)
    obtain ⟨hm, he⟩ := key hq.2 hq'.2 e₁.2.symm (hqq ▸ e₂.2.symm) hh
    exact Or.inr (mem_iUnion.2
      ⟨j, (q.1, (h - η j q.1) / ρ), ⟨hq.1, hm⟩, Prod.ext e₁.1 he⟩)

end Skein

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.GluingCut
import Canon.Lemmas.QuantumTrace.Unique.GluedDisjoint
import Canon.Lemmas.QuantumTrace.Unique.SeamPairs
import Canon.Lemmas.Skein.StatedDisjointSum

/-!
# The state sum of a tangle glued from tangles with matched ends

The State Sum Property of the quantum trace speaks of a stated tangle of a glued surface and of
the stated tangles of the pieces into which it is cut as they stand.  Here the pieces are given
first: a tangle of each of two triangulated surfaces glued along an edge (or one tangle of a
surface two edges of which are glued), whose ends over the glued edges are listed in pairs
with the same image point and the same middle height.  No position of the ends in charts is
asked.  There is then a tangle of the glued surface, with one arc fewer for each pair, whose
ends are the other ends of the pieces, and whose state sum for isotopy invariant functions of
the stated tangles of the pieces is the sum, over the states of the pairs, of their values on
the pieces as given: the isotopy which makes the pieces fit is absorbed by the invariance.

## Main statements

* `Skein.IsTangleParam.sum_append`, `Skein.StatedTangle.boundaryPart_inl_ofParam_sum`,
  `Skein.StatedTangle.boundaryPart_inr_ofParam_sum`: two tangles side by side in the disjoint
  union of their surfaces, and the two parts of their union.
* `Surface.IdealTriangulation.SelfGluing.exists_isTangleParam_selfStateSum`: the state sum of a
  tangle glued along a self-gluing.
* `Surface.IdealTriangulation.Gluing.exists_isTangleParam_stateSum`: the state sum of a tangle
  glued from tangles of two surfaces.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set Function

universe u v w u₁ u₂ u₃

namespace Skein

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂] (o₁ : Manifold.Orientation I S₁) (o₂ : Manifold.Orientation I S₂)
  {n₁ m₁ n₂ m₂ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
  {c₂ : Fin n₂ → ℝ × ℝ → S₂ × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → S₂ × ℝ} {L : Type*}

include o₁ o₂ in
/-- A tangle of a surface and a tangle of a second surface, put side by side, parametrise a
tangle of the disjoint union of the two surfaces. -/
theorem IsTangleParam.sum_append (hp₁ : IsTangleParam I (I.boundary S₁) c₁ a₁)
    (hp₂ : IsTangleParam I (I.boundary S₂) c₂ a₂) :
    IsTangleParam I (I.boundary (S₁ ⊕ S₂))
      (Fin.append (fun i => Prod.map Sum.inl (id : ℝ → ℝ) ∘ c₁ i)
        (fun i => Prod.map Sum.inr (id : ℝ → ℝ) ∘ c₂ i))
      (Fin.append (fun k => Prod.map Sum.inl (id : ℝ → ℝ) ∘ a₁ k)
        (fun k => Prod.map Sum.inr (id : ℝ → ℝ) ∘ a₂ k)) := by
  have hq₁ := (isSummand_inl o₁ o₂).isMarkedEmbedding_boundary.isTangleParam hp₁
  have hq₂ := (isSummand_inr o₁ o₂).isMarkedEmbedding_boundary.isTangleParam hp₂
  refine TangleStack.isTangleParam_append_of_ends hq₁ hq₂ ?_ ?_
  · rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact Sum.inr_ne_inl (congrArg Prod.fst h)
  · rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ hpb - h
    exact absurd h (connectedComponentIn_inl_ne_inr
      ((TangleStack.mem_boundary_prod_real_iff
        (p := Prod.map (Sum.inl : S₁ → S₁ ⊕ S₂) (id : ℝ → ℝ) p)).1 hpb) q.1)

/-- The part over the first surface of two tangles put side by side is the first tangle. -/
theorem StatedTangle.boundaryPart_inl_ofParam_sum (hp₁ : IsTangleParam I (I.boundary S₁) c₁ a₁)
    (hp₂ : IsTangleParam I (I.boundary S₂) c₂ a₂) (σ₁ : Fin m₁ → Bool → L)
    (σ₂ : Fin m₂ → Bool → L) :
    (StatedTangle.ofParam (IsTangleParam.sum_append o₁ o₂ hp₁ hp₂)
      (Fin.append σ₁ σ₂)).boundaryPart (isSummand_inl o₁ o₂) = StatedTangle.ofParam hp₁ σ₁ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [StatedTangle.boundaryPart_fst]
    simp only [StatedTangle.ofParam_val]
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, preimage_prodMap_inl_union]
  · rw [StatedTangle.boundaryPart_snd]
    simp only [StatedTangle.ofParam_val]
    rw [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, TangleStack.bandEnds_comp,
      preimage_prodMap_inl_union]

/-- The part over the second surface of two tangles put side by side is the second tangle. -/
theorem StatedTangle.boundaryPart_inr_ofParam_sum (hp₁ : IsTangleParam I (I.boundary S₁) c₁ a₁)
    (hp₂ : IsTangleParam I (I.boundary S₂) c₂ a₂) (σ₁ : Fin m₁ → Bool → L)
    (σ₂ : Fin m₂ → Bool → L) :
    (StatedTangle.ofParam (IsTangleParam.sum_append o₁ o₂ hp₁ hp₂)
      (Fin.append σ₁ σ₂)).boundaryPart (isSummand_inr o₁ o₂) = StatedTangle.ofParam hp₂ σ₂ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [StatedTangle.boundaryPart_fst]
    simp only [StatedTangle.ofParam_val]
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, preimage_prodMap_inr_union]
  · rw [StatedTangle.boundaryPart_snd]
    simp only [StatedTangle.ofParam_val]
    rw [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, TangleStack.bandEnds_comp,
      preimage_prodMap_inr_union]

end Sum

end Skein

namespace Surface.IdealTriangulation

open Skein

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type w}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam : IdealTriangulation S F E}

/-- **The state sum of a tangle glued along a self-gluing.**  Let `(S, lam)` be glued from the
oriented triangulated surface `(S₁, lam₁)` by a smooth orientation preserving self-gluing, and
let the ends of the tangle `(c₁, a₁)` of `S₁` over the two glued edges be the ends `ends₁ i`
over the first and `ends₂ i` over the second, `i : Fin N`, the middle points of `ends₁ i` and
`ends₂ i` being glued to each other, at the same height.  Then there are a tangle `(c, a)` of
`S` with `N` arcs fewer and a bijection `f` of its ends to the ends of `a₁` off the glued edges,
the middle point of each end of `a` lying over the image of the middle point of the
corresponding end, at the same height, such that for all states `σ` of the ends of `a₁` the
stated tangle `(c, a)` with the states `σ ∘ f` is cut into a stated tangle of `S₁`, and its
state sum for an isotopy invariant function `g` of the stated tangles of `S₁` is the sum of the
values of `g` on the tangle `(c₁, a₁)` with the states `σ` changed to `t i` at the ends
`ends₁ i` and `ends₂ i`, over all `t : Fin N → ℤˣ`. -/
theorem SelfGluing.exists_isTangleParam_selfStateSum (G : SelfGluing lam₁ lam)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hG : o₁.Preserves o G.map) {n m N : ℕ} {c₁ : Fin n → ℝ × ℝ → S₁ × ℝ}
    {a₁ : Fin m → ℝ × ℝ → S₁ × ℝ}
    (hp₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁)
    {ends₁ ends₂ : Fin N → Fin m × Bool} (hi₁ : Injective ends₁) (hi₂ : Injective ends₂)
    (hr₁ : ∀ q : Fin m × Bool,
      (a₁ q.1 (endParam q.2, 0)).1 ∈ lam₁.edgeSet G.edge₁ ↔ q ∈ range ends₁)
    (hr₂ : ∀ q : Fin m × Bool,
      (a₁ q.1 (endParam q.2, 0)).1 ∈ lam₁.edgeSet G.edge₂ ↔ q ∈ range ends₂)
    (hmatch : ∀ i, G.map (a₁ (ends₁ i).1 (endParam (ends₁ i).2, 0)).1 =
        G.map (a₁ (ends₂ i).1 (endParam (ends₂ i).2, 0)).1 ∧
      (a₁ (ends₁ i).1 (endParam (ends₁ i).2, 0)).2 =
        (a₁ (ends₂ i).1 (endParam (ends₂ i).2, 0)).2) :
    ∃ (n' m' : ℕ) (c : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (f : Fin m' × Bool → Fin m × Bool),
      m' + N = m ∧ Injective f ∧ (∀ q, q ∈ range f ↔ q ∉ range ends₁ ∧ q ∉ range ends₂) ∧
      (∀ e', (a e'.1 (endParam e'.2, 0)).1 = G.map (a₁ (f e').1 (endParam (f e').2, 0)).1) ∧
      (∀ e', (a e'.1 (endParam e'.2, 0)).2 = (a₁ (f e').1 (endParam (f e').2, 0)).2) ∧
      ∀ σ : Fin m → Bool → ℤˣ,
        (∃ K₁, (StatedTangle.ofParam hp fun k e => σ (f (k, e)).1 (f (k, e)).2).IsSelfGluing
          G.map K₁) ∧
        ∀ {M : Type u₁} [AddCommMonoid M] (g : StatedSurfaceTangle (𝓡∂ 2) S₁ → M),
          (∀ T T' : StatedSurfaceTangle (𝓡∂ 2) S₁, T.IsotopicB T' → g T = g T') →
          IsQuantumTrace.selfStateSum G.map g
              (StatedTangle.ofParam hp fun k e => σ (f (k, e)).1 (f (k, e)).2) =
            ∑ t : Fin N → ℤˣ,
              g (StatedTangle.ofParam hp₁ (restate (restate σ ends₁ t) ends₂ t)) := by
  classical
  have := lam₁.t2Space
  have hcut := G.isWallCut h hsm hG
  have hW : ∀ q : Fin m × Bool,
      G.map (a₁ q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet (G.edgeMap G.edge₁) ↔
        q ∈ range ends₁ ∨ q ∈ range ends₂ := fun q => by
    rw [G.map_mem_edgeSet_glued_iff, mem_union, hr₁ q, hr₂ q]
  have hAB : ∀ i i', ends₁ i ≠ ends₂ i' := by
    intro i i' hii
    have h1 := (hr₁ (ends₁ i)).2 ⟨i, rfl⟩
    have h2 := (hr₂ (ends₂ i')).2 ⟨i', rfl⟩
    rw [← hii] at h2
    exact Set.disjoint_left.1 (lam₁.edgeSet_disjoint G.edge_ne) h1 h2
  obtain ⟨c', a', h', n', m', c, a, hp, f, hiso, hcount, hinj, hrange, hbase, hlifts⟩ :=
    hcut.exists_isTangleParam_lifts_of_pairs hp₁ hi₁ hi₂ hAB hW
      fun i => Prod.ext (hmatch i).1 (hmatch i).2
  refine ⟨n', m', c, a, hp, f, hcount, hinj, hrange, fun e' => congrArg Prod.fst (hbase e'),
    fun e' => congrArg Prod.snd (hbase e'), fun σ => ?_⟩
  obtain ⟨hl, hlinj⟩ := hlifts σ
  refine ⟨⟨StatedTangle.ofParam h' (restate (restate σ ends₁ 1) ends₂ 1), ?_⟩, fun g hg => ?_⟩
  · have h1 : StatedTangle.ofParam h' (restate (restate σ ends₁ 1) ends₂ 1) ∈
        IsSplittingHom.lifts G.map
          (StatedTangle.ofParam hp fun k e => σ (f (k, e)).1 (f (k, e)).2) := by
      rw [hl]
      exact ⟨1, rfl⟩
    rw [G.lifts_eq] at h1
    exact h1
  · refine (G.finsum_lifts_eq _ g).symm.trans ?_
    rw [hl, finsum_mem_range hlinj, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun t _ => (hg _ _ (hiso _)).symm

end SelfGluing

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o : Manifold.Orientation (𝓡∂ 2) S}
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w} {lam₁ : IdealTriangulation S₁ F₁ E₁}
  {lam₂ : IdealTriangulation S₂ F₂ E₂} {lam : IdealTriangulation S F E}

/-- **The state sum of a tangle glued from two tangles.**  Let `(S, lam)` be glued from the
oriented triangulated surfaces `(S₁, lam₁)` and `(S₂, lam₂)` by smooth orientation preserving
maps, and let the ends over the glued edges of the tangles `(c₁, a₁)` of `S₁` and `(c₂, a₂)` of
`S₂` be the ends `ends₁ i` and `ends₂ i`, `i : Fin N`, the middle points of `ends₁ i` and
`ends₂ i` being glued to each other, at the same height.  Then there are a tangle `(c, a)` of
`S` with `N` arcs fewer than the two tangles together and a bijection `f` of its ends to the
ends of `a₁` and of `a₂` off the glued edges, the middle point of each end of `a` lying over the
image of the middle point of the corresponding end, at the same height, such that for all
states `σ₁`, `σ₂` of the ends of `a₁` and `a₂` the stated tangle `(c, a)` with the states of the
corresponding ends is cut into stated tangles of `S₁` and `S₂`, and its state sum for isotopy
invariant functions `g₁`, `g₂` of the stated tangles of `S₁` and `S₂` is the sum of the tensors
of the values of `g₁` and `g₂` on the two tangles with the states changed to `t i` at the ends
`ends₁ i` and `ends₂ i`, over all `t : Fin N → ℤˣ`. -/
theorem Gluing.exists_isTangleParam_stateSum (G : Gluing lam₁ lam₂ lam)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hG₁ : o₁.Preserves o G.map₁) (hG₂ : o₂.Preserves o G.map₂)
    {n₁ m₁ n₂ m₂ N : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    {c₂ : Fin n₂ → ℝ × ℝ → S₂ × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → S₂ × ℝ}
    (hp₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁)
    (hp₂ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₂) c₂ a₂)
    {ends₁ : Fin N → Fin m₁ × Bool} {ends₂ : Fin N → Fin m₂ × Bool}
    (hi₁ : Injective ends₁) (hi₂ : Injective ends₂)
    (hr₁ : ∀ q : Fin m₁ × Bool,
      (a₁ q.1 (endParam q.2, 0)).1 ∈ lam₁.edgeSet G.edge₁ ↔ q ∈ range ends₁)
    (hr₂ : ∀ q : Fin m₂ × Bool,
      (a₂ q.1 (endParam q.2, 0)).1 ∈ lam₂.edgeSet G.edge₂ ↔ q ∈ range ends₂)
    (hmatch : ∀ i, G.map₁ (a₁ (ends₁ i).1 (endParam (ends₁ i).2, 0)).1 =
        G.map₂ (a₂ (ends₂ i).1 (endParam (ends₂ i).2, 0)).1 ∧
      (a₁ (ends₁ i).1 (endParam (ends₁ i).2, 0)).2 =
        (a₂ (ends₂ i).1 (endParam (ends₂ i).2, 0)).2) :
    ∃ (n' m' : ℕ) (c : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
      (f : Fin m' × Bool → (Fin m₁ × Bool) ⊕ (Fin m₂ × Bool)),
      m' + N = m₁ + m₂ ∧ Injective f ∧
      (∀ q, Sum.inl q ∈ range f ↔ q ∉ range ends₁) ∧
      (∀ q, Sum.inr q ∈ range f ↔ q ∉ range ends₂) ∧
      (∀ e' q, f e' = Sum.inl q →
        (a e'.1 (endParam e'.2, 0)).1 = G.map₁ (a₁ q.1 (endParam q.2, 0)).1) ∧
      (∀ e' q, f e' = Sum.inr q →
        (a e'.1 (endParam e'.2, 0)).1 = G.map₂ (a₂ q.1 (endParam q.2, 0)).1) ∧
      (∀ e' q, f e' = Sum.inl q →
        (a e'.1 (endParam e'.2, 0)).2 = (a₁ q.1 (endParam q.2, 0)).2) ∧
      (∀ e' q, f e' = Sum.inr q →
        (a e'.1 (endParam e'.2, 0)).2 = (a₂ q.1 (endParam q.2, 0)).2) ∧
      ∀ (σ₁ : Fin m₁ → Bool → ℤˣ) (σ₂ : Fin m₂ → Bool → ℤˣ),
        (∃ K₁ K₂, (StatedTangle.ofParam hp fun k e =>
          Sum.elim (fun q => σ₁ q.1 q.2) (fun q => σ₂ q.1 q.2) (f (k, e))).IsGluing
            G.map₁ G.map₂ K₁ K₂) ∧
        ∀ {R : Type u₁} [CommRing R] {M₁ : Type u₂} {M₂ : Type u₃} [AddCommMonoid M₁]
          [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
          (g₁ : StatedSurfaceTangle (𝓡∂ 2) S₁ → M₁) (g₂ : StatedSurfaceTangle (𝓡∂ 2) S₂ → M₂),
          (∀ T T' : StatedSurfaceTangle (𝓡∂ 2) S₁, T.IsotopicB T' → g₁ T = g₁ T') →
          (∀ T T' : StatedSurfaceTangle (𝓡∂ 2) S₂, T.IsotopicB T' → g₂ T = g₂ T') →
          IsQuantumTrace.stateSum (R := R) G.map₁ G.map₂ g₁ g₂
              (StatedTangle.ofParam hp fun k e =>
                Sum.elim (fun q => σ₁ q.1 q.2) (fun q => σ₂ q.1 q.2) (f (k, e))) =
            ∑ t : Fin N → ℤˣ, g₁ (StatedTangle.ofParam hp₁ (restate σ₁ ends₁ t)) ⊗ₜ[R]
              g₂ (StatedTangle.ofParam hp₂ (restate σ₂ ends₂ t)) := by
  classical
  obtain ⟨x₁, -⟩ := lam₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, -⟩ := lam₂.edgeSet_nonempty G.edge₂
  have : Nonempty S₁ := ⟨x₁⟩
  have : Nonempty S₂ := ⟨x₂⟩
  have := lam₁.t2Space
  have := lam₂.t2Space
  have hcut := G.isWallCut_sumElim h hsm₁ hsm₂ hG₁ hG₂
  have h₀ := IsTangleParam.sum_append o₁ o₂ hp₁ hp₂
  -- the ends of the two tangles as ends of their union
  obtain ⟨ψ, hψL, hψR⟩ : ∃ ψ : Fin (m₁ + m₂) × Bool ≃ (Fin m₁ × Bool) ⊕ (Fin m₂ × Bool),
      (∀ k e, ψ (Fin.castAdd m₂ k, e) = Sum.inl (k, e)) ∧
        ∀ k e, ψ (Fin.natAdd m₁ k, e) = Sum.inr (k, e) :=
    ⟨(Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) Bool), fun k e => by simp, fun k e => by simp⟩
  have hmidL : ∀ (k : Fin m₁) (p : ℝ × ℝ),
      Fin.append (fun k => Prod.map Sum.inl (id : ℝ → ℝ) ∘ a₁ k)
        (fun k => Prod.map Sum.inr (id : ℝ → ℝ) ∘ a₂ k) (Fin.castAdd m₂ k) p =
        ((Sum.inl (a₁ k p).1 : S₁ ⊕ S₂), (a₁ k p).2) := fun k p => by
    rw [Fin.append_left]
    rfl
  have hmidR : ∀ (k : Fin m₂) (p : ℝ × ℝ),
      Fin.append (fun k => Prod.map Sum.inl (id : ℝ → ℝ) ∘ a₁ k)
        (fun k => Prod.map Sum.inr (id : ℝ → ℝ) ∘ a₂ k) (Fin.natAdd m₁ k) p =
        ((Sum.inr (a₂ k p).1 : S₁ ⊕ S₂), (a₂ k p).2) := fun k p => by
    rw [Fin.append_right]
    rfl
  obtain ⟨endsA, hendsA⟩ : ∃ endsA : Fin N → Fin (m₁ + m₂) × Bool,
      ∀ i, endsA i = (Fin.castAdd m₂ (ends₁ i).1, (ends₁ i).2) := ⟨_, fun _ => rfl⟩
  obtain ⟨endsB, hendsB⟩ : ∃ endsB : Fin N → Fin (m₁ + m₂) × Bool,
      ∀ i, endsB i = (Fin.natAdd m₁ (ends₂ i).1, (ends₂ i).2) := ⟨_, fun _ => rfl⟩
  have hψA : ∀ i, ψ (endsA i) = Sum.inl (ends₁ i) := fun i => by rw [hendsA, hψL]
  have hψB : ∀ i, ψ (endsB i) = Sum.inr (ends₂ i) := fun i => by rw [hendsB, hψR]
  have hA : Injective endsA := fun i i' hii =>
    hi₁ (Sum.inl_injective ((hψA i).symm.trans ((congrArg ψ hii).trans (hψA i'))))
  have hB : Injective endsB := fun i i' hii =>
    hi₂ (Sum.inr_injective ((hψB i).symm.trans ((congrArg ψ hii).trans (hψB i'))))
  have hAB : ∀ i i', endsA i ≠ endsB i' := fun i i' hii =>
    Sum.inl_ne_inr ((hψA i).symm.trans ((congrArg ψ hii).trans (hψB i')))
  have hrA : ∀ q : Fin m₁ × Bool, (Fin.castAdd m₂ q.1, q.2) ∈ range endsA ↔ q ∈ range ends₁ :=
    fun q => ⟨fun ⟨i, hi⟩ => ⟨i, Sum.inl_injective ((hψA i).symm.trans
      ((congrArg ψ hi).trans (hψL _ _)))⟩, fun ⟨i, hi⟩ => ⟨i, by rw [hendsA, hi]⟩⟩
  have hrB : ∀ q : Fin m₂ × Bool, (Fin.natAdd m₁ q.1, q.2) ∈ range endsB ↔ q ∈ range ends₂ :=
    fun q => ⟨fun ⟨i, hi⟩ => ⟨i, Sum.inr_injective ((hψB i).symm.trans
      ((congrArg ψ hi).trans (hψR _ _)))⟩, fun ⟨i, hi⟩ => ⟨i, by rw [hendsB, hi]⟩⟩
  have hrAB : ∀ q : Fin m₁ × Bool, (Fin.castAdd m₂ q.1, q.2) ∉ range endsB :=
    fun q ⟨i, hi⟩ => Sum.inr_ne_inl ((hψB i).symm.trans ((congrArg ψ hi).trans (hψL _ _)))
  have hrBA : ∀ q : Fin m₂ × Bool, (Fin.natAdd m₁ q.1, q.2) ∉ range endsA :=
    fun q ⟨i, hi⟩ => Sum.inl_ne_inr ((hψA i).symm.trans ((congrArg ψ hi).trans (hψR _ _)))
  have hW : ∀ q : Fin (m₁ + m₂) × Bool,
      Sum.elim G.map₁ G.map₂
        (Fin.append (fun k => Prod.map Sum.inl (id : ℝ → ℝ) ∘ a₁ k)
          (fun k => Prod.map Sum.inr (id : ℝ → ℝ) ∘ a₂ k) q.1 (endParam q.2, 0)).1 ∈
        lam.edgeSet (G.edgeMap₁ G.edge₁) ↔ q ∈ range endsA ∨ q ∈ range endsB := by
    rintro ⟨k, e⟩
    induction k using Fin.addCases with
    | left k =>
      rw [hmidL]
      change G.map₁ (a₁ k (endParam e, 0)).1 ∈ _ ↔ _
      rw [G.map₁_mem_edgeSet_iff, hr₁ (k, e), ← hrA (k, e)]
      exact ⟨Or.inl, fun h1 => h1.resolve_right (hrAB (k, e))⟩
    | right k =>
      rw [hmidR]
      change G.map₂ (a₂ k (endParam e, 0)).1 ∈ _ ↔ _
      rw [G.edgeMap₁_edge₁, G.map₂_mem_edgeSet_iff, hr₂ (k, e), ← hrB (k, e)]
      exact ⟨Or.inr, fun h1 => h1.resolve_left (hrBA (k, e))⟩
  have hmatch' : ∀ i, Prod.map (Sum.elim G.map₁ G.map₂) (id : ℝ → ℝ)
      (Fin.append (fun k => Prod.map Sum.inl (id : ℝ → ℝ) ∘ a₁ k)
        (fun k => Prod.map Sum.inr (id : ℝ → ℝ) ∘ a₂ k) (endsA i).1
        (endParam (endsA i).2, 0)) =
      Prod.map (Sum.elim G.map₁ G.map₂) (id : ℝ → ℝ)
        (Fin.append (fun k => Prod.map Sum.inl (id : ℝ → ℝ) ∘ a₁ k)
          (fun k => Prod.map Sum.inr (id : ℝ → ℝ) ∘ a₂ k) (endsB i).1
          (endParam (endsB i).2, 0)) := fun i => by
    rw [hendsA i, hendsB i, hmidL, hmidR]
    exact Prod.ext (hmatch i).1 (hmatch i).2
  obtain ⟨c', a', h', n', m', c, a, hp, f, hiso, hcount, hinj, hrange, hbase, hlifts⟩ :=
    hcut.exists_isTangleParam_lifts_of_pairs h₀ hA hB hAB hW hmatch'
  have hbaseL : ∀ e' q, ψ (f e') = Sum.inl q →
      (a e'.1 (endParam e'.2, 0)).1 = G.map₁ (a₁ q.1 (endParam q.2, 0)).1 := by
    intro e' q hq
    have h1 : f e' = (Fin.castAdd m₂ q.1, q.2) := ψ.injective (hq.trans (hψL _ _).symm)
    rw [hbase e', h1, hmidL]
    rfl
  have hbaseR : ∀ e' q, ψ (f e') = Sum.inr q →
      (a e'.1 (endParam e'.2, 0)).1 = G.map₂ (a₂ q.1 (endParam q.2, 0)).1 := by
    intro e' q hq
    have h1 : f e' = (Fin.natAdd m₁ q.1, q.2) := ψ.injective (hq.trans (hψR _ _).symm)
    rw [hbase e', h1, hmidR]
    rfl
  have hheightL : ∀ e' q, ψ (f e') = Sum.inl q →
      (a e'.1 (endParam e'.2, 0)).2 = (a₁ q.1 (endParam q.2, 0)).2 := by
    intro e' q hq
    have h1 : f e' = (Fin.castAdd m₂ q.1, q.2) := ψ.injective (hq.trans (hψL _ _).symm)
    rw [hbase e', h1, hmidL]
    rfl
  have hheightR : ∀ e' q, ψ (f e') = Sum.inr q →
      (a e'.1 (endParam e'.2, 0)).2 = (a₂ q.1 (endParam q.2, 0)).2 := by
    intro e' q hq
    have h1 : f e' = (Fin.natAdd m₁ q.1, q.2) := ψ.injective (hq.trans (hψR _ _).symm)
    rw [hbase e', h1, hmidR]
    rfl
  refine ⟨n', m', c, a, hp, fun e' => ψ (f e'), hcount, ψ.injective.comp hinj, fun q => ?_,
    fun q => ?_, hbaseL, hbaseR, hheightL, hheightR, fun σ₁ σ₂ => ?_⟩
  · rw [← hrA q]
    constructor
    · rintro ⟨e', he'⟩ hq
      exact ((hrange _).1 ⟨e', ψ.injective (he'.trans (hψL _ _).symm)⟩).1 hq
    · intro hq
      obtain ⟨e', he'⟩ := (hrange _).2 ⟨hq, hrAB q⟩
      exact ⟨e', (congrArg ψ he').trans (hψL _ _)⟩
  · rw [← hrB q]
    constructor
    · rintro ⟨e', he'⟩ hq
      exact ((hrange _).1 ⟨e', ψ.injective (he'.trans (hψR _ _).symm)⟩).2 hq
    · intro hq
      obtain ⟨e', he'⟩ := (hrange _).2 ⟨hrBA q, hq⟩
      exact ⟨e', (congrArg ψ he').trans (hψR _ _)⟩
  -- the states of the union
  have hσ : ∀ q : Fin (m₁ + m₂) × Bool,
      Sum.elim (fun q : Fin m₁ × Bool => σ₁ q.1 q.2) (fun q : Fin m₂ × Bool => σ₂ q.1 q.2)
        (ψ q) = Fin.append σ₁ σ₂ q.1 q.2 := by
    rintro ⟨k, e⟩
    induction k using Fin.addCases with
    | left k => rw [hψL, Fin.append_left]; rfl
    | right k => rw [hψR, Fin.append_right]; rfl
  have hK : (fun k e => Sum.elim (fun q : Fin m₁ × Bool => σ₁ q.1 q.2)
      (fun q : Fin m₂ × Bool => σ₂ q.1 q.2) (ψ (f (k, e)))) =
      fun k e => Fin.append σ₁ σ₂ (f (k, e)).1 (f (k, e)).2 :=
    funext fun k => funext fun e => hσ _
  rw [hK]
  obtain ⟨hl, hlinj⟩ := hlifts (Fin.append σ₁ σ₂)
  have hre : ∀ t : Fin N → ℤˣ, restate (restate (Fin.append σ₁ σ₂) endsA t) endsB t =
      Fin.append (restate σ₁ ends₁ t) (restate σ₂ ends₂ t) := by
    intro t
    funext k e
    induction k using Fin.addCases with
    | left k =>
      rw [Fin.append_left, restate_apply_of_notMem _ _ (p := (Fin.castAdd m₂ k, e)) (hrAB (k, e))]
      by_cases hq : (k, e) ∈ range ends₁
      · obtain ⟨i, hi⟩ := hq
        have h1 := restate_apply_of_injective (Fin.append σ₁ σ₂) hA t i
        have h2 := restate_apply_of_injective σ₁ hi₁ t i
        have h3 : endsA i = (Fin.castAdd m₂ k, e) := by rw [hendsA, hi]
        rw [hi] at h2
        rw [h3] at h1
        exact h1.trans h2.symm
      · rw [restate_apply_of_notMem _ _ (p := (Fin.castAdd m₂ k, e)) (mt (hrA (k, e)).1 hq),
          restate_apply_of_notMem _ _ (p := (k, e)) hq, Fin.append_left]
    | right k =>
      rw [Fin.append_right]
      by_cases hq : (k, e) ∈ range ends₂
      · obtain ⟨i, hi⟩ := hq
        have h1 := restate_apply_of_injective (restate (Fin.append σ₁ σ₂) endsA t) hB t i
        have h2 := restate_apply_of_injective σ₂ hi₂ t i
        have h3 : endsB i = (Fin.natAdd m₁ k, e) := by rw [hendsB, hi]
        rw [hi] at h2
        rw [h3] at h1
        exact h1.trans h2.symm
      · rw [restate_apply_of_notMem _ _ (p := (Fin.natAdd m₁ k, e)) (mt (hrB (k, e)).1 hq),
          restate_apply_of_notMem _ _ (p := (Fin.natAdd m₁ k, e)) (hrBA (k, e)),
          restate_apply_of_notMem _ _ (p := (k, e)) hq, Fin.append_right]
  refine ⟨?_, fun {R} _ {M₁ M₂} _ _ _ _ g₁ g₂ hg₁ hg₂ => ?_⟩
  · have h1 : StatedTangle.ofParam h'
        (restate (restate (Fin.append σ₁ σ₂) endsA 1) endsB 1) ∈
        IsSplittingHom.lifts (Sum.elim G.map₁ G.map₂)
          (StatedTangle.ofParam hp fun k e => Fin.append σ₁ σ₂ (f (k, e)).1 (f (k, e)).2) := by
      rw [hl]
      exact ⟨1, rfl⟩
    obtain ⟨K₁, K₂, hB', hE'⟩ := StatedTangle.exists_sum_parts_boundary o₁ o₂
      (StatedTangle.ofParam h' (restate (restate (Fin.append σ₁ σ₂) endsA 1) endsB 1))
    exact ⟨K₁, K₂, (StatedTangle.isGluing_iff_mem_lifts_sumElim G.boundaryGluing hB' hE').2 h1⟩
  · have hsum := StatedTangle.finsum_lifts_sumElim o₁ o₂ G.boundaryGluing
      (fun T₁ T₂ => g₁ T₁ ⊗ₜ[R] g₂ T₂)
      (fun T => g₁ (T.boundaryPart (isSummand_inl o₁ o₂)) ⊗ₜ[R]
        g₂ (T.boundaryPart (isSummand_inr o₁ o₂)))
      (fun T₁ T₂ T hT hT' => by
        have e₁ : T.boundaryPart (isSummand_inl o₁ o₂) = T₁ :=
          Subtype.ext (Prod.ext (by rw [StatedTangle.boundaryPart_fst, hT,
            preimage_prodMap_inl_union]) (funext fun l => by
              rw [StatedTangle.boundaryPart_snd, hT' l, preimage_prodMap_inl_union]))
        have e₂ : T.boundaryPart (isSummand_inr o₁ o₂) = T₂ :=
          Subtype.ext (Prod.ext (by rw [StatedTangle.boundaryPart_fst, hT,
            preimage_prodMap_inr_union]) (funext fun l => by
              rw [StatedTangle.boundaryPart_snd, hT' l, preimage_prodMap_inr_union]))
        rw [e₁, e₂])
      (StatedTangle.ofParam hp fun k e => Fin.append σ₁ σ₂ (f (k, e)).1 (f (k, e)).2)
    refine hsum.symm.trans ?_
    rw [hl, finsum_mem_range hlinj, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hisoT := hiso (restate (restate (Fin.append σ₁ σ₂) endsA t) endsB t)
    rw [← hg₁ _ _ (hisoT.boundaryPart (isSummand_inl o₁ o₂)),
      ← hg₂ _ _ (hisoT.boundaryPart (isSummand_inr o₁ o₂)), hre t,
      StatedTangle.boundaryPart_inl_ofParam_sum o₁ o₂ hp₁ hp₂,
      StatedTangle.boundaryPart_inr_ofParam_sum o₁ o₂ hp₁ hp₂]

end Gluing

end Surface.IdealTriangulation

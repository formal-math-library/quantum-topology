/-
Lifting an interior diffeotopy that keeps the wall points of a tangle through a cut map.
-/
import Canon.Lemmas.Skein.Cut.Lift
import Canon.Lemmas.Skein.Wall.Ambient

/-!
# Lifting an interior diffeotopy through a cut map

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`), let a boundary
tangle of `S₁` sweep out the preimage of a set `B` of `S × ℝ`, and let `Φ` be an interior
diffeotopy of `S × ℝ` (`Skein.IsInteriorDiffeotopy`) which, at the times `u ∈ [0, 1]`, fixes the
points of `B` over the wall and sends no other point of `B` over the wall.  Then the tangle
upstairs follows `Φ`: there is a smooth family of boundary tangles of `S₁`, the given one at the
time `0`, the preimage of `Φ 1 '' B` at the time `1`, whose ends do not move
(`Skein.IsCutMap.exists_lift_isInteriorDiffeotopy`).

The closed bands and the inner points of the rectangles lie off the wall at all times, where
the cut map has a smooth inverse (`Skein.IsCutMap.exists_leftInverse`); the closed bands are
carried back by it, after one clamp of their width.  Each rectangle is lifted for all times at
once, by one continuous lift on the product of the line with the closed rectangle
(`Skein.exists_continuousOn_lift_of_convex`), which is smooth because the cut map is an
immersion (`Skein.contMDiffOn_of_comp`).  Over an end the lift stays in one finite fibre, so it
does not depend on the time, and at the time `0` it is the given end.  The family must be
smooth for all real times, while the diffeotopy is controlled for `u ∈ [0, 1]` only: the time is
clamped by a smooth step.

## Main results

* `Skein.IsCutMap.exists_lift_isInteriorDiffeotopy`: the lift of an interior diffeotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}

namespace IsCutMap

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two points of the thickened cut surface with the same image in the thickened surface, one
of which is not a boundary point, are equal. -/
theorem prodMap_eq_of_notMem_boundary (hj : IsCutMap j W) {p q : S₁ × ℝ}
    (h : Prod.map j (id : ℝ → ℝ) p = Prod.map j (id : ℝ → ℝ) q)
    (hp : p ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ)) : p = q :=
  Prod.ext (hj.eq_of_notMem_wall (congrArg (fun r : S × ℝ => r.1) h) fun hw =>
    hp ((hj.mem_boundary_prod_iff p).2 (Or.inr hw))) (congrArg (fun r : S × ℝ => r.2) h)

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **A tangle over the image of a tangle.**  Let `(c₁, a₁)` be a tangle of the cut surface and
`Ψ` an injective immersion of `S × ℝ` which preserves the boundary and sends no point of the
image of the tangle over the wall, unless it is the image of a boundary point.  Closed bands `C`
and smooth rectangles `A` of the cut surface which lie, point by point, over the images under
`Ψ` of the images of the bands of the tangle, and whose rectangles have the ends of the tangle,
are a tangle of the cut surface. -/
theorem isTangleParam_of_prodMap_eq (hj : IsCutMap j W) {n m : ℕ}
    {c₁ C : Fin n → ℝ × ℝ → S₁ × ℝ} {a₁ A : Fin m → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) {Ψ : S × ℝ → S × ℝ}
    (hΨ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ) (hΨi : Injective Ψ)
    (hΨd : ∀ x, Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ x))
    (hΨb : ∀ x, Ψ x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hoff : ∀ x ∈ bandSystemSet c₁ a₁, x ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) →
      (Ψ (Prod.map j id x)).1 ∉ W)
    (hC : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) C)
    (hCval : ∀ i s t, |t| ≤ 1 →
      Prod.map j (id : ℝ → ℝ) (C i (s, t)) = Ψ (Prod.map j id (c₁ i (s, t))))
    (hA : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (A k) bandRect)
    (hAval : ∀ k, ∀ p ∈ bandRect,
      Prod.map j (id : ℝ → ℝ) (A k p) = Ψ (Prod.map j id (a₁ k p)))
    (hAend : ∀ k, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → A k p = a₁ k p) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) C A := by
  obtain ⟨⟨hcband, hasm, hader, haemb, habd, hdisj⟩, hends, hmono, hheights⟩ := h₁
  have hJsm := hj.contMDiff_prodMap
  have hamem : ∀ k, ∀ p ∈ bandRect, a₁ k p ∈ bandSystemSet c₁ a₁ := fun k p hp =>
    Or.inr (mem_iUnion.2 ⟨k, p, hp, rfl⟩)
  have hcint : ∀ i s t, |t| ≤ 1 →
      c₁ i (s, t) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := fun i s t ht hb =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hcband.2.2.2.2 i s t ht) hb
  have hAend'' : ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, A k (t, s) = a₁ k (t, s) :=
    fun k t ht s hs => hAend k (t, s) (mk_mem_bandRect_of_mem_pair ht hs) ht
  -- a rectangle meets the boundary exactly in its ends
  have hbdA : ∀ k, ∀ p ∈ bandRect,
      (A k p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro k p hp
    constructor
    · intro hb
      by_contra hne
      have hnb : a₁ k p ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := fun h =>
        hne ((habd k p hp).1 h)
      rcases (hj.mem_boundary_prod_iff (A k p)).1 hb with h | h
      · have h1 : Ψ (Prod.map j id (a₁ k p)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
          rw [← hAval k p hp]
          exact TangleStack.mem_boundary_prod_real_iff.2 h
        have h2 : j (a₁ k p).1 ∈ (𝓡∂ 2).boundary S :=
          TangleStack.mem_boundary_prod_real_iff.1 ((hΨb _).1 h1)
        exact hnb ((hj.mem_boundary_prod_iff (a₁ k p)).2 (Or.inl h2))
      · have h1 : (Ψ (Prod.map j id (a₁ k p))).1 ∈ W := by
          rw [← hAval k p hp]
          exact h
        exact hoff _ (hamem k p hp) hnb h1
    · intro h
      rw [hAend k p hp h]
      exact (habd k p hp).2 h
  refine ⟨⟨hC, hA, fun k p hp => ?_, fun k k' p hp p' hp' heq => ?_, hbdA, ?_⟩,
    fun k t ht s hs => ?_, fun k t ht => ?_, ?_⟩
  · -- the differential of a rectangle is injective, because that of its image is
    have huniq := TangleStack.uniqueMDiffOn_bandRect p hp
    have h1 := mfderiv_comp_mfderivWithin p
      (hJsm.mdifferentiableAt (by simp) :
        MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Prod.map j (id : ℝ → ℝ)) (A k p))
      (((hA k).mdifferentiableOn (by simp)) p hp) huniq
    have h2 := mfderiv_comp_mfderivWithin p
      ((hΨ.comp hJsm).mdifferentiableAt (by simp) :
        MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Ψ ∘ Prod.map j (id : ℝ → ℝ)) (a₁ k p))
      (((hasm k).mdifferentiableOn (by simp)) p hp) huniq
    have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ) ∘ A k) bandRect p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          ((Ψ ∘ Prod.map j (id : ℝ → ℝ)) ∘ a₁ k) bandRect p :=
      mfderivWithin_congr (fun q hq => hAval k q hq) (hAval k p hp)
    have h4 : Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Ψ ∘ Prod.map j (id : ℝ → ℝ)) (a₁ k p)) := by
      rw [mfderiv_comp _ (hΨ.mdifferentiableAt (by simp)) (hJsm.mdifferentiableAt (by simp))]
      exact (hΨd _).comp (hj.injective_mfderiv_prodMap _)
    have h5 : Injective ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map j (id : ℝ → ℝ)) (A k p)).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (A k) bandRect p)) := by
      rw [← h1, h3, h2]
      exact h4.comp (hader k p hp)
    exact Injective.of_comp h5
  · -- the rectangles are embedded and pairwise disjoint
    have h1 : Prod.map j (id : ℝ → ℝ) (a₁ k p) = Prod.map j id (a₁ k' p') := by
      apply hΨi
      rw [← hAval k p hp, ← hAval k' p' hp', heq]
    by_cases hb : a₁ k p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ)
    · have hb' : a₁ k' p' ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
        rw [hj.mem_boundary_prod_iff] at hb ⊢
        rwa [show j (a₁ k' p').1 = j (a₁ k p).1 from
          (congrArg (fun r : S × ℝ => r.1) h1).symm]
      refine haemb k k' p hp p' hp' ?_
      rw [← hAend k p hp ((habd k p hp).1 hb), ← hAend k' p' hp' ((habd k' p' hp').1 hb'), heq]
    · exact haemb k k' p hp p' hp' (hj.prodMap_eq_of_notMem_boundary h1 hb)
  · -- no closed band meets a rectangle
    rw [Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨k, p, hp, hpe⟩ := mem_iUnion.1 hx
    have h1 : Prod.map j (id : ℝ → ℝ) (c₁ i (s, t)) = Prod.map j id (a₁ k p) := by
      apply hΨi
      rw [← hCval i s t ht, ← hAval k p hp, hpe]
    have h2 : c₁ i (s, t) = a₁ k p := hj.prodMap_eq_of_notMem_boundary h1 (hcint i s t ht)
    exact Set.disjoint_left.1 hdisj ⟨i, s, t, ht, rfl⟩ (h2 ▸ mem_iUnion.2 ⟨k, p, hp, rfl⟩)
  · -- the ends are the given ends
    rw [hAend'' k t ht s hs, hAend'' k t ht 0 ⟨by norm_num, zero_le_one⟩]
    exact hends k t ht s hs
  · exact (hmono k t ht).congr fun s hs => by rw [hAend'' k t ht s hs]
  · -- the boundary points are boundary points of the given tangle
    have hbdpt : ∀ x ∈ bandSystemSet C A,
        x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) → x ∈ bandSystemSet c₁ a₁ := by
      rintro x (⟨i, s, t, ht, rfl⟩ | hx) hb
      · exact absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hC.2.2.2.2 i s t ht))
      · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
        rw [hAend k p hp ((hbdA k p hp).1 hb)]
        exact hamem k p hp
    intro x hx y hy hxb hyb hcomp hh
    exact hheights x (hbdpt x hx hxb) y (hbdpt y hy hyb) hxb hyb hcomp hh

/-- **The lift of an interior diffeotopy.**  Let the tangle `(c₁, a₁)` of the cut surface sweep
out the preimage of `B`, and let `Φ` be an interior diffeotopy of `S × ℝ` which, for
`u ∈ [0, 1]`, fixes the points of `B` over the wall and sends no other point of `B` over the
wall.  Then the tangle upstairs follows `Φ`: there is a smooth family of tangle parametrisations
of the cut surface, sweeping out the given tangle at `u = 0` and the preimage of `Φ 1 '' B` at
`u = 1`, whose ends do not move. -/
theorem exists_lift_isInteriorDiffeotopy [T2Space S₁] (hj : IsCutMap j W)
    {n₁ m₁ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) {B : Set (S × ℝ)}
    (hB : bandSystemSet c₁ a₁ = Prod.map j id ⁻¹' B) {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ B, p.1 ∈ W → Φ u p = p)
    (hnew : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ B, (Φ u p).1 ∈ W → p.1 ∈ W) :
    ∃ (C : ℝ → Fin n₁ → ℝ × ℝ → S₁ × ℝ) (A : ℝ → Fin m₁ → ℝ × ℝ → S₁ × ℝ),
      IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) C A ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) (C u) (A u)) ∧
      bandSystemSet (C 0) (A 0) = bandSystemSet c₁ a₁ ∧
      bandSystemSet (C 1) (A 1) = Prod.map j id ⁻¹' (Φ 1 '' B) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
        A u k (t, s) = a₁ k (t, s) := by
  obtain ⟨⟨hcband, hasm, -, -, habd, -⟩, -, -, -⟩ := id h₁
  -- the clamp of the time
  set χ : ℝ → ℝ := Real.smoothTransition with hχ
  have hχmem : ∀ u, χ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hχ0 : χ 0 = 0 := Real.smoothTransition.zero
  have hχ1 : χ 1 = 1 := Real.smoothTransition.one
  have hχsm : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  have hJsm := hj.contMDiff_prodMap
  have hslice : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (u, p) :=
    fun u => contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  -- the points of the tangle upstairs
  have hmemB : ∀ x ∈ bandSystemSet c₁ a₁, Prod.map j id x ∈ B := fun x hx => by
    rw [hB] at hx
    exact hx
  have hcmem : ∀ i s t, |t| ≤ 1 → c₁ i (s, t) ∈ bandSystemSet c₁ a₁ := fun i s t ht =>
    Or.inl ⟨i, s, t, ht, rfl⟩
  have hamem : ∀ k, ∀ p ∈ bandRect, a₁ k p ∈ bandSystemSet c₁ a₁ := fun k p hp =>
    Or.inr (mem_iUnion.2 ⟨k, p, hp, rfl⟩)
  have hcint : ∀ i s t, |t| ≤ 1 →
      c₁ i (s, t) ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := fun i s t ht hb =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hcband.2.2.2.2 i s t ht) hb
  -- where the diffeotopy sends them
  have hΦoff : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandSystemSet c₁ a₁,
      x ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) → (Φ v (Prod.map j id x)).1 ∉ W :=
    fun v hv x hx hxb hw =>
      hxb ((hj.mem_boundary_prod_iff x).2 (Or.inr (hnew v hv _ (hmemB x hx) hw)))
  have hΦfix : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandSystemSet c₁ a₁,
      x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) →
      Φ v (Prod.map j id x) = Prod.map j id x := by
    intro v hv x hx hxb
    rcases (hj.mem_boundary_prod_iff x).1 hxb with h | h
    · exact hΦ.apply_of_mem_boundary hv (TangleStack.mem_boundary_prod_real_iff.2 h)
    · exact hfix v hv _ (hmemB x hx) h
  have hΦJd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : S₁ × ℝ, Injective
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun y => Φ v (Prod.map j id y)) x) := by
    intro v hv x
    have h1 : (fun y => Φ v (Prod.map j id y)) = Φ v ∘ Prod.map j id := rfl
    rw [h1, mfderiv_comp x ((hΦ.contMDiff_apply v).mdifferentiableAt (by simp))
      (hJsm.mdifferentiableAt (by simp))]
    exact (hΦ.injective_mfderiv v hv _).comp (hj.injective_mfderiv_prodMap x)
  -- the closed bands downstairs, moved by the diffeotopy
  have hFband : ∀ v ∈ Icc (0 : ℝ) 1, IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun i p => Φ v (Prod.map j id (c₁ i p))) := by
    intro v hv
    refine hcband.comp_of_injOn (f := fun x => Φ v (Prod.map j id x))
      ((hΦ.contMDiff_apply v).comp hJsm) ?_ (fun x _ => hΦJd v hv x) ?_
    · rintro x ⟨i, s, t, ht, rfl⟩ y - hxy
      exact hj.prodMap_eq_of_notMem_boundary (hΦ.injective v hv hxy) (hcint i s t ht)
    · rintro x ⟨i, s, t, ht, rfl⟩
      rw [hΦ.isInteriorPoint_apply_iff hv, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      exact hcint i s t ht (TangleStack.mem_boundary_prod_real_iff.2
        (hj.mem_boundary _ (TangleStack.mem_boundary_prod_real_iff.1 hb)))
  have hU : IsOpen {p : S × ℝ | p.1 ∉ W} := hj.isClosed_wall.isOpen_compl.preimage continuous_fst
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_mem_of_isOpen
    (F := fun v i p => Φ v (Prod.map j id (c₁ i p)))
    (fun i => hΦ.contMDiff.continuous.comp (continuous_fst.prodMk
      (hJsm.continuous.comp ((hcband.1 i).continuous.comp continuous_snd))))
    hFband hU fun v hv i s t ht => hΦoff v hv _ (hcmem i s t ht) (hcint i s t ht)
  obtain ⟨g, hg, hgj⟩ := hj.exists_leftInverse
  have hjg : ∀ y, y ∉ W → j (g y) = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := hj.surjective y
    rw [hgj x hy]
  -- the closed bands upstairs
  set D : ℝ → Fin n₁ → ℝ × ℝ → S × ℝ := fun u i p =>
    Φ (χ u) (Prod.map j id (c₁ i (p.1, widthClamp δ p.2))) with hD
  have hDW : ∀ u i p, (D u i p).1 ∉ W := fun u i p =>
    hδU (χ u) (hχmem u) i p.1 _ (abs_widthClamp_lt hδ p.2)
  have hDsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => D q.1 i q.2 := by
    intro i
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × ℝ × ℝ => χ q.1 :=
      (hχsm.comp contDiff_fst).contMDiff
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ × ℝ =>
        (q.2.1, widthClamp δ q.2.2) :=
      contMDiff_iff_contDiff.2 ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_widthClamp δ).comp (contDiff_snd.comp contDiff_snd)))
    exact hΦ.contMDiff.comp (h1.prodMk (hJsm.comp ((hcband.1 i).comp h2)))
  set C : ℝ → Fin n₁ → ℝ × ℝ → S₁ × ℝ := fun u i p => (g (D u i p).1, (D u i p).2) with hC
  have hJC : ∀ u i p, Prod.map j (id : ℝ → ℝ) (C u i p) = D u i p := fun u i p =>
    Prod.ext (hjg _ (hDW u i p)) rfl
  have hCsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => C q.1 i q.2 := fun i =>
    (hg.comp_contMDiff (hDsm i).fst fun q => hDW q.1 i q.2).prodMk (hDsm i).snd
  have hCband : ∀ u, IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (C u) := by
    intro u
    have hDb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D u) :=
      (hFband (χ u) (hχmem u)).comp_widthClamp hδ
    refine hj.isBandFamily_of_prodMap (fun i => ?_) ?_ fun i p => ?_
    · exact (hCsm i).comp (hslice u)
    · simp only [hJC]
      exact hDb
    · rw [show j (C u i p).1 = (D u i p).1 from hjg _ (hDW u i p)]
      exact hDW u i p
  have hCval : ∀ u i s t, |t| ≤ 1 →
      Prod.map j (id : ℝ → ℝ) (C u i (s, t)) = Φ (χ u) (Prod.map j id (c₁ i (s, t))) := by
    intro u i s t ht
    rw [hJC]
    change Φ (χ u) (Prod.map j id (c₁ i (s, widthClamp δ t))) = _
    rw [widthClamp_of_abs_le hδ (by linarith)]
  -- the rectangles: one continuous lift in the time and the point together
  have hβ : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => Φ (χ q.1) (Prod.map j id (a₁ k q.2)))
      ((univ : Set ℝ) ×ˢ bandRect) := by
    intro k
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ × ℝ => χ q.1)
        ((univ : Set ℝ) ×ˢ bandRect) := (hχsm.comp contDiff_fst).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => Prod.map j (id : ℝ → ℝ) (a₁ k q.2))
        ((univ : Set ℝ) ×ˢ bandRect) :=
      hJsm.comp_contMDiffOn
        ((hasm k).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
    exact hΦ.contMDiff.comp_contMDiffOn (h1.prodMk h2)
  have hinner : ∀ k, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a₁ k p ∉ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
    intro k p hp hb
    rcases (habd k p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩).1 hb with h | h
    · exact hp.1.1.ne' h
    · exact hp.1.2.ne h
  have hlift : ∀ k, ∃ G : ℝ × ℝ × ℝ → S₁, ContinuousOn G ((univ : Set ℝ) ×ˢ bandRect) ∧
      ∀ q ∈ (univ : Set ℝ) ×ˢ bandRect, j (G q) = (Φ (χ q.1) (Prod.map j id (a₁ k q.2))).1 := by
    intro k
    refine exists_continuousOn_lift_of_convex hj.isClosedMap hj.surjective hj.finite_preimage
      (R₀ := (univ : Set ℝ) ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (convex_univ.prod ((convex_Ioo (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)))
      (prod_mono subset_rfl (prod_mono Ioo_subset_Icc_self subset_rfl)) ?_
      (β := fun q => (Φ (χ q.1) (Prod.map j id (a₁ k q.2))).1) (hβ k).continuousOn.fst ?_
    · rw [closure_prod_eq, closure_prod_eq, closure_univ,
        closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Icc]
    · rintro q ⟨-, hq⟩ x x' hx hx'
      refine hj.eq_of_notMem_wall (hx.trans hx'.symm) ?_
      rw [hx]
      exact hΦoff (χ q.1) (hχmem q.1) _
        (hamem k q.2 ⟨Ioo_subset_Icc_self hq.1, hq.2⟩) (hinner k q.2 hq)
  choose G hG hGj using hlift
  have hGsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (G k) ((univ : Set ℝ) ×ˢ bandRect) :=
    fun k => contMDiffOn_of_comp hj.contMDiff hj.injective_mfderiv (hG k)
      (((contMDiffOn_prod_iff _).1 (hβ k)).1.congr fun q hq => hGj k q hq)
  set A : ℝ → Fin m₁ → ℝ × ℝ → S₁ × ℝ := fun u k p =>
    (G k (u, p), (Φ (χ u) (Prod.map j id (a₁ k p))).2) with hA
  have hJA : ∀ u k, ∀ p ∈ bandRect,
      Prod.map j (id : ℝ → ℝ) (A u k p) = Φ (χ u) (Prod.map j id (a₁ k p)) :=
    fun u k p hp => Prod.ext (hGj k (u, p) ⟨mem_univ _, hp⟩) rfl
  have hAsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 k q.2) ((univ : Set ℝ) ×ˢ bandRect) :=
    fun k => (hGsm k).prodMk ((contMDiffOn_prod_iff _).1 (hβ k)).2
  have hAusm : ∀ u k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (A u k) bandRect :=
    fun u k => (hAsm k).comp (hslice u).contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
  -- at a time where the clamp vanishes the rectangles are the given ones
  have hA0 : ∀ u, χ u = 0 → ∀ k, ∀ p ∈ bandRect, A u k p = a₁ k p := by
    intro u hu k
    have hopen : EqOn (A u k) (a₁ k) (Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      intro p hp
      have h1 := hJA u k p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
      rw [hu, hΦ.zero] at h1
      exact (hj.prodMap_eq_of_notMem_boundary h1.symm (hinner k p hp)).symm
    refine hopen.of_subset_closure (hAusm u k).continuousOn (hasm k).continuousOn
      (prod_mono Ioo_subset_Icc_self subset_rfl) ?_
    rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Icc]
    exact subset_rfl
  -- the ends do not move
  have hAend : ∀ u k, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      A u k (t, s) = a₁ k (t, s) := by
    intro u k t ht s hs
    have hp : ((t, s) : ℝ × ℝ) ∈ bandRect := mk_mem_bandRect_of_mem_pair ht hs
    have hb : a₁ k (t, s) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := (habd k _ hp).2 ht
    have hconst : ∀ v, Prod.map j (id : ℝ → ℝ) (A v k (t, s)) = Prod.map j id (a₁ k (t, s)) :=
      fun v => by rw [hJA v k _ hp, hΦfix (χ v) (hχmem v) _ (hamem k _ hp) hb]
    have hc : ContinuousOn (fun v : ℝ => G k (v, (t, s))) univ :=
      (hG k).comp (by fun_prop) fun v _ => ⟨mem_univ _, hp⟩
    have hm : MapsTo (fun v : ℝ => G k (v, (t, s))) univ (j ⁻¹' {j (a₁ k (t, s)).1}) :=
      fun v _ => congrArg (fun r : S × ℝ => r.1) (hconst v)
    have hG0 : G k (u, (t, s)) = G k (0, (t, s)) :=
      isPreconnected_univ.constant_of_mapsTo (hj.finite_preimage _).isDiscrete hc hm
        (mem_univ u) (mem_univ 0)
    have h0 := hA0 0 hχ0 k _ hp
    refine Prod.ext ?_ (congrArg (fun r : S × ℝ => r.2) (hconst u))
    change G k (u, (t, s)) = (a₁ k (t, s)).1
    rw [hG0]
    exact congrArg Prod.fst h0
  have hAend' : ∀ u k, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → A u k p = a₁ k p :=
    fun u k p hp h => hAend u k p.1 h p.2 hp.2
  -- the tangles of the family
  have htangle : ∀ u, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) (C u) (A u) := fun u =>
    hj.isTangleParam_of_prodMap_eq h₁ (hΦ.contMDiff_apply (χ u)) (hΦ.injective (χ u) (hχmem u))
      (hΦ.injective_mfderiv (χ u) (hχmem u))
      (fun x => hΦ.apply_mem_boundary_iff (hχmem u)) (hΦoff (χ u) (hχmem u)) (hCband u)
      (hCval u) (hAusm u) (hJA u) (hAend' u)
  -- the tangle at the time `0`
  have hset0 : bandSystemSet (C 0) (A 0) = bandSystemSet c₁ a₁ := by
    have hC0 : ∀ i s t, |t| ≤ 1 → C 0 i (s, t) = c₁ i (s, t) := by
      intro i s t ht
      have h1 := hCval 0 i s t ht
      rw [hχ0, hΦ.zero] at h1
      exact (hj.prodMap_eq_of_notMem_boundary h1.symm (hcint i s t ht)).symm
    have e1 : bandSet (C 0) = bandSet c₁ := by
      ext x
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, s, t, ht, (hC0 i s t ht).symm⟩
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨i, s, t, ht, hC0 i s t ht⟩
    have e2 : arcBandSet (A 0) = arcBandSet a₁ :=
      iUnion_congr fun k => image_congr fun p hp => hA0 0 hχ0 k p hp
    rw [bandSystemSet, bandSystemSet, e1, e2]
  -- the tangle at the time `1`
  have hset1 : bandSystemSet (C 1) (A 1) = Prod.map j id ⁻¹' (Φ 1 '' B) := by
    have hv1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hoffeq : ∀ z x : S₁ × ℝ, Prod.map j (id : ℝ → ℝ) z = Prod.map j id x →
        (Prod.map j (id : ℝ → ℝ) z).1 ∉ W → z = x := fun z x h hw =>
      Prod.ext (hj.eq_of_notMem_wall (congrArg (fun r : S × ℝ => r.1) h) hw)
        (congrArg (fun r : S × ℝ => r.2) h)
    ext x
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | hx)
      · exact ⟨_, hmemB _ (hcmem i s t ht), by rw [hCval 1 i s t ht, hχ1]⟩
      · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨_, hmemB _ (hamem k p hp), by rw [hJA 1 k p hp, hχ1]⟩
    · rintro ⟨b, hb, hbx⟩
      obtain ⟨y, rfl⟩ : ∃ y, Prod.map j (id : ℝ → ℝ) y = b :=
        (hj.surjective.prodMap surjective_id) b
      have hy : y ∈ bandSystemSet c₁ a₁ := by
        rw [hB]
        exact hb
      by_cases hyb : y ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ)
      · -- a boundary point does not move; the point over it is an end point, which stays
        have h1 : Prod.map j (id : ℝ → ℝ) x = Prod.map j id y := by
          rw [← hΦfix 1 hv1 y hy hyb]
          exact hbx.symm
        have hx : x ∈ bandSystemSet c₁ a₁ := by
          rw [hB]
          change Prod.map j id x ∈ B
          rw [h1]
          exact hb
        have hxb : x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
          rw [hj.mem_boundary_prod_iff] at hyb ⊢
          rwa [show j x.1 = j y.1 from congrArg (fun r : S × ℝ => r.1) h1]
        rcases hx with ⟨i, s, t, ht, rfl⟩ | hx
        · exact absurd hxb (hcint i s t ht)
        · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
          exact Or.inr (mem_iUnion.2 ⟨k, p, hp, hAend' 1 k p hp ((habd k p hp).1 hxb)⟩)
      · -- the image of another point lies off the wall, where the cut map is injective
        have hw : (Φ 1 (Prod.map j id y)).1 ∉ W := hΦoff 1 hv1 y hy hyb
        rcases hy with ⟨i, s, t, ht, rfl⟩ | hy
        · refine Or.inl ⟨i, s, t, ht, hoffeq _ _ ?_ ?_⟩
          · rw [hCval 1 i s t ht, hχ1]
            exact hbx
          · rw [hCval 1 i s t ht, hχ1]
            exact hw
        · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hy
          refine Or.inr (mem_iUnion.2 ⟨k, p, hp, hoffeq _ _ ?_ ?_⟩)
          · rw [hJA 1 k p hp, hχ1]
            exact hbx
          · rw [hJA 1 k p hp, hχ1]
            exact hw
  exact ⟨C, A, ⟨hCsm, hAsm⟩, fun u _ => htangle u, hset0, hset1, fun u _ => hAend u⟩

end IsCutMap

end Skein

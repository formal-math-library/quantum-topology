import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# What a union of ribbon graphs covers

A union of two ribbon graphs covers what the two cover, strands and coupons. A graph covers the
same along maps that agree near it.

## Main results

* `Canon.EmbeddedRibbonGraph.strandsAlong_id_graphUnion`
* `Canon.EmbeddedRibbonGraph.couponsAlong_id_graphUnion`
* `Canon.EmbeddedRibbonGraph.strandsAlong_congr`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T S : EmbeddedRibbonGraph κ Coupon I M) (h : Disjoint T.image S.image)

omit [FiniteDimensional ℝ E] in
/-- The strands of a union are those of the two parts. -/
theorem strandsAlong_id_graphUnion (U : Set M) :
    (T.union S h).strandsAlong I id U = T.strandsAlong I id U ∪ S.strandsAlong I id U := by
  simp only [strandsAlong_id_eq_ribbons, Skein.RibbonPicture.ofGraph_union]
  refine (congrArg (Set.image Skein.RibbonPoint.withRay) (Set.ext fun d => ?_)).trans
    (Set.image_union _ _ _)
  exact or_and_right

omit [FiniteDimensional ℝ E] in
/-- The coupons of a union are those of the two parts. -/
theorem couponsAlong_id_graphUnion :
    (T.union S h).couponsAlong id = T.couponsAlong id ∪ S.couponsAlong id := by
  simp only [couponsAlong_id_eq_coupons, Skein.RibbonPicture.ofGraph_union]
  exact Set.image_union _ _ _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] in
/-- What a graph covers depends only on the map near it. -/
theorem strandsAlong_congr {f g : M → N} (he : ∀ x ∈ T.image, f =ᶠ[nhds x] g) (U : Set M) :
    T.strandsAlong J f U = T.strandsAlong J g U := by
  refine Set.ext fun q => exists_congr fun e => exists_congr fun t => and_congr_right fun ht =>
    and_congr_right fun _ => ?_
  have h := he _ (.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩))
  simp only [differential, h.mfderiv_eq]
  have key : ∀ v : E', (⟨f (T.curve e t), v⟩ : TangentBundle J N) = ⟨g (T.curve e t), v⟩ :=
    fun v => congrArg (fun y => (⟨y, v⟩ : TangentBundle J N)) h.self_of_nhds
  exact Iff.of_eq (congrArg (q = ·) (Prod.ext rfl (Prod.ext (key _) rfl)))

end Canon.EmbeddedRibbonGraph

end

import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried

/-!
# Ribbon graphs pulled back point by point

A ribbon graph inside the image of an open set on which a map is an injective local diffeomorphism
is covered, point for point with framings and directions, by a graph inside that set: along the
map the one has the strands and the coupons of the other, and it is carried onto it.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_strandsAlong_eq_of_injOn`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A graph inside the image of an open set, under a map that is an injective local
diffeomorphism there, is what some graph inside that set covers along the map. -/
theorem exists_strandsAlong_eq_of_injOn {f : M → N} {V : Set M} (hV : IsOpen V)
    (hinj : InjOn f V) (hf : ∀ x ∈ V, IsLocalDiffeomorphAt I J ∞ f x)
    (T' : EmbeddedRibbonGraph κ Coupon J N) (h : T'.image ⊆ f '' V) :
    ∃ T : EmbeddedRibbonGraph κ Coupon I M, T.numEnds = T'.numEnds ∧ T.image ⊆ V ∧
      IsCarriedBy f T T' ∧ T.strandsAlong J f univ = T'.strandsAlong J id univ ∧
      T.couponsAlong f = T'.couponsAlong id := by
  have hW : IsOpen (f '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    have hl := hf x hx
    refine mem_of_superset (Filter.inter_mem
      (hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source)
      (hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hV.mem_nhds
        (show hl.localInverse (f x) ∈ V by
          rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hx)))) ?_
    exact fun y hy => ⟨_, hy.2, hl.localInverse_right_inv hy.1⟩
  let W : TopologicalSpace.Opens N := ⟨f '' V, hW⟩
  choose i hival hfi using fun w : W => w.2
  have hval : f ∘ i = Subtype.val := funext hfi
  have his : ContMDiff J I ∞ i := fun w => by
    have hl := hf _ (hival w)
    have h1 : ∀ᶠ y in 𝓝 (w : N), y ∈ hl.localInverse.source ∧ hl.localInverse y ∈ V := by
      rw [← hfi w]
      exact (hl.localInverse.open_source.eventually_mem hl.localInverse_mem_source).and
        (hl.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds (hV.mem_nhds
          (show hl.localInverse (f (i w)) ∈ V by
            rw [hl.localInverse_left_inv hl.localInverse_mem_target]; exact hival w)))
    refine ((hfi w ▸ hl.localInverse_contMDiffAt : ContMDiffAt J I ∞ hl.localInverse w.1).comp w
      contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with v hv
    exact hinj (hival v) hv.2 ((hfi v).trans (hl.localInverse_right_inv hv.1).symm)
  have hiinj : Injective i := fun v w e =>
    Subtype.ext ((hfi v).symm.trans ((congrArg f e).trans (hfi w)))
  have hfd : ∀ w, MDifferentiableAt I J f (i w) := fun w =>
    (hf _ (hival w)).mdifferentiableAt (by simp)
  have hd : ∀ (w : W) (v : E'),
      (differential I J f (i w) (mfderiv J I i w v) : E') =
        mfderiv J J (Subtype.val : W → N) w v := fun w v => by
    have e := mfderiv_comp w (hfd w) (his.mdifferentiableAt (by simp))
    rw [hval] at e
    exact (DFunLike.congr_fun e v).symm
  have himm : ∀ w, Injective (mfderiv J I i w) := fun w a b hab =>
    injective_mfderiv_opens_val_of_isManifold W w
      (((hd w a).symm.trans (congrArg _ hab)).trans (hd w b))
  obtain ⟨T₁, hn, hT₁⟩ := T'.exists_map_val W h
  set T := T₁.map his hiinj himm
  have htm : ∀ p : TangentBundle J W,
      tangentMap I J f (tangentMap J I i p) = tangentMap J J (Subtype.val : W → N) p := fun p => by
    rw [← tangentMap_comp_at p (hfd _) (his.mdifferentiableAt (by simp)), hval]
  refine ⟨T, hn, ?_, ?_, ?_, ?_⟩
  · rw [T₁.image_map]
    rintro _ ⟨w, -, rfl⟩
    exact hival w
  · obtain ⟨eL, eE, eC, hLc, hEc, hCl, hL, hE, hC⟩ := hT₁
    refine .of_tangentMap_eq eL.symm eE.symm eC.symm (fun j => ?_) (fun j => ?_) (fun c => ?_)
      (fun j t => ?_) (fun j t ht => ?_) fun c p hp => ?_
    · obtain ⟨j, rfl⟩ := eL.surjective j
      exact (congrArg T'.loopColour (eL.symm_apply_apply j)).trans (hLc j).symm
    · obtain ⟨j, rfl⟩ := eE.surjective j
      exact (congrArg T'.edgeColour (eE.symm_apply_apply j)).trans (hEc j).symm
    · obtain ⟨c, rfl⟩ := eC.surjective c
      exact (congrArg T'.label (eC.symm_apply_apply c)).trans (hCl c).symm
    · obtain ⟨j, rfl⟩ := eL.surjective j
      exact ((htm _).trans (hL j t)).trans (congrArg (T'.loop · t) (eL.symm_apply_apply j)).symm
    · obtain ⟨j, rfl⟩ := eE.surjective j
      exact ((htm _).trans (hE j t ht)).trans (congrArg (T'.edge · t) (eE.symm_apply_apply j)).symm
    · obtain ⟨c, rfl⟩ := eC.surjective c
      exact ((congrFun hval _).trans (hC c p hp)).trans
        (congrArg (T'.coupon · p) (eC.symm_apply_apply c)).symm
  · refine ((T₁.strandsAlong_map his hiinj himm hfd).trans ?_).trans
      ((T₁.strandsAlong_map contMDiff_subtype_val Subtype.val_injective
        (injective_mfderiv_opens_val_of_isManifold W) fun w => mdifferentiableAt_id).symm.trans
          (hT₁.strandsAlong_eq id univ))
    rw [hval]
    rfl
  · refine Eq.trans ?_ (hT₁.couponsAlong_eq id)
    show T₁.couponsAlong (f ∘ i) = T₁.couponsAlong (id ∘ Subtype.val)
    rw [hval]
    rfl

end Canon.EmbeddedRibbonGraph

end

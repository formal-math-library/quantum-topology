import Canon.Lemmas.Manifold.DiscNonseparating

/-!
# Surfaces without finitely many discs

## Main results

* `RefinedNotions.StringNet.isPreconnected_sdiff_discs`: an open connected part of a surface stays
  connected without finitely many disjoint closed discs.
* `RefinedNotions.StringNet.mem_connectedComponentIn_compl_discs`: points that are joined in the
  surface are joined off the discs.
-/

namespace RefinedNotions.StringNet

open Set Metric

variable {S A : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {E : A → ℂ → S} {r : ℝ}

/-- **Finitely many disjoint closed discs do not separate** an open connected part of a surface. -/
theorem isPreconnected_sdiff_discs (hc : ∀ a, Continuous (E a)) (hi : ∀ a, Function.Injective (E a))
    (hr : 0 < r)
    (hd : Pairwise fun a b => Disjoint (E a '' closedBall 0 r) (E b '' closedBall 0 r)) {W : Set S}
    (hW : IsOpen W) (hW' : IsPreconnected W)
    (hE : ∀ a, E a '' closedBall 0 r ⊆ W ∨ Disjoint (E a '' closedBall 0 r) W) (B : Finset A) :
    IsPreconnected (W \ ⋃ b ∈ B, E b '' closedBall 0 r) := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using hW'
  | insert a B ha ih =>
    have e : W \ ⋃ b ∈ insert a B, E b '' closedBall 0 r =
        (W \ ⋃ b ∈ B, E b '' closedBall 0 r) \ E a '' closedBall 0 r := by
      rw [Finset.set_biUnion_insert, union_comm, sdiff_sdiff]
    rw [e]
    rcases hE a with h | h
    · have hK : IsClosed (⋃ b ∈ B, E b '' closedBall 0 r) := B.finite_toSet.isClosed_biUnion
        fun b _ => ((isCompact_closedBall 0 r).image (hc b)).isClosed
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have e' : (fun w => E a (r * w)) '' closedBall 0 1 = E a '' closedBall 0 r := by
        have := smul_closedBall' hr' (0 : ℂ) 1
        rw [smul_zero, mul_one, Complex.norm_of_nonneg hr.le] at this
        rw [← this, ← image_smul, image_image]
        rfl
      rw [← e'] at h ⊢
      refine Manifold.isPreconnected_sdiff_image_closedBall (hW.sdiff hK) ih (by fun_prop)
        (fun w _ z _ h => mul_left_cancel₀ hr' (hi a h)) fun x hx => ⟨h hx, fun hx' => ?_⟩
      obtain ⟨b, hb, hx'⟩ := mem_iUnion₂.1 hx'
      exact disjoint_left.1 (hd (ne_of_mem_of_not_mem hb ha).symm) (e' ▸ hx) hx'
    · rwa [sdiff_eq_left.2 (h.symm.mono_left sdiff_subset)]

/-- **Points that are joined in the surface** are joined off finitely many disjoint discs. -/
theorem mem_connectedComponentIn_compl_discs (hc : ∀ a, Continuous (E a))
    (hi : ∀ a, Function.Injective (E a)) (hr : 0 < r)
    (hd : Pairwise fun a b => Disjoint (E a '' closedBall 0 r) (E b '' closedBall 0 r))
    (B : Finset A) {x y : S} (hx : x ∉ ⋃ b ∈ B, E b '' closedBall 0 r)
    (hy : y ∉ ⋃ b ∈ B, E b '' closedBall 0 r) (hxy : y ∈ connectedComponent x) :
    y ∈ connectedComponentIn (⋃ b ∈ B, E b '' closedBall 0 r)ᶜ x := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  refine (isPreconnected_sdiff_discs hc hi hr hd isOpen_connectedComponent
    isPreconnected_connectedComponent (fun a => ?_) B).subset_connectedComponentIn
      ⟨mem_connectedComponent, hx⟩ (fun z hz => hz.2) ⟨hxy, hy⟩
  by_cases h : Disjoint (E a '' closedBall 0 r) (connectedComponent x)
  · exact .inr h
  · obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h
    refine .inl (connectedComponent_eq hz' ▸ ?_)
    exact ((convex_closedBall 0 r).isPreconnected.image _
      (hc a).continuousOn).subset_connectedComponent hz

end RefinedNotions.StringNet

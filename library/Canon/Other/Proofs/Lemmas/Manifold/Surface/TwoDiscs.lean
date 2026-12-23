import Canon.Other.Proofs.Lemmas.Manifold.CoverLoops
import Canon.Other.Proofs.Lemmas.Manifold.RiemannSphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic

/-!
# Two discs with one boundary circle

If, besides the inner disc, some other connected open set of a connected space is bordered by a
round circle of a plane chart, then the closed inner disc and that set are the whole space; if
the set is simply connected, the first homology of the space vanishes.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {S : Type*} [TopologicalSpace S] [T2Space S] [PreconnectedSpace S] {e : ℂ → S}
  {B : Set S} {r : ℝ}

/-- The outside of a disc is the image of a half-plane. -/
private lemma outside_eq (hr : 0 ≤ r) : {z : ℂ | r < ‖z‖} =
    (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi r ×ˢ univ) := by
  ext z
  constructor
  · exact fun hz => ⟨(‖z‖, z.arg), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    show r < ‖(p.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (hr.trans hp.le)]
    exact hp

/-- The closed inner disc and an open connected set bordered by its circle fill the space, and
the chart meets the set in the outside of the disc. -/
theorem union_eq_univ_of_circle_border (he : IsOpenEmbedding e) (hr : 0 < r) (hB : IsOpen B)
    (hBc : IsPreconnected B) (hne : B.Nonempty) (hBC : Disjoint B (e '' sphere 0 r))
    (hcl : closure B ⊆ B ∪ e '' sphere 0 r) (h0 : e 0 ∉ B) :
    e '' closedBall 0 r ∪ B = univ ∧ range e ∩ B = e '' {z | r < ‖z‖} := by
  have hK : IsClosed (e '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image he.continuous).isClosed
  have hsub : B ⊆ e '' ball 0 r ∪ (e '' closedBall 0 r)ᶜ := fun x hx => by
    by_cases hxK : x ∈ e '' closedBall 0 r
    · obtain ⟨z, hz, rfl⟩ := hxK
      rcases (mem_closedBall.1 hz).lt_or_eq with h | h
      · exact .inl ⟨z, h, rfl⟩
      · exact absurd ⟨z, h, rfl⟩ (Set.disjoint_left.1 hBC hx)
    · exact .inr hxK
  have hdisj : Disjoint (e '' ball 0 r) (e '' closedBall 0 r)ᶜ :=
    disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  have hBK : B ⊆ (e '' closedBall 0 r)ᶜ := by
    rcases hBc.subset_or_subset (he.isOpenMap _ isOpen_ball) hK.isOpen_compl hdisj hsub with h | h
    · -- `B` would be the whole inner disc
      have hpre : ball (0 : ℂ) r ⊆ e ⁻¹' B ∪ (e ⁻¹' closure B)ᶜ := fun z hz => by
        by_cases hzB : e z ∈ closure B
        · refine .inl ((hcl hzB).resolve_right fun ⟨w, hw, hwz⟩ => ?_)
          rw [he.injective hwz] at hw
          exact (mem_ball.1 hz).ne (mem_sphere.1 hw)
        · exact .inr hzB
      rcases (convex_ball (0 : ℂ) r).isPreconnected.subset_or_subset (hB.preimage he.continuous)
        (isClosed_closure.preimage he.continuous).isOpen_compl
        (disjoint_compl_right.mono_left (preimage_mono subset_closure)) hpre with h' | h'
      · exact absurd (h' (mem_ball_self hr)) h0
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨z, hz, rfl⟩ := h hx
        exact absurd (subset_closure hx) (h' hz)
    · exact h
  -- the circle lies in the closure of `B`
  obtain ⟨_, ⟨w, hw, rfl⟩, hwB⟩ : (e '' sphere 0 r ∩ closure B).Nonempty := by
    by_contra hn
    have hclosed : IsClosed B := isClosed_of_closure_subset fun x hx =>
      (hcl hx).resolve_right fun hC => hn ⟨x, hC, hx⟩
    rcases isClopen_iff.1 ⟨hclosed, hB⟩ with h | h
    · exact hne.ne_empty h
    · exact h0 (h ▸ mem_univ _)
  let out : Set ℂ := {z | r < ‖z‖}
  have hout : IsPreconnected out := by
    rw [show out = _ from outside_eq hr.le]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
  have hmeet : (e '' out ∩ B).Nonempty := by
    obtain ⟨x, ⟨z, rfl⟩, hzB⟩ := mem_closure_iff.1 hwB (range e) he.isOpen_range (mem_range_self w)
    refine ⟨_, ⟨z, ?_, rfl⟩, hzB⟩
    by_contra hz
    exact hBK hzB ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 hz), rfl⟩
  have houtB : e '' out ⊆ B := by
    have hsub' : e '' out ⊆ B ∪ (closure B)ᶜ := fun x hx => by
      by_cases hxB : x ∈ closure B
      · refine .inl ((hcl hxB).resolve_right ?_)
        rintro ⟨w', hw', hwx⟩
        obtain ⟨z, hz, rfl⟩ := hx
        rw [he.injective hwx, mem_sphere_zero_iff_norm] at hw'
        exact (hz : r < ‖z‖).ne' hw'
      · exact .inr hxB
    rcases (hout.image _ he.continuous.continuousOn).subset_or_subset hB
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub' with h | h
    · exact h
    · obtain ⟨x, hx, hxB⟩ := hmeet
      exact absurd (subset_closure hxB) (h hx)
  have heq : e '' closedBall 0 r ∪ B = range e ∪ B :=
    Subset.antisymm (union_subset_union_left _ (image_subset_range _ _)) (union_subset (by
      rintro _ ⟨z, rfl⟩
      rcases le_or_gt ‖z‖ r with h | h
      · exact .inl ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
      · exact .inr (houtB ⟨z, h, rfl⟩)) subset_union_right)
  refine ⟨?_, Subset.antisymm ?_ (subset_inter (image_subset_range _ _) houtB)⟩
  · have hclosed : IsClosed (e '' closedBall 0 r ∪ B) := by
      refine isClosed_of_closure_subset ?_
      rw [closure_union, hK.closure_eq]
      exact union_subset subset_union_left (hcl.trans (union_subset subset_union_right
        ((image_mono sphere_subset_closedBall).trans subset_union_left)))
    rcases isClopen_iff.1 ⟨hclosed, heq ▸ he.isOpen_range.union hB⟩ with h | h
    · exact absurd h (hne.mono subset_union_right).ne_empty
    · exact h
  · rintro _ ⟨⟨z, rfl⟩, hzB⟩
    refine ⟨z, ?_, rfl⟩
    by_contra hz
    exact hBK hzB ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 hz), rfl⟩

/-- A connected space made of two discs with one boundary circle has no first homology. -/
theorem subsingleton_firstHomology_of_circle_border {X : Type} [TopologicalSpace X] [T2Space X]
    [PathConnectedSpace X] {e : ℂ → X} {B : Set X} {r : ℝ} (he : IsOpenEmbedding e) (hr : 0 < r)
    (hB : IsOpen B) [SimplyConnectedSpace B] (hBC : Disjoint B (e '' sphere 0 r))
    (hcl : closure B ⊆ B ∪ e '' sphere 0 r) (h0 : e 0 ∉ B) (x₀ : X) :
    Subsingleton (AbelianizedFundamentalGroup X x₀) := by
  have hne : B.Nonempty := nonempty_coe_sort.1 PathConnectedSpace.nonempty
  obtain ⟨hu, hi⟩ := union_eq_univ_of_circle_border he hr hB
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) hne hBC hcl h0
  have : SimplyConnectedSpace (range e) :=
    he.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hP : IsPathConnected (range e ∩ B) := by
    rw [hi]
    refine IsPathConnected.image ?_ he.continuous
    rw [outside_eq hr.le]
    exact (((convex_Ioi r).prod convex_univ).isPathConnected
      (nonempty_Ioi.prod univ_nonempty)).image (by fun_prop)
  obtain ⟨c, hce, hcB⟩ := hP.nonempty
  have hcov : range e ∪ B = univ := eq_univ_of_univ_subset
    (hu.symm.subset.trans (union_subset_union_left _ (image_subset_range _ _)))
  have htop := firstHomology_eq_top_of_cover x₀ he.isOpen_range hB hcov hce hcB ⊥
    fun w hw hwB => by
      have hj := hP.joinedIn c ⟨hce, hcB⟩ w ⟨hw, hwB⟩
      refine ⟨⟨⟨fun t => ⟨hj.somePath t, (hj.somePath_mem t).1⟩, by fun_prop⟩,
          Subtype.ext hj.somePath.source, Subtype.ext hj.somePath.target⟩,
        ⟨⟨fun t => ⟨hj.somePath t, (hj.somePath_mem t).2⟩, by fun_prop⟩,
          Subtype.ext hj.somePath.source, Subtype.ext hj.somePath.target⟩, ?_⟩
      rw [AddSubgroup.mem_bot, sub_eq_zero]
      rfl
  exact (AddSubgroup.subsingleton_iff).1 ⟨fun a b => by
    have : a = ⊥ ∧ b = ⊥ := ⟨le_bot_iff.1 (htop ▸ le_top), le_bot_iff.1 (htop ▸ le_top)⟩
    rw [this.1, this.2]⟩

end Canon

end

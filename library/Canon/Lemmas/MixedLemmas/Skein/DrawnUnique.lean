/-
Disjoint curves draw only one link, up to isotopy.
-/
import Canon.Lemmas.Supplements.SkeinClasses.DrawnUnion
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Lemmas.MixedLemmas.Skein.BandNeighbourhood
import Canon.Lemmas.MixedLemmas.Skein.FlattenedDrawing
import Canon.Lemmas.MixedLemmas.Skein.MixedLinks

/-!
# The link drawn by disjoint curves

Two links of a marked surface drawn by the same curves are isotopic, whatever flows push them to
the surface and whatever their heights and the widths of their bands are.  The first link is made
so thin that, pushed to the surface, it lies inside the second one; then it is carried over to the
flow and the heights of the second link, where it becomes a thin part of this link.

## Main results

* `Supplements.exists_isDrawnAlong`: a link carried over to other flows and heights.
* `MixedLemmas.Skein.IsFlatlyDrawnBy.mk_eq_mk`: links drawn by the same curves have the same class.
* `MixedLemmas.Skein.IsDrawnBy.mk_eq_mk`: a diagram without crossings represents one link.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ : ℝ → F → F}
  {η : F → ℝ}

/-- A set of the thickened surface whose push lies in the graph of `η` is the lift of its push. -/
theorem IsForwardFlow.lift_image_push (h : IsForwardFlow o B φ) {X : Set (F × ℝ)}
    (hX : ∀ x ∈ X, x.2 = η (push φ x)) : lift φ η '' (push φ '' X) = X := by
  rw [image_image]
  refine (image_congr fun x hx => Prod.ext ?_ (hX x hx).symm).trans (image_id' X)
  rw [lift, ← hX x hx]
  exact h.apply_neg_apply _ _

/-- The flow that pushes a link to disjoint curves carries marked points to their ends. -/
theorem IsForwardFlow.exists_apply_exp_eq (h : IsForwardFlow o B φ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} (hp : IsMarkedLinkParam (𝓡∂ 2) B c a)
    (hends : ∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B)
    (hgr : ∀ x ∈ bandSystemSet c a, x.2 = η (push φ x)) {e : F} (he : e ∈ push φ '' relCoreSet c a)
    (hb : e ∈ (𝓡∂ 2).boundary F) : ∃ b ∈ B, φ (Real.exp (η e)) b = e := by
  obtain ⟨x, hx, rfl⟩ := he
  refine ⟨x.1, ?_, by rw [← hgr x (relCoreSet_subset_bandSystemSet c a hx), push]⟩
  have hxb := TangleStack.mem_boundary_prod_real_iff.2 ((h.mem_boundary_iff _).1 hb)
  rcases hx with ⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩
  · exact absurd (hp.1.1.2.2.2.2 i s 0 (by simp)) (disjoint_left.1
      (ModelWithCorners.disjoint_interior_boundary (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))) · hxb)
  · rcases (hp.1.2.2.2.2.1 j (s, 0) ⟨⟨h0, h1⟩, by norm_num⟩).1 hxb with e | e <;>
      obtain rfl : s = _ := e
    exacts [(hends j).1, (hends j).2]

/-- The lift of a point of the surface is pushed back to this point. -/
theorem IsForwardFlow.push_lift (h : IsForwardFlow o B φ) (x : F) : push φ (lift φ η x) = x := by
  have h1 := h.apply_neg_apply (-Real.exp (η x)) x
  rwa [neg_neg] at h1

/-- **A link drawn along another flow.**  Let a forward flow carry marked points to the ends of the
curves `C`, at the times given by a height function that is constant on the boundary near the ends.
Then each link drawn by `C` is isotopic to one that `C` draws along this flow, with narrow bands. -/
theorem _root_.Supplements.exists_isDrawnAlong [T2Space F] (hB : B.Finite)
    {L : MarkedLink (𝓡∂ 2) B} {C : Set F} (h : IsFlatlyDrawnBy o L C) {φ' : ℝ → F → F} {η' : F → ℝ}
    (hφ' : IsForwardFlow o B φ') (hη' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η')
    (he : ∀ e ∈ C ∩ (𝓡∂ 2).boundary F, (∃ b ∈ B, φ' (Real.exp (η' e)) b = e) ∧
      ∀ᶠ x in 𝓝[(𝓡∂ 2).boundary F] e, η' x = η' e) {V : Set F} (hV : ∀ x ∈ C, V ∈ 𝓝 x) :
    ∃ L' : MarkedLink (𝓡∂ 2) B, MarkedLinkClass.mk L' = MarkedLinkClass.mk L ∧
      Supplements.IsDrawnAlong φ' η' L' C ∧ ∀ x ∈ L'.1, push φ' x ∈ V := by
  obtain ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, hends, hgr, hC⟩ := h
  have hs := hφ.isBandSystem_push hη hp.1 (hL ▸ hgr)
  have hcore := (relCoreSet_comp (push φ) c a).trans hC.symm
  -- the ends of the curves
  have hzR : ∀ {t s : ℝ}, t = 0 ∨ t = 1 → s ∈ Icc (-1 : ℝ) 1 → (t, s) ∈ bandRect := by
    rintro t s (rfl | rfl) hs
    exacts [⟨⟨le_rfl, zero_le_one⟩, hs⟩, ⟨⟨zero_le_one, le_rfl⟩, hs⟩]
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  set d : Fin m → ℝ × ℝ → F := fun j p => push φ (a j p) with hd
  set E : Set F := range fun q : Fin m × Bool => d q.1 (cond q.2 1 0, 0) with hE
  have hdE : ∀ j t, t = 0 ∨ t = 1 → d j (t, 0) ∈ E := by
    rintro j t (rfl | rfl)
    exacts [⟨(j, false), rfl⟩, ⟨(j, true), rfl⟩]
  have hED : ∀ e ∈ E, e ∈ C ∩ (𝓡∂ 2).boundary F := by
    rintro _ ⟨⟨j, t⟩, rfl⟩
    have ht : (cond t 1 0 : ℝ) = 0 ∨ (cond t 1 0 : ℝ) = 1 := by cases t <;> simp
    refine ⟨?_, (hs.2.2.2.2.1 j _ (hzR ht hz)).2 ht⟩
    rw [← hcore]
    exact Or.inr ⟨j, _, (hzR ht hz).1.1, (hzR ht hz).1.2, rfl⟩
  obtain ⟨U, hU, hmix⟩ := hφ.exists_isotopicB_lift hφ' hB hη hη' (finite_range _)
    (fun e he => hφ.exists_apply_exp_eq hp hends (hL ▸ hgr) (hC ▸ (hED e he).1) (hED e he).2)
    fun e he' => (he e (hED e he')).1
  -- the levels of the bands near the centre lines
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ((∀ i t, push φ (c i (t, s)) ∈ V) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, d j (t, s) ∈ V) ∧
      ∀ j t, t = 0 ∨ t = 1 → s ∈ Icc (-1 : ℝ) 1 →
        d j (t, s) ∈ U (d j (t, 0)) ∧ η' (d j (t, s)) = η' (d j (t, 0)) := by
    refine (eventually_levels_subset hs fun x hx => hV x (hcore ▸ hx)).and
      (eventually_all.2 fun j => ?_)
    have h1 : ∀ t, t = 0 ∨ t = 1 → ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Icc (-1 : ℝ) 1 →
        d j (t, s) ∈ U (d j (t, 0)) ∧ η' (d j (t, s)) = η' (d j (t, 0)) := fun t ht => by
      have h2 : Tendsto (fun s : ℝ => d j (t, s)) (𝓝[Icc (-1) 1] 0)
          (𝓝[(𝓡∂ 2).boundary F] (d j (t, 0))) :=
        tendsto_nhdsWithin_iff.2 ⟨((hs.2.1 j).continuousOn.comp
          (Continuous.prodMk_right t).continuousOn fun s hs => hzR ht hs) 0 hz,
          eventually_nhdsWithin_of_forall fun s hs1 => (hs.2.2.2.2.1 j _ (hzR ht hs1)).2 ht⟩
      exact eventually_nhdsWithin_iff.1 (h2.eventually
        (Filter.inter_mem (nhdsWithin_le_nhds (hU _ (hdE j t ht))) (he _ (hED _ (hdE j t ht))).2))
    filter_upwards [h1 0 (.inl rfl), h1 1 (.inr rfl)] with s h2 h3 t ht
    rcases ht with rfl | rfl
    exacts [h2, h3]
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
  -- the thin part of the link
  set δ : ℝ := min (ε / 2) 1
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩
  have hδs : ∀ s, |s| ≤ 1 → dist (δ * s) 0 < ε ∧ δ * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    have h1 : |δ * s| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ.1]
      exact mul_le_of_le_one_right hδ.1.le hs
    refine ⟨?_, abs_le.1 (h1.trans hδ.2)⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    exact h1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hs₁ := hs.thin (ρc := fun _ _ => δ) (ρa := fun _ _ => δ) (fun _ => contDiff_const)
    (fun _ _ => rfl) (fun _ _ => hδ) (fun _ => contDiff_const) fun _ _ => hδ
  have h0 : ∀ t, thinMap (fun _ => δ) (t, 0) = (t, 0) := fun t => Prod.ext rfl (mul_zero _)
  obtain ⟨h₁, h₂, hiso⟩ := hmix hs₁ fun j t ht => by
    show d j (thinMap (fun _ => δ) (t, 0)) ∈ E ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      d j (thinMap (fun _ => δ) (t, s)) ∈ U (d j (thinMap (fun _ => δ) (t, 0))) ∧
        η (d j (thinMap (fun _ => δ) (t, s))) = η (d j (thinMap (fun _ => δ) (t, 0))) ∧
        η' (d j (thinMap (fun _ => δ) (t, s))) = η' (d j (thinMap (fun _ => δ) (t, 0)))
    rw [h0]
    refine ⟨hdE j t ht, fun s hs1 => ?_⟩
    obtain ⟨h1, h2⟩ := hδs s (abs_le.2 hs1)
    have h3 : ∀ s ∈ Icc (-1 : ℝ) 1, η (d j (t, s)) = (a j (t, s)).2 := fun s hs1 =>
      (hgr _ (hL ▸ Or.inr (mem_iUnion.2 ⟨j, _, hzR ht hs1, rfl⟩))).symm
    exact ⟨((hεs h1).2 j t ht h2).1,
      (h3 _ h2).trans ((hp.2.1 j _ (hzR ht h2) _ (hzR ht hz) rfl ht).trans (h3 0 hz).symm),
      ((hεs h1).2 j t ht h2).2⟩
  have hcore₁ : relCoreSet (fun i p => push φ (c i (thinMap (fun _ => δ) p)))
      (fun j p => d j (thinMap (fun _ => δ) p)) = C := by
    rw [← hcore]
    simp only [relCoreSet, h0]
  have hsub₁ : bandSystemSet (fun i p => push φ (c i (thinMap (fun _ => δ) p)))
      (fun j p => d j (thinMap (fun _ => δ) p)) ⊆ push φ '' L.1 ∩ V := by
    rintro _ (⟨i, s, t, ht, rfl⟩ | hx)
    · obtain ⟨h1, h2⟩ := hδs t ht
      exact ⟨mem_image_of_mem _ (hL ▸ Or.inl ⟨i, s, δ * t, abs_le.2 h2, rfl⟩), (hεs h1).1.1 i s⟩
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨h1, h2⟩ := hδs p.2 (abs_le.2 hp.2)
      exact ⟨mem_image_of_mem _ (hL ▸ Or.inr (mem_iUnion.2 ⟨j, (p.1, δ * p.2), ⟨hp.1, h2⟩, rfl⟩)),
        (hεs h1).1.2 j p.1 hp.1⟩
  -- lifted along the second flow, the thin bands are the required link
  have hset := TangleStack.bandSystemSet_comp (lift φ' η')
    (fun i p => push φ (c i (thinMap (fun _ => δ) p))) fun j p => d j (thinMap (fun _ => δ) p)
  refine ⟨⟨_, _, _, _, _, h₂, rfl⟩, ?_, ⟨_, _, _, _, h₂, rfl, fun j => ?_, fun x hx => ?_, ?_⟩,
    fun x hx => ?_⟩
  · refine (Quot.sound (hiso ⟨_, _, _, _, _, h₁, rfl⟩ ⟨_, _, _, _, _, h₂, rfl⟩ rfl rfl)).symm.trans
      (mk_eq_mk_of_subset h₁ hp rfl hL hends ?_ ?_)
    · exact (relCoreSet_comp (lift φ η) _ _).trans ((congrArg _ (hcore₁.trans hC)).trans
        (hφ.lift_image_push fun x hx => hgr x (hL ▸ relCoreSet_subset_bandSystemSet c a hx)))
    · exact (TangleStack.bandSystemSet_comp (lift φ η) _ _).subset.trans
        ((image_mono (hsub₁.trans inter_subset_left)).trans (hφ.lift_image_push hgr).subset)
  · have key : ∀ t, t = 0 ∨ t = 1 →
        (lift φ' η' (d j (thinMap (fun _ => δ) (t, 0)))).1 ∈ B := fun t ht => by
      obtain ⟨b, hb, hbe⟩ := (he _ (hED _ (hdE j t ht))).1
      have h1 := hφ'.apply_neg_apply (Real.exp (η' (d j (t, 0)))) b
      rw [hbe] at h1
      rw [h0]
      show φ' (-Real.exp (η' (d j (t, 0)))) (d j (t, 0)) ∈ B
      rwa [h1]
    exact ⟨key 0 (.inl rfl), key 1 (.inr rfl)⟩
  · obtain ⟨z, -, rfl⟩ := hset.subset hx
    rw [hφ'.push_lift]
    rfl
  · refine Eq.trans ?_ (congrArg (push φ' '' ·) (relCoreSet_comp (lift φ' η') _ _)).symm
    rw [image_image, image_congr fun x _ => hφ'.push_lift x, image_id']
    exact hcore₁.symm
  · obtain ⟨z, hz, rfl⟩ := hset.subset hx
    rw [hφ'.push_lift]
    exact (hsub₁ hz).2

/-- **Disjoint curves draw one link up to isotopy.**  Two links of a marked surface which are drawn
by the same curves have the same isotopy class. -/
theorem IsFlatlyDrawnBy.mk_eq_mk [T2Space F] (hB : B.Finite) {L L' : MarkedLink (𝓡∂ 2) B}
    {C : Set F} (h : IsFlatlyDrawnBy o L C) (h' : IsFlatlyDrawnBy o L' C) :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
  obtain ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, hends, hgr, hC⟩ := h'
  have hs := hφ.isBandSystem_push hη hp.1 (hL ▸ hgr)
  -- the bands of the second link, pushed to the surface, are a neighbourhood of the curves
  have hN : ∀ x ∈ C, push φ '' L'.1 ∈ 𝓝 x := fun x hx => by
    have h1 := TangleStack.bandSystemSet_comp (push φ) c a
    rw [hL, ← h1]
    exact bandSystemSet_mem_nhds hs ((relCoreSet_comp (push φ) c a).ge (hC ▸ hx))
  -- the ends of the second link have finitely many heights
  have hfin : ((fun x => η x) '' (push φ '' L'.1 ∩ (𝓡∂ 2).boundary F)).Finite := by
    refine (finite_range fun q : Fin m × Bool => (a q.1 (cond q.2 1 0, 0)).2).subset ?_
    rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, hyb⟩, rfl⟩
    have hyb : y ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.2 ((hφ.mem_boundary_iff _).1 hyb)
    beta_reduce
    rw [← hgr y hy]
    rw [hL] at hy
    rcases hy with ⟨i, s, t, ht, rfl⟩ | hy
    · exact absurd (hp.1.1.2.2.2.2 i s t ht) (disjoint_left.1
        (ModelWithCorners.disjoint_interior_boundary (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))) · hyb)
    · obtain ⟨j, ⟨t, s⟩, hq, rfl⟩ := mem_iUnion.1 hy
      have h3 := (hp.1.2.2.2.2.1 j _ hq).1 hyb
      have h4 := hp.2.1 j _ hq (t, 0) ⟨hq.1, by norm_num⟩ rfl h3
      rcases h3 with h3 | h3 <;> obtain rfl : t = _ := h3
      exacts [⟨(j, false), h4.symm⟩, ⟨(j, true), h4.symm⟩]
  obtain ⟨M, hM, ⟨n', m', c', a', hp', hL', hends', hgr', hC'⟩, hsub⟩ :=
    Supplements.exists_isDrawnAlong hB h hφ hη (fun e he => ⟨hφ.exists_apply_exp_eq hp hends
      (hL ▸ hgr) (hC ▸ he.1) he.2, by
        have h1 := hη.continuous.continuousAt.eventually_mem ((hfin.subset
          sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h : η e ∈ _ \ {η e} => h.2 rfl)
        filter_upwards [nhdsWithin_le_nhds (hN e he.1), nhdsWithin_le_nhds h1,
          self_mem_nhdsWithin] with x h2 h3 h4
        by_contra hne
        exact h3 ⟨⟨x, ⟨h2, h4⟩, rfl⟩, hne⟩⟩) hN
  refine hM.symm.trans (mk_eq_mk_of_subset hp' hp hL' hL hends ?_ fun x hx => ?_)
  · rw [← hφ.lift_image_push fun x hx => hgr' x (hL' ▸ relCoreSet_subset_bandSystemSet c' a' hx),
      ← hC', hC, hφ.lift_image_push fun x hx => hgr x (hL ▸ relCoreSet_subset_bandSystemSet c a hx)]
  · obtain ⟨y, hy, e⟩ := hsub x hx
    have h1 : lift φ η (push φ x) ∈ lift φ η '' (push φ '' L'.1) :=
      mem_image_of_mem _ ⟨y, hy, e⟩
    rw [hφ.lift_image_push hgr] at h1
    have h2 : lift φ η '' (push φ '' {x}) = {x} := hφ.lift_image_push fun z hz => hz ▸ hgr' x hx
    rw [image_singleton, image_singleton, singleton_eq_singleton_iff] at h2
    exact h2 ▸ h1

/-- **A diagram without crossings represents one link up to isotopy.** -/
theorem IsDrawnBy.mk_eq_mk [T2Space F] (hB : B.Finite) {L L' : MarkedLink (𝓡∂ 2) B}
    {D D' : SurfaceDiagram B} (hL : IsDrawnBy o L D) (hL' : IsDrawnBy o L' D')
    (hD : D.crossings = ∅) (hD' : D'.crossings = ∅) (h : D.carrier = D'.carrier) :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
  obtain ⟨L₁, h₁, e₁⟩ := hL.exists_isFlatlyDrawnBy hD
  obtain ⟨L₂, h₂, e₂⟩ := hL'.exists_isFlatlyDrawnBy hD'
  exact e₁.symm.trans ((h₁.mk_eq_mk hB (h ▸ h₂)).trans e₂)

end MixedLemmas.Skein

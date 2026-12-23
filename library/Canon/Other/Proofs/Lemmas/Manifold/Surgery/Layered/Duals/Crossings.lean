import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.OneCrossing

/-!
# Curves crossing a given curve once are carried to one another

Inside an open set, any two curves crossing `y` once are carried to one another by twists along
`y` and along curves off it, and an isotopy keeping `y`. The number of crossings of the two is
brought down by surgery along arcs which keep one crossing with `y`.

## Main results

* `Canon.CarriedKeeping.of_meetsOnce`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F]

namespace CarriedKeeping

/-- Transverse curves crossing `y` once each, at points off one another, are carried to one
another keeping `y`. -/
theorem of_isTransverse (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {y : SimpleClosedCurve (𝓡 2) F} (hyU : y.range ⊆ U) :
    ∀ (m : ℕ) (a b : SimpleClosedCurve (𝓡 2) F), a.range ⊆ U → b.range ⊆ U → a.MeetsOnce y →
      b.MeetsOnce y → a.IsTransverse b → Disjoint (a.range ∩ b.range) y.range →
      (a.range ∩ b.range).ncard = m → CarriedKeeping o U y a b := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b haU hbU hay hby ht hoff hm
    have hfin := finite_inter_range o ht
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · interval_cases m
      · exact of_disjoint o hU hyU haU hbU hay hby
          (disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero hfin).1 hm))
      · obtain ⟨p, hp⟩ := ncard_eq_one.1 hm
        exact of_one_crossing o hU hyU haU hbU hay hby ht hp
          (disjoint_left.1 hoff (hp ▸ mem_singleton p))
    obtain ⟨x₀, x₁, φ₀, φ₁, hx, hx', hφ, hφ', hends, hfree, hyarc⟩ :=
      a.exists_dual_arcs o ht hay hby hoff (hm ▸ h2)
    obtain ⟨q, hq⟩ := ncard_eq_one.1 hby.2
    obtain ⟨hqb, hqy⟩ : q ∈ b.range ∩ y.range := hq ▸ mem_singleton q
    have hqa : q ∉ a.range := fun h => disjoint_left.1 hoff ⟨h, hqb⟩ hqy
    have hends' : b φ₀ ∈ a.range ∧ a x₀ ∈ b.range := by
      rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
      exacts [⟨⟨_, e₀⟩, ⟨_, e₀.symm⟩⟩, ⟨⟨_, e₁⟩, ⟨_, e₀.symm⟩⟩]
    obtain ⟨e, he, hea, heU⟩ := exists_annularBand_subset o hU haU
    obtain ⟨f, hf, hfb, hfU⟩ := exists_annularBand_subset o hU hbU
    obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1 (he.eventually_meetsOnce o hea hay hqa)
    obtain ⟨r, hr, hrδ, ha't, ha'card⟩ := he.exists_parallel_arc o (g := b) (hea.symm ▸ ht)
      hφ hφ' (hea.symm ▸ hends'.1) hδ
    obtain ⟨ha'y, hqa'⟩ := hev (show dist r 0 < δ by rwa [Real.dist_eq, sub_zero])
    obtain ⟨δ', hδ', hev'⟩ := Metric.eventually_nhds_iff.1
      (hf.eventually_ncard_eq o (g := y) (hfb.symm ▸ hby.1))
    obtain ⟨r', hr', hr'δ, hb't, hb'card⟩ := hf.exists_parallel_arc o (g := a) (hfb.symm ▸ ht.symm)
      hx hx' (hfb.symm ▸ hends'.2) hδ'
    obtain ⟨hb'y, hb'1⟩ := hev' (show dist r' 0 < δ' by rwa [Real.dist_eq, sub_zero])
    rw [hfb, hby.2] at hb'1
    have hdisa : Disjoint a.range (he.parallel r).range := hea ▸ he.disjoint_parallel hr.symm
    have hdisb : Disjoint b.range (hf.parallel r').range := hfb ▸ hf.disjoint_parallel hr'.symm
    have ha'U : (he.parallel r).range ⊆ U :=
      (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : (he.parallel r).range ⊆ range e).trans heU
    have hb'U : (hf.parallel r').range ⊆ U :=
      (range_subset_iff.2 fun t => ⟨(t, r'), rfl⟩ : (hf.parallel r').range ⊆ range f).trans hfU
    obtain ⟨c, hcU, hcy, hcy', hca', hcaeq, hcb', hcbeq⟩ := a.exists_dual_surgery o hU haU hbU ht
      hay.1 hby hoff hx hx' hφ hφ' hends hfree hyarc hdisa hdisb ha't.symm hb't.symm
    have h₁ : CarriedKeeping o U y (he.parallel r) c := by
      refine ih _ ?_ _ c ha'U hcU ha'y hcy hca'.symm (disjoint_left.2 fun z hz hzy => ?_) rfl
      · rw [inter_comm, hcaeq, inter_comm]
        refine lt_of_le_of_lt (ha'card.trans ((ncard_le_ncard ?_ (finite_singleton (b φ₁))).trans
          (ncard_singleton _).le)) h2
        rintro - ⟨hza, t, htI, rfl⟩
        rcases htI.2.lt_or_eq with h | rfl
        · exact absurd (hea ▸ hza) (hfree t ⟨htI.1, h⟩)
        · rfl
      · obtain rfl : z = q := hq.subset (hcy'.subset ⟨hz.2, hzy⟩)
        exact hqa' hz.1
    have h₂ : CarriedKeeping o U y c (hf.parallel r') := by
      refine ih _ ?_ c _ hcU hb'U hcy ⟨hb'y, hb'1⟩ hcb' (disjoint_left.2 fun z hz hzy => ?_) rfl
      · rw [hcbeq, inter_comm, ← hm]
        refine hb'card.trans_lt ?_
        rw [hfb]
        refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩ hfin
        obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, hends'.2⟩).2
        have := a.injOn_Ico x₀ ⟨htI.1.le, by linarith [htI.2]⟩ ⟨le_rfl, by linarith⟩ hta
        linarith [htI.1]
      · exact disjoint_left.1 hdisb (hcy'.subset ⟨hz.1, hzy⟩).1 hz.2
    exact ((of_disjoint o hU hyU haU ha'U hay ha'y hdisa).trans h₁).trans
      (h₂.trans (of_disjoint o hU hyU hb'U hbU ⟨hb'y, hb'1⟩ hby hdisb.symm))

/-- Curves of an open set crossing `y` once each are carried to one another keeping `y`. -/
theorem of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b y : SimpleClosedCurve (𝓡 2) F} (hyU : y.range ⊆ U) (haU : a.range ⊆ U) (hbU : b.range ⊆ U)
    (hay : a.MeetsOnce y) (hby : b.MeetsOnce y) : CarriedKeeping o U y a b := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 hay.2
  obtain ⟨f, hf, hfb, hfU⟩ := exists_annularBand_subset o hU hbU
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (hf.eventually_ncard_eq o (g := y) (hfb.symm ▸ hby.1))
  obtain ⟨s, hsI, hs, hst⟩ := hf.exists_isTransverse_parallel (fun _ : Unit => a) hδ
    (finite_singleton (bandHeight f p))
  obtain ⟨hsy, hs1⟩ := hev (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hsI.1]; exact hsI.2)
  rw [hfb, hby.2] at hs1
  have hsU : (hf.parallel s).range ⊆ U :=
    (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : (hf.parallel s).range ⊆ range f).trans hfU
  refine (of_isTransverse o hU hyU _ a _ haU hsU hay ⟨hsy, hs1⟩ (hst ()).symm
    (disjoint_left.2 fun z hz hzy => ?_) rfl).trans
    (of_disjoint o hU hyU hsU hbU ⟨hsy, hs1⟩ hby (hfb ▸ hf.disjoint_parallel hsI.1.ne'))
  obtain rfl : z = p := hp.subset ⟨hz.1, hzy⟩
  exact hs (hf.mem_range_parallel_iff.1 hz.2).2.symm

end CarriedKeeping

end Canon

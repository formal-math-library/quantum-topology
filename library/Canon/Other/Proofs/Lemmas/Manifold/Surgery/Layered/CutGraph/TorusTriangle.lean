import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PathClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.TwistedParallel

/-!
# Triangles of curves crossing once in one place

Three systems which differ in one place, by curves crossing one another once, bound a homotopically
trivial triangle. The complement of the kept curves has no two disjoint curves which do not
separate it together. Hence a curve made of an arc of the third curve and an arc of a twisted
parallel of the first crosses the first two once and misses suitable parallels of both. The face
of a twist and the faces of slides fill the triangle through these.

## Main results

* `Canon.CutVertex.ofStep_comp_of_meetsOnce`
-/

noncomputable section

open Set Function Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Of two parameters of crossing points the arc after the first, the second included, holds
only the second. -/
private lemma inter_image_Ioc_subset {γ : SimpleClosedCurve (𝓡 2) F} {S : Set F} {p q : ℝ}
    (hpq : q < p + 1) (hS : S ∩ γ.range ⊆ {γ p, γ q}) :
    S ∩ γ.toFun '' Ioc p q ⊆ {γ q} := by
  rintro - ⟨hv, t, ht, rfl⟩
  rcases hS ⟨hv, t, rfl⟩ with h | h
  · have := γ.injOn_Ico p ⟨ht.1.le, by linarith [ht.2]⟩ ⟨le_rfl, by linarith⟩ h
    exact absurd this ht.1.ne'
  · exact h

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- An even number not above one vanishes. -/
private lemma eq_empty_of_even {s : Set F} (hs : s.Finite) (h : Even s.ncard) (h1 : s.ncard ≤ 1) :
    s = ∅ := by
  refine (ncard_eq_zero hs).1 ?_
  obtain ⟨k, hk⟩ := h
  omega

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Of three curves crossing one another once in three points of an open set in which no curve
missing the first leaves it and the first together non-separating, a twist of the first along the
second is isotopic to a curve missing a curve which misses also a parallel of the third; all these
cross the first two once. -/
private lemma exists_between (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    (hconn : IsPreconnected U) {a b c : SimpleClosedCurve (𝓡 2) F} (haU : a.range ⊆ U)
    (hbU : b.range ⊆ U) (hcU : c.range ⊆ U) (hab : a.MeetsOnce b) (hbc : b.MeetsOnce c)
    (hac : a.MeetsOnce c) (hgen : Disjoint (a.range ∩ b.range) c.range)
    (hmax : ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U → Disjoint a.range γ.range →
      ¬ IsPreconnected ((U \ γ.range) \ a.range)) :
    ∃ (E : ℝ × ℝ → F) (ε : ℤˣ) (h : F → F) (z w c' : SimpleClosedCurve (𝓡 2) F),
      IsAnnularBand (𝓡 2) E ∧ range (fun t => E (t, 0)) = b.range ∧
      IsCompactlyIsotopicToId (𝓡 2) h ∧ h '' (Band.twist E (ε : ℤ) '' a.range) = z.range ∧
      z.range ⊆ U ∧ w.range ⊆ U ∧ c'.range ⊆ U ∧
      (a.MeetsOnce z ∧ b.MeetsOnce z) ∧ (a.MeetsOnce w ∧ b.MeetsOnce w) ∧
      (a.MeetsOnce c' ∧ b.MeetsOnce c') ∧
      Disjoint z.range w.range ∧ Disjoint w.range c'.range ∧ Disjoint c'.range c.range := by
  obtain ⟨E, D, ε, hD, η, x₀, x₁, φ₀, φ₁, hE, hcore, hDU, htw, hza, hzb, hcz, hcz2, hx, hx', hφ,
    hφ', hends, hxfree, hzab⟩ := exists_twisted_parallel o hU haU hbU hab hbc hac hgen
  set z := hD.parallel 0
  -- the two crossings
  have hzne : z φ₀ ≠ z φ₁ := fun h => hφ.ne (z.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩
    ⟨hφ.le, hφ'⟩ h)
  have hset : c.range ∩ z.range = {z φ₀, z φ₁} := by
    symm
    refine eq_of_subset_of_ncard_le ?_ (by rw [hcz2, ncard_pair hzne])
      (finite_inter_range o hcz)
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rintro p (rfl | rfl)
    exacts [⟨⟨x₀, e₀⟩, φ₀, rfl⟩, ⟨⟨x₁, e₁⟩, φ₁, rfl⟩, ⟨⟨x₁, e₁⟩, φ₀, rfl⟩, ⟨⟨x₀, e₀⟩, φ₁, rfl⟩]
  have hset' : z.range ∩ c.range ⊆ {c x₀, c x₁} := by
    rw [inter_comm, hset]
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁]
    rw [pair_comm]
  have hfreez : ∀ t ∈ Ioo φ₀ (φ₀ + 1), t ≠ φ₁ → z t ∉ c.range := fun t ht hne hmem => by
    rcases hset.subset ⟨hmem, t, rfl⟩ with h | h
    · exact ht.1.ne' (z.injOn_Ico φ₀ ⟨ht.1.le, ht.2⟩ ⟨le_rfl, by linarith⟩ h)
    · exact hne (z.injOn_Ico φ₀ ⟨ht.1.le, ht.2⟩ ⟨hφ.le, hφ'⟩ h)
  have hA : ∀ t ∈ Ioo φ₀ φ₁, z t ∉ c.range := fun t ht =>
    hfreez t ⟨ht.1, ht.2.trans hφ'⟩ ht.2.ne
  have hB : ∀ t ∈ Ioo φ₁ (φ₀ + 1), z t ∉ c.range := fun t ht =>
    hfreez t ⟨hφ.trans ht.1, ht.2⟩ ht.1.ne'
  have hsplit : ∀ p ∈ z.range, p ∈ c.range ∨ p ∈ z.toFun '' Ioo φ₀ φ₁ ∨
      p ∈ z.toFun '' Ioo φ₁ (φ₀ + 1) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu, hut⟩ := z.periodic.exists_mem_Ico one_pos t φ₀
    rw [hut]
    rcases hu.1.eq_or_lt with h | h
    · exact .inl (hset.superset (.inl (by rw [h]))).1
    rcases lt_trichotomy u φ₁ with h' | h' | h'
    · exact .inr (.inl ⟨u, ⟨h, h'⟩, rfl⟩)
    · exact .inl (hset.superset (.inr (by rw [h']; rfl))).1
    · exact .inr (.inr ⟨u, ⟨h', hu.2⟩, rfl⟩)
  have hdisj : Disjoint (z.toFun '' Ioo φ₀ φ₁) (z.toFun '' Ioo φ₁ (φ₀ + 1)) := by
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩
    exact z.notMem_image_arc hu.1 hu.2 hφ'
  -- parallels of the third curve and of the twisted one, each missing one of the arcs
  obtain ⟨C, hC, hC0, hCU⟩ := exists_annularBand_subset o hU hcU
  obtain ⟨δ, hδ, hCev⟩ := Metric.eventually_nhds_iff.1
    ((hC.eventually_ncard_eq o (g := a) (hC0.symm ▸ hac.1.symm)).and
      ((hC.eventually_ncard_eq o (g := b) (hC0.symm ▸ hbc.1.symm)).and
        (hC.eventually_ncard_eq o (g := z) (hC0.symm ▸ hcz))))
  obtain ⟨r, hr0, hrδ, -, hrarc⟩ := hC.exists_parallel_arc o (g := z) (hC0.symm ▸ hcz) hφ hφ'
    (hC0.symm ▸ (hset.superset (.inl rfl)).1) hδ
  obtain ⟨⟨hc'at, hc'a⟩, ⟨hc'bt, hc'b⟩, hc'zt, hc'z⟩ :=
    hCev (show dist r 0 < δ by rwa [Real.dist_eq, sub_zero])
  set c' := hC.parallel r
  rw [hC0] at hc'a hc'b hc'z hrarc
  obtain ⟨δ', hδ', hDev⟩ := Metric.eventually_nhds_iff.1
    ((hD.eventually_ncard_eq o (g := a) hza.1).and (hD.eventually_ncard_eq o (g := b) hzb.1))
  have hx₀z : c x₀ ∈ z.range := by
    rcases hends with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e ▸ ⟨_, rfl⟩
  obtain ⟨s, hs0, hsδ, hsct, hsarc⟩ := hD.exists_parallel_arc o (g := c) hcz.symm hx hx' hx₀z hδ'
  obtain ⟨⟨hsat, hsa⟩, hsbt, hsb⟩ := hDev (show dist s 0 < δ' by rwa [Real.dist_eq, sub_zero])
  set z' := hD.parallel s
  have hcc' : Disjoint c'.range c.range := hC0 ▸ hC.disjoint_parallel hr0
  have hzz' : Disjoint z.range z'.range := hD.disjoint_parallel hs0.symm
  have hc'U : c'.range ⊆ U := fun _ ⟨t, ht⟩ => hCU ⟨(t, r), ht⟩
  have hzU : z.range ⊆ U := fun _ ⟨t, ht⟩ => hDU ⟨(t, 0), ht⟩
  have hz'U : z'.range ⊆ U := fun _ ⟨t, ht⟩ => hDU ⟨(t, s), ht⟩
  -- the two surgeries
  set K := a.range ∪ b.range ∪ (c'.range ∪ z'.range)
  have hKc : IsClosed K := (a.isCompact_range.isClosed.union b.isCompact_range.isClosed).union
    (c'.isCompact_range.isClosed.union z'.isCompact_range.isClosed)
  have hoff : ∀ t ∈ Icc x₀ x₁, c t ∈ z.range → c t ∉ K := fun t ht htz => by
    rintro (h | h | h)
    · exact hxfree t ht h
    · exact disjoint_left.1 hcc' h ⟨t, rfl⟩
    · exact disjoint_left.1 hzz' htz h
  have hx₁z : c x₁ ∈ z.range := by
    rcases hends with ⟨-, e⟩ | ⟨-, e⟩ <;> exact e ▸ ⟨_, rfl⟩
  obtain ⟨w, hwU, hwK, hwt⟩ := exists_surgery_inter o hU hcU hzU hcz hx hx' hφ hφ' hends hA hKc
    (hoff _ (left_mem_Icc.2 hx.le) hx₀z) (hoff _ (right_mem_Icc.2 hx.le) hx₁z)
  have hends' : c x₀ = z φ₁ ∧ c x₁ = z (φ₀ + 1) ∨ c x₀ = z (φ₀ + 1) ∧ c x₁ = z φ₁ := by
    rw [show z (φ₀ + 1) = z φ₀ from z.periodic φ₀]
    exact hends.symm
  obtain ⟨γ, hγU, hγK, hγt⟩ := exists_surgery_inter o hU hcU hzU hcz hx hx'
    (show φ₁ < φ₀ + 1 from hφ') (show φ₀ + 1 < φ₁ + 1 by linarith) hends' hB hKc
    (hoff _ (left_mem_Icc.2 hx.le) hx₀z) (hoff _ (right_mem_Icc.2 hx.le) hx₁z)
  have hread : ∀ {v : SimpleClosedCurve (𝓡 2) F} {A G : Set F}, v.range ∩ K = A ∩ K → G ⊆ K →
      v.range ∩ G = A ∩ G := fun h hG => by
    rw [← inter_eq_right.2 hG, ← inter_assoc, h, inter_assoc]
  have hKa : a.range ⊆ K := subset_union_left.trans subset_union_left
  have hKb : b.range ⊆ K := subset_union_right.trans subset_union_left
  have hKc' : c'.range ⊆ K := subset_union_left.trans subset_union_right
  have hKz' : z'.range ⊆ K := subset_union_right.trans subset_union_right
  have hcab : ∀ G, G ⊆ a.range ∪ b.range → c.toFun '' Ioo x₀ x₁ ∩ G = ∅ := fun G hG => by
    rw [eq_empty_iff_forall_notMem]
    rintro - ⟨⟨t, ht, rfl⟩, h⟩
    exact hxfree t (Ioo_subset_Icc_self ht) (hG h)
  have hwG : ∀ G, G ⊆ a.range ∪ b.range → w.range ∩ G = z.range ∩ G := fun G hG => by
    rw [hread hwK (hG.trans (union_subset hKa hKb)), union_inter_distrib_right, hcab G hG,
      empty_union]
    exact subset_antisymm (inter_subset_inter_left _ (image_subset_range _ _))
      fun p hp => ⟨hzab p ⟨hp.1, hG hp.2⟩, hp.2⟩
  have hγG : ∀ G, G ⊆ a.range ∪ b.range → γ.range ∩ G = ∅ := fun G hG => by
    rw [hread hγK (hG.trans (union_subset hKa hKb)), union_inter_distrib_right, hcab G hG,
      empty_union, eq_empty_iff_forall_notMem]
    exact fun p hp => disjoint_left.1 hdisj
      (hzab p ⟨image_subset_range _ _ hp.1, hG hp.2⟩) hp.1
  -- the second separates, so it is crossed evenly
  have hev : ∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ U → γ.IsTransverse g →
      Even (γ.range ∩ g.range).ncard := fun g hg ht => by
    by_contra hne
    have hγa : Disjoint γ.range a.range := disjoint_iff_inter_eq_empty.2 (hγG _ subset_union_left)
    have hγb : Disjoint γ.range b.range := disjoint_iff_inter_eq_empty.2 (hγG _ subset_union_right)
    refine hmax γ hγU hγa.symm (isPreconnected_diff_of_odd o
      (hU.sdiff γ.isCompact_range.isClosed)
      (isPreconnected_diff_of_odd o hU hconn hγU hg ht (Nat.not_even_iff_odd.1 hne))
      (subset_sdiff.2 ⟨haU, hγa.symm⟩) (subset_sdiff.2 ⟨hbU, hγb.symm⟩) hab.1 ?_)
    rw [hab.2]
    exact odd_one
  have hfin : ∀ {v : SimpleClosedCurve (𝓡 2) F} (g : SimpleClosedCurve (𝓡 2) F),
      v.IsTransverse g → (v.range ∩ g.range).Finite := fun _ => finite_inter_range o
  have hwc' : Disjoint w.range c'.range := by
    have hcc : c.toFun '' Ioo x₀ x₁ ∩ c'.range = ∅ :=
      (hcc'.symm.mono_left (image_subset_range _ _)).inter_eq
    rw [disjoint_iff_inter_eq_empty, hread hwK hKc', union_inter_distrib_right, hcc, empty_union]
    have hγc' : γ.range ∩ c'.range = z.toFun '' Ioo φ₁ (φ₀ + 1) ∩ c'.range := by
      rw [hread hγK hKc', union_inter_distrib_right, hcc, empty_union]
    have hsum : z.range ∩ c'.range =
        z.toFun '' Ioo φ₀ φ₁ ∩ c'.range ∪ z.toFun '' Ioo φ₁ (φ₀ + 1) ∩ c'.range := by
      refine subset_antisymm (fun p hp => ?_) (union_subset
        (inter_subset_inter_left _ (image_subset_range _ _))
        (inter_subset_inter_left _ (image_subset_range _ _)))
      rcases hsplit p hp.1 with h | h | h
      · exact absurd h (disjoint_left.1 hcc' hp.2)
      · exact .inl ⟨h, hp.2⟩
      · exact .inr ⟨h, hp.2⟩
    have hfz := hfin c' hc'zt.symm
    have hle : (z.toFun '' Ioo φ₀ φ₁ ∩ c'.range).ncard ≤ 1 := by
      rw [inter_comm]
      refine hrarc.trans ((ncard_le_ncard ?_ (finite_singleton _)).trans_eq
        (ncard_singleton (z φ₁)))
      exact inter_image_Ioc_subset hφ' hset.subset
    have hf : (z.toFun '' Ioo φ₀ φ₁ ∩ c'.range).Finite :=
      hfz.subset (inter_subset_inter_left _ (image_subset_range _ _))
    refine eq_empty_of_even hf ?_ hle
    have htot : Even (z.range ∩ c'.range).ncard := by
      rw [inter_comm, hc'z, hcz2]
      exact even_two
    have hev' := hev c' hc'U (hγt c' hKc' (SimpleClosedCurve.isTransverse_of_disjoint
      hcc'.symm) hc'zt.symm)
    rw [hsum, ncard_union_eq (hdisj.mono inter_subset_left inter_subset_left) hf
      (hfz.subset (inter_subset_inter_left _ (image_subset_range _ _))), Nat.even_add,
      ← hγc'] at htot
    exact htot.2 hev'
  have hzw : Disjoint z'.range w.range := by
    have hnil : ∀ S, S ⊆ z.range → S ∩ z'.range = ∅ := fun S hS =>
      (hzz'.mono_left hS).inter_eq
    have hw' : w.range ∩ z'.range = c.toFun '' Ioo x₀ x₁ ∩ z'.range := by
      rw [hread hwK hKz', union_inter_distrib_right,
        hnil (z.toFun '' Ioo φ₀ φ₁) (image_subset_range _ _), union_empty]
    have hγ' : γ.range ∩ z'.range = c.toFun '' Ioo x₀ x₁ ∩ z'.range := by
      rw [hread hγK hKz', union_inter_distrib_right,
        hnil (z.toFun '' Ioo φ₁ (φ₀ + 1)) (image_subset_range _ _),
        union_empty]
    rw [disjoint_comm, disjoint_iff_inter_eq_empty, hw']
    refine eq_empty_of_even ((hfin z' hsct.symm).subset
      (inter_subset_inter_left _ (image_subset_range _ _))) (hγ' ▸ hev z' hz'U (hγt z' hKz'
        hsct.symm (SimpleClosedCurve.isTransverse_of_disjoint hzz'))) ?_
    rw [inter_comm]
    refine hsarc.trans ((ncard_le_ncard ?_ (finite_singleton _)).trans_eq (ncard_singleton (c x₁)))
    exact inter_image_Ioc_subset hx' hset'
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hU hD hDU η s
  refine ⟨E, ε, h, z', w, c', hE, hcore, hh.isCompactlyIsotopicToId, ?_, hz'U, hwU, hc'U,
    ⟨⟨hsat.symm, inter_comm a.range z'.range ▸ hsa.trans hza.2⟩,
      hsbt.symm, inter_comm b.range z'.range ▸ hsb.trans hzb.2⟩,
    ⟨⟨(hwt a hKa hac.1.symm hza.1).symm, ?_⟩, (hwt b hKb hbc.1.symm hzb.1).symm, ?_⟩,
    ⟨⟨hc'at.symm, inter_comm a.range c'.range ▸ hc'a.trans (inter_comm a.range c.range ▸ hac.2)⟩,
      hc'bt.symm, inter_comm b.range c'.range ▸ hc'b.trans (inter_comm b.range c.range ▸ hbc.2)⟩,
    hzw, hwc', hcc'⟩
  · rw [htw, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hmove)
  · rw [inter_comm, hwG _ subset_union_left]
    exact hza.2
  · rw [inter_comm, hwG _ subset_union_right]
    exact hzb.2

namespace CutVertex

variable {n : ℕ} {x y z : CutVertex n F} {i : Fin n}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Three trivial triangles round a further system make the fourth one trivial. -/
private lemma ofStep_cone {u v w p : CutVertex n F} {huv : u.IsStep v} {hvw : v.IsStep w}
    {huw : u.IsStep w} (hup : u.IsStep p) (hvp : v.IsStep p) (hwp : w.IsStep p)
    (h₁ : ofStep huv ≫ ofStep hvp = ofStep hup) (h₂ : ofStep hvw ≫ ofStep hwp = ofStep hvp)
    (h₃ : ofStep huw ≫ ofStep hwp = ofStep hup) :
    ofStep huv ≫ ofStep hvw = ofStep huw := by
  rw [← h₂, ← Category.assoc, ← h₃] at h₁
  exact (cancel_mono (ofStep hwp)).1 h₁

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Two systems missing each other in the place of a simple step from a third: the steps to them
differ by the disjoint one. -/
private lemma ofStep_comp_slide_right {u p q : CutVertex n F} (hp : IsSimpleStepAt i u p)
    (hq : IsSimpleStepAt i u q) (hpq : IsDisjointStepAt i p q) :
    ofStep hp.isStep ≫ ofStep (IsStepAt.isStep (.inl hpq)) = ofStep hq.isStep := by
  have h := ofStep_comp_slide hpq.symm hp.symm hq.symm
  rw [← cancel_mono (ofStep (IsStepAt.isStep (.inl hpq.symm))), Category.assoc,
    ofStep_comp_ofStep_symm, Category.comp_id, ← cancel_mono (ofStep hp.symm.isStep),
    Category.assoc, h, ofStep_comp_ofStep_symm, ofStep_comp_ofStep_symm]

/-- Three systems which differ in one place by curves crossing one another once bound a trivial
triangle. -/
theorem ofStep_comp_of_meetsOnce (o : ManifoldOrientation (𝓡 2) F) (h₁ : IsSimpleStepAt i x y)
    (h₂ : IsSimpleStepAt i y z) (h₃ : IsSimpleStepAt i x z) :
    ofStep h₁.isStep ≫ ofStep h₂.isStep = ofStep h₃.isStep := by
  classical
  set U := (⋃ j ∈ ({i}ᶜ : Set (Fin n)), (x.curve j).range)ᶜ with hUdef
  have hU : IsOpen U := isOpen_compl_iff.2 ((toFinite _).isClosed_biUnion fun j _ =>
    (x.curve j).isCompact_range.isClosed)
  have hconn : IsPreconnected U := x.isCutSystem.isPreconnected_compl _
  have hsub : ∀ v : CutVertex n F, (∀ j, j ≠ i → (x.curve j).range = (v.curve j).range) →
      (v.curve i).range ⊆ U := fun v hv p hp hmem => by
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hmem
    exact disjoint_left.1 (v.isCutSystem.1 (show i ≠ j from fun h => hj h.symm)) hp (hv j hj ▸ hpj)
  have haU : (x.curve i).range ⊆ U := hsub x fun _ _ => rfl
  have hbU : (y.curve i).range ⊆ U := hsub y h₁.2
  have hcU : (z.curve i).range ⊆ U := hsub z h₃.2
  -- systems with another curve in the place
  have hvert : ∀ p : SimpleClosedCurve (𝓡 2) F, p.range ⊆ U → (x.curve i).MeetsOnce p →
      ∃ v : CutVertex n F, v.curve i = p ∧ ∀ j, j ≠ i → (x.curve j).range = (v.curve j).range := by
    intro p hp hmp
    let e : Fin 1 ≃ {j : Fin n // j ∉ ({i}ᶜ : Set (Fin n))} :=
      { toFun := fun _ => ⟨i, fun h => h rfl⟩
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun j => Subtype.ext (not_not.1 j.2).symm }
    have hw : IsSystemIn U (fun _ : Fin 1 => p) :=
      ⟨fun _ => hp, fun k l hkl => absurd (Subsingleton.elim k l) hkl, by
        rw [iUnion_const]
        exact isPreconnected_diff_of_odd o hU hconn hp haU hmp.1.symm
          (by rw [inter_comm, hmp.2]; exact odd_one)⟩
    obtain ⟨v, hv, hvp⟩ := exists_eq_of_isSystemIn o x _ e hw
    exact ⟨v, hvp 0, fun j hj => by rw [hv j hj]⟩
  have hmax : ∀ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U → Disjoint (x.curve i).range γ.range →
      ¬ IsPreconnected ((U \ γ.range) \ (x.curve i).range) := fun γ hγ hd hpre => by
    refine x.maximal γ (fun j => ?_) ?_
    · rcases eq_or_ne j i with rfl | hj
      · exact hd
      · exact disjoint_left.2 fun p hp hpγ => hγ hpγ (mem_biUnion hj hp)
    · convert hpre using 1
      ext p
      simp only [hUdef, Set.mem_sdiff, mem_compl_iff, mem_iUnion, not_exists, mem_singleton_iff]
      constructor
      · exact fun h => ⟨⟨fun j _ => h.1 j, h.2⟩, h.1 i⟩
      · refine fun h => ⟨fun j => ?_, h.1.2⟩
        rcases eq_or_ne j i with rfl | hj
        · exact h.2
        · exact h.1.1 j hj
  -- the case of three points
  have key : ∀ v : CutVertex n F, (v.curve i).range ⊆ U → ∀ (g₂ : IsSimpleStepAt i y v)
      (g₃ : IsSimpleStepAt i x v), Disjoint ((x.curve i).range ∩ (y.curve i).range)
        (v.curve i).range → ofStep h₁.isStep ≫ ofStep g₂.isStep = ofStep g₃.isStep := by
    intro v hvU g₂ g₃ hgen
    obtain ⟨E, ε, h, c₁, c₂, c₃, hE, hcore, hh, him, hc₁U, hc₂U, hc₃U, ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩,
      ⟨ha₃, hb₃⟩, h₁₂, h₂₃, h₃v⟩ :=
      exists_between o hU hconn haU hbU hvU h₁.1 g₂.1 g₃.1 hgen hmax
    obtain ⟨v₁, rfl, hk₁⟩ := hvert c₁ hc₁U ha₁
    obtain ⟨v₂, rfl, hk₂⟩ := hvert c₂ hc₂U ha₂
    obtain ⟨v₃, rfl, hk₃⟩ := hvert c₃ hc₃U ha₃
    have hy : ∀ {u : CutVertex n F}, (∀ j, j ≠ i → (x.curve j).range = (u.curve j).range) →
        ∀ j, j ≠ i → (y.curve j).range = (u.curve j).range := fun hk j hj =>
      (h₁.2 j hj).symm.trans (hk j hj)
    have sx₁ : IsSimpleStepAt i x v₁ := ⟨ha₁, hk₁⟩
    have sy₁ : IsSimpleStepAt i y v₁ := ⟨hb₁, hy hk₁⟩
    have sx₂ : IsSimpleStepAt i x v₂ := ⟨ha₂, hk₂⟩
    have sy₂ : IsSimpleStepAt i y v₂ := ⟨hb₂, hy hk₂⟩
    have sx₃ : IsSimpleStepAt i x v₃ := ⟨ha₃, hk₃⟩
    have sy₃ : IsSimpleStepAt i y v₃ := ⟨hb₃, hy hk₃⟩
    have d₂₁ : IsDisjointStepAt i v₂ v₁ := ⟨h₁₂.symm, fun j hj => (hk₂ j hj).symm.trans (hk₁ j hj)⟩
    have d₃₂ : IsDisjointStepAt i v₃ v₂ := ⟨h₂₃.symm, fun j hj => (hk₃ j hj).symm.trans (hk₂ j hj)⟩
    have dv₃ : IsDisjointStepAt i v v₃ := ⟨h₃v.symm, fun j hj => (g₃.2 j hj).symm.trans (hk₃ j hj)⟩
    have t₁ : ofStep h₁.isStep ≫ ofStep sy₁.isStep = ofStep sx₁.isStep :=
      ofStep_comp_triangle ε h₁ sy₁ sx₁ hE hcore hh him
    have t₂ : ofStep h₁.isStep ≫ ofStep sy₂.isStep = ofStep sx₂.isStep :=
      ofStep_cone _ _ _ t₁ (ofStep_comp_slide_right sy₂ sy₁ d₂₁)
        (ofStep_comp_slide_right sx₂ sx₁ d₂₁)
    have t₃ : ofStep h₁.isStep ≫ ofStep sy₃.isStep = ofStep sx₃.isStep :=
      ofStep_cone _ _ _ t₂ (ofStep_comp_slide_right sy₃ sy₂ d₃₂)
        (ofStep_comp_slide_right sx₃ sx₂ d₃₂)
    exact ofStep_cone _ _ _ t₃ (ofStep_comp_slide_right g₂ sy₃ dv₃)
      (ofStep_comp_slide_right g₃ sx₃ dv₃)
  -- a parallel of the third curve avoids the common point of the first two
  obtain ⟨C, hC, hC0, hCU⟩ := exists_annularBand_subset o hU hcU
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h₁.1.2
  obtain ⟨r, ⟨⟨hat, ha⟩, hbt, hb⟩, hr0, hrp⟩ :=
    ((((hC.eventually_ncard_eq o (g := x.curve i) (hC0.symm ▸ h₃.1.1.symm)).and
      (hC.eventually_ncard_eq o (g := y.curve i) (hC0.symm ▸ h₂.1.1.symm)))).filter_mono
        nhdsWithin_le_nhds |>.and
      ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0 from self_mem_nhdsWithin).and
      (show ∀ᶠ r in 𝓝[>] (0 : ℝ), p ∉ (hC.parallel r).range by
        rcases lt_or_ge (0 : ℝ) (bandHeight C p) with h | h
        · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds h)] with r hr hmem
          exact hr.ne' (hC.mem_range_parallel_iff.1 hmem).2
        · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr hmem
          exact (h.trans_lt hr).ne (hC.mem_range_parallel_iff.1 hmem).2))).exists
  rw [hC0] at ha hb
  have hma : (x.curve i).MeetsOnce (hC.parallel r) :=
    ⟨hat.symm, inter_comm (x.curve i).range _ ▸ ha.trans (inter_comm (x.curve i).range _ ▸ h₃.1.2)⟩
  have hmb : (y.curve i).MeetsOnce (hC.parallel r) :=
    ⟨hbt.symm, inter_comm (y.curve i).range _ ▸ hb.trans (inter_comm (y.curve i).range _ ▸ h₂.1.2)⟩
  obtain ⟨v, hvc, hkv⟩ := hvert (hC.parallel r) (fun _ ⟨t, ht⟩ => hCU ⟨(t, r), ht⟩) hma
  have g₃ : IsSimpleStepAt i x v := ⟨hvc.symm ▸ hma, hkv⟩
  have g₂ : IsSimpleStepAt i y v :=
    ⟨hvc.symm ▸ hmb, fun j hj => (h₁.2 j hj).symm.trans (hkv j hj)⟩
  have dz : IsDisjointStepAt i z v :=
    ⟨hvc.symm ▸ hC0 ▸ hC.disjoint_parallel (ne_of_lt hr0), fun j hj =>
      (h₃.2 j hj).symm.trans (hkv j hj)⟩
  exact ofStep_cone _ _ _ (key v (hvc.symm ▸ fun _ ⟨t, ht⟩ => hCU ⟨(t, r), ht⟩) g₂ g₃
    (hvc.symm ▸ hp.symm ▸ disjoint_singleton_left.2 hrp))
    (ofStep_comp_slide_right h₂ g₂ dz) (ofStep_comp_slide_right h₃ g₃ dz)

end CutVertex

end Canon

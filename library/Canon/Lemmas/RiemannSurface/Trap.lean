/-
An open map whose boundary values lie in a closed set and near a few points is trapped there.
-/
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.Topology.Grid.SideFunction
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Trapping by a point that is not covered

Let `A` be a closed set with connected complement in a compact surface, and let a point off `A`
be left uncovered.  The image of an open map whose boundary goes into `A` and into a small
neighbourhood of a few points is then small itself: any point far from them could be joined to the
uncovered one off `A` and away from them, and the image cannot end on the way.

This replaces the exclusion of bubbles for curves in a surface: a short arc bounds a small image.

## Main results

* `RiemannSurface.Trap.isPreconnected_sdiff_singleton`: a domain of a surface less a point.
* `RiemannSurface.Trap.exists_joining_nhds`: the joins avoid a neighbourhood of the points.
* `RiemannSurface.Trap.exists_trap_nhds`: the trap.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace RiemannSurface.Trap

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]

omit [T2Space S] in
/-- An open preconnected set of a surface stays so without one of its points. -/
theorem isPreconnected_sdiff_singleton {O : Set S} (hO : IsOpen O) (hc : IsPreconnected O)
    (a : S) : IsPreconnected (O \ {a}) := by
  refine hc.sdiff_of_forall_exists_nhds fun z ⟨hz, hza⟩ U hU => ?_
  obtain rfl : z = a := hza
  set e := chartAt ℂ z
  have hsrc : z ∈ e.source := mem_chart_source ℂ z
  have he : (e.symm ⁻¹' (U ∩ O)) ∩ e.target ∈ 𝓝 (e z) :=
    inter_mem ((e.continuousAt_symm (e.map_source hsrc)).preimage_mem_nhds
      (by rw [e.left_inv hsrc]; exact inter_mem hU (hO.mem_nhds hz)))
      (e.open_target.mem_nhds (e.map_source hsrc))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 he
  have hrt : Metric.ball (e z) r ⊆ e.target := fun w hw => (hrs hw).2
  refine ⟨e.symm '' Metric.ball (e z) r, ?_, ?_, ?_, ?_⟩
  · exact ((e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hrt)).mem_nhds
      ⟨e z, Metric.mem_ball_self hr, e.left_inv hsrc⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hrs hw).1.1
  all_goals
    have heq : (e.symm '' Metric.ball (e z) r ∩ O) \ {z} =
        e.symm '' (Metric.ball (e z) r \ {e z}) := by
      ext p
      constructor
      · rintro ⟨⟨⟨w, hw, rfl⟩, -⟩, hne⟩
        exact ⟨w, ⟨hw, fun h => hne (by simp [show w = e z from h, e.left_inv hsrc])⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
        refine ⟨⟨⟨w, hw, rfl⟩, (hrs hw).1.2⟩, fun h => hne ?_⟩
        rw [mem_singleton_iff, ← e.right_inv (hrt hw), show e.symm w = z from h]
    rw [heq]
  · exact (BorderedRiemannSurface.isPreconnected_ball_diff_singleton hr).image _
      (e.continuousOn_symm.mono fun w hw => hrt hw.1)
  · refine Nonempty.image _ ⟨e z + (r / 2 : ℝ), ?_, ?_⟩
    · simp [dist_eq_norm, abs_of_pos hr, hr]
    · simp [hr.ne']

/-- An open preconnected set of a surface stays so without finitely many of its points. -/
theorem isPreconnected_sdiff_finite {O F : Set S} (hO : IsOpen O) (hc : IsPreconnected O)
    (hF : F.Finite) : IsPreconnected (O \ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using hc
  | @insert a F _ hF ih =>
    rw [← union_singleton, ← sdiff_sdiff]
    exact isPreconnected_sdiff_singleton (hO.sdiff hF.isClosed) ih a

variable [CompactSpace S] {A C O : Set S}

/-- Outside a neighbourhood `W` of finitely many points all points off `C` are joined to an
uncovered point by preconnected sets off `A` that avoid one neighbourhood of these points, if the complement of `A` is
connected and that of `C` is locally finitely connected. -/
theorem exists_joining_nhds (hA : IsClosed A) (hAc : IsPreconnected Aᶜ) (hAC : A ⊆ C)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ C) ∧ U \ C ⊆ ⋃₀ P)
    (hO : IsOpen O) (hOA : (O \ A).Nonempty) {F : Set S} (hF : F.Finite) {W : Set S}
    (hW : ∀ a ∈ F, W ∈ 𝓝 a) :
    ∃ W' : Set S, (∀ a ∈ F, W' ∈ 𝓝 a) ∧ ∀ s ∉ C ∪ W, ∃ G : Set S, IsPreconnected G ∧ s ∈ G ∧ (G ∩ O).Nonempty ∧
      Disjoint G (A ∪ W') := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  set V := Aᶜ \ F
  have hVo : IsOpen V := hA.isOpen_compl.sdiff hF.isClosed
  obtain ⟨b, hbO, hbV⟩ : ∃ b, b ∈ O ∧ b ∈ V := by
    obtain ⟨b₀, hb₀⟩ := hOA
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (((chartAt ℂ b₀).open_target.inter
      (((chartAt ℂ b₀).isOpen_image_of_subset_source
        ((hO.sdiff hA).inter (chartAt ℂ b₀).open_source) inter_subset_right))).mem_nhds
      ⟨(chartAt ℂ b₀).map_source (mem_chart_source ℂ b₀), b₀, ⟨hb₀, mem_chart_source ℂ b₀⟩, rfl⟩)
    have hinf : ((O \ A) ∩ (chartAt ℂ b₀).source).Infinite := by
      refine fun hfin => (infinite_of_mem_nhds (chartAt ℂ b₀ b₀) (Metric.ball_mem_nhds _ hr))
        ((hfin.image (chartAt ℂ b₀)).subset fun z hz => (hrO hz).2)
    obtain ⟨b, hb, hbF⟩ := (hinf.sdiff hF).nonempty
    exact ⟨b, hb.1.1, hb.1.2, hbF⟩
  have hVp : IsPathConnected V := hVo.isConnected_iff_isPathConnected.1
    ⟨⟨b, hbV⟩, isPreconnected_sdiff_finite hA.isOpen_compl hAc hF⟩
  -- around each other point finitely many pieces, each joined to the uncovered point
  have hstep : ∀ p : S, p ∉ F → ∃ U ∈ 𝓝 p, ∃ T : Set S, IsClosed T ∧ Disjoint T F ∧
      ∀ s ∈ U \ C, ∃ G ⊆ T \ A, IsPreconnected G ∧ s ∈ G ∧ b ∈ G := by
    intro p hp
    obtain ⟨K, hK, hKc, hKa⟩ := exists_mem_nhds_isClosed_subset
      (hF.isClosed.isOpen_compl.mem_nhds hp)
    obtain ⟨U, hU, P, hPfin, hP, hcov⟩ := hloc p K hK
    have hpath : ∀ s : Set S, s ∈ P → s.Nonempty → ∃ R ⊆ V, IsCompact R ∧ IsPreconnected R ∧
        b ∈ R ∧ (s ∩ R).Nonempty := by
      intro s hs ⟨t, ht⟩
      have htV : t ∈ V := ⟨fun h => ((hP s hs).2 ht).2 (hAC h), fun h => hKa ((hP s hs).2 ht).1 h⟩
      obtain ⟨γ, hγ⟩ := hVp.joinedIn b hbV t htV
      exact ⟨range γ, range_subset_iff.2 hγ, isCompact_range γ.continuous,
        isPreconnected_range γ.continuous, ⟨0, γ.source⟩, t, ht, 1, γ.target⟩
    choose! R hRV hRc hRp hbR hsR using hpath
    refine ⟨U, hU, K ∪ ⋃ s ∈ {s ∈ P | s.Nonempty}, R s, hKc.union
      ((hPfin.subset (sep_subset _ _)).isClosed_biUnion fun s hs => (hRc s hs.1 hs.2).isClosed),
      ?_, fun s hs => ?_⟩
    · refine disjoint_left.2 ?_
      rintro x (h | h) hxF
      · exact hKa h hxF
      · obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 h
        exact (hRV s hs.1 hs.2 h).2 hxF
    · obtain ⟨Q, hQ, hsQ⟩ := hcov hs
      have hne : Q.Nonempty := ⟨s, hsQ⟩
      obtain ⟨t, htQ, htR⟩ := hsR Q hQ hne
      refine ⟨Q ∪ R Q, union_subset (fun x hx => ⟨.inl ((hP Q hQ).2 hx).1,
        fun h => ((hP Q hQ).2 hx).2 (hAC h)⟩) (fun x hx => ⟨.inr (mem_iUnion₂.2 ⟨Q, ⟨hQ, hne⟩, hx⟩),
        (hRV Q hQ hne hx).1⟩), (hP Q hQ).1.union t htQ htR (hRp Q hQ hne), .inl hsQ,
        .inr (hbR Q hQ hne)⟩
  choose! U hU T hTc hTa hG using hstep
  obtain ⟨ts, hts, hcover⟩ := (isOpen_interior (s := W)).isClosed_compl.isCompact.elim_nhds_subcover
    U fun p hp => hU p fun h => hp (mem_interior_iff_mem_nhds.2 (hW p h))
  have hne : ∀ p ∈ ts, p ∉ F := fun p hp h => hts p hp (mem_interior_iff_mem_nhds.2 (hW p h))
  refine ⟨(⋃ p ∈ ts, T p)ᶜ, fun a ha => (isClosed_biUnion_finset fun p hp =>
    hTc p (hne p hp)).isOpen_compl.mem_nhds (by
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      exact fun p hp h => disjoint_left.1 (hTa p (hne p hp)) h ha), fun s hs => ?_⟩
  obtain ⟨p, hp, hsU⟩ := mem_iUnion₂.1 (hcover (fun h => hs (.inr (interior_subset h)) :
    s ∈ (interior W)ᶜ))
  obtain ⟨G, hGT, hGc, hsG, hbG⟩ := hG p (hne p hp) s ⟨hsU, fun h => hs (.inl h)⟩
  exact ⟨G, hGc, hsG, ⟨b, hbG, hbO⟩, disjoint_left.2 fun x hx hx' =>
    hx'.elim (hGT hx).2 fun h => h (mem_iUnion₂.2 ⟨p, hp, (hGT hx).1⟩)⟩

/-- **The trap.** A neighbourhood `W'` of the points so small that a compact set whose inner points are
off `A ∪ W'`, that misses `O` and has its points outside `C` dense, lies in the closed
neighbourhood `W`. -/
theorem exists_trap_nhds (hA : IsClosed A) (hAc : IsPreconnected Aᶜ) (hAC : A ⊆ C)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ C) ∧ U \ C ⊆ ⋃₀ P)
    (hO : IsOpen O) (hOA : (O \ A).Nonempty) {F : Set S} (hF : F.Finite) {W : Set S}
    (hW : ∀ a ∈ F, W ∈ 𝓝 a) (hWc : IsClosed W) :
    ∃ W' : Set S, (∀ a ∈ F, W' ∈ 𝓝 a) ∧ ∀ K : Set S, IsClosed K → Disjoint K O → K ⊆ closure (K \ C) →
      (∀ s ∈ K, s ∉ A ∪ W' → K ∈ 𝓝 s) → K ⊆ W := by
  obtain ⟨W', hW', hjoin⟩ := exists_joining_nhds hA hAc hAC hloc hO hOA hF hW
  refine ⟨W', hW', fun K hK hKO hdense hopen => ?_⟩
  refine hdense.trans (closure_minimal (fun s hs => ?_) hWc)
  by_contra hsW
  obtain ⟨G, hG, hsG, ⟨b, hbG, hbO⟩, hdisj⟩ := hjoin s fun h => h.elim hs.2 hsW
  have hsub : G ⊆ interior K := by
    refine hG.subset_left_of_subset_union isOpen_interior hK.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun x hx => ?_)
      ⟨s, hsG, mem_interior_iff_mem_nhds.2 (hopen s hs.1 (disjoint_left.1 hdisj hsG))⟩
    exact or_iff_not_imp_right.2 fun hxK =>
      mem_interior_iff_mem_nhds.2 (hopen x (not_not.1 hxK) (disjoint_left.1 hdisj hx))
  exact disjoint_left.1 hKO (interior_subset (hsub hbG)) hbO

end RiemannSurface.Trap

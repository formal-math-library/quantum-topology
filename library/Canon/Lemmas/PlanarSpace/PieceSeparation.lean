/-
If a Jordan curve separates two points of a cell, one of its pieces in the cell does.
-/
import Canon.Lemmas.PlanarSpace.CurvePieces
import Canon.Lemmas.PlanarSpace.PlanarCells

/-!
# Separation by one piece of a curve

Let `J` and `C` be Jordan curves in a planar space, and let `C` separate two points inside `J`.  If
at least two points of `C` do not lie inside `J`, the part of `C` inside `J` consists of crosscuts
of `J`, in general infinitely many.  One of them separates the two points
(`Jordan.IsPlanar.exists_component_separating`).
-/

open Set Metric Topology

namespace Jordan

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
  [LocallyCompactSpace Z] [Nontrivial Z] {o : Z} {J C : Set Z}

omit [LocallyCompactSpace Z] [Nontrivial Z] in
/-- **The pieces of a curve inside another curve are crosscuts.** -/
theorem IsPlanar.exists_isCutOf_component (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    (hC : IsJordanCurve C) (hCJ : (C \ insideFrom o J).Nontrivial) {x : Z}
    (hx : x ∈ C ∩ insideFrom o J) :
    ∃ p ∈ C ∩ J, ∃ q ∈ C ∩ J,
      IsArc (connectedComponentIn (C ∩ insideFrom o J) x ∪ {p, q}) p q ∧
      IsClosed (C \ connectedComponentIn (C ∩ insideFrom o J) x) := by
  have hJc : IsClosed J := (isCompact_of_isJordanCurve hJ).isClosed
  obtain ⟨p, hp, q, hq, hA, hcl⟩ := hC.exists_isArc_component (isOpen_insideFrom hJc) hCJ hx
  have hsub := connectedComponentIn_subset (C ∩ insideFrom o J) x
  -- the ends are limits of points inside the curve
  have key : ∀ z ∈ ({p, q} : Set Z), z ∈ J := by
    intro z hz
    have hzU : z ∉ insideFrom o J := by
      rcases hz with rfl | rfl
      exacts [hp.2, hq.2]
    have h1 := hA.isPreconnected_sdiff_pair.2 (Or.inr hz)
    have h2 : z ∈ closure (insideFrom o J) := by
      refine closure_mono ?_ h1
      rintro w ⟨hw | hw, hw'⟩
      exacts [(hsub hw).2, absurd hw hw']
    rw [← hZ.frontier_insideFrom hJ ho, (isOpen_insideFrom hJc).frontier_eq]
    exact ⟨h2, hzU⟩
  exact ⟨p, ⟨hp.1, key p (Or.inl rfl)⟩, q, ⟨hq.1, key q (Or.inr rfl)⟩, hA, hcl⟩

omit [Nontrivial Z] in
/-- **Separation by one piece.** If two points inside the Jordan curve `J` are separated by the part
of the Jordan curve `C` inside `J`, they are separated by a component of this part. -/
theorem IsPlanar.exists_component_separating (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    (hC : IsJordanCurve C) (hCJ : (C \ insideFrom o J).Nontrivial) {u v : Z}
    (hu : u ∈ insideFrom o J \ C) (hv : v ∈ insideFrom o J \ C)
    (huv : v ∉ connectedComponentIn (insideFrom o J \ C) u) :
    ∃ x ∈ C ∩ insideFrom o J, v ∉ connectedComponentIn
      (insideFrom o J \ connectedComponentIn (C ∩ insideFrom o J) x) u := by
  by_contra! hcon
  have hJc : IsClosed J := (isCompact_of_isJordanCurve hJ).isClosed
  have hCc : IsClosed C := (isCompact_of_isJordanCurve hC).isClosed
  set U := insideFrom o J with hU
  have hUo : IsOpen U := isOpen_insideFrom hJc
  set R := connectedComponentIn (U \ C) u with hR
  have hRo : IsOpen R := (hUo.sdiff hCc).connectedComponentIn
  have hRsub : R ⊆ U \ C := connectedComponentIn_subset _ _
  -- a path from the first point to the second, and its last point in the closure of `R`
  obtain ⟨γ, hγ⟩ := (hUo.isConnected_iff_isPathConnected.1
    (hZ.isConnected_insideFrom hJ ho)).joinedIn u hu.1 v hv.1
  obtain ⟨t₁, ht₁, hmax⟩ := ((isClosed_closure (s := R)).preimage γ.continuous).isCompact
    |>.exists_isGreatest ⟨0, by
      rw [mem_preimage, γ.source]
      exact subset_closure (mem_connectedComponentIn hu)⟩
  set c := γ t₁ with hc
  -- points after this one
  have hafter : ∀ t, t₁ < t → γ t ∉ closure R := fun t ht h => not_lt.2 (hmax h) ht
  have hnear : t₁ < 1 → ∀ N ∈ 𝓝 c, ∃ t, t₁ < t ∧ γ t ∈ N := by
    intro h1 N hN
    have := nhdsGT_neBot_of_exists_gt ⟨1, h1⟩
    have h2 : ∀ᶠ t in 𝓝[>] t₁, γ t ∈ N :=
      (γ.continuous.continuousAt.eventually hN).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨t, ht', ht⟩
  have hcR : c ∉ R := by
    intro h
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := t₁)) with h1 | h1
    · exact huv (by rw [← γ.target, ← h1]; exact h)
    · obtain ⟨t, ht, ht'⟩ := hnear h1 R (hRo.mem_nhds h)
      exact hafter t ht (subset_closure ht')
  have hcC : c ∈ C := by
    by_contra h
    obtain ⟨y, hy, hyR⟩ := mem_closure_iff.1 ht₁ _ (hUo.sdiff hCc).connectedComponentIn
      (mem_connectedComponentIn (⟨hγ t₁, h⟩ : c ∈ U \ C))
    refine hcR ?_
    rw [hR, connectedComponentIn_eq hyR, ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn ⟨hγ t₁, h⟩
  have ht₁1 : t₁ < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hv.2 (by
    rw [← γ.target, ← h]; exact hcC)
  have hcCU : c ∈ C ∩ U := ⟨hcC, hγ t₁⟩
  -- the piece of the curve through this point
  obtain ⟨p, hp, q, hq, hA, hcl⟩ := hZ.exists_isCutOf_component hJ ho hC hCJ hcCU
  have hsep := hcon c hcCU
  set E := connectedComponentIn (C ∩ U) c with hE
  have hEsub : E ⊆ C ∩ U := connectedComponentIn_subset _ _
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_isArc_union_eq hp.2 hq.2 hA.ne
  have hAU : E ∪ {p, q} ⊆ U ∪ {p, q} := union_subset_union_left _ fun z hz => (hEsub hz).2
  -- the side of the first point
  obtain ⟨W, W', hWo, hWo', hdisj, hun', hWE, huW, hulc⟩ : ∃ W W' : Set Z, IsOpen W ∧ IsOpen W' ∧
      Disjoint W W' ∧ U = W ∪ W' ∪ E ∧ E ⊆ closure W \ W ∧ u ∈ W ∧ ∀ c' ∈ E, ∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ W ∩ ball c' δ, ∀ y ∈ W ∩ ball c' δ, y ∈ connectedComponentIn (W ∩ ball c' ε) x := by
    have hoA : o ∉ E ∪ {p, q} := fun h => by
      rcases hAU h with h' | h' | h'
      exacts [notMem_insideFrom ho h', ho (h' ▸ hp.2), ho (h' ▸ hq.2)]
    have hpqU : ∀ z ∈ ({p, q} : Set Z), z ∉ U := by
      rintro z (rfl | rfl)
      exacts [fun h => disjoint_left.1 (disjoint_insideFrom o J) h hp.2,
        fun h => disjoint_left.1 (disjoint_insideFrom o J) h hq.2]
    have key : ∀ A B : Set Z, IsArc A p q → IsArc B p q → A ∪ B = J → A ∩ B = {p, q} →
        u ∈ insideFrom o (A ∪ (E ∪ {p, q})) → ∃ W W' : Set Z, IsOpen W ∧ IsOpen W' ∧
        Disjoint W W' ∧ U = W ∪ W' ∪ E ∧ E ⊆ closure W \ W ∧ u ∈ W ∧ ∀ c' ∈ E, ∀ ε > 0, ∃ δ > 0,
        ∀ x ∈ W ∩ ball c' δ, ∀ y ∈ W ∩ ball c' δ, y ∈ connectedComponentIn (W ∩ ball c' ε) x := by
      intro A B hA' hB' hAB hAB' huA
      obtain ⟨hK, hK', hd, hun'⟩ :=
        hZ.insideFrom_eq_union_of_crosscut hJ ho hA' hB' hAB hAB' hA hAU
      have hoK : o ∉ A ∪ (E ∪ {p, q}) := fun h => h.elim (fun h => ho (hAB ▸ Or.inl h)) hoA
      have hWo := isOpen_insideFrom (o := o) (isCompact_of_isJordanCurve hK).isClosed
      refine ⟨_, _, hWo, isOpen_insideFrom (isCompact_of_isJordanCurve hK').isClosed, hd, ?_, ?_,
        huA, fun c' hc' ε hε =>
          hZ.exists_forall_mem_connectedComponentIn hK hoK (Or.inr (Or.inl hc')) hε⟩
      · rw [hU, hun', union_sdiff_right, sdiff_eq_left.2]
        exact disjoint_left.2 fun z hz hz' => hpqU z hz' (hEsub hz).2
      · rw [← hWo.frontier_eq, hZ.frontier_insideFrom hK hoK]
        exact subset_union_left.trans subset_union_right
    obtain ⟨-, -, -, hun'⟩ := hZ.insideFrom_eq_union_of_crosscut hJ ho h₁ h₂ hun hint hA hAU
    have hu' := hu.1
    rw [hU, hun'] at hu'
    rcases hu' with (h | h) | h
    · exact key J₁ J₂ h₁ h₂ hun hint h
    · exact key J₂ J₁ h₂ h₁ (by rw [union_comm]; exact hun) (by rw [inter_comm]; exact hint) h
    · exact absurd (hEsub (h.1.resolve_right h.2)).1 hu.2
  have hWU : W ⊆ U := hun' ▸ subset_union_left.trans subset_union_left
  have hoff : ∀ S : Set Z, IsPreconnected S → S ⊆ U \ E → (S ∩ W).Nonempty → S ⊆ W := by
    intro S hS hSU hSW
    refine hS.subset_left_of_subset_union hWo hWo' hdisj (fun z hz => ?_) hSW
    have := (hSU hz).1
    rw [hun'] at this
    exact this.resolve_right (hSU hz).2
  have huE : u ∉ E := fun h => hu.2 (hEsub h).1
  have hRW : R ⊆ W := hoff R isPreconnected_connectedComponentIn
    (fun z hz => ⟨(hRsub hz).1, fun h => (hRsub hz).2 (hEsub h).1⟩)
    ⟨u, mem_connectedComponentIn hu, huW⟩
  have hvW : v ∈ W := hoff _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    ⟨u, mem_connectedComponentIn ⟨hu.1, huE⟩, huW⟩ hsep
  -- near a point of the piece in the closure of `R`, the side `W` lies in `R`
  have hloc : ∀ c' ∈ E, c' ∈ closure R → ∃ δ > 0, W ∩ ball c' δ ⊆ R := by
    intro c' hc' hc'R
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl c' fun h => h.2 hc'
    obtain ⟨δ, hδ, h⟩ := hulc c' hc' ε hε
    obtain ⟨x, hx, hxR⟩ := mem_closure_iff.1 hc'R _ isOpen_ball (mem_ball_self hδ)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h1 := h x ⟨hRW hxR, hx⟩ y hy
    have h2 : W ∩ ball c' ε ⊆ U \ C := fun z hz => ⟨hWU hz.1, fun hzC => by
      by_cases hzE : z ∈ E
      exacts [(hWE hzE).2 hz.1, hball hz.2 ⟨hzC, hzE⟩]⟩
    have h3 := connectedComponentIn_mono x h2 h1
    rwa [← connectedComponentIn_eq hxR] at h3
  -- hence the whole piece lies in the closure of `R`
  have hER : E ⊆ closure R := by
    have hO : IsOpen {z | ∃ δ > 0, W ∩ ball z δ ⊆ R} := by
      refine Metric.isOpen_iff.2 fun z ⟨δ, hδ, h⟩ => ⟨δ / 2, by positivity, fun w hw => ?_⟩
      refine ⟨δ / 2, by positivity, fun y hy => h ⟨hy.1, ?_⟩⟩
      have h1 := dist_triangle y w z
      have h2 := mem_ball.1 hy.2
      have h3 := mem_ball.1 hw
      exact mem_ball.2 (by linarith)
    have hd : E ∩ ({z | ∃ δ > 0, W ∩ ball z δ ⊆ R} ∩ (closure R)ᶜ) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨hz, ⟨δ, hδ, h⟩, hz'⟩
      refine hz' (Metric.mem_closure_iff.2 fun η hη => ?_)
      obtain ⟨w, hw, hwW⟩ := mem_closure_iff.1 (hWE hz).1 _ isOpen_ball
        (mem_ball_self (lt_min hδ hη))
      exact ⟨w, h ⟨hwW, ball_subset_ball (min_le_left _ _) hw⟩, by
        rw [dist_comm]; exact (mem_ball.1 hw).trans_le (min_le_right _ _)⟩
    have hcov : E ⊆ {z | ∃ δ > 0, W ∩ ball z δ ⊆ R} ∪ (closure R)ᶜ := fun z hz => by
      by_cases h : z ∈ closure R
      exacts [Or.inl (hloc z hz h), Or.inr h]
    rcases isPreconnected_iff_subset_of_disjoint.1
      (isPreconnected_connectedComponentIn (x := c) (F := C ∩ U)) _ _ hO
      isClosed_closure.isOpen_compl hcov hd with h | h
    · intro z hz
      by_contra hz'
      exact (hd.subset ⟨hz, h hz, hz'⟩).elim
    · exact absurd ht₁ (h (mem_connectedComponentIn hcCU))
  -- the path stays in `W` after its last point in the closure of `R`
  have htail : γ '' Ioc t₁ 1 ⊆ W := by
    refine hoff _ (isPreconnected_Ioc.image γ γ.continuous.continuousOn) ?_
      ⟨v, ⟨1, ⟨ht₁1, le_rfl⟩, γ.target⟩, hvW⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hγ t, fun h => hafter t ht.1 (hER h)⟩
  obtain ⟨δ, hδ, h⟩ := hloc c (mem_connectedComponentIn hcCU) ht₁
  obtain ⟨t, ht, ht'⟩ := hnear ht₁1 _ (ball_mem_nhds c hδ)
  exact hafter t ht (subset_closure (h ⟨htail ⟨t, ⟨ht, unitInterval.le_one'⟩, rfl⟩, ht'⟩))

end Jordan

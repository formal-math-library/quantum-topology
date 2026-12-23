/-
Subdivision of the cells of a planar space into small cells.
-/
import Canon.Lemmas.PlanarSpace.CutThrough
import Canon.Lemmas.PlanarSpace.PieceSeparation
import Canon.Lemmas.PlanarSpace.SmallCurve

/-!
# Every cell of a planar space can be cut into small cells

Let `J` be a Jordan curve in a planar space that bounds a compact cell.  The cell can be cut by
successive crosscuts into cells of diameter less than any given `ε` (`Jordan.IsPlanar.divisibleOf`).

The cell is covered by the insides of finitely many small Jordan curves, which are treated one after
the other.  Let `C` be one of them.  The part of `C` inside `J` consists of crosscuts of `J`.  The
cell is cut along those that pass through one of finitely many points of `C`.  The others are short,
and so each of them cuts off only a small piece of the cell of `J`.  Two points inside one of the
new curves that are separated by `C` are separated by one of these short crosscuts, and so one of
them is close to `C`: the new curve is *one-sided* (`Jordan.IsOneSided`).  A curve that is one-sided
for all the small curves bounds a small cell.
-/

open Set Metric Topology

namespace Jordan

/-- The curve `K` is one-sided for the curve `C`, up to `d`: of two points inside `K`, one inside
and one outside `C`, one is closer to `C` than `d`. -/
def IsOneSided {Z : Type*} [MetricSpace Z] (o : Z) (C : Set Z) (d : ℝ) (K : Set Z) : Prop :=
  ∀ u ∈ insideFrom o K, ∀ v ∈ insideFrom o K, u ∈ insideFrom o C → v ∈ outsideFrom o C →
    ∃ c ∈ C, dist u c < d ∨ dist v c < d

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
  [LocallyCompactSpace Z] [Nontrivial Z] {o : Z} {J C S : Set Z}

omit [LocallyCompactSpace Z] [Nontrivial Z] in
/-- A set inside a Jordan curve has its inside inside the curve. -/
theorem IsPlanar.insideFrom_subset_insideFrom (hZ : IsPlanar Z) (hC : IsJordanCurve C) (hoC : o ∉ C)
    (hS : S ⊆ insideFrom o C) : insideFrom o S ⊆ insideFrom o C := by
  have h1 : IsPreconnected (C ∪ outsideFrom o C) := by
    refine (isPreconnected_connectedComponentIn (F := Cᶜ) (x := o)).subset_closure
      subset_union_right (union_subset (fun z hz => ?_) subset_closure)
    rw [← hZ.frontier_outsideFrom hC hoC] at hz
    exact frontier_subset_closure hz
  have h2 : C ∪ outsideFrom o C ⊆ outsideFrom o S :=
    h1.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hoC)) fun z hz hzS => hS hzS hz
  exact compl_subset_compl.2 (h2.trans subset_union_right)

/-- **Short crosscuts cut off small pieces.** -/
theorem IsPlanar.exists_forall_isCutOf_subset_ball (hZ : IsPlanar Z) (hJ : IsJordanCurve J)
    (ho : o ∉ J) {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, ∀ p ∈ J, ∀ q ∈ J, ∀ L, IsArc L p q → L ⊆ insideFrom o J ∪ {p, q} → L ⊆ ball p δ →
      ∃ J₁ J₂, IsCutOf (insideFrom o) J J₁ J₂ L p q ∧ insideFrom o (J₁ ∪ L) ⊆ ball p d := by
  -- small curves have small insides
  have hcur : ∀ x : J, ∃ C, IsJordanCurve C ∧ o ∉ C ∧ x.1 ∈ insideFrom o C ∧
      cellFrom o C ⊆ ball x.1 (d / 2) := fun x =>
    hZ.exists_isJordanCurve_cellFrom_subset (fun h : x.1 = o => ho (h ▸ x.2)) (by positivity)
  choose C hC hoC hxC hCd using hcur
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_of_isJordanCurve hJ)
    (fun x => isOpen_insideFrom (o := o) (isCompact_of_isJordanCurve (hC x)).isClosed)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxC ⟨x, hx⟩⟩
  obtain ⟨δ, hδ, harc⟩ := hJ.exists_forall_isArc_subset_ball hr
  refine ⟨min r δ, lt_min hr hδ, fun p hp q hq L hL hLU hLb => ?_⟩
  have hpq : dist p q < δ := by
    rw [dist_comm]
    exact (mem_ball.1 (hLb hL.right_mem)).trans_le (min_le_right _ _)
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint, hsub⟩ := harc p hp q hq hL.ne hpq
  refine ⟨J₁, J₂, ⟨h₁, h₂, hun, hint, hL, hLU⟩, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := hball p hp
  have h3 : J₁ ∪ L ⊆ insideFrom o (C x) :=
    (union_subset hsub (hLb.trans (ball_subset_ball (min_le_left _ _)))).trans hx
  have h4 := mem_ball.1 (hCd x (Or.inl (hZ.insideFrom_subset_insideFrom (hC x) (hoC x) h3 hz)))
  have h5 := mem_ball.1 (hCd x (Or.inl (hx (mem_ball_self hr))))
  have h6 := dist_triangle_right z p x.1
  exact mem_ball.2 (by linarith)

/-- **The lemma on one curve.** A cell can be cut into cells that are one-sided for a given
curve. -/
theorem IsPlanar.divisibleOf_isOneSided (hZ : IsPlanar Z) (hJ : BoundsCell o J)
    (hC : IsJordanCurve C) (hoC : o ∉ C) {d : ℝ} (hd : 0 < d) :
    DivisibleOf (insideFrom o) (IsOneSided o C d) J := by
  have hS := hZ.isCellSystem o
  -- the case in which two points of the curve do not lie inside `J`
  have main : ∀ J, BoundsCell o J → (C \ insideFrom o J).Nontrivial →
      DivisibleOf (insideFrom o) (IsOneSided o C d) J := by
    intro J hJ hCJ
    obtain ⟨δ, hδ, hsmall⟩ := hZ.exists_forall_isCutOf_subset_ball hJ.1 hJ.2.1 hd
    obtain ⟨G, hG, hshort⟩ := hC.exists_finite_forall_dist_lt (half_pos hδ)
    -- the pieces of the curve that miss the finite set are short crosscuts
    set U := insideFrom o J with hU
    have hpiece : ∀ x ∈ C ∩ U, ∃ p ∈ C ∩ J, ∃ q ∈ C ∩ J,
        IsArc (connectedComponentIn (C ∩ U) x ∪ {p, q}) p q :=
      fun x hx => by
        obtain ⟨p, hp, q, hq, hA, -⟩ := hZ.exists_isCutOf_component hJ.1 hJ.2.1 hC hCJ hx
        exact ⟨p, hp, q, hq, hA⟩
    have hEsub : ∀ x, connectedComponentIn (C ∩ U) x ⊆ C ∩ U := connectedComponentIn_subset _
    have hUJ := disjoint_left.1 (disjoint_insideFrom o J)
    have hcl : ∀ {x p q : Z}, IsArc (connectedComponentIn (C ∩ U) x ∪ {p, q}) p q →
        connectedComponentIn (C ∩ U) x ∪ {p, q} ⊆ closure (connectedComponentIn (C ∩ U) x) :=
      fun hA => hA.isPreconnected_sdiff_pair.2.trans
        (closure_mono fun z hz => hz.1.resolve_right hz.2)
    -- a cell without points of the finite set is one-sided
    have hleaf : ∀ K, BoundsCell o K → insideFrom o K ⊆ U →
        (∀ x ∈ C ∩ insideFrom o K, connectedComponentIn (C ∩ U) x ⊆ insideFrom o K) →
        C ∩ G ∩ insideFrom o K = ∅ → IsOneSided o C d K := by
      intro K hK hKU hinv hKG u hu v hv huC hvC
      have huC' : u ∉ C := fun h => huC (Or.inl h)
      have hvC' : v ∉ C := connectedComponentIn_subset _ _ hvC
      have huUC : u ∈ U \ C := ⟨hKU hu, huC'⟩
      obtain ⟨x, hx, hsep⟩ := hZ.exists_component_separating hJ.1 hJ.2.1 hC hCJ huUC
        ⟨hKU hv, hvC'⟩ fun h => by
          have h1 : connectedComponentIn (U \ C) u ⊆ insideFrom o C :=
            subset_insideFrom isPreconnected_connectedComponentIn (disjoint_left.2
              fun z hz => (connectedComponentIn_subset (U \ C) u hz).2)
              (mem_connectedComponentIn huUC) huC
          exact h1 h (Or.inr hvC)
      have hoff : ∀ W : Set Z, IsPreconnected W → W ⊆ U → Disjoint W
          (connectedComponentIn (C ∩ U) x) → u ∈ W → v ∉ W := fun W hW hWU hd huW hvW =>
        hsep (hW.subset_connectedComponentIn (F := U \ connectedComponentIn (C ∩ U) x) huW
          (fun z hz => ⟨hWU hz, disjoint_left.1 hd hz⟩) hvW)
      -- the piece that separates the two points lies inside `K`, hence it is short
      obtain ⟨y, hyK, hyE⟩ : (insideFrom o K ∩ connectedComponentIn (C ∩ U) x).Nonempty := by
        by_contra h
        exact hoff _ (hZ.isConnected_insideFrom hK.1 hK.2.1).isPreconnected hKU
          (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h)) hu hv
      have hEK : connectedComponentIn (C ∩ U) x ⊆ insideFrom o K := by
        rw [connectedComponentIn_eq hyE]
        exact hinv y ⟨(hEsub x hyE).1, hyK⟩
      have hEδ := hshort _ ((hEsub x).trans inter_subset_left) isPreconnected_connectedComponentIn
        (disjoint_left.2 fun z hz hzG => (hKG.subset ⟨⟨(hEsub x hz).1, hzG⟩, hEK hz⟩).elim)
      obtain ⟨p, hp, q, hq, hA⟩ := hpiece x hx
      have hAU : connectedComponentIn (C ∩ U) x ∪ {p, q} ⊆ U ∪ {p, q} :=
        union_subset_union_left _ ((hEsub x).trans inter_subset_right)
      have hball : connectedComponentIn (C ∩ U) x ∪ {p, q} ⊆ ball p δ := by
        intro z hz
        have h1 : closure (connectedComponentIn (C ∩ U) x ×ˢ connectedComponentIn (C ∩ U) x) ⊆
            {w : Z × Z | dist w.1 w.2 ≤ δ / 2} :=
          closure_minimal (fun w hw => (hEδ _ hw.1 _ hw.2).le)
            (isClosed_le continuous_dist continuous_const)
        rw [closure_prod_eq] at h1
        have h2 : dist z p ≤ δ / 2 := h1 (a := (z, p)) ⟨hcl hA hz, hcl hA hA.left_mem⟩
        exact mem_ball.2 (by linarith)
      -- one of the two points lies in the small piece that it cuts off
      obtain ⟨J₁, J₂, hcut, hsub⟩ := hsmall p hp.2 q hq.2 _ hA hAU hball
      obtain ⟨-, hJ₂, -, hun⟩ := hS.cut hJ hcut
      have hmem : ∀ z ∈ U, z ∉ C → dist z p < d ∨
          z ∈ insideFrom o (J₂ ∪ (connectedComponentIn (C ∩ U) x ∪ {p, q})) := by
        intro z hz hzC
        rw [hU, hun] at hz
        rcases hz with (h | h) | h
        exacts [Or.inl (hsub h), Or.inr h, absurd (hEsub x (h.1.resolve_right h.2)).1 hzC]
      refine ⟨p, hp.1, ?_⟩
      rcases hmem u (hKU hu) huC' with h | h
      · exact Or.inl h
      rcases hmem v (hKU hv) hvC' with h' | h'
      · exact Or.inr h'
      refine absurd h' (hoff _ (hZ.isConnected_insideFrom hJ₂.1 hJ₂.2.1).isPreconnected
        (hS.ins_left_subset hJ hcut.symm) (disjoint_left.2 fun z hz hzE => ?_) h)
      exact hz (Or.inl (Or.inr (Or.inl hzE)))
    have key : ∀ n : ℕ, ∀ K, BoundsCell o K → insideFrom o K ⊆ U →
        (∀ x ∈ C ∩ insideFrom o K, connectedComponentIn (C ∩ U) x ⊆ insideFrom o K) →
        (C ∩ G ∩ insideFrom o K).ncard ≤ n →
        DivisibleOf (insideFrom o) (IsOneSided o C d) K := by
      intro n
      induction n with
      | zero =>
        intro K hK hKU hinv hn
        refine DivisibleOf.leaf (hleaf K hK hKU hinv ?_)
        exact (ncard_eq_zero ((hG.inter_of_right C).inter_of_left _)).1 (Nat.le_zero.1 hn)
      | succ n ih =>
        intro K hK hKU hinv hn
        rcases (C ∩ G ∩ insideFrom o K).eq_empty_or_nonempty with h | ⟨g, ⟨hgC, hgG⟩, hgK⟩
        · exact DivisibleOf.leaf (hleaf K hK hKU hinv h)
        obtain ⟨p, hp, q, hq, hA⟩ := hpiece g ⟨hgC, hKU hgK⟩
        have hEK := hinv g ⟨hgC, hgK⟩
        have hgE : g ∈ connectedComponentIn (C ∩ U) g := mem_connectedComponentIn ⟨hgC, hKU hgK⟩
        have hend : ∀ z ∈ ({p, q} : Set Z), z ∈ K := by
          intro z hz
          have hzJ : z ∈ J := by
            rcases hz with rfl | rfl
            exacts [hp.2, hq.2]
          rw [← hZ.frontier_insideFrom hK.1 hK.2.1, (hS.isOpen hK).frontier_eq]
          exact ⟨closure_mono hEK (hcl hA (Or.inr hz)), fun h => hUJ (hKU h) hzJ⟩
        obtain ⟨K₁, K₂, h₁, h₂, hun, hint⟩ :=
          hK.1.exists_isArc_union_eq (hend p (Or.inl rfl)) (hend q (Or.inr rfl)) hA.ne
        have hcut : IsCutOf (insideFrom o) K K₁ K₂ (connectedComponentIn (C ∩ U) g ∪ {p, q}) p q :=
          ⟨h₁, h₂, hun, hint, hA, union_subset_union_left _ hEK⟩
        have side : ∀ A ⊆ K, BoundsCell o (A ∪ (connectedComponentIn (C ∩ U) g ∪ {p, q})) →
            insideFrom o (A ∪ (connectedComponentIn (C ∩ U) g ∪ {p, q})) ⊆ insideFrom o K →
            DivisibleOf (insideFrom o) (IsOneSided o C d)
              (A ∪ (connectedComponentIn (C ∩ U) g ∪ {p, q})) := by
          intro A hAK hB hsub
          refine ih _ hB (hsub.trans hKU) (fun x hx => ?_) (Nat.lt_succ_iff.1 ?_)
          · refine subset_insideFrom isPreconnected_connectedComponentIn (disjoint_left.2 ?_)
              (mem_connectedComponentIn ⟨hx.1, hKU (hsub hx.2)⟩) hx.2
            have hxK := hinv x ⟨hx.1, hsub hx.2⟩
            rintro z hz (h | h | h)
            · exact hxK hz (Or.inl (hAK h))
            · refine hx.2 (Or.inl (Or.inr (Or.inl ?_)))
              rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hz]
              exact mem_connectedComponentIn ⟨hx.1, hKU (hsub hx.2)⟩
            · exact hxK hz (Or.inl (hend z h))
          · refine lt_of_lt_of_le (ncard_lt_ncard ⟨inter_subset_inter_right _ hsub, fun h => ?_⟩
              ((hG.inter_of_right C).inter_of_left _)) hn
            exact (h ⟨⟨hgC, hgG⟩, hgK⟩).2 (Or.inl (Or.inr (Or.inl hgE)))
        exact DivisibleOf.cut hcut
          (side K₁ hcut.left_subset (hS.cut hK hcut).1 (hS.ins_left_subset hK hcut))
          (side K₂ hcut.right_subset (hS.cut hK hcut).2.1 (hS.ins_left_subset hK hcut.symm))
    exact key _ J hJ Subset.rfl (fun x _ => (hEsub x).trans inter_subset_right) le_rfl
  by_cases h : ∃ x ∈ insideFrom o C, x ∉ insideFrom o J
  · obtain ⟨x, hxC, hxJ⟩ := h
    exact main J hJ (hZ.nontrivial_sdiff_insideFrom hJ.1 hJ.2.1 hC hoC hxC hxJ)
  -- otherwise cut first through the inside of the curve
  push Not at h
  obtain ⟨p, hp, q, hq, L, hL, hLU, x, hxL, hxC⟩ := hZ.exists_crosscut_through hJ.1 hJ.2.1
    (isOpen_insideFrom (isCompact_of_isJordanCurve hC).isClosed)
    (hZ.isConnected_insideFrom hC hoC) h
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.1.exists_isArc_union_eq hp hq hL.ne
  have hcut : IsCutOf (insideFrom o) J J₁ J₂ L p q := ⟨h₁, h₂, hun, hint, hL, hLU⟩
  have key : ∀ A, BoundsCell o (A ∪ L) → DivisibleOf (insideFrom o) (IsOneSided o C d) (A ∪ L) :=
    fun A hA => main _ hA (hZ.nontrivial_sdiff_insideFrom hA.1 hA.2.1 hC hoC hxC fun hx =>
      hx (Or.inl (Or.inr hxL)))
  exact DivisibleOf.cut hcut (key _ (hS.cut hJ hcut).1) (key _ (hS.cut hJ hcut).2.1)

/-- **Cells can be cut into small cells.** The cell of a Jordan curve in a planar space can be cut
by successive crosscuts into cells of diameter less than `ε`. -/
theorem IsPlanar.divisibleOf (hZ : IsPlanar Z) (hJ : BoundsCell o J) {ε : ℝ} (hε : 0 < ε) :
    DivisibleOf (insideFrom o) (fun K => ∀ x ∈ insideFrom o K ∪ K, ∀ y ∈ insideFrom o K ∪ K,
      dist x y < ε) J := by
  classical
  have hS := hZ.isCellSystem o
  -- finitely many small curves whose insides cover the cell
  have hcur : ∀ x ∈ cellFrom o J, ∃ (C : Set Z) (r : ℝ), IsJordanCurve C ∧ o ∉ C ∧
      cellFrom o C ⊆ ball x (ε / 8) ∧ 0 < r ∧ ball x (2 * r) ⊆ insideFrom o C := by
    intro x hx
    obtain ⟨C, hC, hoC, hxC, hCε⟩ := hZ.exists_isJordanCurve_cellFrom_subset (o := o) (x := x)
      (fun h => (h ▸ hx).elim (notMem_insideFrom hJ.2.1) hJ.2.1) (by positivity : 0 < ε / 8)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_insideFrom (o := o) (isCompact_of_isJordanCurve hC).isClosed) x hxC
    exact ⟨C, r / 2, hC, hoC, hCε, half_pos hr, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose! C r hC hoC hCε hr hball using hcur
  obtain ⟨t, ht, hcov⟩ := hJ.2.2.elim_nhds_subcover (fun x => ball x (r x))
    fun x hx => ball_mem_nhds x (hr x hx)
  obtain ⟨d, hd, hdε, hdr⟩ : ∃ d > 0, d ≤ ε / 8 ∧ ∀ x ∈ t, d ≤ r x := by
    have hne : (insert (ε / 8) (t.image r)).Nonempty := Finset.insert_nonempty _ _
    refine ⟨(insert (ε / 8) (t.image r)).min' hne, ?_, Finset.min'_le _ _ (by simp), fun x hx =>
      Finset.min'_le _ _ (by simp only [Finset.mem_insert, Finset.mem_image]
                             exact Or.inr ⟨x, hx, rfl⟩)⟩
    have h := Finset.min'_mem _ hne
    simp only [Finset.mem_insert, Finset.mem_image] at h
    rcases h with h | ⟨x, hx, h⟩
    · rw [h]
      positivity
    · rw [← h]
      exact hr x (ht x hx)
  -- cells that are one-sided for all these curves
  have hdiv : ∀ s : Finset Z, s ⊆ t →
      DivisibleOf (insideFrom o) (fun K => ∀ x ∈ s, IsOneSided o (C x) d K) J := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => DivisibleOf.leaf fun x hx => absurd hx (Finset.notMem_empty x)
    | insert x s _ ih =>
      intro hs
      refine (ih ((Finset.subset_insert x s).trans hs)).bind hS hJ fun K hK _ hKs => ?_
      have hxJ := ht x (hs (Finset.mem_insert_self x s))
      refine (hZ.divisibleOf_isOneSided hK (hC x hxJ) (hoC x hxJ) hd).mono hS hK
        fun K' hK' hsub hK'x y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hK'x
      · have h1 : insideFrom o K' ⊆ insideFrom o K :=
          hS.subset_of_isOpen hK (hS.isOpen hK') (subset_union_left.trans hsub)
        exact fun u hu v hv => hKs y hy u (h1 hu) v (h1 hv)
  refine (hdiv t Subset.rfl).mono hS hJ fun K hK hsub hKt => ?_
  -- they are small
  obtain ⟨w, hw⟩ := (hZ.isConnected_insideFrom hK.1 hK.2.1).nonempty
  obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcov (hsub (Or.inl hw)))
  have hxJ := ht x hx
  have hwC : ball w (r x) ⊆ insideFrom o (C x) := by
    refine (ball_subset_ball' ?_).trans (hball x hxJ)
    have := mem_ball.1 hwx
    linarith
  have hfar : ∀ c ∈ C x, ¬ dist w c < d := fun c hc h =>
    hwC (mem_ball'.2 (h.trans_le (hdr x hx))) (Or.inl hc)
  have hin : insideFrom o K ⊆ closedBall x (ε / 4) := by
    intro v hv
    rw [mem_closedBall]
    by_cases hvC : v ∈ cellFrom o (C x)
    · have := mem_ball.1 (hCε x hxJ hvC)
      linarith
    · have hvC' : v ∈ outsideFrom o (C x) :=
        (mem_insideFrom_or fun h => hvC (Or.inr h)).resolve_left fun h => hvC (Or.inl h)
      obtain ⟨c, hc, h⟩ := hKt x hx w hw v hv (hwC (mem_ball_self (hr x hxJ))) hvC'
      have h1 := h.resolve_left (hfar c hc)
      have h2 := mem_ball.1 (hCε x hxJ (Or.inr hc))
      have h3 := dist_triangle v c x
      linarith
  have hcl : insideFrom o K ∪ K ⊆ closedBall x (ε / 4) := by
    refine (union_subset subset_closure fun z hz => ?_).trans
      (closure_minimal hin isClosed_closedBall)
    rw [← hZ.frontier_insideFrom hK.1 hK.2.1] at hz
    exact frontier_subset_closure hz
  intro y hy z hz
  have h1 := mem_closedBall.1 (hcl hy)
  have h2 := mem_closedBall.1 (hcl hz)
  have h3 := dist_triangle_right y z x
  linarith

end Jordan

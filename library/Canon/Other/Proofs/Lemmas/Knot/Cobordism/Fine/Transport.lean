import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Regular
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# Drawings carried along a moving link

Near a time at which a moving link is in general position every drawing of a code on it extends
to drawings of the same code at the nearby times whose crossings move continuously and whose free
circles stay on their components.

## Main results

* `LinkDiagram.Drawing.pullback`: the drawing of a code that a relabelled code pulls back;
* `CurveFamily.exists_drawing_near`, `CurveFamily.exists_drawing_path`.
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace LinkDiagram

variable {D D' : LinkDiagram} {L : Link}

/-- A drawing of a relabelled code, read back on the code. -/
def Drawing.pullback (V : D'.Drawing L) (M : D.Relabelling D') : D.Drawing L where
  generic := V.generic
  strand x := V.strand (M.crossing x.1, x.2)
  injective x y h := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ V.injective h
    exact Prod.ext (M.crossing.injective h₁) h₂
  mem_range p := by
    rw [← V.mem_range p]
    exact ⟨fun ⟨x, hx⟩ => ⟨(M.crossing x.1, x.2), hx⟩,
      fun ⟨x, hx⟩ => ⟨(M.crossing.symm x.1, x.2), by simpa using hx⟩⟩
  meets c := V.meets _
  higher c := V.higher _
  positive c := by
    rw [← M.isPositive_eq]
    exact V.positive _
  next c b := by
    have hout : D'.outSlot (M.crossing c) b = D.outSlot c b := by simp [outSlot, M.isPositive_eq]
    obtain ⟨c', b', he, h₁, h₂⟩ := V.next (M.crossing c) b
    refine ⟨M.crossing.symm c', b', ?_, by simpa using h₁, by simpa using h₂⟩
    have hin : D'.inSlot c' b' = D.inSlot (M.crossing.symm c') b' := by
      simp [inSlot, ← M.isPositive_eq]
    refine (Equiv.prodCongr M.crossing (Equiv.refl (Fin 4))).injective ?_
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl]
    rw [M.edge_eq, Prod.map_apply, Prod.map_apply, id, id, ← hout, he, hin]
    simp
  free := by
    rw [← Nat.card_fin D.numFreeCircles, Nat.card_congr M.circle, Nat.card_fin, V.free]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h x => h _, fun h x => by simpa using h (M.crossing.symm x.1, x.2)⟩)
  freeCircle := M.circle.trans (V.freeCircle.trans (Equiv.subtypeEquivRight fun i =>
    ⟨fun h x => h _, fun h x => by simpa using h (M.crossing.symm x.1, x.2)⟩))

end LinkDiagram

namespace CurveFamily

variable {F : CurveFamily}

/-- A crossing list of the link of a drawing: its strands. -/
theorem _root_.Canon.LinkDiagram.Drawing.isCrossingList {D : LinkDiagram} {L : Link}
    (V : D.Drawing L) : L.IsCrossingList V.strand :=
  LinkDiagram.IsProjectionVia.isCrossingList V.generic
    ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩

/-- About a time of general position, every drawing of a code at a time nearby extends to drawings
of the code at all times nearby, with continuous crossing points and constant free components. -/
theorem exists_drawing_near {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hgen : (F.link hτ₀).IsGeneric) :
    ∃ U ∈ 𝓝 τ₀, ∀ (τ₁ : ℝ) (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1), τ₁ ∈ U →
      ∀ (D : LinkDiagram) (V : D.Drawing (F.link hτ₁)),
      ∃ W : ∀ (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1), τ ∈ U → D.Drawing (F.link hτ),
        (∀ hU, ∀ c, (W τ₁ hτ₁ hU).crossingPoint c = V.crossingPoint c) ∧
        (∀ c, Continuous fun τ : ↥(U ∩ Icc (0 : ℝ) 1) =>
          (W τ.1 τ.2.2 τ.2.1).crossingPoint c) ∧
        ∀ τ hτ hU k, ((W τ hτ hU).freeCircle k).1 = (V.freeCircle k).1 := by
  obtain ⟨C, _, P₀, hP₀⟩ := hgen.exists_finite_crossingList
  have hm : ∀ c, F.plane (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) =
      F.plane (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) := fun c =>
    (link_shadow_eq_iff hτ₀ _ _).1 (hP₀.shadow_eq c)
  have hz : ∀ c, F.height (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) <
      F.height (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) := fun c =>
    (link_height_lt_iff hτ₀ _ _).1 (hP₀.height_lt c)
  have himm : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0 := fun i t => by
    rw [← deriv_link_shadow hτ₀]
    exact hgen.immersed i t
  obtain ⟨P, hP, htrack⟩ := F.exists_isTracking τ₀ P₀ hm hz fun c =>
    cross_ne_zero_of_isGeneric hgen _ _
      ⟨hm c, fun h => (hz c).ne (height_eq_of_sameParam h τ₀)⟩
  have hcov := htrack.eventually_covered (fun _ _ _ => False) (fun _ _ _ _ _ _ _ h => h)
    fun i j s _ t _ heq => by
      by_cases hs : SameParam (i, s) (j, t)
      · exact .inl ⟨hs, himm i s⟩
      refine .inr (.inl ?_)
      rcases lt_or_gt_of_ne (height_ne_of_isMeeting hτ₀ ⟨heq, hs⟩) with h | h
      · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet (j, t) (i, s)
          ((link_shadow_eq_iff hτ₀ (j, t) (i, s)).2 heq.symm)
          ((link_height_lt_iff hτ₀ (i, s) (j, t)).2 h)
        exact ⟨c, false, hP ▸ h₂, hP ▸ h₁⟩
      · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet (i, s) (j, t)
          ((link_shadow_eq_iff hτ₀ (i, s) (j, t)).2 heq)
          ((link_height_lt_iff hτ₀ (j, t) (i, s)).2 h)
        exact ⟨c, true, hP ▸ h₁, hP ▸ h₂⟩
  have himm' := eventually_immersed (F := F) (τ₀ := τ₀) (Q := fun _ => True) fun i t _ =>
    ((contDiff_partialParam (F.contDiff_plane i)).continuous.continuousAt.eventually_ne
      (himm i t)).mono fun z hz _ => hz
  have hdiff : ∀ᶠ τ in 𝓝 τ₀, ∀ x, ContinuousAt (fun τ => (P τ x).2) τ := by
    suffices ∀ c, ∀ᶠ τ in 𝓝 τ₀, ∀ b, ContinuousAt (fun τ => (P τ (c, b)).2) τ by
      filter_upwards [eventually_all.2 this] with τ hτ x
      exact hτ x.1 x.2
    intro c
    -- the continuation from a nearby time stays where meetings are unique
    have hlim : Tendsto (fun τ => (τ, (P τ (c, true)).2, (P τ (c, false)).2)) (𝓝 τ₀)
        (𝓝 (τ₀, (P τ₀ (c, true)).2, (P τ₀ (c, false)).2)) :=
      (continuousAt_id.prodMk ((htrack.differentiableAt (c, true)).continuousAt.prodMk
        (htrack.differentiableAt (c, false)).continuousAt)).tendsto
    filter_upwards [hlim.eventually (htrack.unique c).eventually_nhds,
      htrack.eventually_crossing] with τ huniq hcr
    obtain ⟨heq, -, hne⟩ := hcr c
    simp only [htrack.comp τ] at heq
    have hne' := left_ne_zero_of_mul hne.ne'
    simp only [cross, htrack.comp τ, Link.planeCross] at hne'
    obtain ⟨S, T, hS, hT, hSd, hTd, hmeet, -⟩ := exists_meeting_continuation
      (F.contDiff_plane (P τ₀ (c, true)).1) (F.contDiff_plane (P τ₀ (c, false)).1) heq hne'
    have hST : Tendsto (fun σ => (σ, S σ, T σ)) (𝓝 τ)
        (𝓝 (τ, (P τ (c, true)).2, (P τ (c, false)).2)) := by
      have := (continuousAt_id.prodMk
        (hSd.continuousAt.prodMk hTd.continuousAt) : ContinuousAt (fun σ => (σ, S σ, T σ)) τ).tendsto
      rwa [hS, hT] at this
    have heq' : ∀ᶠ σ in 𝓝 τ, S σ = (P σ (c, true)).2 ∧ T σ = (P σ (c, false)).2 := by
      filter_upwards [hmeet, hST.eventually huniq] with σ h₁ h₂
      exact h₂ h₁
    intro b
    cases b
    · exact hTd.continuousAt.congr_of_eventuallyEq (heq'.mono fun σ h => h.2.symm)
    · exact hSd.continuousAt.congr_of_eventuallyEq (heq'.mono fun σ h => h.1.symm)
  obtain ⟨U, hUn, hUgood⟩ := eventually_iff_exists_mem.1 (htrack.eventually_crossing.and
    (htrack.eventually_floor_eq.and (hcov.and (himm'.and hdiff))))
  refine ⟨U, hUn, fun τ₁ hτ₁ h₁U D V => ?_⟩
  -- every nearby time is listed by the followed parameters
  have hinj : ∀ {τ}, (∀ x y, (¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k) →
      (¬ ∃ k : ℤ, (P τ y).2 - (P τ x).2 = k) ∧
        ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋) →
      ∀ x y, SameParam (P τ x) (P τ y) → x = y := fun hfl =>
    htrack.eq_of_sameParam (hP.symm ▸ hP₀.eq_of_sameParam) hfl
  obtain ⟨hcr₁, hfl₁, hco₁, -⟩ := hUgood τ₁ h₁U
  have hlist₁ : (F.link hτ₁).IsCrossingList (P τ₁) := isCrossingList hτ₁ (fun c => (hcr₁ c).1)
    (fun c => (hcr₁ c).2.1) (hinj hfl₁) fun p q h hz => (hco₁ p q h hz).resolve_right id
  obtain ⟨e, he, hfree, hsign, hsame⟩ :=
    LinkDiagram.exists_equiv_of_visits (LinkDiagram.IsProjectionVia.followsOrder
      ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩)
      V.isCrossingList V.free V.positive hlist₁
  have hkey : ∀ (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1), (∀ c,
      F.plane (P τ (c, true)).1 (τ, (P τ (c, true)).2) =
        F.plane (P τ (c, false)).1 (τ, (P τ (c, false)).2) ∧
      F.height (P τ (c, false)).1 (τ, (P τ (c, false)).2) <
        F.height (P τ (c, true)).1 (τ, (P τ (c, true)).2) ∧
      0 < F.cross τ (P τ (c, true)) (P τ (c, false)) *
        F.cross τ₀ (P τ₀ (c, true)) (P τ₀ (c, false))) →
      (∀ x y, (¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k) →
      (¬ ∃ k : ℤ, (P τ y).2 - (P τ x).2 = k) ∧
        ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋) →
      (∀ p q, F.IsMeeting τ p q → F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) →
        (∃ c, SameParam (P τ (c, true)) p ∧ SameParam (P τ (c, false)) q) ∨ False) →
      (∀ i t, partialParam (F.plane i) (τ, t) ≠ 0) →
      ∃ W : D.Drawing (F.link hτ), (∀ c, W.crossingPoint c =
        F.plane (P τ₀ (e c, true)).1 (τ, (P τ (e c, true)).2)) ∧
        ∀ k, (W.freeCircle k).1 = (V.freeCircle k).1 := by
    intro τ hτ hcr hfl hco hi
    have hlist : (F.link hτ).IsCrossingList (P τ) := isCrossingList hτ (fun c => (hcr c).1)
      (fun c => (hcr c).2.1) (hinj hfl) fun p q h hz => (hco p q h hz).resolve_right id
    have hg : (F.link hτ).IsGeneric := isGeneric_link hτ hlist hi
      fun c => left_ne_zero_of_mul (hcr c).2.2.ne'
    obtain ⟨D', hD'⟩ := LinkDiagram.exists_isProjectionOf hg hlist
    obtain ⟨V'⟩ := hD'.nonempty_drawing
    obtain ⟨e', he', hfree', hsign', hsame'⟩ :=
      LinkDiagram.exists_equiv_of_visits (LinkDiagram.IsProjectionVia.followsOrder
        ⟨V'.injective, V'.mem_range, fun c => ⟨V'.meets c, V'.higher c, V'.positive c⟩, V'.next,
          V'.free⟩) V'.isCrossingList V'.free V'.positive hlist
    let σ := e.trans e'.symm
    have hpos : ∀ c, D'.isPositive (σ c) = D.isPositive c := fun c => by
      rw [Bool.eq_iff_iff, hsign', hsign, planeCross_link, planeCross_link]
      simpa [σ] using pos_iff_pos_of_mul_pos (hcr (e c)).2.2 (hcr₁ (e c)).2.2
    have hc : ∀ x, (P τ x).1 = (P τ₁ x).1 := fun x => (htrack.comp τ x).trans
      (htrack.comp τ₁ x).symm
    have hmap : ∀ x, Prod.map e' id (Prod.map σ id x) = Prod.map e id (x : _ × Bool) := fun x =>
      Prod.ext (e'.apply_symm_apply _) rfl
    obtain ⟨hn, hedge⟩ := LinkDiagram.edge_of_keepsOrder (e := σ) he he' hpos
      (LinkDiagram.keepsOrder_of_floor he he' (σ.injective.prodMap Function.injective_id)
        (fun x y => by
          show (P τ₁ _).1 = (P τ₁ _).1 ↔ (P τ _).1 = (P τ _).1
          rw [hmap, hmap, hc, hc])
        fun x y hxy hne => by
          show ⌊(P τ₁ _).2 - (P τ₁ _).2⌋ = ⌊(P τ _).2 - (P τ _).2⌋
          rw [hmap, hmap]
          exact htrack.floor_eq (hP.symm ▸ hP₀.eq_of_sameParam) hfl₁ hfl hxy
            fun h => hne ((e.injective.prodMap Function.injective_id) h))
      (V.toVisits.isProjectionOf.numComponents_eq.trans hD'.numComponents_eq.symm)
    have hstrand : ∀ x, (V'.strand (Prod.map σ id x)).1 = (V.strand x).1 := fun x => by
      rw [(hsame' _).1, hmap, hc]
      exact (hsame x).1.symm
    have hfreeIff : ∀ i, (∀ x, (V.strand x).1 ≠ i) ↔ ∀ x, (V'.strand x).1 ≠ i := fun i => by
      refine ⟨fun h y => ?_, fun h x => hstrand x ▸ h _⟩
      obtain ⟨x, rfl⟩ := σ.surjective.prodMap (g := id) Function.surjective_id y
      rw [hstrand]
      exact h x
    let M : D.Relabelling D' :=
      ⟨σ, (V.freeCircle.trans (Equiv.subtypeEquivRight hfreeIff)).trans V'.freeCircle.symm, hpos,
        hedge⟩
    refine ⟨V'.pullback M, fun c => ?_, fun k => ?_⟩
    · refine ((F.link hτ).shadow_eq_of_sameParam (hsame' (σ c, true)).symm).trans ?_
      rw [link_shadow]
      show F.plane (P τ (Prod.map e' id (Prod.map σ id (c, true)))).1
        (τ, (P τ (Prod.map e' id (Prod.map σ id (c, true)))).2) = _
      rw [hmap, htrack.comp τ]
      rfl
    · exact congrArg Subtype.val (V'.freeCircle.apply_symm_apply _)
  choose W hW using fun (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : τ ∈ U) =>
    hkey τ hτ (hUgood τ hU).1 (hUgood τ hU).2.1 (hUgood τ hU).2.2.1
      ((hUgood τ hU).2.2.2.1 trivial)
  refine ⟨W, fun hU c => ?_, fun c => ?_, fun τ hτ hU k => (hW τ hτ hU).2 k⟩
  · rw [(hW τ₁ hτ₁ hU).1 c, ← htrack.comp τ₁]
    refine Eq.trans ?_ ((F.link hτ₁).shadow_eq_of_sameParam (hsame (c, true))).symm.symm
    rw [link_shadow]
    rfl
  · simp only [(hW _ _ _).1]
    exact (F.contDiff_plane _).continuous.comp (continuous_subtype_val.prodMk
      (continuous_iff_continuousAt.2 fun τ => ((hUgood _ τ.2.1).2.2.2.2 (e c, true)).comp
        continuous_subtype_val.continuousAt))

/-- Through times of general position every drawing of a code at the first time extends to
drawings of the code at all the times, with continuous crossing points and constant free
components. -/
theorem exists_drawing_path {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ Icc (0 : ℝ) 1)
    (hgen : ∀ τ, ∀ hτ : τ ∈ Icc a b, (F.link (hsub hτ)).IsGeneric) {D : LinkDiagram}
    (V : D.Drawing (F.link (hsub ⟨le_rfl, hab⟩))) :
    ∃ W : ∀ τ : Icc a b, D.Drawing (F.link (hsub τ.2)),
      (∀ c, (W ⟨a, le_rfl, hab⟩).crossingPoint c = V.crossingPoint c) ∧
      (∀ c, Continuous fun τ => (W τ).crossingPoint c) ∧
      ∀ τ k, ((W τ).freeCircle k).1 = (V.freeCircle k).1 := by
  choose U hU hUW using fun τ : Icc a b => F.exists_drawing_near (hsub τ.2) (hgen _ τ.2)
  obtain ⟨t, ht₀, htm, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun τ : Icc a b => Subtype.val ⁻¹' interior (U τ))
    (fun τ => isOpen_interior.preimage continuous_subtype_val)
    fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  suffices ∀ n, ∃ W : ∀ τ : Icc a b, τ ≤ t n → D.Drawing (F.link (hsub τ.2)),
      (∀ h c, (W ⟨a, le_rfl, hab⟩ h).crossingPoint c = V.crossingPoint c) ∧
      (∀ c, Continuous fun τ : {τ : Icc a b // τ ≤ t n} => (W τ.1 τ.2).crossingPoint c) ∧
      ∀ τ h k, ((W τ h).freeCircle k).1 = (V.freeCircle k).1 by
    obtain ⟨W, h₁, h₂, h₃⟩ := this m
    have hle : ∀ τ : Icc a b, τ ≤ t m := fun τ => Subtype.coe_le_coe.1 (τ.2.2.trans_eq (hm m le_rfl).symm)
    exact ⟨fun τ => W τ (hle τ), h₁ _, fun c =>
      (h₂ c).comp (continuous_id.subtype_mk hle), fun τ => h₃ τ _⟩
  intro n
  induction n with
  | zero =>
    have he : ∀ τ : Icc a b, τ ≤ t 0 → τ = ⟨a, le_rfl, hab⟩ := fun τ h =>
      Subtype.ext (le_antisymm ((Subtype.coe_le_coe.2 h).trans_eq ht₀) τ.2.1)
    have : ∀ τ : Icc a b, τ ≤ t 0 → ∃ W : D.Drawing (F.link (hsub τ.2)),
        (∀ c, W.crossingPoint c = V.crossingPoint c) ∧
          ∀ k, (W.freeCircle k).1 = (V.freeCircle k).1 := fun τ h => by
      cases he τ h
      exact ⟨V, fun _ => rfl, fun _ => rfl⟩
    choose W hW₁ hW₂ using this
    exact ⟨W, fun h c => hW₁ _ h c, fun c => continuous_const.congr fun τ => (hW₁ _ τ.2 c).symm,
      hW₂⟩
  | succ n ih =>
    obtain ⟨W, h₁, h₂, h₃⟩ := ih
    obtain ⟨i, hi⟩ := htc n
    have hin : ∀ τ : Icc a b, t n ≤ τ → τ ≤ t (n + 1) → τ.1 ∈ U i := fun τ h h' =>
      interior_subset (hi ⟨h, h'⟩ : τ ∈ Subtype.val ⁻¹' interior (U i))
    obtain ⟨W', h₁', h₂', h₃'⟩ := hUW i (t n).1 (hsub (t n).2)
      (hin _ le_rfl (htm n.le_succ)) D (W (t n) le_rfl)
    refine ⟨fun τ h => if hn : τ ≤ t n then W τ hn else W' τ.1 (hsub τ.2)
      (hin τ (le_of_not_ge hn) h), fun h c => ?_, fun c => ?_, fun τ h k => ?_⟩
    · exact (congrArg (fun W : D.Drawing _ => W.crossingPoint c)
        (dif_pos ((t n).2.1 : (⟨a, le_rfl, hab⟩ : Icc a b) ≤ t n))).trans (h₁ _ c)
    · let f : {τ : Icc a b // τ ≤ t (n + 1)} → ℝ × ℝ := fun τ =>
        (W (min τ.1 (t n)) (min_le_right _ _)).crossingPoint c
      let g : {τ : Icc a b // τ ≤ t (n + 1)} → ℝ × ℝ := fun τ =>
        (W' (max τ.1 (t n)).1 (hsub (max τ.1 (t n)).2) (hin _ (le_max_right _ _)
          (max_le τ.2 (htm n.le_succ)))).crossingPoint c
      have hf : Continuous f := (h₂ c).comp <|
        (continuous_subtype_val.min continuous_const).subtype_mk fun τ => min_le_right _ _
      have hg : Continuous g := (h₂' c).comp <| (continuous_subtype_val.comp
        (continuous_subtype_val.max continuous_const)).subtype_mk fun τ =>
          ⟨hin _ (le_max_right _ _) (max_le τ.2 (htm n.le_succ)), hsub (max τ.1 (t n)).2⟩
      have hfg : ∀ τ : {τ : Icc a b // τ ≤ t (n + 1)}, τ.1 = t n → f τ = g τ := fun τ h => by
        have e₁ : ∀ (x : Icc a b) (hx : x ≤ t n), x = t n →
            (W x hx).crossingPoint c = (W (t n) le_rfl).crossingPoint c := by
          rintro x hx rfl; rfl
        have e₂ : ∀ (x : Icc a b) (hx hU), x = t n →
            (W' x.1 hx hU).crossingPoint c = (W (t n) le_rfl).crossingPoint c := by
          rintro x hx hU rfl; exact h₁' _ c
        simp only [f, g]
        rw [e₁ _ _ (by simp [h]), e₂ _ _ _ (by simp [h])]
      refine (continuous_if_le continuous_subtype_val continuous_const hf.continuousOn
        hg.continuousOn hfg).congr fun ⟨τ, h⟩ => ?_
      have e₁ : ∀ (x y : Icc a b) (hx : x ≤ t n) (hy : y ≤ t n), x = y →
          (W x hx).crossingPoint c = (W y hy).crossingPoint c := by
        rintro x y hx hy rfl; rfl
      have e₂ : ∀ (x y : Icc a b) (hx hU hy hV), x = y →
          (W' x.1 hx hU).crossingPoint c = (W' y.1 hy hV).crossingPoint c := by
        rintro x y hx hU hy hV rfl; rfl
      by_cases hn : τ ≤ t n
      · exact (if_pos hn).trans <| (e₁ _ _ _ _ (min_eq_left hn)).trans
          (congrArg (fun W : D.Drawing _ => W.crossingPoint c) (dif_pos hn)).symm
      · exact (if_neg hn).trans <| (e₂ _ τ _ _ (hsub τ.2) (hin τ (le_of_not_ge hn) h)
          (max_eq_left (le_of_not_ge hn))).trans
          (by simp only [dif_neg hn])
    · by_cases hn : τ ≤ t n
      · exact (congrArg (fun W : D.Drawing _ => (W.freeCircle k).1) (dif_pos hn)).trans
          (h₃ _ _ k)
      · exact (congrArg (fun W : D.Drawing _ => (W.freeCircle k).1) (dif_neg hn)).trans
          ((h₃' τ.1 (hsub τ.2) (hin τ (le_of_not_ge hn) h) k).trans (h₃ _ _ k))

end CurveFamily

end Canon

import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.CrossingSeparation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.StableGeneric
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement

/-!
# Motions of nearby surfaces without events

Let no event take place during a column. A surface got by a small shift that has the same slices
at the two times and no events on the way moves the crossings and the components of the first
slice where the surface itself moves them: taken back by the motion, a moving crossing stays near
the finitely many crossings of the first picture, and a moving component near that component.
So too any two such surfaces with common slices at the two times move each crossing alike.

## Main results

* `LinkCobordism.exists_stable_generic_Icc`: no events appear under small shifts;
* `LinkCobordism.ColumnMotion.exists_planeMap_eq_pair`,
  `LinkCobordism.ColumnMotion.exists_planeMap_eq_of_generic`;
* `LinkCobordism.ColumnMotion.exists_image_range_eq_of_generic`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}

/-- Where no event takes place during an interval, none does for nearby surfaces. -/
theorem exists_stable_generic_Icc (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ τ ∈ Icc a b, S.IsGenericOver τ univ := by
  choose e he hmid using fun t : Icc a b => (hgen t t.2).exists_stable isClosed_univ
  obtain ⟨I, hI⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b => ball (t : ℝ) (e t))
    (fun _ => isOpen_ball) fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (he _)⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ I, ε ≤ e t := I.finite_toSet.eventually_all.2 fun t _ =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (he t))
  obtain ⟨ε, hle, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun w hw S hS τ hτ => ?_⟩
  obtain ⟨t, htI, hτt⟩ := mem_iUnion₂.1 (hI hτ)
  exact hmid t w (hw.mono (hle t htI)) S hS τ (by rw [mem_ball, Real.dist_eq] at hτt; exact hτt.le)

namespace ColumnMotion

variable (M : T.ColumnMotion c r c₀ ρ a b)

include M in
/-- When no event takes place, the motions of two nearby surfaces without events and with common
slices at the two times carry each crossing of the first slice to one crossing. -/
theorem exists_planeMap_eq_pair (hab : a ≤ b) (hL : T.IsSliceAt a L)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) {D : LinkDiagram} (V : D.Drawing L) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → (∀ τ ∈ Icc a b, S.IsGenericOver τ univ) →
      ∀ w', IsSmallShift ε w' → ∀ S' : LinkCobordism L₀ L₁,
        S'.carrier = (fun q => q + w' q) '' T.carrier → (∀ τ ∈ Icc a b, S'.IsGenericOver τ univ) →
        ∀ {K K' : Link}, S.IsSliceAt a K → S'.IsSliceAt a K → S.IsSliceAt b K' →
          S'.IsSliceAt b K' →
          ∀ {c₁ c₂ : ℝ × ℝ} {ρ₁ ρ₂ : ℝ} (N : S.ColumnMotion c r c₁ ρ₁ a b)
            (N' : S'.ColumnMotion c r c₂ ρ₂ a b) {D' : LinkDiagram} (W : D'.Drawing K)
            (k : Fin D'.numCrossings),
            N'.planeMap (W.crossingPoint k) = N.planeMap (W.crossingPoint k) := by
  obtain ⟨ε₀, hε₀, hsepb⟩ := (hgen b (right_mem_Icc.2 hab)).exists_separated
  obtain ⟨δ, hδ, hsep, hclose⟩ : ∃ δ > 0, (∀ P ∈ range V.crossingPoint,
      ∀ Q ∈ range V.crossingPoint, P ≠ Q → Disjoint (ball P δ) (ball Q δ)) ∧
      ∀ P ∈ range V.crossingPoint, ∀ R ∈ ball P δ,
        dist (M.planeMap R) (M.planeMap P) ≤ ε₀ / 2 := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ P ∈ range V.crossingPoint, ∀ Q ∈ range V.crossingPoint,
        P ≠ Q → Disjoint (ball P δ) (ball Q δ) :=
      (finite_range _).eventually_all.2 fun P _ => (finite_range _).eventually_all.2 fun Q _ => by
        rcases eq_or_ne P Q with e | e
        · exact Eventually.of_forall fun _ h => absurd e h
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          (eventually_le_nhds (half_pos (dist_pos.2 e)))] with δ hδ _
        exact ball_disjoint_ball (by linarith)
    have h' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ P ∈ range V.crossingPoint, ∀ R ∈ ball P δ,
        dist (M.planeMap R) (M.planeMap P) ≤ ε₀ / 2 :=
      (finite_range _).eventually_all.2 fun P _ => by
        obtain ⟨η, hη, hη'⟩ := continuousAt_iff.1 (M.planeMap.continuous.continuousAt (x := P))
          (ε₀ / 2) (half_pos hε₀)
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hη)]
          with δ hδ R hR
        exact (hη' (hR.trans_le hδ)).le
    obtain ⟨δ, ⟨h₁, h₂⟩, hpos⟩ := ((h.and h').and self_mem_nhdsWithin).exists
    exact ⟨δ, hpos, h₁, h₂⟩
  set O : Set (ℝ × ℝ) := ⋃ P ∈ range V.crossingPoint, ball P δ
  have hO : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  set g : SpaceTime → ℝ × ℝ := fun p => (M.planeFlow (a - p.2) (shadowPoint p, p.2)).1
  have hg : Continuous g := continuous_fst.comp (M.continuous_planeFlow.comp
    ((continuous_const.sub continuous_snd).prodMk
      ((show Continuous shadowPoint by unfold shadowPoint; fun_prop).prodMk continuous_snd)))
  obtain ⟨ε, hε, hP⟩ := T.exists_size_forall
    (A := {p | p.2 ∈ Icc a b ∧ g p ∉ O})
    ((isClosed_Icc.preimage continuous_snd).inter (hO.isClosed_compl.preimage hg))
    (P := fun w x => ∀ y ∈ T.carrier, shadowTime (x + w x) = shadowTime (y + w y) → x = y)
    fun η w x p hw hη hx hxp hp => by
      have hpT := T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)
      refine T.eventually_forall_eq shadowTime hw hη hx hxp ((hasNoVerticalTangent_iff T).1
        ((hgen p.2 hp.1).1 p ⟨hpT, rfl, mem_univ _⟩).2) fun q hq e => ?_
      simp only [shadowTime_apply, Prod.mk.injEq] at e
      obtain ⟨hsh, ht⟩ := e
      refine Prod.ext ?_ ht
      by_contra hne
      exact hp.2 (mem_biUnion (M.planeFlow_back_mem_crossing hL hab V hp.1 hpT
        (ht ▸ hq : ((q.1, p.2) : SpaceTime) ∈ T.carrier) (Ne.symm hne) hsh.symm (.inr hgen))
        (mem_ball_self hδ))
  -- taken back by the motion, a moving crossing stays in the ball where it starts
  have hend : ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → (∀ τ ∈ Icc a b, S.IsGenericOver τ univ) →
      ∀ {K : Link}, S.IsSliceAt a K → ∀ {c₁ : ℝ × ℝ} {ρ₁ : ℝ}
        (N : S.ColumnMotion c r c₁ ρ₁ a b) {D' : LinkDiagram} (W : D'.Drawing K)
        (k : Fin D'.numCrossings), ∃ P ∈ range V.crossingPoint, W.crossingPoint k ∈ ball P δ ∧
          dist (N.planeMap (W.crossingPoint k)) (M.planeMap P) ≤ ε₀ / 2 ∧
          ∃ q ∈ S.carrier, ∃ q' ∈ S.carrier, q.2 = b ∧ q'.2 = b ∧ q ≠ q' ∧
            shadowPoint q = shadowPoint q' ∧
            shadowPoint q = N.planeMap (W.crossingPoint k) := by
    intro w hw S hS hSgen K hSa c₁ ρ₁ N D' W k
    -- two points of the moved surface over one point are taken back near a crossing
    have hnear : ∀ q ∈ S.carrier, ∀ q' ∈ S.carrier, q.2 ∈ Icc a b → q'.2 = q.2 →
        shadowPoint q = shadowPoint q' → q ≠ q' → g q ∈ O := by
      intro q hq q' hq' hqt ht hsh hne
      by_contra hgO
      rw [hS] at hq hq'
      obtain ⟨x, hx, rfl⟩ := hq
      obtain ⟨y, hy, rfl⟩ := hq'
      exact hne (by rw [hP w hw x hx ⟨x + w x, ⟨hqt, hgO⟩, by simpa using hε.le⟩ y hy
        (by simp only [shadowTime_apply, hsh, ht])])
    set u := W.strand (k, true)
    set v := W.strand (k, false)
    have hne : K.curve u.1 u.2 ≠ K.curve v.1 v.2 :=
      fun e => (W.higher k).ne' (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) e)
    have hmem : ∀ i s, ((K.curve i s, a) : SpaceTime) ∈ S.carrier := fun i s =>
      hSa.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
    set R := W.crossingPoint k
    set Q : ℝ → ℝ × ℝ := fun σ => (N.planeFlow (σ - a) (R, a)).1
    have hQ : Continuous Q := continuous_fst.comp (N.continuous_planeFlow.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const))
    have hpair : ∀ σ ∈ Icc a b, ∃ q ∈ S.carrier, ∃ q' ∈ S.carrier, q.2 = σ ∧ q'.2 = σ ∧
        q ≠ q' ∧ shadowPoint q = shadowPoint q' ∧ shadowPoint q = Q σ := by
      intro σ hσ
      obtain ⟨h₁, t₁, -⟩ := N.orbit_mem (p := (K.curve u.1 u.2, a)) (hmem _ _)
        (left_mem_Icc.2 hab) (.inr hSgen) hσ
      obtain ⟨h₂, t₂, -⟩ := N.orbit_mem (p := (K.curve v.1 v.2, a)) (hmem _ _)
        (left_mem_Icc.2 hab) (.inr hSgen) hσ
      refine ⟨_, h₁, _, h₂, t₁, t₂, fun e => hne ?_, ?_, N.shadowPoint_flow _ _⟩
      · have h := congrArg (N.flow (-(σ - a))) e
        simp only [← N.flow_add, neg_add_cancel, N.flow_zero, Prod.mk.injEq, and_true] at h
        exact h
      · rw [N.shadowPoint_flow, N.shadowPoint_flow]
        exact congrArg (fun z => (N.planeFlow (σ - a) (z, a)).1) (W.meets k)
    set Z : ℝ → ℝ × ℝ := fun σ => (M.planeFlow (a - σ) (Q σ, σ)).1
    have hZ : Continuous Z := continuous_fst.comp (M.continuous_planeFlow.comp
      ((continuous_const.sub continuous_id).prodMk (hQ.prodMk continuous_id)))
    have hZO : ∀ σ ∈ Icc a b, Z σ ∈ O := fun σ hσ => by
      obtain ⟨q, hq, q', hq', t₁, t₂, hne, he, hsq⟩ := hpair σ hσ
      simpa [g, Z, t₁, hsq] using hnear q hq q' hq' (t₁ ▸ hσ) (t₂.trans t₁.symm) he hne
    have hstart : Z a = R := by simp [Z, Q, M.planeFlow_zero, N.planeFlow_zero]
    obtain ⟨P, hP, hPR⟩ := mem_iUnion₂.1 (hstart ▸ hZO a (left_mem_Icc.2 hab))
    have hsub : Z '' Icc a b ⊆ ball P δ ∪ ⋃ X ∈ range V.crossingPoint \ {P}, ball X δ := by
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨X, hX, hmem⟩ := mem_iUnion₂.1 (hZO σ hσ)
      rcases eq_or_ne X P with rfl | e
      exacts [.inl hmem, .inr (mem_biUnion ⟨hX, e⟩ hmem)]
    have hin := (isPreconnected_Icc.image Z hZ.continuousOn).subset_left_of_subset_union
      isOpen_ball (isOpen_biUnion fun _ _ => isOpen_ball)
      (disjoint_iUnion₂_right.2 fun X hX => hsep P hP X hX.1 (Ne.symm hX.2)) hsub
      ⟨R, ⟨a, left_mem_Icc.2 hab, hstart⟩, hPR⟩ ⟨b, right_mem_Icc.2 hab, rfl⟩
    have hZb : M.planeMap.symm (N.planeMap R) = Z b := M.planeMap_symm_apply _
    refine ⟨P, hP, hPR, ?_, hpair b (right_mem_Icc.2 hab)⟩
    have h := hclose P hP _ hin
    rwa [← hZb, Homeomorph.apply_symm_apply] at h
  refine ⟨min ε ε₀, lt_min hε hε₀, fun w hw S hS hgS w' hw' S' hS' hgS' K K' hSa hSa' hSb hSb' c₁ c₂
    ρ₁ ρ₂ N N' D' W k => ?_⟩
  obtain ⟨P, hP, hWP, hd, q₁, hq₁, q₂, hq₂, t₁, t₂, hne, he, hq⟩ :=
    hend w (hw.mono (min_le_left _ _)) S hS hgS hSa N W k
  obtain ⟨P', hP', hWP', hd', q₁', hq₁', q₂', hq₂', t₁', t₂', hne', he', hq'⟩ :=
    hend w' (hw'.mono (min_le_left _ _)) S' hS' hgS' hSa' N' W k
  obtain rfl : P = P' := by_contra fun e => disjoint_left.1 (hsep P hP P' hP' e) hWP hWP'
  have hmem : ∀ q ∈ S'.carrier, q.2 = b → q ∈ S.carrier := by
    rintro ⟨z, _⟩ hz rfl
    exact hSb.1.symm.subset (hSb'.1.subset hz)
  rw [← hq', ← hq]
  refine (hsepb w (hw.mono (min_le_right _ _)) S hS b (by simpa using hε₀.le) q₁ hq₁ q₂ hq₂ q₁'
    (hmem _ hq₁' t₁') q₂' (hmem _ hq₂' t₂') t₁ t₂ t₁' t₂' he hne he' hne' ?_).symm
  rw [hq, hq', ← dist_eq_norm]
  linarith [dist_triangle_right (N.planeMap (W.crossingPoint k)) (N'.planeMap (W.crossingPoint k))
    (M.planeMap P)]

/-- When no event takes place, the motions of nearby surfaces without events move the crossings of
the first picture as the motion does. -/
theorem exists_planeMap_eq_of_generic (hab : a ≤ b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) {D : LinkDiagram} (V : D.Drawing L) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → S.IsSliceAt a L → S.IsSliceAt b L' →
      (∀ τ ∈ Icc a b, S.IsGenericOver τ univ) →
        ∀ {c₀' : ℝ × ℝ} {ρ' : ℝ} (M' : S.ColumnMotion c r c₀' ρ' a b) (k : Fin D.numCrossings),
          M'.planeMap (V.crossingPoint k) = M.planeMap (V.crossingPoint k) := by
  obtain ⟨ε, hε, h⟩ := M.exists_planeMap_eq_pair hab hL hgen V
  exact ⟨ε, hε, fun w hw S hS hSa hSb hSgen c₀' ρ' M' k =>
    h _ (isSmallShift_zero hε.le) T (by simp) hgen w hw S hS hSgen hL hSa hL' hSb M M' V k⟩

/-- When no event takes place, the motions of nearby surfaces without events carry each component
of the first slice onto the component onto which the motion carries it. -/
theorem exists_image_range_eq_of_generic (hab : a < b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    (i : Fin L.numComponents) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → S.IsSliceAt a L → S.IsSliceAt b L' →
      (∀ τ ∈ Icc a b, S.IsGenericOver τ univ) →
        ∀ {c₀' : ℝ × ℝ} {ρ' : ℝ} (M' : S.ColumnMotion c r c₀' ρ' a b),
          M'.spaceMap '' range (L.curve i) = M.spaceMap '' range (L.curve i) := by
  have hclosed : ∀ k, IsCompact (range (L.curve k)) := fun k => by
    rw [← (L.periodic k).image_Icc one_pos 0]
    exact isCompact_Icc.image (L.smooth k).continuous
  set Rest := ⋃ k ∈ {k | k ≠ i}, range (L.curve k)
  have hRest : IsClosed Rest := (toFinite _).isClosed_biUnion fun k _ => (hclosed k).isClosed
  have hd : Disjoint (range (L.curve i)) Rest := disjoint_left.2 fun z ⟨s, hs⟩ hz => by
    obtain ⟨k, hk, t, ht⟩ := mem_iUnion₂.1 hz
    exact hk (L.eq_imp i k s t (hs.trans ht.symm)).1.symm
  obtain ⟨U, W, hU, hW, hiU, hRW, hUW⟩ := normal_separation (hclosed i).isClosed hRest hd
  have hUW' : L.image ⊆ U ∪ W := fun z hz => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    rcases eq_or_ne k i with rfl | e
    exacts [.inl (hiU hk), .inr (hRW (mem_biUnion e hk))]
  set g : SpaceTime → EuclideanSpace ℝ (Fin 3) := fun p => (M.flow (a - p.2) p).1
  have hg : Continuous g := continuous_fst.comp (M.contDiff_flow.continuous.comp
    ((continuous_const.sub continuous_snd).prodMk continuous_id))
  obtain ⟨ε, hε, hP⟩ := T.exists_size_forall
    (A := {p | p.2 ∈ Icc a b ∧ g p ∉ U ∪ W})
    ((isClosed_Icc.preimage continuous_snd).inter ((hU.union hW).isClosed_compl.preimage hg))
    (P := fun _ _ => False) fun δ w x p _ _ hx hxp hp =>
      absurd (hUW' (M.flow_back_mem_image hL hab.le hp.1
        (T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)) (.inr hgen))) hp.2
  refine ⟨ε, hε, fun w hw S hS hSa hSb hSgen c₀' ρ' M' => ?_⟩
  have hnear : ∀ q ∈ S.carrier, q.2 ∈ Icc a b → g q ∈ U ∪ W := fun q hq hqt => by
    by_contra hgO
    rw [hS] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact hP w hw x hx ⟨x + w x, ⟨hqt, hgO⟩, by simpa using hε.le⟩
  have himg : ∀ x, M'.spaceMap x ∈ L'.image ↔ x ∈ L.image := fun x =>
    M'.spaceMap_mem_image_iff hab hSa hSb (.inr hSgen)
  have himg₀ : ∀ x, M.spaceMap x ∈ L'.image ↔ x ∈ L.image := fun x =>
    M.spaceMap_mem_image_iff hab hL hL' (.inr hgen)
  have hsub : M'.spaceMap '' range (L.curve i) ⊆ M.spaceMap '' range (L.curve i) := by
    rintro _ ⟨x, hx, rfl⟩
    set y : ℝ → SpaceTime := fun σ => M'.flow (σ - a) (x, a)
    have hy : Continuous y := M'.contDiff_flow.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hmem : ∀ σ ∈ Icc a b, g (y σ) ∈ U ∪ W := fun σ hσ => by
      obtain ⟨h, t, -⟩ := M'.orbit_mem (p := (x, a))
        (hSa.1.symm.subset (mem_iUnion.2 ⟨i, hx⟩)) (left_mem_Icc.2 hab.le) (.inr hSgen) hσ
      exact hnear _ h (t.symm ▸ hσ)
    have hb : g (y b) = M.spaceMap.symm (M'.spaceMap x) := by
      have h2 : y b = (M'.spaceMap x, b) := M'.flow_eq_spaceMap x
      simp only [g, h2, M.spaceMap_symm_apply]
    have hend := (isPreconnected_Icc.image (g ∘ y) (hg.comp hy).continuousOn)
      |>.subset_left_of_subset_union hU hW hUW (image_subset_iff.2 hmem)
        ⟨x, ⟨a, left_mem_Icc.2 hab.le, by simp [g, y, M.flow_zero, M'.flow_zero]⟩, hiU hx⟩
        ⟨b, right_mem_Icc.2 hab.le, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, g (y b) ∈ range (L.curve k) := mem_iUnion.1 (hb ▸
      (himg₀ _).1 (by rw [Homeomorph.apply_symm_apply]; exact (himg x).2 (mem_iUnion.2 ⟨i, hx⟩)))
    obtain rfl : k = i := by
      by_contra e
      exact disjoint_left.1 hUW hend (hRW (mem_biUnion e hk))
    exact ⟨_, hb ▸ hk, Homeomorph.apply_symm_apply _ _⟩
  obtain ⟨j, hj⟩ := Link.exists_image_range_eq (i := i) M'.spaceMap isOpen_univ
    (fun x _ => himg x) (subset_univ _)
  obtain ⟨j', hj'⟩ := Link.exists_image_range_eq (i := i) M.spaceMap isOpen_univ
    (fun x _ => himg₀ x) (subset_univ _)
  rw [hj, hj'] at hsub ⊢
  obtain ⟨t, ht⟩ := hsub ⟨0, rfl⟩
  rw [(L'.eq_imp j j' 0 t ht.symm).1]

end ColumnMotion

end Canon.LinkCobordism

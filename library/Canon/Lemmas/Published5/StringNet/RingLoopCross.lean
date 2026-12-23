import Canon.Lemmas.Published5.StringNet.RingCross

/-!
# Small loops round a marked point as crossings in a ring

A graph with a small loop round a marked point agrees in a ring round this point with every crossing
of a piece of the edge from the point with the loop that has the same colours.

## Main results

* `Published5.StringNet.agreeOutside_openRing`: the graphs agree in the ring.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] {S : Type s} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {g : ℂ → S}
  {m r M : ℝ} {y : Center C} {B : C}

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [Category.{v} C] in
/-- A path and the same path with another parameter begin in the same way. -/
theorem sameStart_of_eq {γ γ' : ℝ → S} {χ : ℝ → ℝ} (h0 : χ 0 = 0) (hm : StrictMonoOn χ (Icc 0 1))
    (hc : ContinuousOn χ (Icc 0 1)) (h1 : χ 1 ≤ 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, γ (χ t) = γ' t) :
    SameStart γ γ' :=
  have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  ⟨1, ⟨one_pos, le_rfl⟩, χ, id, ⟨h0, hm, hc, fun _ ht =>
    ⟨h0.symm.trans_le (hm.monotoneOn hl ht ht.1), (hm.monotoneOn ht hr ht.2).trans h1⟩⟩,
    ⟨rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _⟩, h⟩

/-- The inverse of an increasing function. -/
theorem exists_inverse_of_strictMonoOn {β : ℝ → ℝ} (hm : StrictMonoOn β (Icc 0 1))
    (hc : ContinuousOn β (Icc 0 1)) : ∃ ι : ℝ → ℝ, StrictMonoOn ι (Icc (β 0) (β 1)) ∧
      ContinuousOn ι (Icc (β 0) (β 1)) ∧
        ∀ x ∈ Icc (β 0) (β 1), ι x ∈ Icc (0 : ℝ) 1 ∧ β (ι x) = x := by
  have hsub : Icc (β 0) (β 1) ⊆ β '' Icc 0 1 := intermediate_value_Icc zero_le_one hc
  have hmem : ∀ x ∈ Icc (β 0) (β 1), invFunOn β (Icc 0 1) x ∈ Icc (0 : ℝ) 1 ∧
      β (invFunOn β (Icc 0 1) x) = x := fun x hx => ⟨invFunOn_mem (hsub hx), invFunOn_eq (hsub hx)⟩
  exact ⟨invFunOn β (Icc 0 1), fun x hx y hy hxy => (hm.lt_iff_lt (hmem x hx).1 (hmem y hy).1).1
    (by rwa [(hmem x hx).2, (hmem y hy).2]),
    (continuousOn_invFunOn_of_isCompact isCompact_Icc hc hm.injOn).mono hsub, hmem⟩

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [T2Space S]
  [Category.{v} C] in
/-- The ring is open. -/
theorem isOpen_openRing {U : Set S} (hd : IsEmbeddedDisc σ U g) (hM : M ≤ 1) :
    IsOpen (openRing g m M) := by
  have hc : Continuous fun z => 2 * boxDist squareCentre z :=
    continuous_const.mul (isTameFun_boxDist squareCentre).continuous
  exact isOpen_image_disc hd ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))
    fun _ hz => centredBox_subset_openUnitSquare
      (by linarith [hz.2.trans_le hM]) (mem_centredBox_iff.2 le_rfl)

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Category.{v} C] in
/-- The small disc is closed. -/
theorem isClosed_shrunkDisc {U : Set S} (hd : IsEmbeddedDisc σ U g) (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsClosed (shrunkDisc g r '' unitSquare) :=
  (isCompact_unitSquare.image_of_continuousOn ((continuousOn_disc hd).comp
    (AffineMap.homothety_continuous _ _).continuousOn fun _ hz =>
      homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hz)).isClosed

/-- **A graph with a small loop round a marked point agrees in a ring with every crossing** of the
same colours. -/
theorem agreeOutside_openRing (hd : IsEmbeddedDisc σ univ g) (hm : 0 < m) (hmr : m < r)
    (hrM : r < M) (hM : M ≤ 1) {G L Q : ColouredGraph C σ univ}
    (hL : IsCrossLoop g (5 / 8) r y B G.toGraphData L.toGraphData) {γ : ℝ → S} {κ : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) 1) (hγ : ∀ x ∈ Icc (0 : ℝ) 1, γ (κ * x) = straightLeg g x)
    (hG : IsLegIn g γ y.1 G.toGraphData) (hQ : IsRingCross g m r M y B Q.toGraphData) :
    L.AgreeOutside Q.toGraphData (openRing g m M)ᶜ := by
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨hm.trans hmr, hrM.le.trans hM⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨p, q, e, l, e', hp, hq, hB, hpe, hqe, hel, hLe, hLc⟩ := hL.exists_loop
  obtain ⟨q', f₀, f₁, f₂, β₀, β₁, τ, hq', hQv, hf, hqf, ⟨a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩,
    ⟨c1, c2, c3, c4⟩, hfe, hQe, hQc⟩ := hQ.exists_cross
  obtain ⟨⟨p₀, e₀, hp₀, -, -, hec, hee, hG₀⟩, hGs⟩ := hG
  set R := openRing g m M with hR
  set B' := shrunkDisc g r '' unitSquare with hB'
  have hB'c : IsClosed B' := isClosed_shrunkDisc hd hr
  have hRsq : R ⊆ g '' unitSquare := image_mono fun z hz => mem_unitSquare_iff.2 (hz.2.le.trans hM)
  have hRo : IsOpen R := isOpen_openRing hd hM
  have hray : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → (straightLeg g x ∈ R ↔ m < x ∧ x < M) := fun hx =>
    straightLeg_mem_openRing_iff hd hM hx
  have hrim : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → shrunkDisc g r (rim x) ∈ R := fun hx =>
    rim_mem_openRing hr.1 hmr hrM hx
  have hfr : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hel' : ∀ t ∈ Icc (0 : ℝ) 1, L.edge e t = straightLeg g (r * t) := fun t ht =>
    (hel t ht).1.trans (shrunkDisc_lineMap g r t)
  have hqr : L.vertex q = straightLeg g r := by
    have := shrunkDisc_lineMap g r 1
    rwa [AffineMap.lineMap_apply_one, mul_one, ← hq] at this
  have hrr : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → r * t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨mul_nonneg hr.1.le ht.1, by nlinarith [hr.1, hr.2, ht.1, ht.2]⟩
  -- the edge from the marked point in the graph without the loop
  have hleg : ∀ x ∈ Icc (0 : ℝ) 1, G.edge e₀ (κ * x) = straightLeg g x := fun x hx => hee ▸ hγ x hx
  have hκx : ∀ {x : ℝ}, m < x → x < M → κ * x ∈ Ioo (0 : ℝ) 1 := fun h1 h2 =>
    ⟨mul_pos hκ.1 (hm.trans h1), by nlinarith [hκ.1, hκ.2]⟩
  have hGR : ∀ x ∈ G.support, x ∈ R → ∃ s, m < s ∧ s < M ∧ x = straightLeg g s := fun x hx hxR => by
    obtain ⟨z, hz, rfl⟩ := hGs ⟨hx, hRsq hxR⟩
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have e₁ : g (AffineMap.lineMap squareCentre (rim (5 / 8)) t) = straightLeg g t := by
      have := shrunkDisc_lineMap g 1 t
      rwa [one_mul, shrunkDisc, AffineMap.homothety_one, comp_apply] at this
    rw [e₁] at hxR ⊢
    exact ⟨t, ((hray ht).1 hxR).1, ((hray ht).1 hxR).2, rfl⟩
  have hc0 : straightLeg g 0 = g squareCentre := by rw [straightLeg, add_zero]
  -- the vertices in the ring
  have hLv : ∀ w, L.vertex w ∈ R → w = q := fun w hw => by
    by_cases hwB : L.vertex w ∈ B'
    · refine (hB w hwB).resolve_left fun h => ?_
      subst h
      rw [hp, ← hc0, hray hI0] at hw
      exact hw.1.not_gt hm
    · obtain ⟨w', hw', -⟩ := hL.agree.2.2 w hwB
      have h1 := hG₀ w' (hw' ▸ hRsq hw)
      rw [← hw', h1, hp₀, ← hc0, hray hI0] at hw
      exact (hw.1.not_gt hm).elim
  have hcol : L.colour e = y.1 ∧ L.colour e' = y.1 ∧ Q.colour f₀ = y.1 := by
    rw [GraphData.ends, hqe] at hLe
    rw [GraphData.ends, hqf] at hQe
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at hLe hQe
    exact ⟨hLe.1.1, hLe.2.2.1.1, hQe.2.2.1.1⟩
  -- the edge that goes on from the crossing
  obtain ⟨ι, ι1, ι2, ι3⟩ := exists_inverse_of_strictMonoOn a3 a4
  rw [a1, a2] at ι1 ι2 ι3
  have htr : ∀ i, i ≠ e → i ≠ l → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ t ∈ Icc a b, L.edge i t ∈ R) → IsTraced L.toGraphData Q.toGraphData i a b := by
    intro i hie hil a b ha hab hb hR'
    refine isTraced_of_interior L Q ha hb hab ?_ fun s u has hsu hub => ?_
    · rintro t ht ⟨w, hw⟩
      have h1 := hQv w (hw ▸ hR' t (Ioo_subset_Icc_self ht))
      refine (L.edge_mem i t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).2 ⟨q, ?_⟩
      rw [hqr, ← hq', ← h1, hw]
    have hI : ∀ t ∈ Icc s u, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
      ⟨ha.trans_lt (has.trans_le ht.1), (ht.2.trans_lt hub).trans_le hb⟩
    have hoff : ∀ t ∈ Icc s u, L.edge i t ∉ B' := fun t ht h =>
      (hL.eq_or_eq hel (hI t ht) h).elim hie hil
    obtain ⟨j, ψ, hj, h1, h2, h3, h4⟩ := hL.agree.2.1 i
      s (Ioo_subset_Icc_self (hI s ⟨le_rfl, hsu.le⟩)) u
      (Ioo_subset_Icc_self (hI u ⟨hsu.le, le_rfl⟩)) hsu hoff
    have key : ∀ t ∈ Icc s u, j = e₀ ∧ ψ t / κ ∈ Icc r M ∧
        L.edge i t = straightLeg g (ψ t / κ) := by
      intro t ht
      have h5 := hR' t ⟨has.le.trans ht.1, ht.2.trans hub.le⟩
      obtain ⟨x, hx1, hx2, hx⟩ := hGR (L.edge i t) (h4 t ht ▸ edge_mem_support _ j (h3 ht)) h5
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨(hm.trans hx1).le, hx2.le.trans hM⟩
      obtain ⟨rfl, h6⟩ := eq_of_edge_eq G (hκx hx1 hx2) (h3 ht)
        ((hleg x hxI).trans (hx.symm.trans (h4 t ht).symm))
      have h7 : r < x := not_le.1 fun h => hoff t ht
        (hx ▸ (straightLeg_mem_shrunkDisc_iff hd hr hxI).2 h)
      rw [h6, mul_div_cancel_left₀ _ hκ.1.ne']
      exact ⟨rfl, ⟨h7.le, hx2.le⟩, hx⟩
    obtain ⟨rfl, -, -⟩ := key s ⟨le_rfl, hsu.le⟩
    have hmaps : MapsTo (fun t => ψ t / κ) (Icc s u) (Icc r M) := fun t ht => (key t ht).2.1
    refine ⟨f₀, fun t => ι (ψ t / κ), ?_, fun x hx z hz hxz => ι1 (hmaps hx) (hmaps hz)
      (div_lt_div_of_pos_right (h1 hx hz hxz) hκ.1), ι2.comp (h2.div_const _) hmaps,
      fun t ht => (ι3 _ (hmaps ht)).1, fun t ht => ?_⟩
    · rw [hcol.2.2, ← hj, hec]
    · rw [(hfe _ (ι3 _ (hmaps ht)).1).1, (ι3 _ (hmaps ht)).2, (key t ht).2.2]
  have hne : e' ≠ e ∧ e' ≠ l := by
    have h0 : L.source e' = q := (L.mem_halfEdges q (e', true)).1 (by simp [hqe])
    refine ⟨?_, ?_⟩
    · rintro rfl
      have h1 : L.source e' = p := (L.mem_halfEdges p (e', true)).1 (by simp [hpe])
      have h2 := congrArg List.length ((congrArg L.halfEdges (h1.symm.trans h0)).symm.trans hpe)
      simp [hqe] at h2
    · rintro rfl
      have := L.nodup_halfEdges q
      simp [hqe] at this
  have hsurj : ∀ {β : ℝ → ℝ}, ContinuousOn β (Icc 0 1) → ∀ x ∈ Icc (β 0) (β 1),
      ∃ t ∈ Icc (0 : ℝ) 1, β t = x := fun hβ x hx => intermediate_value_Icc zero_le_one hβ hx
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, β₁ t ∈ Icc (0 : ℝ) r := fun t ht =>
    ⟨b0.trans (b3.monotoneOn hI0 ht ht.1), b2 ▸ b3.monotoneOn ht hI1 ht.2⟩
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, β₀ t ∈ Icc r M := fun t ht =>
    ⟨a1 ▸ a3.monotoneOn hI0 ht ht.1, a2 ▸ a3.monotoneOn ht hI1 ht.2⟩
  have hbI : ∀ t ∈ Icc (0 : ℝ) 1, β₁ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(hb t ht).1, (hb t ht).2.trans hr.2⟩
  have haI : ∀ t ∈ Icc (0 : ℝ) 1, β₀ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hr.1.le.trans (ha t ht).1, (ha t ht).2.trans hM⟩
  -- the points in the ring
  have hLs : ∀ x ∈ R, x ∈ L.support ↔ (∃ s, m < s ∧ s < M ∧ x = straightLeg g s) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, x = shrunkDisc g r (rim s) := fun x hx => by
    constructor
    · intro hxL
      by_cases hxB : x ∈ B'
      · obtain ⟨z, hz | ⟨s, hs, rfl⟩, rfl⟩ := hL.support_subset ⟨hxL, hxB⟩
        · rw [segment_eq_image_lineMap] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          rw [shrunkDisc_lineMap] at hx ⊢
          exact .inl ⟨r * t, ((hray (hrr ht)).1 hx).1, ((hray (hrr ht)).1 hx).2, rfl⟩
        · exact .inr ⟨s, hs, rfl⟩
      · exact .inl (hGR x (mem_support_of_agreeOutside hB'c ⟨hL.agree.2, hL.agree.1⟩ hxB hxL) hx)
    · rintro (⟨s, h1, h2, rfl⟩ | ⟨s, hs, rfl⟩)
      · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(hm.trans h1).le, h2.le.trans hM⟩
        rcases le_or_gt s r with h | h
        · have ht : s / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hsI.1 hr.1.le, (div_le_one hr.1).2 h⟩
          have := edge_mem_support L.toGraphData e ht
          rwa [hel' _ ht, mul_div_cancel₀ _ hr.1.ne'] at this
        · refine mem_support_of_agreeOutside hB'c hL.agree (fun h' => h.not_ge
            ((straightLeg_mem_shrunkDisc_iff hd hr hsI).1 h')) (hleg s hsI ▸ edge_mem_support _ e₀
              (Ioo_subset_Icc_self (hκx h1 h2)))
      · obtain ⟨t, ht, e₁⟩ := exists_rim_fract_eq (5 / 8) hs
        rw [← e₁, ← (hel t ht).2]
        exact edge_mem_support _ l ht
  have hQs : ∀ x ∈ R, x ∈ Q.support ↔ (∃ s, m < s ∧ s < M ∧ x = straightLeg g s) ∨
      ∃ s ∈ Icc (0 : ℝ) 1, x = shrunkDisc g r (rim s) := fun x hx => by
    constructor
    · rintro (⟨w, rfl⟩ | hxQ)
      · rw [hQv w hx, hq']
        exact .inl ⟨r, hmr, hrM, rfl⟩
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hxQ
        rcases hf i with rfl | rfl | rfl
        · rw [(hfe t ht).1] at hx ⊢
          exact .inl ⟨_, ((hray (haI t ht)).1 hx).1, ((hray (haI t ht)).1 hx).2, rfl⟩
        · rw [(hfe t ht).2.1] at hx ⊢
          exact .inl ⟨_, ((hray (hbI t ht)).1 hx).1, ((hray (hbI t ht)).1 hx).2, rfl⟩
        · rw [(hfe t ht).2.2]
          exact .inr ⟨_, hfr _, rfl⟩
    · rintro (⟨s, h1, h2, rfl⟩ | ⟨s, hs, rfl⟩)
      · rcases le_total s r with h | h
        · obtain ⟨t, ht, rfl⟩ := hsurj b4 s ⟨b1.trans h1.le, b2 ▸ h⟩
          exact (hfe t ht).2.1 ▸ edge_mem_support _ f₁ ht
        · obtain ⟨t, ht, rfl⟩ := hsurj a4 s ⟨a1.trans_le h, a2 ▸ h2.le⟩
          exact (hfe t ht).1 ▸ edge_mem_support _ f₀ ht
      · obtain ⟨t, ht, e₁⟩ := exists_rim_fract_eq (5 / 8) hs
        obtain ⟨u, hu, rfl⟩ := hsurj c4 t ⟨c1.trans_le ht.1, ht.2.trans_eq c2.symm⟩
        rw [← e₁, ← (hfe u hu).2.2]
        exact edge_mem_support _ f₂ hu
  -- the half-edges
  have hgerm : SameStart (L.germ (e', true)) (Q.germ (f₀, true)) := by
    have h0 : L.edge e' 0 = L.vertex q := by
      rw [L.edge_zero, (L.mem_halfEdges q (e', true)).1 (by simp [hqe])]
    obtain ⟨ε, hε, hεR⟩ : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 ε, L.edge e' t ∈ R := by
      obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (continuousOn_graph_edge L e' 0 hI0
        (hRo.mem_nhds (h0.trans hqr ▸ (hray ⟨hr.1.le, hr.2⟩).2 ⟨hmr, hrM⟩)))
      refine ⟨min 1 (δ / 2), ⟨lt_min one_pos (half_pos hδ), min_le_left _ _⟩, fun t ht => hb ⟨?_,
        ht.1, ht.2.trans (min_le_left _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    obtain ⟨j, hj, ψ, h1, h2, h3, h4, h5⟩ := exists_half_edge_of_isTraced Q hε.1
      (htr e' hne.1 hne.2 0 ε le_rfl hε.1 hε.2 hεR) (hq'.trans (hqr.symm.trans h0.symm))
    have hj2 : j ≠ f₂ := by
      rintro rfl
      have h6 : ε / 2 ∈ Icc 0 ε := ⟨(half_pos hε.1).le, (half_lt_self hε.1).le⟩
      refine (hL.eq_or_eq hel ⟨half_pos hε.1, (half_lt_self hε.1).trans_le hε.2⟩ ?_).elim
        hne.1 hne.2
      rw [← h5 _ h6, (hfe _ (h4 h6)).2.2]
      exact mem_image_of_mem _ (rim_mem (hfr _)).1
    obtain rfl : j = f₀ := by simpa [hqf, hj2] using hj
    exact ⟨ε, hε, id, ψ, ⟨rfl, strictMonoOn_id, continuousOn_id, fun t ht =>
      ⟨ht.1, ht.2.trans hε.2⟩⟩, ⟨h1, h2, h3, h4⟩, fun t ht => (h5 t ht).symm⟩
  have hrev : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcrev : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 1) := by fun_prop
  refine agreeOutside_of_sdiff_eq L Q ?_ ?_ (fun v v' h hv => ?_) (fun i a b ha' hab hb' hn => ?_)
    fun i a b ha' hab hb' hn => ?_
  · ext x
    simp only [mem_sdiff, notMem_compl_iff]
    exact and_congr_left fun hx => (hLs x hx).trans (hQs x hx).symm
  · ext x
    simp only [mem_sdiff, notMem_compl_iff]
    refine and_congr_left fun hx => ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      exact ⟨q', by rw [hLv w hx, hq', hqr]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨q, by rw [hQv w hx, hq', hqr]⟩
  · rw [notMem_compl_iff] at hv
    obtain rfl := hLv v hv
    obtain rfl := hQv v' (h ▸ hv)
    refine ⟨hLe.trans hQe.symm, ?_, fun i x x' hx hx' => ?_⟩
    · rw [← cancel_mono (castLine hQe), hQc, ← hLc, Category.assoc, eqToHom_trans]
    rw [hqe] at hx
    rw [hqf] at hx'
    match i, hx, hx' with
    | 0, hx, hx' =>
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hx'
      refine sameStart_of_eq (χ := fun t => 1 - β₁ (1 - t) / r) ?_ (fun x hx z hz hxz => ?_)
        (continuousOn_const.sub ((b4.comp hcrev fun t ht => hrev ht).div_const _)) ?_ fun t ht => ?_
      · simp only [sub_zero]
        rw [b2, div_self hr.1.ne', sub_self]
      · have := b3 (hrev hz) (hrev hx) (by linarith)
        exact sub_lt_sub_left (div_lt_div_of_pos_right this hr.1) 1
      · simpa using div_nonneg b0 hr.1.le
      · have h1 := hb _ (hrev ht)
        change L.edge e (1 - (1 - β₁ (1 - t) / r)) = Q.edge f₁ (1 - t)
        rw [sub_sub_cancel, hel' _ ⟨div_nonneg h1.1 hr.1.le, (div_le_one hr.1).2 h1.2⟩,
          mul_div_cancel₀ _ hr.1.ne', (hfe _ (hrev ht)).2.1]
    | 1, hx, hx' =>
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hx'
      refine sameStart_of_eq (χ := fun t => 1 - τ (1 - t)) (by simp [c2])
        (fun x hx z hz hxz => sub_lt_sub_left (c3 (hrev hz) (hrev hx) (by linarith)) 1)
        (continuousOn_const.sub (c4.comp hcrev fun t ht => hrev ht)) (by simp [c1]) fun t ht => ?_
      change L.edge l (1 - (1 - τ (1 - t))) = Q.edge f₂ (1 - t)
      rw [sub_sub_cancel, (hel _ ⟨c1.symm.trans_le (c3.monotoneOn hI0 (hrev ht) (hrev ht).1),
        (c3.monotoneOn (hrev ht) hI1 (hrev ht).2).trans_eq c2⟩).2, (hfe _ (hrev ht)).2.2]
    | 2, hx, hx' =>
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hx'
      exact hgerm
    | 3, hx, hx' =>
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hx'
      refine sameStart_of_eq (χ := τ) c1 c3 c4 c2.le fun t ht => ?_
      change L.edge l (τ t) = Q.edge f₂ t
      rw [(hel _ ⟨c1.symm.trans_le (c3.monotoneOn hI0 ht ht.1),
        (c3.monotoneOn ht hI1 ht.2).trans_eq c2⟩).2, (hfe _ ht).2.2]
  · simp only [notMem_compl_iff] at hn ⊢
    by_cases hie : i = e
    · subst hie
      have h1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha', hab.le.trans hb'⟩
      have h2 := hn a ⟨le_rfl, hab.le⟩
      rw [hel' a h1, hray (hrr h1)] at h2
      refine .inr (.inr fun t ht => ?_)
      have h3 : t ∈ Icc (0 : ℝ) 1 := ⟨ha'.trans ht.1, ht.2⟩
      rw [hel' t h3, hray (hrr h3)]
      exact ⟨h2.1.trans_le (mul_le_mul_of_nonneg_left ht.1 hr.1.le), lt_of_le_of_lt
        (mul_le_of_le_one_right hr.1.le ht.2) hrM⟩
    by_cases hil : i = l
    · subst hil
      exact .inr (.inl fun t ht => (hel t ⟨ht.1, ht.2.trans hb'⟩).2 ▸ hrim (hfr _))
    · exact .inl (htr i hie hil a b ha' hab hb' hn)
  · simp only [notMem_compl_iff] at hn ⊢
    rcases hf i with rfl | rfl | rfl
    · have h1 : b ∈ Icc (0 : ℝ) 1 := ⟨ha'.trans hab.le, hb'⟩
      have h2 := hn b ⟨hab.le, le_rfl⟩
      rw [(hfe b h1).1, hray (haI b h1)] at h2
      refine .inr (.inl fun t ht => ?_)
      have h3 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hb'⟩
      rw [(hfe t h3).1, hray (haI t h3)]
      exact ⟨hmr.trans_le (ha t h3).1, (a3.monotoneOn h3 h1 ht.2).trans_lt h2.2⟩
    · have h1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha', hab.le.trans hb'⟩
      have h2 := hn a ⟨le_rfl, hab.le⟩
      rw [(hfe a h1).2.1, hray (hbI a h1)] at h2
      refine .inr (.inr fun t ht => ?_)
      have h3 : t ∈ Icc (0 : ℝ) 1 := ⟨ha'.trans ht.1, ht.2⟩
      rw [(hfe t h3).2.1, hray (hbI t h3)]
      exact ⟨h2.1.trans_le (b3.monotoneOn h1 h3 ht.1), (hb t h3).2.trans_lt hrM⟩
    · exact .inr (.inl fun t ht => (hfe t ⟨ht.1, ht.2.trans hb'⟩).2.2 ▸ hrim (hfr _))

end Published5.StringNet

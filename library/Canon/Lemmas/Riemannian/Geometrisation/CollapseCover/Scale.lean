/-
Covers without four common points of a collapsed space with a scale function.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CollapseCover.Spheres

/-!
# Collapse gives a cover without four common points

On a compact metric space let `r` be a positive scale that varies slowly, and `μ` a finite measure
that has density at least `c` in dimension three at small radii, is doubling at the scale `r` and
gives balls of that scale little mass relative to `r ^ 3`.  Then there is a finite open cover, each
member in a ball of twice the scale about its centre, no four members of which meet, and a chosen
closed ball of the scale lies in one member and misses all others.  On a collapsing 3-manifold this
replaces the map to the nerve.

Route: centres of a maximal separated family, whose multiplicity is bounded by doubling; small
content from small measure; three rounds of spheres.

## Main results

* `CollapseCover.exists_cover_of_scale`: the cover.
* `CollapseCover.exists_connected_refinement`: members other than the chosen one made connected.
-/

open Set Metric MeasureTheory

namespace CollapseCover

variable {X : Type*} [PseudoMetricSpace X]

/-- A maximal separated family at the scale `r` through a given point covers. -/
theorem exists_centres [CompactSpace X] (r : X → ℝ) (hr : ∀ y, 0 < r y)
    (hlip : ∀ y z, |r y - r z| ≤ dist y z / 16) (x₀ : X) :
    ∃ (n : ℕ) (x : Fin (n + 1) → X), x 0 = x₀ ∧ (∀ y, ∃ i, y ∈ ball (x i) (r (x i))) ∧
      Pairwise fun i j => (r (x i) + r (x j)) / 4 ≤ dist (x i) (x j) := by
  classical
  have hcont : Continuous r := (LipschitzWith.of_dist_le_mul (K := 1 / 16) fun y z => by
    rw [Real.dist_eq]
    exact (hlip y z).trans_eq (by push_cast; ring)).continuous
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn ⟨x₀, mem_univ _⟩ hcont.continuousOn
  have hmin : ∀ y, r z ≤ r y := fun y => hz (mem_univ y)
  obtain ⟨T, -, hT, hTcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := X)) (div_pos (hr z) (by norm_num : (0:ℝ) < 8))
  choose near hnearT hnear using fun y => mem_iUnion₂.1 (hTcov (mem_univ y))
  let P : Finset X → Prop := fun S =>
    x₀ ∈ S ∧ (S : Set X).Pairwise fun a b => (r a + r b) / 4 ≤ dist a b
  have hbound : ∀ S, P S → S.card ≤ hT.toFinset.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn near (fun y _ => hT.mem_toFinset.2 (hnearT y))
      fun a ha b hb hab => by_contra fun hne => ?_
    have h1 : (r a + r b) / 4 ≤ dist a b := hS.2 ha hb hne
    have h2 : dist a (near a) < r z / 8 := hnear a
    have h3 : dist b (near b) < r z / 8 := hnear b
    rw [← hab] at h3
    linarith [dist_triangle_right a b (near a), hmin a, hmin b, hr z]
  obtain ⟨S, hS, hScard⟩ : ∃ S, P S ∧ ∀ S', P S' → S'.card ≤ S.card := by
    have hne : ((Finset.range (hT.toFinset.card + 1)).filter
        fun m => ∃ S, P S ∧ S.card = m).Nonempty :=
      ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le (hbound {x₀} ⟨by simp, by simp⟩)), {x₀}, ⟨by simp, by simp⟩, rfl⟩⟩
    obtain ⟨-, S, hS, hm⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    exact ⟨S, hS, fun S' hS' => hm ▸ Finset.le_max' _ _ (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hbound S' hS')), S', hS', rfl⟩)⟩
  have hcov : ∀ y, ∃ a ∈ S, dist y a < r a := by
    intro y
    by_cases hyS : y ∈ S
    · exact ⟨y, hyS, by rw [dist_self]; exact hr y⟩
    by_contra! hy
    have hP : P (insert y S) := by
      refine ⟨Finset.mem_insert_of_mem hS.1, ?_⟩
      rw [Finset.coe_insert]
      refine hS.2.insert fun b hb _ => ?_
      have h1 := hy b hb
      have h2 := (abs_le.1 (hlip y b)).2
      constructor <;> linarith [dist_comm y b, hr b]
    have h := hScard _ hP
    rw [Finset.card_insert_of_notMem hyS] at h
    omega
  let e := (S.erase x₀).equivFin.symm
  refine ⟨(S.erase x₀).card, Fin.cons x₀ fun i => (e i : X), Fin.cons_zero _ _, fun y => ?_,
    fun i j hij => ?_⟩
  · obtain ⟨a, ha, hya⟩ := hcov y
    by_cases h : a = x₀
    · exact ⟨0, by rw [Fin.cons_zero]; exact h ▸ hya⟩
    · refine ⟨(e.symm ⟨a, Finset.mem_erase.2 ⟨h, ha⟩⟩).succ, ?_⟩
      rw [Fin.cons_succ, e.apply_symm_apply]
      exact hya
  · have hmem : ∀ i, (Fin.cons x₀ fun i => (e i : X) : Fin _ → X) i ∈ S := fun i => by
      cases i using Fin.cases with
      | zero => exact hS.1
      | succ i => exact Finset.mem_of_mem_erase (e i).2
    refine hS.2 (hmem i) (hmem j) fun heq => hij ?_
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd heq.symm (by simpa using (Finset.mem_erase.1 (e j).2).1)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd heq (by simpa using (Finset.mem_erase.1 (e i).2).1)
      | succ j => simpa using e.injective (Subtype.ext (by simpa using heq))

/-- **Collapse gives a cover without four common points**, with a chosen ball in one member. -/
theorem exists_cover_of_scale [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (r : X → ℝ) (hr : ∀ y, 0 < r y)
    (hlip : ∀ y z, |r y - r z| ≤ dist y z / 16) {C c δ : ℝ} (hc : 0 < c)
    (hdens : ∀ y, ∀ ε > 0, ∃ ρ ∈ Ioc 0 ε, c * ρ ^ 3 ≤ μ.real (closedBall y ρ))
    (hdouble : ∀ y, μ.real (closedBall y (20 * r y)) ≤ C * μ.real (ball y (r y / 4)))
    (hthin : ∀ y, μ.real (closedBall y (3 * r y)) ≤ δ * r y ^ 3) (hδ : 4096 * C ^ 3 * δ < c)
    (x₀ : X) :
    ∃ (n : ℕ) (U : Fin (n + 1) → Set X) (x : Fin (n + 1) → X), x 0 = x₀ ∧ (∀ i, IsOpen (U i)) ∧
      (∀ y, ∃ i, y ∈ U i) ∧ (∀ i, U i ⊆ ball (x i) (2 * r (x i))) ∧
      closedBall x₀ (r x₀) ⊆ U 0 ∧ (∀ i ≠ 0, Disjoint (U i) (closedBall x₀ (r x₀))) ∧
      ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅ := by
  classical
  obtain ⟨N, x, hx0, hcov, hsep⟩ := exists_centres r hr hlip x₀
  have hball : ∀ y, 0 < μ.real (ball y (r y / 4)) := fun y => by
    obtain ⟨ρ, hρ, h⟩ := hdens y (r y / 8) (by have := hr y; positivity)
    exact (mul_pos hc (pow_pos hρ.1 3)).trans_le (h.trans (measureReal_mono
      (closedBall_subset_ball (by linarith [hρ.2, hr y]))))
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    (measureReal_nonneg.trans (hdouble x₀)) (hball x₀)
  have hδ₀ : 0 ≤ δ :=
    nonneg_of_mul_nonneg_left (measureReal_nonneg.trans (hthin x₀)) (pow_pos (hr x₀) 3)
  let nb : Fin (N + 1) → Finset (Fin (N + 1)) := fun i => Finset.univ.filter fun j =>
    dist (x i) (x j) ≤ 2 * r (x i) + 2 * r (x j)
  have hnb : ∀ i, ∀ j ∈ nb i,
      dist (x i) (x j) ≤ 2 * r (x i) + 2 * r (x j) ∧ 7 * r (x j) ≤ 9 * r (x i) ∧
        7 * r (x i) ≤ 9 * r (x j) := fun i j hj => by
    have h := (Finset.mem_filter.1 hj).2
    have := abs_le.1 (hlip (x i) (x j))
    exact ⟨h, by linarith, by linarith⟩
  have hcard : ∀ i, ((nb i).card : ℝ) ≤ C := by
    intro i
    set A := μ.real (closedBall (x i) (7 * r (x i)))
    have hsum : ∑ j ∈ nb i, μ.real (ball (x j) (r (x j) / 4)) ≤ A := by
      rw [← measureReal_biUnion_finset (f := fun j => ball (x j) (r (x j) / 4))
        (fun j _ l _ hjl => ball_disjoint_ball (by linarith [hsep hjl]))
        fun j _ => isOpen_ball.measurableSet]
      refine measureReal_mono (iUnion₂_subset fun j hj y hy => ?_)
      obtain ⟨h, h', -⟩ := hnb i j hj
      exact mem_closedBall.2 (by
        linarith [mem_ball.1 hy, dist_triangle y (x j) (x i), dist_comm (x i) (x j), hr (x i)])
    have hterm : ∀ j ∈ nb i, A ≤ C * μ.real (ball (x j) (r (x j) / 4)) := fun j hj =>
      (measureReal_mono fun y hy => by
        obtain ⟨h, -, h''⟩ := hnb i j hj
        exact mem_closedBall.2 (by
          linarith [mem_closedBall.1 hy, dist_triangle y (x i) (x j), hr (x j)])).trans
        (hdouble (x j))
    have hA : 0 < A := (hball (x i)).trans_le (measureReal_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr (x i)]))))
    refine le_of_mul_le_mul_right ?_ hA
    calc ((nb i).card : ℝ) * A = ∑ _j ∈ nb i, A := by simp
      _ ≤ ∑ j ∈ nb i, C * μ.real (ball (x j) (r (x j) / 4)) := Finset.sum_le_sum hterm
      _ ≤ C * A := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hC
  have hcont : ∀ i, HasContent 3 (closedBall (x i) (2 * r (x i)))
      (64 * δ / c * r (x i) ^ 3) := fun i => by
    refine (hasContent_of_measure (t := closedBall (x i) (3 * r (x i))) hc
      isClosed_closedBall.isCompact (fun y _ => hdens y _ (hr (x i))) fun y hy =>
        closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hy])).mono subset_rfl ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    norm_num1
    linarith [hthin (x i)]
  have hsmall : 64 * (⌊C⌋₊ : ℝ) ^ 3 * (64 * δ / c) < 1 :=
    calc 64 * (⌊C⌋₊ : ℝ) ^ 3 * (64 * δ / c) ≤ 64 * C ^ 3 * (64 * δ / c) := by
          gcongr
          exact Nat.floor_le hC
      _ = 4096 * C ^ 3 * δ / c := by ring
      _ < 1 := (div_lt_one hc).2 hδ
  obtain ⟨V, hVo, hVcov, hVball, hVdisj, hV0, hVmiss⟩ := exists_three_families x (fun i => r (x i))
    nb (D := ⌊C⌋₊) (a := 64 * δ / c) (by positivity) hsmall (fun i => hr _) hcov
    (fun i j ⟨y, hy, hy'⟩ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      linarith [mem_closedBall.1 hy, mem_closedBall.1 hy', dist_triangle_left (x i) (x j) y]⟩)
    (fun i => Nat.le_floor (hcard i))
    (fun i j hj => by linarith [(hnb i j hj).2.1, hr (x i)]) hcont
  let e : Fin 3 × Fin (N + 1) ≃ Fin (3 * (N + 1)) := finProdFinEquiv
  let f : Fin (3 * N + 2 + 1) → Fin 3 × Fin (N + 1) := e.symm ∘ Fin.cast (by omega)
  have hf : f.Injective := e.symm.injective.comp (Fin.cast_injective _)
  have hf0 : f 0 = (0, 0) := by
    refine e.injective ?_
    simp [f, e, finProdFinEquiv]
  have hsurj : ∀ p, ∃ i, f i = p := fun p => ⟨Fin.cast (by omega) (e p), by simp [f]⟩
  subst hx0
  refine ⟨3 * N + 2, fun i => V (f i).1 (f i).2, fun i => x (f i).2, by simp only [hf0],
    fun i => hVo _ _, fun y => ?_, fun i => hVball _ _,
    by simp only [hf0]; exact hV0,
    fun i hi => hVmiss _ _ ?_, fun a b p q hba hpb hqp => ?_⟩
  · obtain ⟨l, i, h⟩ := hVcov y
    obtain ⟨j, hj⟩ := hsurj (l, i)
    exact ⟨j, by simp only [hj]; exact h⟩
  · rw [Prod.mk.eta, ← hf0]
    exact hf.ne hi
  · refine eq_empty_of_forall_notMem fun y ⟨⟨⟨ha, hb⟩, hp⟩, hq⟩ => ?_
    let g : Fin 4 → Fin (3 * N + 2 + 1) := ![a, b, p, q]
    have hg : ∀ u, y ∈ V (f (g u)).1 (f (g u)).2 := by
      intro u; fin_cases u; exacts [ha, hb, hp, hq]
    obtain ⟨u, v, huv, hl⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun u => (f (g u)).1) (by simp)
    have hne : (f (g u)).2 ≠ (f (g v)).2 := fun h => by
      have : g u = g v := hf (Prod.ext hl h)
      have hanti : StrictAnti g := Fin.strictAnti_iff_succ_lt.2 fun u => by
        fin_cases u <;> simpa [g]
      exact huv (hanti.injective this)
    exact disjoint_left.1 (hVdisj _ hne) (hg u) (hl ▸ hg v)

/-- In a compact locally connected space the members of such a cover other than the chosen one can
be taken connected. -/
theorem exists_connected_refinement {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [LocallyConnectedSpace Y] {n : ℕ} (U : Fin (n + 1) → Set Y) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i)
    (four : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅) :
    ∃ (m : ℕ) (W : Fin (m + 1) → Set Y) (idx : Fin (m + 1) → Fin (n + 1)),
      (∀ j, IsOpen (W j)) ∧ (∀ y, ∃ j, y ∈ W j) ∧ (∀ j, W j ⊆ U (idx j)) ∧ W 0 = U 0 ∧
      (∀ j ≠ 0, IsPreconnected (W j) ∧ idx j ≠ 0) ∧
      ∀ a b c d, b < a → c < b → d < c → W a ∩ W b ∩ W c ∩ W d = ∅ := by
  classical
  let P : Option {p : Fin (n + 1) × Y // p.1 ≠ 0 ∧ p.2 ∈ U p.1} → Set Y
    | none => U 0
    | some p => connectedComponentIn (U p.1.1) p.1.2
  have hPo : ∀ o, IsOpen (P o) := fun o => by
    cases o with
    | none => exact hU 0
    | some p => exact (hU _).connectedComponentIn
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover P hPo fun y _ => by
    obtain ⟨i, hi⟩ := hcov y
    by_cases h : i = 0
    · exact mem_iUnion.2 ⟨none, show y ∈ U 0 from h ▸ hi⟩
    · exact mem_iUnion.2 ⟨some ⟨(i, y), h, hi⟩, mem_connectedComponentIn hi⟩
  let Q : Finset (Fin (n + 1) × Set Y) :=
    F.eraseNone.image
      fun p => (p.1.1, connectedComponentIn (U p.1.1) p.1.2)
  have hQ : ∀ q ∈ Q, q.1 ≠ 0 ∧ ∃ y, q.2 = connectedComponentIn (U q.1) y := fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨p.2.1, _, rfl⟩
  let e := Q.equivFin.symm
  let idx : Fin (Q.card + 1) → Fin (n + 1) := Fin.cons 0 fun j => (e j).1.1
  let W : Fin (Q.card + 1) → Set Y := Fin.cons (U 0) fun j => (e j).1.2
  have hW : ∀ j ≠ 0, idx j ≠ 0 ∧ ∃ y, W j = connectedComponentIn (U (idx j)) y := fun j hj => by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    simpa [W, idx] using hQ _ (e j).2
  have hsub : ∀ j, W j ⊆ U (idx j) := fun j => by
    by_cases hj : j = 0
    · simp [hj, W, idx]
    · obtain ⟨y, hy⟩ := (hW j hj).2
      exact hy ▸ connectedComponentIn_subset _ _
  refine ⟨Q.card, W, idx, fun j => ?_, fun y => ?_, hsub, Fin.cons_zero _ _,
    fun j hj => ⟨?_, (hW j hj).1⟩, fun a b p q hba hpb hqp => ?_⟩
  · by_cases hj : j = 0
    · simpa [hj, W] using hU 0
    · obtain ⟨y, hy⟩ := (hW j hj).2
      exact hy ▸ (hU _).connectedComponentIn
  · obtain ⟨o, ho, hy⟩ := mem_iUnion₂.1 (hF (mem_univ y))
    cases o with
    | none => exact ⟨0, by simpa [W] using hy⟩
    | some p =>
      have hmem : (p.1.1, connectedComponentIn (U p.1.1) p.1.2) ∈ Q :=
        Finset.mem_image_of_mem _ (Finset.mem_eraseNone.2 ho)
      exact ⟨(e.symm ⟨_, hmem⟩).succ, by
        simp only [W, Fin.cons_succ, e.apply_symm_apply]; exact hy⟩
  · obtain ⟨y, hy⟩ := (hW j hj).2
    exact hy ▸ isPreconnected_connectedComponentIn
  · refine eq_empty_of_forall_notMem fun y ⟨⟨⟨ha, hb⟩, hp⟩, hq⟩ => ?_
    have hinj : ∀ u v, y ∈ W u → y ∈ W v → idx u = idx v → u = v := by
      intro u v hu hv h
      by_cases hu0 : u = 0
      · by_cases hv0 : v = 0
        · rw [hu0, hv0]
        · exact absurd (h.symm.trans (by simp [hu0, idx])) (hW v hv0).1
      have hv0 : v ≠ 0 := fun hv0 => (hW u hu0).1 (h.trans (by simp [hv0, idx]))
      have hWuv : W u = W v := by
        obtain ⟨z, hz⟩ := (hW u hu0).2
        obtain ⟨z', hz'⟩ := (hW v hv0).2
        rw [hz] at hu
        rw [hz'] at hv
        rw [hz, hz', connectedComponentIn_eq hu, connectedComponentIn_eq hv, h]
      obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.2 hu0
      obtain ⟨v, rfl⟩ := Fin.exists_succ_eq.2 hv0
      simp only [idx, W, Fin.cons_succ] at h hWuv
      rw [e.injective (Subtype.ext (Prod.ext h hWuv))]
    -- sort the four distinct indices
    let g : Fin 4 → Fin (Q.card + 1) := ![a, b, p, q]
    have hg : ∀ u, y ∈ W (g u) := by intro u; fin_cases u; exacts [ha, hb, hp, hq]
    have hanti : StrictAnti g := Fin.strictAnti_iff_succ_lt.2 fun u => by
      fin_cases u <;> simpa [g]
    let T := Finset.univ.image (idx ∘ g)
    have hT : T.card = 4 := (Finset.card_image_of_injective _ fun u v huv =>
      hanti.injective (hinj _ _ (hg u) (hg v) huv)).trans (by simp)
    let s := T.orderEmbOfFin hT
    have hs : ∀ u, y ∈ U (s u) := fun u => by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (T.orderEmbOfFin_mem hT u)
      exact hv ▸ hsub _ (hg v)
    refine (four (s 3) (s 2) (s 1) (s 0) (s.strictMono ?_) (s.strictMono ?_)
      (s.strictMono ?_)).subset ⟨⟨⟨hs 3, hs 2⟩, hs 1⟩, hs 0⟩ <;> decide

end CollapseCover

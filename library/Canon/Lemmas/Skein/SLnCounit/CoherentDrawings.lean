/-
Drawings of webs which agree outside a set.
-/
import Canon.Lemmas.Skein.SLnCounit.Choices
import Canon.Lemmas.Skein.SLnCounit.PreparedReadings

/-!
# Coherent drawings

Finitely many webs of the half-plane which agree outside a closed set have drawings of webs, near
readings which are joined to presenting readings, that agree outside the set with their choices.
Inside the set a drawing has the framed points of its web away from the vertices and end points,
and everywhere if the web is straight near those in the set; at the ends in the set it has the
given framing, and the principal angles for the upward directions of that framing.

## Main definitions

* `Skein.SLnCounit.upOf`: the upward direction chosen at a vertex with a given framing.

## Main results

* `Skein.SLnCounit.exists_coherent_drawings`: the drawings.
-/

open scoped Manifold ContDiff Topology
open Set Filter RibbonGraphB

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ}

/-- The upward direction at a vertex with the framing `ν`. -/
def upOf (ν : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if ν.1 = 0 ∧ ν.2.1 = 0 then (0, 1, 1) else (0, 0, 1)

/-- It has positive height and is transversal to a framing that is not zero. -/
theorem upOf_spec {ν : ℝ × ℝ × ℝ} (hν : ν ≠ 0) :
    0 < (upOf ν).2.2 ∧ cross (upOf ν) ν ≠ 0 := by
  unfold upOf
  split_ifs with h
  · refine ⟨one_pos, fun h0 => hν (Prod.ext h.1 (Prod.ext h.2 ?_))⟩
    have := congrArg Prod.fst h0
    simp [cross, h.2] at this
    exact this
  · refine ⟨one_pos, fun h0 => h ⟨?_, ?_⟩⟩
    · have := congrArg (fun p => p.2.1) h0
      simpa [cross] using this
    · have := congrArg Prod.fst h0
      simpa [cross] using this

variable [NeZero n]

/-- The upward directions at the vertices by their framings fit. -/
theorem isUp_upOf {N : Net n} {D : Drawing N} (hD : D.IsGood) :
    IsUp D fun v => upOf (vertexFrame D v) := fun v =>
  upOf_spec ((hD.embedded.edge_independent _ _ (endTime_mem_unit (N.legEquiv v 0).1.2)).ne_zero 1)

/-- Matched ends of two readings straightened alike have the same end pieces and choices. -/
theorem straightened_end_eq {N N' : Net n} {γ : Reading N} {γ' : Reading N'}
    {H H' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {h : Fin N.edges → ℝ → ℝ × ℝ × ℝ}
    {h' : Fin N'.edges → ℝ → ℝ × ℝ × ℝ} {τ δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hD : (γ.straightened H h τ δ).IsGood) (hD' : (γ'.straightened H' h' τ δ).IsGood)
    {x : Fin N.edges × Bool} {y : Fin N'.edges × Bool} (hpos : γ'.pos y = γ.pos x)
    (htilt : γ'.endTilt τ y = γ.endTilt τ x) (hH : H' (γ.pos x) = H (γ.pos x))
    (hiff : (∃ i, N.attach x = .inl i) ↔ ∃ i', N'.attach y = .inl i') :
    (γ'.straightened H' h' τ δ).reading.pos y = (γ.straightened H h τ δ).reading.pos x ∧
      (γ'.straightened H' h' τ δ).away y = (γ.straightened H h τ δ).away x ∧
      (γ'.straightened H' h' τ δ).reading.frame y = (γ.straightened H h τ δ).reading.frame x ∧
      (∀ i, N.attach x = .inl i → ∃ i', N'.attach y = .inl i') ∧
      ∀ v, N.attach x = .inr v → ∃ w, N'.attach y = .inr w ∧
        upOf (vertexFrame (γ'.straightened H' h' τ δ) w) =
          upOf (vertexFrame (γ.straightened H h τ δ) v) ∧
        (principalChoice (γ'.straightened H' h' τ δ)
            fun w => upOf (vertexFrame (γ'.straightened H' h' τ δ) w)).angle y =
          (principalChoice (γ.straightened H h τ δ)
            fun v => upOf (vertexFrame (γ.straightened H h τ δ) v)).angle x := by
  obtain ⟨p1, p2, p3⟩ :=
    Reading.straightened_end (γ := γ) (H := H) (h := h) (τ := τ) hδ hδ' x
  obtain ⟨q1, q2, q3⟩ :=
    Reading.straightened_end (γ := γ') (H := H') (h := h') (τ := τ) hδ hδ' y
  have e3 : (γ'.straightened H' h' τ δ).reading.frame y =
      (γ.straightened H h τ δ).reading.frame x := by rw [q3, p3, hpos, hH]
  have e2 : (γ'.straightened H' h' τ δ).away y = (γ.straightened H h τ δ).away x := by
    rw [q2, p2, htilt]
  refine ⟨by rw [q1, p1, hpos], e2, e3, fun i hi => hiff.1 ⟨i, hi⟩, fun v hv => ?_⟩
  cases hy : N'.attach y with
  | inl i' =>
    obtain ⟨i, hi⟩ := hiff.2 ⟨i', hy⟩
    rw [hv] at hi
    cases hi
  | inr w =>
    have hfr : vertexFrame (γ'.straightened H' h' τ δ) w =
        vertexFrame (γ.straightened H h τ δ) v := by
      rw [← (pos_eq_vertexPos hD'.placed hy).2, ← (pos_eq_vertexPos hD.placed hv).2, e3]
    refine ⟨w, rfl, by rw [hfr], ?_⟩
    rw [principalChoice_angle _ _ hy, principalChoice_angle _ _ hv, e2, e3, hfr]

/-- **Coherent drawings.** -/
theorem exists_coherent_drawings {ι : Type*} [Finite ι]
    {W : ι → FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} {B : Set (ℝ × ℝ × ℝ)} (hB : IsClosed B)
    (hW : ∀ i j, (W i).AgreeOutside (cubeCoord ⁻¹' B) (W j))
    {G : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ∀ i, IsInsideFraming B (W i) (G i))
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hfr : ∀ i, ∀ z ∈ cubeFrames (W i), z.1 ∈ frontier B → z.1 ∈ O)
    (hGO : ∀ i j, EqOn (G i) (G j) O) {N : ι → Net n} {γ : ∀ i, Reading (N i)}
    {σ : ∀ i, Fin (N i).ends → Fin n} (hγ : ∀ i, (γ i).Presents (σ i) (W i))
    {μ : ∀ i, Reading (N i) → ℝ} (hμ : ∀ i (δ : Reading (N i)), δ.IsWeb → 0 < μ i δ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (D : ∀ i, Drawing (N i)) (C : ∀ i, Choice (N i)),
      (∀ i, ∃ Γ : ℝ → Reading (N i), Reading.IsContinuousFamily Γ (Icc 0 1) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, (Γ u).IsWeb) ∧ Γ 0 = γ i ∧ (Γ 1).Near (μ i (Γ 1)) (D i) ∧
        (D i).IsGood ∧ (C i).IsAdapted (D i) ∧
        ∀ x, (D i).reading.pos x = (γ i).pos x) ∧
      (∀ i j, (D i).AgreesOutside B (C i) (D j) (C j)) ∧
      (∀ i z, z.1 ∈ B → (∀ p ∈ specialPoints (W i), p ∈ B → ρ ≤ dist z.1 p) →
        (z ∈ (D i).reading.framedPoints ↔ z ∈ cubeFrames (W i))) ∧
      (∀ i, (∀ x, (γ i).pos x ∈ B → ∀ᶠ u in 𝓝[Icc 0 1] 0,
          cross ((γ i).edge x.1 (intoTime x.2 u) - (γ i).pos x) ((γ i).away x) = 0) →
        ∀ z, z.1 ∈ B → (z ∈ (D i).reading.framedPoints ↔ z ∈ cubeFrames (W i))) ∧
      ∀ i x, (γ i).pos x ∈ B → (D i).reading.frame x = G i ((γ i).pos x) ∧
        ∀ c, (N i).attach x = .inr c → (C i).up c = upOf (G i ((γ i).pos x)) ∧
          (C i).angle x = Complex.arg
            ⟨(chartCoord ((C i).up c) ((D i).reading.frame x) ((D i).away x)).1,
              (chartCoord ((C i).up c) ((D i).reading.frame x) ((D i).away x)).2.1⟩ := by
  classical
  have hw : ∀ i, (γ i).IsWeb := fun i => (hγ i).isWeb
  obtain ⟨H, hHout, hHin, hH⟩ := exists_framingFields hB hW hG hO hfr hGO hγ
  choose Γ δr hΓc hΓw hΓ0 hΓ1 htimed hsedge hloop hfl hfe hpos hmem hline using fun i =>
    (hw i).exists_family_prepared (fun j => (hγ i).contDiffOn_edge j) (hH i).1
      fun x => ⟨((hH i).2 x).2.1, ((hH i).2 x).2.2⟩
  have hwr : ∀ i, (δr i).IsWeb := fun i => hΓ1 i ▸ hΓw i 1 ⟨zero_le_one, le_rfl⟩
  have hext : ∀ i (j : Fin (N i).edges), ∃ g : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ g ∧
      EqOn g ((δr i).edge j) (Icc 0 1) := fun i j => by
    have h := hsedge i j
    obtain ⟨g₁, hg₁, e₁⟩ := Clasper.exists_contDiff_eqOn_Icc zero_lt_one
      ((contDiff_fst (𝕜 := ℝ)).comp_contDiffOn h)
    obtain ⟨g₂, hg₂, e₂⟩ := Clasper.exists_contDiff_eqOn_Icc zero_lt_one
      (((contDiff_fst (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).comp_contDiffOn
        h)
    obtain ⟨g₃, hg₃, e₃⟩ := Clasper.exists_contDiff_eqOn_Icc zero_lt_one
      (((contDiff_snd (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))).comp_contDiffOn
        h)
    exact ⟨fun t => (g₁ t, g₂ t, g₃ t), hg₁.prodMk (hg₂.prodMk hg₃),
      fun t ht => Prod.ext (e₁ ht) (Prod.ext (e₂ ht) (e₃ ht))⟩
  choose h hh hhγ using hext
  -- what the readings have in common
  have hsub : ∀ i j, ∀ z ∈ (δr i).framedPoints, z.1 ∉ B → z ∈ (δr j).framedPoints := by
    intro i j z hz hn
    obtain ⟨w, hwm, he, hs⟩ := (hmem i z).1 hz
    rw [hHout i j _ (he ▸ hn)] at hs
    refine (hmem j z).2 ⟨w, ?_, he, hs⟩
    rw [(hγ j).framedPoints_eq]
    exact cubeFrames_subset_of_agreeOutside (hW i j) ((hγ i).framedPoints_eq ▸ hwm) (he ▸ hn)
  have hinside : ∀ i z, z.1 ∈ B → (z ∈ (δr i).framedPoints ↔ z ∈ cubeFrames (W i)) := by
    intro i z hz
    rw [← (hγ i).framedPoints_eq, hmem]
    constructor
    · rintro ⟨w, hwm, he, hs⟩
      rw [← he] at hz
      rw [hHin i _ hz] at hs
      have hs' := ((hG i).mem_frames w ((hγ i).framedPoints_eq ▸ hwm) hz).trans hs
      rcases hwm with hwm | hwm <;> obtain ⟨k, t, ht, hp, hf⟩ := mem_iUnion.1 hwm
      exacts [Or.inl (mem_iUnion.2 ⟨k, t, ht, he ▸ hp, hf.trans hs'⟩),
        Or.inr (mem_iUnion.2 ⟨k, t, ht, he ▸ hp, hf.trans hs'⟩)]
    · intro hzm
      refine ⟨z, hzm, rfl, ?_⟩
      rw [hHin i _ hz]
      exact ((hG i).mem_frames z ((hγ i).framedPoints_eq ▸ hzm) hz).symm
  have hspec : ∀ i x, (δr i).pos x ∈ specialPoints (W i) := fun i x => by
    rw [(hγ i).specialPoints_eq, hpos]
    exact mem_range_self x
  have hgerm : ∀ i j x, ∃ ε > (0 : ℝ), (δr i).pos x ∉ B → ∃ y, y.2 = x.2 ∧
      (δr j).pos y = (δr i).pos x ∧
      ((∃ k, (N i).attach x = .inl k) ↔ ∃ k', (N j).attach y = .inl k') ∧
      (∀ τ, (δr j).endTilt τ y = (δr i).endTilt τ x) ∧
      ∀ u, 0 ≤ u → u < ε → (δr j).edge y.1 (intoTime y.2 u) = (δr i).edge x.1 (intoTime x.2 u) := by
    intro i j x
    by_cases hx : (δr i).pos x ∈ B
    · exact ⟨1, one_pos, fun h' => absurd hx h'⟩
    have hp : ∃ y, (δr j).pos y = (δr i).pos x := by
      have := specialPoints_subset_of_agreeOutside (hW i j) (hspec i x) hx
      rw [(hγ j).specialPoints_eq] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, (hpos j y).trans hy⟩
    obtain ⟨y, hside, hy, haway, hiff, hev⟩ := Reading.exists_germ (hwr i) (hwr j) (htimed i)
      (htimed j) hB (hsub i j) hx hp
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    refine ⟨min e 1, lt_min he one_pos, fun _ => ⟨y, hside, hy, hiff, fun τ => ?_,
      fun u hu hu' => hball (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu]
        exact hu'.trans_le (min_le_left _ _)) ⟨hu, hu'.le.trans (min_le_right _ _)⟩⟩⟩
    have hd : (δr j).endDir y = (δr i).endDir x := by
      rw [← (htimed i).away_eq, ← (htimed j).away_eq, haway]
    cases hxi : (N i).attach x with
    | inl k =>
      obtain ⟨k', hk'⟩ := hiff.1 ⟨k, hxi⟩
      simp [Reading.endTilt, hxi, hk', hd]
    | inr v =>
      cases hyj : (N j).attach y with
      | inl k' =>
        obtain ⟨k, hk⟩ := hiff.2 ⟨k', hyj⟩
        rw [hxi] at hk
        cases hk
      | inr w => simp [Reading.endTilt, hxi, hyj, hd]
  choose εg hεg hgerm using hgerm
  have hstr : ∀ i x, ∃ ε > (0 : ℝ), (δr i).pos x ∈ B →
      (∀ x, (γ i).pos x ∈ B → ∀ᶠ u in 𝓝[Icc 0 1] 0,
        cross ((γ i).edge x.1 (intoTime x.2 u) - (γ i).pos x) ((γ i).away x) = 0) →
      ∀ u, 0 ≤ u → u < ε →
        (δr i).edge x.1 (intoTime x.2 u) = (δr i).pos x + u • (δr i).endDir x := by
    intro i x
    by_cases hc : (δr i).pos x ∈ B ∧ ∀ x, (γ i).pos x ∈ B → ∀ᶠ u in 𝓝[Icc 0 1] 0,
        cross ((γ i).edge x.1 (intoTime x.2 u) - (γ i).pos x) ((γ i).away x) = 0
    · obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
        (hline i x (hc.2 x (hpos i x ▸ hc.1))))
      exact ⟨min e 1, lt_min he one_pos, fun _ _ u hu hu' => hball (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu]
        exact hu'.trans_le (min_le_left _ _)) ⟨hu, hu'.le.trans (min_le_right _ _)⟩⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose εs hεs hstr using hstr
  -- the drawings
  choose m hm hmgood using fun i => (hwr i).exists_pos_forall_isGood
  have hnear := fun i => Reading.eventually_straightened (hwr i) (htimed i)
    (fun k => by rw [hloop i]; exact (hγ i).contDiff_loop k) (hh i) (hhγ i)
    (fun z hz => by
      obtain ⟨w, hwm, he, -⟩ := (hmem i z).1 hz
      exact he ▸ ((hH i).1 w hwm).1) (hfl i) (hfe i) (lt_min (hμ i _ (hwr i)) (hm i))
  obtain ⟨τ, hτ, hτ0⟩ :=
    ((eventually_all.2 hnear).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  set U : ∀ i, Fin (N i).edges × Bool → Set (ℝ × ℝ × ℝ) := fun i x =>
    (if (δr i).pos x ∈ B then interior B else Bᶜ) ∩ Metric.ball ((δr i).pos x) ρ with hU
  have hUn : ∀ i x, U i x ∈ 𝓝 ((δr i).pos x) := fun i x => by
    refine inter_mem ?_ (Metric.ball_mem_nhds _ hρ)
    split_ifs with hx
    · exact isOpen_interior.mem_nhds (by_contra fun h' =>
        (hG i).notMem_frontier _ (hspec i x) ⟨subset_closure hx, h'⟩)
    · exact hB.isOpen_compl.mem_nhds hx
  have hmarg : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (δr i).IsMargin (H i) (h i) τ δ (U i) := fun i =>
    Reading.eventually_isMargin (hwr i) (hhγ i) (hUn i)
      (fun x => by rw [hpos i]; exact ((hH i).2 x).1) τ
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ i j x, 2 * δ < εg i j x) ∧ ∀ i x, 2 * δ < εs i x := by
    have key : ∀ e : ℝ, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < e := fun e he =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (half_pos he)) fun δ hδ => by
        show 2 * δ < e
        linarith [hδ.2]
    exact (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun x =>
      key _ (hεg i j x)).and (eventually_all.2 fun i => eventually_all.2 fun x => key _ (hεs i x))
  obtain ⟨δ, ⟨hδn, hδm⟩, hδg, hδs⟩ :=
    (((eventually_all.2 hτ).and (eventually_all.2 hmarg)).and hsmall).exists
  set D : ∀ i, Drawing (N i) := fun i => (δr i).straightened (H i) (h i) τ δ with hD
  have hgood : ∀ i, (D i).IsGood := fun i => hmgood i _
    ⟨fun k s hs => ⟨((hδn i).1.1 k s hs).1.trans_le (min_le_right _ _),
      ((hδn i).1.1 k s hs).2.1.trans_le (min_le_right _ _),
      ((hδn i).1.1 k s hs).2.2.trans_le (min_le_right _ _)⟩,
    fun k s hs => ⟨((hδn i).1.2 k s hs).1.trans_le (min_le_right _ _),
      ((hδn i).1.2 k s hs).2.1.trans_le (min_le_right _ _),
      ((hδn i).1.2 k s hs).2.2.trans_le (min_le_right _ _)⟩⟩ (hδn i).2
  set C : ∀ i, Choice (N i) := fun i =>
    principalChoice (D i) fun v => upOf (vertexFrame (D i) v) with hC
  refine ⟨D, C, fun i => ⟨Γ i, hΓc i, hΓw i, hΓ0 i, ?_, hgood i,
    (isUp_upOf (hgood i)).isAdapted_principalChoice (hgood i), fun x => ?_⟩, ?_, ?_, ?_,
    fun i x hx => ?_⟩
  · rw [hΓ1 i]
    exact ⟨fun k s hs => ⟨((hδn i).1.1 k s hs).1.trans_le (min_le_left _ _),
        ((hδn i).1.1 k s hs).2.1.trans_le (min_le_left _ _),
        ((hδn i).1.1 k s hs).2.2.trans_le (min_le_left _ _)⟩,
      fun k s hs => ⟨((hδn i).1.2 k s hs).1.trans_le (min_le_left _ _),
        ((hδn i).1.2 k s hs).2.1.trans_le (min_le_left _ _),
        ((hδn i).1.2 k s hs).2.2.trans_le (min_le_left _ _)⟩⟩
  · rw [(Reading.straightened_end (γ := δr i) (H := H i) (h := h i) (τ := τ) (hδm i).pos
      (by linarith [(hδm i).le]) x).1, hpos i x]
  · intro i j
    have hsmallε : ∀ {e : ℝ}, 2 * δ < e → min e (1 / 2) ≤ 1 - 2 * δ ∧ 2 * δ < min e (1 / 2) :=
      fun he => ⟨(min_le_right _ _).trans (by linarith [(hδm i).le]),
        lt_min he (by linarith [(hδm i).le])⟩
    have hδ4 : δ ≤ 1 / 4 := by linarith [(hδm i).le]
    refine ⟨fun z hz hn => ?_, fun x hx => ?_⟩
    · rcases (hδm i).framedPoints_cases (hwr i) (hhγ i) (hfl i) (hfe i) hz with
        ⟨hzγ, hout⟩ | ⟨x, u, hu, hp, hs⟩
      · refine (hδm j).mem_framedPoints (hwr j) (hhγ j) (hfl j) (hfe j) (hsub i j z hzγ hn)
          fun y u hu e => ?_
        have hmemU := ((hδm j).zone y u hu).1
        rw [← e] at hmemU
        by_cases hy : (δr j).pos y ∈ B
        · simp only [hU, hy, if_true] at hmemU
          exact hn (interior_subset hmemU.1)
        · obtain ⟨x, -, -, -, -, hg⟩ := hgerm j i y hy
          exact hout x u hu (e.trans (hg u hu.1 (hu.2.trans_lt (hδg j i y))).symm)
      · have hmemU := ((hδm i).zone x u hu).2.1
        rw [← hp] at hmemU
        by_cases hx : (δr i).pos x ∈ B
        · simp only [hU, hx, if_true] at hmemU
          exact absurd (interior_subset hmemU.1) hn
        · obtain ⟨y, hside, hy, -, htilt, hg⟩ := hgerm i j x hx
          obtain ⟨hε1, hε2⟩ := hsmallε (hδg i j x)
          obtain ⟨e1, e2⟩ := Reading.straightened_germ_eq (H := H i) (H' := H j) (hδm i).pos
            (hhγ i) (hhγ j) hside hy (htilt τ) hε1
            (fun w hw hw' => hg w hw (hw'.trans_le (min_le_left _ _))) (hu.2.trans_lt hε2)
          refine Or.inr (mem_iUnion.2 ⟨y.1, intoTime y.2 u,
            intoTime_mem_Icc _ ⟨hu.1, by linarith [hu.2, (hδm i).le]⟩, hp.trans e1.symm, ?_⟩)
          show SameFrame (deriv ((D j).edge y.1) (intoTime y.2 u))
            ((D j).edgeFraming y.1 (intoTime y.2 u)) _ _
          rw [(hδm j).edgeFraming_eq y hu, hy, hHout j i _ hx, e2]
          exact hs
    · obtain ⟨hp1, -, -⟩ := Reading.straightened_end (γ := δr i) (H := H i) (h := h i) (τ := τ)
        (hδm i).pos hδ4 x
      rw [hp1] at hx
      obtain ⟨y, hside, hy, hiff, htilt, -⟩ := hgerm i j x hx
      obtain ⟨q1, q2, q3, q4, q5⟩ := straightened_end_eq (hδm i).pos hδ4 (hgood i) (hgood j) hy
        (htilt τ) (hHout j i _ hx) hiff
      exact ⟨y, hside, q1, q2, q3, q4, q5⟩
  · intro i z hz hdist
    have hfar : ∀ x q, q ∈ U i x → q = z.1 → False := by
      rintro x q hq rfl
      by_cases hx : (δr i).pos x ∈ B
      · exact (Metric.mem_ball.1 hq.2).not_ge (hdist _ (hspec i x) hx)
      · simp only [hU, hx, if_false] at hq
        exact hq.1 hz
    constructor
    · intro hzD
      rcases (hδm i).framedPoints_cases (hwr i) (hhγ i) (hfl i) (hfe i) hzD with
        ⟨hzγ, -⟩ | ⟨x, u, hu, hp, -⟩
      · exact (hinside i z hz).1 hzγ
      · exact (hfar x _ ((hδm i).zone x u hu).2.1 hp.symm).elim
    · exact fun hzW => (hδm i).mem_framedPoints (hwr i) (hhγ i) (hfl i) (hfe i)
        ((hinside i z hz).2 hzW) fun x u hu e => hfar x _ ((hδm i).zone x u hu).1 e.symm
  · intro i hst z hz
    have hzone : ∀ x : Fin (N i).edges × Bool, ∀ u ∈ Icc (0 : ℝ) (2 * δ),
        ((δr i).edge x.1 (intoTime x.2 u) ∈ B ∨
        (D i).edge x.1 (intoTime x.2 u) ∈ B) →
        (D i).edge x.1 (intoTime x.2 u) = (δr i).edge x.1 (intoTime x.2 u) ∧
          deriv ((D i).edge x.1) (intoTime x.2 u) = (δr i).edgeVel x.1 (intoTime x.2 u) ∧
          (D i).edgeFraming x.1 (intoTime x.2 u) =
            (δr i).edgeFraming x.1 (intoTime x.2 u) := by
      intro x u hu hmemB
      have hx : (δr i).pos x ∈ B := by
        by_contra hx
        obtain ⟨z1, z2, -⟩ := (hδm i).zone x u hu
        simp only [hU, hx, if_false] at z1 z2
        rcases hmemB with h' | h'
        exacts [z1.1 h', z2.1 h']
      have hI : ∀ w, 0 ≤ w → w ≤ 1 → intoTime x.2 w ∈ Icc (0 : ℝ) 1 := fun w h1 h2 =>
        intoTime_mem_Icc _ ⟨h1, h2⟩
      have htilt : (δr i).endTilt τ x = (δr i).endDir x := by
        cases hxi : (N i).attach x with
        | inr v => simp [Reading.endTilt, hxi]
        | inl k =>
          simp only [Reading.endTilt, hxi]
          rw [if_neg]
          intro h0
          obtain ⟨w, hw0, hwe, hw2⟩ : ∃ w, 0 < w ∧ w < εs i x ∧ w < 1 / 2 :=
            ⟨min (εs i x) (1 / 2) / 2, half_pos (lt_min (hεs i x) (by norm_num)),
              by linarith [min_le_left (εs i x) (1 / 2), hεs i x],
              by linarith [min_le_right (εs i x) (1 / 2 : ℝ)]⟩
          have hlt := (hwr i).edge_below x.1 _ (hI w hw0.le (by linarith)) fun e k' he _ => by
            cases hb : x.2 <;> cases e <;>
              simp [hb, intoTime_false, intoTime_true, endTime] at he <;> linarith
          rw [hstr i x hx hst w hw0.le hwe] at hlt
          simp [h0, ((hwr i).pos_level_iff x).2 ⟨k, hxi⟩] at hlt
      have hε1 : min (εs i x) (1 / 2) ≤ 1 - 2 * δ :=
        (min_le_right _ _).trans (by linarith [(hδm i).le])
      have hε2 : u < min (εs i x) (1 / 2) :=
        hu.2.trans_lt (lt_min (hδs i x) (by linarith [(hδm i).le]))
      obtain ⟨e1, e2⟩ := Reading.straightened_line (H := H i) (hwr i) (hhγ i) (hδm i).pos htilt
        hε1 (fun w hw hw' => hstr i x hx hst w hw (hw'.trans_le (min_le_left _ _))) hu.1 hε2
      refine ⟨e1, e2, ?_⟩
      rw [(hδm i).edgeFraming_eq x hu, hfe i x.1 _ (hI u hu.1 (by linarith [hu.2, (hδm i).le])),
        ((hδm i).zone x u hu).2.2]
    constructor
    · intro hzD
      rcases (hδm i).framedPoints_cases (hwr i) (hhγ i) (hfl i) (hfe i) hzD with
        ⟨hzγ, -⟩ | ⟨x, u, hu, hp, hs⟩
      · exact (hinside i z hz).1 hzγ
      · refine (hinside i z hz).1 (Or.inr (mem_iUnion.2 ⟨x.1, intoTime x.2 u,
          intoTime_mem_Icc _ ⟨hu.1, by linarith [hu.2, (hδm i).le]⟩, ?_⟩))
        obtain ⟨e1, e2, e3⟩ := hzone x u hu (Or.inr (hp ▸ hz))
        refine ⟨hp.trans e1, ?_⟩
        rw [← e2, ← e3]
        show SameFrame _ ((D i).edgeFraming x.1 _) _ _
        rw [(hδm i).edgeFraming_eq x hu]
        exact hs
    · intro hzW
      have hzγ := (hinside i z hz).2 hzW
      by_cases hout : ∀ x : Fin (N i).edges × Bool, ∀ u ∈ Icc 0 (2 * δ),
          z.1 ≠ (δr i).edge x.1 (intoTime x.2 u)
      · exact (hδm i).mem_framedPoints (hwr i) (hhγ i) (hfl i) (hfe i) hzγ hout
      push Not at hout
      obtain ⟨x, u, hu, he⟩ := hout
      rcases hzγ with hzγ | hzγ <;> obtain ⟨k, s, hs, hp, hf⟩ := mem_iUnion.1 hzγ
      · exact absurd (hp.symm.trans he) ((hwr i).loop_edge k x.1 s hs _
          (intoTime_mem_Icc _ ⟨hu.1, by linarith [hu.2, (hδm i).le]⟩))
      · obtain ⟨b, hb⟩ : ∃ b, inward b s ≤ 2 * δ := by
          rcases (hwr i).edge_injective k x.1 s hs _
              (intoTime_mem_Icc _ ⟨hu.1, by linarith [hu.2, (hδm i).le]⟩) (hp.symm.trans he) with
            ⟨-, hsu⟩ | ⟨b, b', -, hb, -, -, -⟩
          · exact ⟨x.2, by rw [hsu, inward_intoTime]; exact hu.2⟩
          · exact ⟨b, by rw [hb]; simp [inward]; linarith [(hδm i).pos]⟩
        have hu' : inward b s ∈ Icc 0 (2 * δ) :=
          ⟨by rw [inward_eq_abs b hs]; exact abs_nonneg _, hb⟩
        obtain ⟨e1, e2, e3⟩ := hzone (k, b) _ hu'
          (Or.inl (by rw [intoTime_inward]; exact hp ▸ hz))
        rw [intoTime_inward] at e1 e2 e3
        refine Or.inr (mem_iUnion.2 ⟨k, s, hs, hp.trans e1.symm, ?_⟩)
        show SameFrame (deriv ((D i).edge k) s) ((D i).edgeFraming k s) _ _
        rw [e2, e3]
        exact hf
  · have hfr : (D i).reading.frame x = G i ((γ i).pos x) := by
      rw [(Reading.straightened_end (γ := δr i) (H := H i) (h := h i) (τ := τ) (hδm i).pos
        (by linarith [(hδm i).le]) x).2.2, hpos i x, hHin i _ hx]
    refine ⟨hfr, fun c hc => ⟨?_, principalChoice_angle _ _ hc⟩⟩
    show upOf (vertexFrame (D i) c) = _
    rw [← (pos_eq_vertexPos (hgood i).placed hc).2, hfr]

end Skein.SLnCounit

end

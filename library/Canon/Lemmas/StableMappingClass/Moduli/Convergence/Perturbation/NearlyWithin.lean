/-
Stable curves nearly within nodal data converge to it in the sense of the perturbation theorem.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Basic

/-!
# Convergence of curves nearly within nodal data

Stable curves which are nearly within nodal marked data, with errors tending to zero outside
discs shrinking to the special points, converge to the data as glued surfaces: coordinates follow
by the local theorem, and a neck together with the two collars outside it is a linked piece
between the two fixed circles.

## Main results

* `StableMappingClass.Moduli.isCurveLimit_of_isNearlyWithinBy`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- A preconnected subset of a closed set lies in one of two complementary closed parts. -/
private theorem subset_or_disjoint_of_isPreconnected {Z : Type*} [TopologicalSpace Z]
    {C A N : Set Z} (hC : IsPreconnected C) (hCN : C ⊆ N) (hA : IsClosed A)
    (hA' : IsClosed (N \ A)) : C ⊆ A ∨ Disjoint C A := by
  by_cases h : Disjoint C A
  · exact Or.inr h
  refine Or.inl fun x hx => by_contra fun hxA => ?_
  obtain ⟨y, hy, hyA⟩ := Set.not_disjoint_iff.1 h
  obtain ⟨w, -, hwA, hwN⟩ := isPreconnected_closed_iff.1 hC A (N \ A) hA hA'
    (fun v hv => (em (v ∈ A)).imp_right fun hvA => ⟨hCN hv, hvA⟩) ⟨y, hy, hyA⟩
    ⟨x, hx, hCN hx, hxA⟩
  exact hwN.2 hwA

/-- A neck holds with each branch its partner and is linked. -/
private theorem IsNeck.saturated_linked {D : StableNodalCurve g n}
    {A B N : Set D.carrier} (hN : IsNeck D A B N) :
    (∀ m, (D.node m).1 ∈ N ↔ (D.node m).2 ∈ N) ∧
      ∀ E : Set D.carrier, E ⊆ N → IsClosed E → IsClosed (N \ E) →
        (∀ m, (D.node m).1 ∈ E ↔ (D.node m).2 ∈ E) → N ⊆ E ∨ Disjoint N E := by
  obtain ⟨a, -, rfl, -, -, hfree⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := hN
  · refine ⟨fun m => ?_, fun E hE hEc hEc' _ =>
      subset_or_disjoint_of_isPreconnected (isPreconnected_range a.continuous) subset_rfl hEc hEc'⟩
    exact iff_of_false (fun h => Set.disjoint_left.1 hfree h (Or.inl (Or.inl ⟨m, rfl⟩)))
      (fun h => Set.disjoint_left.1 hfree h (Or.inl (Or.inr ⟨m, rfl⟩)))
  have hp : P ∩ (D.branchSet ∪ range D.mark) = {p} := by
    obtain ⟨a, -, rfl, -, -, h⟩ := hP
    exact h
  have hq : Q ∩ (D.branchSet ∪ range D.mark) = {q} := by
    obtain ⟨a, -, rfl, -, -, h⟩ := hQ
    exact h
  have hpP : p ∈ P := (hp.symm.subset rfl).1
  have hqQ : q ∈ Q := (hq.symm.subset rfl).1
  obtain ⟨m₀, hm₀⟩ := hpq
  have hpair : ∀ m, (D.node m).1 ∈ P ∪ Q ∨ (D.node m).2 ∈ P ∪ Q → m = m₀ := by
    intro m hm
    have hbr : ∀ v, v ∈ P ∪ Q → v ∈ D.branchSet → v = p ∨ v = q := fun v hv hb =>
      hv.imp (fun h => hp.subset ⟨h, Or.inl hb⟩) fun h => hq.subset ⟨h, Or.inl hb⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (D.node m).2 else (D.node m).1) = p ∨
        (if b then (D.node m).2 else (D.node m).1) = q := by
      rcases hm with h | h
      · exact ⟨false, hbr _ h (Or.inl ⟨m, rfl⟩)⟩
      · exact ⟨true, hbr _ h (Or.inr ⟨m, rfl⟩)⟩
    rcases Sym2.eq_iff.1 hm₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb with hb | hb
    · exact congrArg Prod.fst (D.injective_branch (a₁ := (m, b)) (a₂ := (m₀, false))
        (hb.trans h1.symm))
    · exact congrArg Prod.fst (D.injective_branch (a₁ := (m, b)) (a₂ := (m₀, true))
        (hb.trans h2.symm))
    · exact congrArg Prod.fst (D.injective_branch (a₁ := (m, b)) (a₂ := (m₀, true))
        (hb.trans h2.symm))
    · exact congrArg Prod.fst (D.injective_branch (a₁ := (m, b)) (a₂ := (m₀, false))
        (hb.trans h1.symm))
  have hmem : (D.node m₀).1 ∈ P ∪ Q ∧ (D.node m₀).2 ∈ P ∪ Q := by
    rcases Sym2.eq_iff.1 hm₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [⟨Or.inl hpP, Or.inr hqQ⟩, ⟨Or.inr hqQ, Or.inl hpP⟩]
  refine ⟨fun m => ⟨fun h => ?_, fun h => ?_⟩,
    fun E hE hEc hEc' hsat => ?_⟩
  · obtain rfl := hpair m (Or.inl h)
    exact hmem.2
  · obtain rfl := hpair m (Or.inr h)
    exact hmem.1
  have hpq' : p ∈ E ↔ q ∈ E := by
    rcases Sym2.eq_iff.1 hm₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
    exacts [hsat m₀, (hsat m₀).symm]
  rcases subset_or_disjoint_of_isPreconnected hP.isPreconnected
      subset_union_left hEc hEc' with h | h <;>
    rcases subset_or_disjoint_of_isPreconnected hQ.isPreconnected
      subset_union_right hEc hEc' with h' | h'
  · exact Or.inl (union_subset h h')
  · exact absurd (hpq'.1 (h hpP)) (Set.disjoint_left.1 h' hqQ)
  · exact absurd (hpq'.2 (h' hqQ)) (Set.disjoint_left.1 h hpP)
  · exact Or.inr (h.union_left h')

variable {X ι α : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [Finite ι] {p : (ι × Bool) ⊕ Fin n → X}
  {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {l : Filter α} {r ε : α → ℝ}
  {D : α → StableNodalCurve g n} {h : ∀ a, X → (D a).carrier}

omit [RiemannSurface X] [CompactSpace X] in
/-- A compact set off the special points lies in all cores of small radius. -/
theorem IsCoordinateSystem.eventually_subset_core [T2Space X] (hz : IsCoordinateSystem p z)
    {K : Set X} (hK : IsCompact K) (hKp : Disjoint K (range p)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), K ⊆ core z r := by
  refine hK.induction_on (p := fun s => ∀ᶠ r in 𝓝 (0 : ℝ), s ⊆ core z r)
    (Eventually.of_forall fun _ => empty_subset _)
    (fun s t hst ht => ht.mono fun r hr => hst.trans hr)
    (fun s t hs ht => (hs.and ht).mono fun r hr => union_subset hr.1 hr.2) fun x hx => ?_
  obtain ⟨N, hN, hev⟩ := hz.exists_nhds_subset_core (x := x)
    fun s he => Set.disjoint_left.1 hKp hx ⟨s, he⟩
  exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hev⟩

/-- **Curves nearly within nodal data converge to it.**  Stable curves nearly within the data by
`h a`, up to bounds tending to zero outside discs shrinking to the special points, converge to the
data glued at the pairs. -/
theorem isCurveLimit_of_isNearlyWithinBy
    (hz : IsCoordinateSystem p z) (hr : Tendsto r l (𝓝[>] 0)) (hε : Tendsto ε l (𝓝 0))
    (hD : ∀ᶠ a in l, IsNearlyWithinBy z (r a) (ε a) (D a) (h a)) :
    IsCurveLimit l (fun k => (p (.inl (k, false)), p (.inl (k, true))))
      (fun a => (D a).node) h (range p) := by
  have hr0 : Tendsto r l (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hr
  refine ⟨finite_range p, fun k => ⟨⟨_, rfl⟩, _, rfl⟩, fun x hx => ?_, fun K hK hKp => ?_,
    Eventually.of_forall fun a => (D a).connected, fun k V₀ hV₀ V₁ hV₁ => ?_⟩
  · obtain ⟨R, hR, hRt, -, hφ⟩ := exists_coordinates hz hr hε hD (fun s he => hx ⟨s, he⟩)
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
    obtain ⟨φ, hev, hlim⟩ := hφ R ⟨hR, le_rfl⟩
    refine ⟨chartAt ℂ x, R, φ, mem_chart_source ℂ x, IsManifold.chart_mem_maximalAtlas x, hR,
      (closedBall_subset_closedBall (by linarith)).trans hRt, hev.mono fun a ha => ⟨ha.1,
        fun w hw => ha.2.1.symm.subset (mem_image_of_mem _ (mem_image_of_mem _ hw)), ha.2.2, ?_⟩,
      hlim⟩
    rintro _ ⟨w, hw, rfl⟩
    exact ha.2.1.subset ((φ a).map_target (ha.2.2 hw))
  · filter_upwards [hD, hr0.eventually (hz.eventually_subset_core hK hKp)] with a ha hKa
    obtain ⟨U, neck, cap, hU, hKU, hh, hinj, -, hfree, -⟩ := ha
    exact ⟨hinj.mono (hKa.trans hKU), fun m =>
      ⟨fun h => Set.disjoint_left.1 hfree (image_mono hKa h) (Or.inl (Or.inl ⟨m, rfl⟩)),
        fun h => Set.disjoint_left.1 hfree (image_mono hKa h) (Or.inl (Or.inr ⟨m, rfl⟩))⟩⟩
  -- the radius of the fixed circles
  let s₀ : (ι × Bool) ⊕ Fin n := .inl (k, false)
  let s₁ : (ι × Bool) ⊕ Fin n := .inl (k, true)
  have hnhd : ∀ s, ∀ V ∈ 𝓝 (p s), ∀ᶠ ρ in 𝓝 (0 : ℝ), (z s).symm '' closedBall 0 ρ ⊆ V := by
    intro s V hV
    have h1 : (z s).symm ⁻¹' V ∈ 𝓝 (0 : ℂ) := by
      rw [← (hz.1 s).2.2.1]
      exact (z s).tendsto_symm (hz.1 s).2.1 hV
    obtain ⟨η, hη, hηV⟩ := nhds_basis_closedBall.mem_iff.1 h1
    filter_upwards [gt_mem_nhds hη] with ρ hρ
    exact image_subset_iff.2 ((closedBall_subset_closedBall hρ.le).trans hηV)
  obtain ⟨ρ, ⟨hρ₀, hρ₁, hρh⟩, hρ⟩ := ((((hnhd s₀ V₀ hV₀).and ((hnhd s₁ V₁ hV₁).and
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hρ : 0 < ρ := hρ
  have hρ1 : ρ ≤ 1 := by linarith
  have hsym : ∀ s, p s = (z s).symm 0 := fun s => by
    rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]
  have hrimB : ∀ s, rim (z s) ρ ⊆ (z s).symm '' closedBall 0 ρ \ range p := by
    rintro s _ ⟨v, hv, rfl⟩
    refine ⟨mem_image_of_mem _ (sphere_subset_closedBall hv), ?_⟩
    rintro ⟨t, ht⟩
    rw [mem_sphere_zero_iff_norm] at hv
    obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq (hv.le.trans hρ1) (by simp) (ht.symm.trans (hsym t))
    rw [norm_zero] at hv
    linarith
  have hrim : ∀ s, IsCompact (rim (z s) ρ) ∧ (rim (z s) ρ).Nonempty := fun s =>
    ⟨(isCompact_sphere _ _).image_of_continuousOn ((z s).continuousOn_symm.mono
      ((sphere_subset_closedBall.trans (closedBall_subset_closedBall hρ1)).trans (hz.1 s).2.2.2)),
      (NormedSpace.sphere_nonempty.2 hρ.le).image _⟩
  refine ⟨rim (z s₀) ρ, rim (z s₁) ρ, (hrim s₀).1, (hrim s₁).1, (hrim s₀).2, (hrim s₁).2,
    (hrimB s₀).trans (sdiff_subset_sdiff_left hρ₀),
    (hrimB s₁).trans (sdiff_subset_sdiff_left hρ₁), fun K hK hKp hK₀ hK₁ => ?_⟩
  filter_upwards [hD, hr0.eventually (hz.eventually_subset_core hK hKp),
    hr0.eventually (gt_mem_nhds hρ), hr.eventually self_mem_nhdsWithin] with a ha hKa hra hra0
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, -, hfree, hneck, hcap, hdisj, hcover⟩ := ha
  have hra1 : r a ≤ 1 := hra.le.trans hρ1
  choose c hc hcr hc0 hc1 using
    hz.exists_cylinder_collar hra0 hra hρ1 hh.continuousOn hinj hKU
  have hCcore := fun s => hz.collar_subset_core hra.le hρ1 s
  -- the rest of the core
  let rest : Set X := core z (r a) ∩
    ((z s₀).symm '' ball 0 ρ ∪ (z s₁).symm '' ball 0 ρ)ᶜ
  have hcoreC : IsCompact (core z (r a)) := (hz.isClosed_core hra1).isCompact
  have hrestC : IsCompact rest :=
    hcoreC.inter_right ((hz.isOpen_disc hρ1 s₀).union (hz.isOpen_disc hρ1 s₁)).isClosed_compl
  obtain ⟨hnsat, hnlink⟩ := (hneck k).1.saturated_linked
  have hnC := (hneck k).1.isCompact
  let N : Set (D a).carrier := neck k ∪ range (c s₀) ∪ range (c s₁)
  have hNc : IsClosed N := ((hnC.isClosed).union (isCompact_range (c s₀).continuous).isClosed).union
    (isCompact_range (c s₁).continuous).isClosed
  let M : Set (D a).carrier :=
    h a '' rest ∪ (⋃ j ∈ {j | j ≠ k}, neck j) ∪ ⋃ i, cap i
  have hMc : IsClosed M := by
    refine (((hrestC.image_of_continuousOn (hh.continuousOn.mono
      (inter_subset_left.trans hKU))).isClosed).union ?_).union ?_
    · exact ((Set.toFinite _).isCompact_biUnion fun j _ =>
        (hneck j).1.isCompact).isClosed
    · exact (isCompact_iUnion fun i => (hcap i).1.isCompact).isClosed
  have hrimsub : ∀ s, h a '' rim (z s) (r a) ⊆ range (c s) :=
    fun s => (hc0 s).symm.subset.trans (image_subset_range _ _)
  -- a point of the collars outside the fixed circles belongs to the piece alone
  have hcolN : ∀ s x, x ∈ collar (z s) (r a) ρ → (s = s₀ ∨ s = s₁) → h a x ∈ N := by
    rintro s x hx (rfl | rfl)
    exacts [Or.inl (Or.inr ((hcr _).symm.subset ⟨x, hx, rfl⟩)),
      Or.inr ((hcr _).symm.subset ⟨x, hx, rfl⟩)]
  have hMN : M ∩ N ⊆ h a '' rim (z s₀) ρ ∪ h a '' rim (z s₁) ρ := by
    have hcol : ∀ s, (s = s₀ ∨ s = s₁) → ∀ y ∈ M, y ∈ range (c s) → y ∈ h a '' rim (z s) ρ := by
      intro s hs y hy hys
      obtain ⟨x, hx, rfl⟩ := (hcr s).subset hys
      have hxc := hCcore s hx
      rcases hy with (⟨x', hx', he⟩ | hy) | hy
      · obtain rfl := hinj (hKU hx'.1) (hKU hxc) he
        obtain ⟨v, ⟨hv, -⟩, rfl⟩ := hx
        refine ⟨_, ⟨v, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hv).antisymm
          (not_lt.1 fun hlt => hx'.2 ?_)), rfl⟩, rfl⟩
        rcases hs with rfl | rfl
        exacts [Or.inl ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩, Or.inr ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩]
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
        obtain ⟨x', hx', he⟩ | ⟨x', hx', he⟩ :=
          (hneck j).2.subset ⟨hyj, x, hxc, rfl⟩ <;>
        · obtain rfl := hinj (hKU (hz.rim_subset_core hra1 _ hx')) (hKU hxc) he
          have := hz.eq_of_mem_rim_of_mem_collar hra.le hρ1 hx' hx
          rcases hs with rfl | rfl <;>
            exact absurd (congrArg Prod.fst (Sum.inl.inj this)) hj
      · obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
        obtain ⟨x', hx', he⟩ := (hcap i).2.subset ⟨hyi, x, hxc, rfl⟩
        obtain rfl := hinj (hKU (hz.rim_subset_core hra1 _ hx')) (hKU hxc) he
        have := hz.eq_of_mem_rim_of_mem_collar hra.le hρ1 hx' hx
        rcases hs with rfl | rfl <;> simp [s₀, s₁] at this
    rintro y ⟨hy, (hyn | hyc) | hyc⟩
    · rcases hy with (⟨x, hx, rfl⟩ | hy) | hy
      · obtain ⟨x', hx', he⟩ | ⟨x', hx', he⟩ := (hneck k).2.subset ⟨hyn, x, hx.1, rfl⟩ <;>
        · obtain rfl := hinj (hKU (hz.rim_subset_core hra1 _ hx')) (hKU hx.1) he
          obtain ⟨v, hv, rfl⟩ := hx'
          refine absurd ?_ hx.2
          have hvb : v ∈ ball (0 : ℂ) ρ :=
            mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hv]; exact hra)
          first
            | exact Or.inl ⟨v, hvb, rfl⟩
            | exact Or.inr ⟨v, hvb, rfl⟩
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
        exact absurd hyn (Set.disjoint_left.1 (hdisj (i := .inl j) (j := .inl k)
          (by simpa using hj)) hyj)
      · obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
        exact absurd hyn (Set.disjoint_left.1 (hdisj (i := .inr i) (j := .inl k) (by simp)) hyi)
    · exact Or.inl (hcol s₀ (Or.inl rfl) y hy hyc)
    · exact Or.inr (hcol s₁ (Or.inr rfl) y hy hyc)
  have hcov : ∀ y, y ∈ N ∨ y ∈ M := by
    intro y
    obtain (⟨x, hx, rfl⟩ | hy) | hy := hcover.symm.subset (mem_univ y)
    · by_cases hb : x ∈ (z s₀).symm '' ball 0 ρ ∪ (z s₁).symm '' ball 0 ρ
      · obtain ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := hb
        · exact Or.inl (hcolN s₀ _ ⟨v, ⟨ball_subset_closedBall hv,
            fun hv' => hx s₀ ⟨v, hv', rfl⟩⟩, rfl⟩ (Or.inl rfl))
        · exact Or.inl (hcolN s₁ _ ⟨v, ⟨ball_subset_closedBall hv,
            fun hv' => hx s₁ ⟨v, hv', rfl⟩⟩, rfl⟩ (Or.inr rfl))
      · exact Or.inr (Or.inl (Or.inl ⟨x, ⟨hx, hb⟩, rfl⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hjk : j = k
      · subst hjk; exact Or.inl (Or.inl (Or.inl hj))
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hjk, hj⟩)))
    · exact Or.inr (Or.inr hy)
  refine ⟨N, hNc, fun m => ?_, fun E hE hEc hEc' hEsat => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the branches in the piece are those in the neck
    have hbr : ∀ v ∈ (D a).branchSet, v ∈ N → v ∈ neck k := fun v hv hvN =>
      hvN.elim (fun h1 => h1.elim id fun h2 => by
        obtain ⟨x, hx, rfl⟩ := (hcr s₀).subset h2
        exact absurd (Or.inl hv) (Set.disjoint_left.1 hfree ⟨x, hCcore _ hx, rfl⟩))
        fun h2 => by
          obtain ⟨x, hx, rfl⟩ := (hcr s₁).subset h2
          exact absurd (Or.inl hv) (Set.disjoint_left.1 hfree ⟨x, hCcore _ hx, rfl⟩)
    exact ⟨fun h => Or.inl (Or.inl ((hnsat m).1 (hbr _ (Or.inl ⟨m, rfl⟩) h))),
      fun h => Or.inl (Or.inl ((hnsat m).2 (hbr _ (Or.inr ⟨m, rfl⟩) h)))⟩
  · -- linked
    have hn : neck k ⊆ E ∨ Disjoint (neck k) E := by
      have hd : neck k \ (neck k ∩ E) = neck k ∩ (N \ E) := by
        ext v; exact ⟨fun hv => ⟨hv.1, Or.inl (Or.inl hv.1), fun h => hv.2 ⟨hv.1, h⟩⟩,
          fun hv => ⟨hv.1, fun h => hv.2.2 h.2⟩⟩
      refine (hnlink _ inter_subset_left (hnC.isClosed.inter hEc)
        (hd ▸ hnC.isClosed.inter hEc') fun m => ?_).imp
        (fun h => h.trans inter_subset_right) fun h => Set.disjoint_left.2 fun v hv hvE =>
          Set.disjoint_left.1 h hv (show v ∈ neck k ∩ E from ⟨hv, hvE⟩)
      rw [mem_inter_iff, mem_inter_iff, hnsat m, hEsat m]
    have hcyl : ∀ s, range (c s) ⊆ N → range (c s) ⊆ E ∨ Disjoint (range (c s)) E := fun s hs =>
      subset_or_disjoint_of_isPreconnected (isPreconnected_range (ContinuousMap.continuous _)) hs hEc hEc'
    have hmeet : ∀ b : Bool, (range (c (.inl (k, b))) ∩ neck k).Nonempty := fun b => by
      obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℂ))).2 hra0.le
      refine ⟨h a ((z _).symm v), hrimsub _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
      have h1 := (hneck k).2.symm.subset
      cases b
      exacts [(h1 (Or.inl ⟨_, ⟨v, hv, rfl⟩, rfl⟩)).1, (h1 (Or.inr ⟨_, ⟨v, hv, rfl⟩, rfl⟩)).1]
    rcases hn with hn | hn
    · refine Or.inr (hE.antisymm (union_subset (union_subset hn ?_) ?_))
      · obtain ⟨v, hv, hvn⟩ := hmeet false
        exact (hcyl s₀ (subset_union_right.trans subset_union_left)).resolve_right
          fun hd => Set.disjoint_left.1 hd hv (hn hvn)
      · obtain ⟨v, hv, hvn⟩ := hmeet true
        exact (hcyl s₁ subset_union_right).resolve_right
          fun hd => Set.disjoint_left.1 hd hv (hn hvn)
    · refine Or.inl (eq_empty_of_forall_notMem fun y hy => ?_)
      rcases hE hy with (h1 | h1) | h1
      · exact Set.disjoint_left.1 hn h1 hy
      · obtain ⟨v, hv, hvn⟩ := hmeet false
        exact Set.disjoint_left.1 hn hvn
          (((hcyl s₀ (subset_union_right.trans subset_union_left)).resolve_right
            fun hd => Set.disjoint_left.1 hd h1 hy) hv)
      · obtain ⟨v, hv, hvn⟩ := hmeet true
        exact Set.disjoint_left.1 hn hvn
          (((hcyl s₁ subset_union_right).resolve_right
            fun hd => Set.disjoint_left.1 hd h1 hy) hv)
  · -- the frontier is not empty
    obtain ⟨c', -, hc'r, -, hc'1⟩ := hz.exists_cylinder_collar hρ (show ρ < 2 * ρ by linarith)
      (show 2 * ρ ≤ 1 by linarith) hh.continuousOn hinj
      ((core_antitone hra.le).trans hKU) s₀
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen N := isClopen_iff_frontier_eq_empty.2 hempty
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℂ))).2 hρ.le
    obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := (0 : ℂ))).2
      (show 0 ≤ 2 * ρ by linarith)
    have hsub := (isPreconnected_range c'.continuous).subset_isClopen hclopen
      ⟨h a ((z s₀).symm v), hc'r.symm.subset ⟨_, ⟨v, ⟨sphere_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)) hv,
        fun h' => (mem_ball_zero_iff.1 h').ne (mem_sphere_zero_iff_norm.1 hv)⟩, rfl⟩, rfl⟩,
        Or.inl (Or.inr ((hc1 s₀).symm.subset.trans (image_subset_range _ _)
          ⟨_, ⟨v, hv, rfl⟩, rfl⟩))⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have hwx : (z s₀).symm w ∈ rest := by
      refine ⟨(hz.symm_mem_core_iff hra1 (by linarith)).2 (by linarith), ?_⟩
      rintro (⟨v', hv', he⟩ | ⟨v', hv', he⟩) <;>
      · rw [mem_ball_zero_iff] at hv'
        obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq (hv'.le.trans hρ1) (by linarith) he
        linarith
    have hwN : h a ((z s₀).symm w) ∈ N := hsub ((hc'1.symm.subset.trans (image_subset_range _ _))
      ⟨_, ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩, rfl⟩)
    obtain ⟨x, hx, he⟩ | ⟨x, hx, he⟩ := hMN ⟨Or.inl (Or.inl ⟨_, hwx, rfl⟩), hwN⟩ <;>
    · obtain rfl := hinj (hKU (core_antitone hra.le (hz.rim_subset_core hρ1 _ hx)))
        (hKU hwx.1) he
      obtain ⟨v', hv', he'⟩ := hx
      rw [mem_sphere_zero_iff_norm] at hv'
      obtain ⟨-, rfl⟩ := hz.eq_of_symm_eq (hv'.le.trans hρ1) (by linarith) he'
      linarith
  · refine fun y hy => hMN ⟨?_, hNc.frontier_subset hy⟩
    refine closure_minimal (fun v (hv : v ∈ Nᶜ) => (hcov v).resolve_left hv) hMc ?_
    rw [hNc.frontier_eq] at hy
    rw [closure_compl]
    exact hy.2
  · exact fun y hy => Or.inl (Or.inr (((hc1 s₀).symm.subset.trans (image_subset_range _ _)) hy))
  · exact fun y hy => Or.inr (((hc1 s₁).symm.subset.trans (image_subset_range _ _)) hy)
  · rw [Set.disjoint_left]
    rintro _ hy ⟨x, hx, rfl⟩
    have hcolK : ∀ s, (s = s₀ ∨ s = s₁) → h a x ∈ range (c s) → False := by
      intro s hs hxs
      obtain ⟨x', hx', he⟩ := (hcr s).subset hxs
      obtain rfl := hinj (hKU (hCcore s hx')) (hKU (hKa hx)) he
      obtain ⟨v, ⟨hv, -⟩, rfl⟩ := hx'
      rcases hs with rfl | rfl
      exacts [Set.disjoint_left.1 hK₀ hx (hρ₀ ⟨v, hv, rfl⟩),
        Set.disjoint_left.1 hK₁ hx (hρ₁ ⟨v, hv, rfl⟩)]
    rcases hy with (hy | hy) | hy
    · obtain hy' | hy' := (hneck k).2.subset ⟨hy, x, hKa hx, rfl⟩
      exacts [hcolK s₀ (Or.inl rfl) (hrimsub _ hy'), hcolK s₁ (Or.inr rfl) (hrimsub _ hy')]
    · exact hcolK s₀ (Or.inl rfl) hy
    · exact hcolK s₁ (Or.inr rfl) hy

end StableMappingClass.Moduli

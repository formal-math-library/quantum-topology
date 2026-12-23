import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Manifold
import Canon.CobordismSingularities.Structured.Proofs.Collar.SubmersedImage
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Nearby

/-!
# The universal family over the space of closed submanifolds

The pairs of a closed submanifold of a finite-dimensional space and one of its points form a family
of submanifolds over the space of closed submanifolds, closed in the product.

## Main results

* `Links5.SubmanifoldSpace.isClosed_universal`
* `Links5.SubmanifoldSpace.isFibrewiseSubmanifold_universal`
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace Links5.SubmanifoldSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

open Nearby

/-- A set of pairs of a point of a locally compact space and a closed submanifold is open when it
contains the pairs near each of its members. -/
theorem isOpen_of_forall_nearby {A : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    {U : Set (A × SubmanifoldSpace (univ : Set E) d)}
    (h : ∀ (a : A) (M : ClosedSubmanifold (univ : Set E) d), (a, M) ∈ U →
      ∀ᶠ w : A × Nearby M in 𝓝 (a, base M), (w.1, w.2.sub) ∈ U) : IsOpen U := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨a, M : ClosedSubmanifold (univ : Set E) d⟩ hz
  have hc : ContinuousAt (fun a => (a, base M)) a := by fun_prop
  obtain ⟨J, hJ, hJU, hJc⟩ := local_compact_nhds (hc.eventually (h a M hz))
  have hQ : IsOpen {N : SubmanifoldSpace (univ : Set E) d | ∀ a ∈ J, (a, N) ∈ U} := by
    intro N hN
    have hev : ∀ᶠ q in 𝓝 (base N), ∀ a ∈ J, (a, q.sub) ∈ U :=
      hJc.eventually_forall_of_forall_eventually fun a ha => by
        have hs : Tendsto Prod.swap (𝓝 (base N, a)) (𝓝 (a, base N)) := continuous_swap.tendsto _
        exact hs.eventually (h a N (hN a ha))
    obtain ⟨K, k, ε, hK, hε, hsub⟩ := mem_nhds_base.1 hev
    refine ⟨K, k, fun _ => ε, hK, subset_univ _, continuous_const, fun _ => hε, ?_⟩
    rintro N' ⟨j, hj, hn, hN'⟩
    exact hsub (a := ⟨N', j⟩) ⟨hj, hn, hN'⟩
  exact mem_of_superset (prod_mem_nhds hJ (hQ.mem_nhds fun a ha => hJU ha)) fun w hw =>
    hw.2 w.1 hw.1

/-- Near a point outside `M` there are no points of the submanifolds near `M`. -/
theorem eventually_notMem_nearby [ProperSpace E] {M : ClosedSubmanifold (univ : Set E) d} {e : E}
    (he : e ∉ M.1) : ∀ᶠ w : E × Nearby M in 𝓝 (e, base M), w.1 ∉ w.2.sub.1 := by
  have hM : IsClosed M.1 := isClosed_of_closure_subset (by simpa using M.2.2.1)
  obtain ⟨r, hr, hrM⟩ := Metric.mem_nhds_iff.1 (hM.isOpen_compl.mem_nhds he)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds e (half_pos hr))
    (basicNhd_mem_nhds (isCompact_closedBall e r) 0 (half_pos hr))]
  rintro ⟨e', q⟩ ⟨he' : dist e' e < r / 2, hq⟩ hmem
  obtain ⟨x, -, hx⟩ := exists_emb_eq hq hmem (Metric.mem_closedBall.2 (by linarith))
  have := dist_triangle (x : E) e' e
  exact hrM (Metric.mem_ball.2 (by linarith : dist (x : E) e < r)) x.2

/-- The pairs of a closed submanifold and one of its points form a closed subset of
`E × SubmanifoldSpace univ d`. -/
theorem isClosed_universal [ProperSpace E] :
    IsClosed {z : E × SubmanifoldSpace (univ : Set E) d | z.1 ∈ Subtype.val z.2} :=
  ⟨isOpen_of_forall_nearby fun _ _ h => eventually_notMem_nearby h⟩

section Graph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

/-- Near each of its points a submanifold consists of the values of a smooth section. -/
theorem exists_isGraphAt {M : Set E} (hM : IsSubmanifold d M) {e : E} (he : e ∈ M) :
    ∃ (T : Submodule ℝ E) (π : E →L[ℝ] T), Module.finrank ℝ T = d ∧ (∀ x : T, π x = x) ∧
      IsGraphAt π M e := by
  have hp : (e, PUnit.unit) ∈ M ×ˢ (univ : Set PUnit.{1}) := ⟨he, trivial⟩
  obtain ⟨T, π, O, W, σ, hT, hπ, -, hO, hW, heW, hσ, hval, huniq⟩ :=
    (isFibrewiseSubmanifold_of_isSubmanifold hM).exists_graph_preserving_map hp
      (0 : E →L[ℝ] (Fin 0 → ℝ)) fun w => ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  refine ⟨T, π, hT, hπ, {t | (t, PUnit.unit) ∈ O}, fun t => σ (t, PUnit.unit),
    hO.preimage (by fun_prop), fun t ht => (hσ.1 _ ht).contDiffWithinAt,
    fun t ht => ⟨(hval _ ht).1.1, (hval _ ht).2⟩, ?_⟩
  filter_upwards [(hW.preimage (Continuous.prodMk_left PUnit.unit)).mem_nhds heW] with e' he' heM
  exact huniq _ he' ⟨heM, trivial⟩

variable {T : Submodule ℝ E} {π : E →L[ℝ] T} {c : E} {s : ℝ}

/-- The point `e` of `N` lies in the open ball about `c`, no other point of `N` in the closed ball
has the same projection `t`, and `N` consists of the values of a section at `e`. -/
def IsOnlyPoint (π : E →L[ℝ] T) (c : E) (s : ℝ) (N : Set E) (t : T) (e : E) : Prop :=
  e ∈ N ∧ dist e c < s ∧ π e = t ∧ IsGraphAt π N e ∧ ∀ e' ∈ N, dist e' c ≤ s → π e' = t → e' = e

/-- Being the only point over its projection is kept by the submanifolds nearby. -/
theorem IsOnlyPoint.exists_section {M : ClosedSubmanifold (univ : Set E) d} {t : T} {e : E}
    (h : IsOnlyPoint π c s M.1 t e) : ∃ (O : Set (T × Nearby M)) (σ : T × Nearby M → E),
      IsOpen O ∧ Canon.Bordism.IsSmoothAlongFibres σ O ∧ (t, base M) ∈ O ∧
        ∀ᶠ w : T × Nearby M in 𝓝 (t, base M), IsOnlyPoint π c s w.2.sub.1 w.1 (σ w) := by
  obtain ⟨heM, hes, rfl, hg, hu⟩ := h
  obtain ⟨O, σ, hO, hσ, hval, hev⟩ := Nearby.exists_section heM hg
  obtain ⟨hO₀, hσ₀⟩ := hev.self_of_nhds heM
  have hσc : Tendsto σ (𝓝 (π e, base M)) (𝓝 e) := by
    have := (hσ.continuousOn.continuousAt (hO.mem_nhds hO₀)).tendsto
    rwa [hσ₀] at this
  refine ⟨O, σ, hO, hσ, hO₀, ?_⟩
  have h1 : ∀ᶠ w : T × Nearby M in 𝓝 (π e, base M), dist (σ w) c < s :=
    hσc.eventually (Metric.isOpen_ball.mem_nhds hes)
  have h2 : ∀ᶠ w : T × Nearby M in 𝓝 (π e, base M), ∀ᶠ z in 𝓝 (σ w, w.2),
      z.1 ∈ z.2.sub.1 → (π z.1, z.2) ∈ O ∧ σ (π z.1, z.2) = z.1 :=
    (hσc.prodMk_nhds continuousAt_snd).eventually hev.eventually_nhds
  have h3 : ∀ᶠ w : T × Nearby M in 𝓝 (π e, base M), ∀ e' ∈ Metric.closedBall c s,
      e' ∈ w.2.sub.1 → π e' = w.1 → e' = σ w := by
    refine (isCompact_closedBall c s).eventually_forall_of_forall_eventually fun y hy => ?_
    have hc : Tendsto (fun z : (T × Nearby M) × E => (z.2, z.1.2)) (𝓝 ((π e, base M), y))
        (𝓝 (y, base M)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
    by_cases hyM : y ∈ M.1
    · by_cases hye : π y = π e
      · obtain rfl := hu y hyM hy hye
        exact (hc.eventually hev).mono fun z hz hzM hzπ => by
          have := (hz hzM).2
          simp only [hzπ] at this
          exact this.symm
      · have hd : Continuous fun z : (T × Nearby M) × E => (π z.2, z.1.1) := by fun_prop
        exact mem_of_superset ((isClosed_diagonal.isOpen_compl.preimage hd).mem_nhds
          (x := ((π e, base M), y)) hye) fun z hz _ hzπ => absurd hzπ hz
    · exact (hc.eventually (eventually_notMem_nearby hyM)).mono fun z hz hzM => absurd hzM hz
  filter_upwards [hO.mem_nhds hO₀, h1, h2, h3] with w hwO hw1 hw2 hw3
  refine ⟨(hval w hwO).1, hw1, (hval w hwO).2, ⟨{t | (t, w.2) ∈ O}, fun t => σ (t, w.2),
    hO.preimage (by fun_prop), fun t ht => (hσ.1 (t, w.2) ht).contDiffWithinAt,
    fun t ht => hval (t, w.2) ht, ?_⟩, fun e' he' hes' hπ => hw3 e' hes' he' hπ⟩
  have h4 : Tendsto (fun e' => (e', w.2)) (𝓝 (σ w)) (𝓝 (σ w, w.2)) :=
    (Continuous.prodMk_left w.2).tendsto _
  exact h4.eventually hw2

/-- The pairs of a closed submanifold and one of its points form a fibrewise submanifold of
`E × SubmanifoldSpace univ d`. -/
theorem isFibrewiseSubmanifold_universal : Canon.Bordism.IsFibrewiseSubmanifold d
    {z : E × SubmanifoldSpace (univ : Set E) d | z.1 ∈ Subtype.val z.2} := by
  refine CobordismSingularities.Collar.isFibrewiseSubmanifold_of_graph ?_
  rintro ⟨c, M : ClosedSubmanifold (univ : Set E) d⟩ (hc : c ∈ M.1)
  obtain ⟨T, π, hT, hπ, hg⟩ := exists_isGraphAt M.2.2.2 hc
  obtain ⟨s, hs, hsu⟩ : ∃ s > 0, ∀ e' ∈ M.1, dist e' c ≤ s → π e' = π c → e' = c := by
    obtain ⟨B, σ, -, -, -, hu⟩ := hg
    obtain ⟨s, hs, hsu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hu
    refine ⟨s, hs, fun e' he' hd hπe => ?_⟩
    rw [← (hsu hd he').2, hπe, (hu.self_of_nhds hc).2]
  let O : Set (T × SubmanifoldSpace (univ : Set E) d) :=
    {z | ∃ e, IsOnlyPoint π c s (Subtype.val z.2) z.1 e}
  let σ : T × SubmanifoldSpace (univ : Set E) d → E := fun z =>
    Classical.epsilon (IsOnlyPoint π c s (Subtype.val z.2) z.1)
  have hσ : ∀ z ∈ O, IsOnlyPoint π c s (Subtype.val z.2) z.1 (σ z) := fun z hz =>
    Classical.epsilon_spec hz
  have hσu : ∀ {z e}, IsOnlyPoint π c s (Subtype.val z.2) z.1 e → σ z = e := fun {z e} h =>
    h.2.2.2.2 _ (hσ z ⟨e, h⟩).1 (hσ z ⟨e, h⟩).2.1.le (hσ z ⟨e, h⟩).2.2.1
  have hO : IsOpen O := isOpen_of_forall_nearby fun t N ⟨e, he⟩ => by
    obtain ⟨-, σ', -, -, -, h⟩ := he.exists_section
    exact h.mono fun w hw => ⟨_, hw⟩
  refine ⟨T, π, O, {z | dist z.1 c < s ∧ (π z.1, z.2) ∈ O}, σ, hT, hπ, hO,
    (isOpen_lt (by fun_prop) continuous_const :
      IsOpen {z : E × SubmanifoldSpace (univ : Set E) d | dist z.1 c < s}).inter
      (hO.preimage (by fun_prop : Continuous fun z : E × SubmanifoldSpace (univ : Set E) d =>
        (π z.1, z.2))),
    ⟨by simpa using hs, c, hc, by simpa using hs, rfl, hg, hsu⟩, ?_,
    fun z hz => ⟨(hσ z hz).1, (hσ z hz).2.2.1⟩, fun z hz hzS => ⟨hz.2, ?_⟩⟩
  · have hloc : ∀ (t : T) (N : ClosedSubmanifold (univ : Set E) d), (t, N) ∈ O →
        ∃ (O' : Set (T × Nearby N)) (σ' : T × Nearby N → E), IsOpen O' ∧
          Canon.Bordism.IsSmoothAlongFibres σ' O' ∧ (t, base N) ∈ O' ∧
            ∀ᶠ w : T × Nearby N in 𝓝 (t, base N), (w.1, w.2.sub) ∈ O ∧
              ∀ᶠ t' in 𝓝 w.1, σ (t', w.2.sub) = σ' (t', w.2) := fun t N ⟨e, he⟩ => by
      obtain ⟨O', σ', hO', hσ', htO', h⟩ := he.exists_section
      refine ⟨O', σ', hO', hσ', htO', h.eventually_nhds.mono fun w hw =>
        ⟨⟨_, hw.self_of_nhds⟩, ?_⟩⟩
      have hc : Tendsto (fun t' => (t', w.2)) (𝓝 w.1) (𝓝 w) :=
        (Continuous.prodMk_left w.2).tendsto _
      exact (hc.eventually hw).mono fun t' ht' => hσu (z := (t', w.2.sub)) ht'
    refine ⟨?_, fun i => (continuousOn_open_iff hO).2 fun V hV => ?_⟩
    · rintro ⟨t, N : ClosedSubmanifold (univ : Set E) d⟩ hz
      obtain ⟨O', σ', -, hσ', htO', h⟩ := hloc t N hz
      exact (hσ'.1 _ htO').congr_of_eventuallyEq h.self_of_nhds.2
    · refine isOpen_of_forall_nearby fun t N ⟨hz, hzV⟩ => ?_
      obtain ⟨O', σ', hO', hσ', htO', h⟩ := hloc t N hz
      have hi := (hσ'.2 i).continuousAt (hO'.mem_nhds htO')
      have heq : ∀ᶠ w : T × Nearby N in 𝓝 (t, base N), (w.1, w.2.sub) ∈ O ∧
          iteratedFDeriv ℝ i (fun t' => σ (t', w.2.sub)) w.1 =
            iteratedFDeriv ℝ i (fun t' => σ' (t', w.2)) w.1 :=
        h.mono fun w hw => ⟨hw.1, (EventuallyEq.iteratedFDeriv ℝ hw.2 i).eq_of_nhds⟩
      have hV' := hi.eventually (hV.mem_nhds (mem_of_eq_of_mem heq.self_of_nhds.2.symm hzV))
      filter_upwards [heq, hV'] with w hw hwV
      exact ⟨hw.1, show iteratedFDeriv ℝ i (fun t' => σ (t', w.2.sub)) w.1 ∈ V from hw.2 ▸ hwV⟩
  · exact ((hσ _ hz.2).2.2.2.2 z.1 hzS hz.1.le rfl).symm

end Graph

end Links5.SubmanifoldSpace

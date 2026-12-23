import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Topology.PrincipalBundle
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Higher homotopy groups of the base of Milnor's universal bundle

Homotopies into the base of a locally trivial map lift, and they stay constant where they are
constant.  As the infinite join is contractible, this compares the homotopy groups of `B G` with
those of the topological group `G` one dimension lower.

## Main results

* `Bundle.exists_lift`: the homotopy lifting property over a compact metric space, relative to
  the points whose track is constant.
* `MilnorJoin.subsingleton_homotopyGroup_succ_base`: if every generalized loop of dimension `m`
  in `G` is null-homotopic then `π_(m+1) (B G)` is trivial.
* `MilnorJoin.infinite_homotopyGroup_succ_base`: if `π_m (G, 1)` is infinite then so is
  `π_(m+1) (B G)`.
-/

open Set Topology Metric
open scoped unitInterval Topology.Homotopy

namespace Bundle

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  {p : E → B} {Y : Type*}

/-- One step of the lifting: a lift defined up to the time `τ` is extended to the time `τ'`
through one trivialisation, whose base set contains the homotopy between the two times wherever
they differ. -/
theorem exists_lift_step [TopologicalSpace Y] (e : Trivialization F p) (h : C(Y × I, B))
    (τ τ' : C(Y, I)) (hle : ∀ y, τ y ≤ τ' y) {K : Set Y} (hK : IsClosed K)
    (hne : ∀ y, τ y ≠ τ' y → y ∈ K)
    (hbase : ∀ y ∈ K, ∀ s, τ y ≤ s → s ≤ τ' y → h (y, s) ∈ e.baseSet) (g : Y → E)
    (L : C(Y × I, E)) (hL : ∀ y s, p (L (y, s)) = h (y, min s (τ y)))
    (hL0 : ∀ y, L (y, 0) = g y)
    (hLc : ∀ y, (∀ s, h (y, s) = h (y, 0)) → ∀ s, L (y, s) = g y) :
    ∃ L' : C(Y × I, E), (∀ y s, p (L' (y, s)) = h (y, min s (τ' y))) ∧
      (∀ y, L' (y, 0) = g y) ∧
      ∀ y, (∀ s, h (y, s) = h (y, 0)) → ∀ s, L' (y, s) = g y := by
  classical
  let v : Y × I → I := fun z => max (τ z.1) (min z.2 (τ' z.1))
  let top : Y × I → E := fun z => L (z.1, τ z.1)
  let A : Set (Y × I) := {z | z.2 ≤ τ z.1} ∪ {z | τ z.1 = τ' z.1}
  let A' : Set (Y × I) := {z | z.1 ∈ K ∧ τ z.1 ≤ z.2}
  let next : Y × I → E := fun z => e.toOpenPartialHomeomorph.symm (h (z.1, v z), (e (top z)).2)
  let L' : Y × I → E := fun z => if z ∈ A then L (z.1, min z.2 (τ z.1)) else next z
  have hp : ∀ z, p (top z) = h (z.1, τ z.1) := fun z => by
    simp only [top, hL, min_self]
  have hv : ∀ z ∈ A', h (z.1, v z) ∈ e.baseSet := fun z hz =>
    hbase _ hz.1 _ (le_max_left _ _) (max_le (hle _) (min_le_right _ _))
  have htop : ∀ z ∈ A', top z ∈ e.source := fun z hz => by
    rw [e.mem_source, hp]
    exact hbase _ hz.1 _ le_rfl (hle _)
  have hvA : ∀ z ∈ A, τ z.1 ≤ z.2 → v z = τ z.1 := by
    rintro z (hz | hz) hz'
    · exact max_eq_left ((min_le_left _ _).trans hz)
    · exact max_eq_left ((min_le_right _ _).trans (le_of_eq hz.symm))
  have hagree : ∀ z ∈ A', L' z = next z := fun z hz => by
    by_cases hA : z ∈ A
    · simp only [L', if_pos hA, next, hvA z hA hz.2, ← hp, min_eq_right hz.2]
      exact (e.symm_apply_mk_proj (htop z hz)).symm
    · exact if_neg hA
  have hcov : ∀ z : Y × I, z ∈ A ∪ A' := fun z => by
    by_cases hA : z ∈ A
    · exact Or.inl hA
    · simp only [A, mem_union, mem_ofPred_eq, not_or, not_le] at hA
      exact Or.inr ⟨hne _ hA.2, hA.1.le⟩
  have hAc : IsClosed A := (isClosed_le (by fun_prop) (by fun_prop)).union
    (isClosed_eq (by fun_prop) (by fun_prop))
  have hA'c : IsClosed A' := (hK.preimage continuous_fst).inter
    (isClosed_le (by fun_prop) (by fun_prop))
  have h1 : ContinuousOn L' A :=
    (Continuous.continuousOn (by fun_prop : Continuous fun z : Y × I =>
      L (z.1, min z.2 (τ z.1)))).congr fun z hz => if_pos hz
  have h2 : ContinuousOn L' A' := by
    refine ContinuousOn.congr ?_ hagree
    have h3 : ContinuousOn (fun z => e (top z)) A' :=
      e.toOpenPartialHomeomorph.continuousOn_toFun.comp
        (Continuous.continuousOn (show Continuous top by fun_prop)) htop
    exact e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (ContinuousOn.prodMk (Continuous.continuousOn (by fun_prop)) h3.snd)
      fun z hz => e.mem_target.2 (hv z hz)
  have hcont : Continuous L' := by
    rw [← continuousOn_univ, ← eq_univ_of_forall hcov]
    exact h1.union_of_isClosed h2 hAc hA'c
  refine ⟨⟨L', hcont⟩, fun y s => ?_, fun y => ?_, fun y hy s => ?_⟩
  · change p (L' (y, s)) = _
    by_cases hA : (y, s) ∈ A
    · simp only [L', if_pos hA, hL, min_assoc, min_self]
      rcases hA with hz | hz
      · rw [min_eq_left (show s ≤ τ y from hz), min_eq_left (le_trans hz (hle y))]
      · rw [show τ y = τ' y from hz]
    · have hz : (y, s) ∈ A' := (hcov (y, s)).resolve_left hA
      simp only [L', if_neg hA, next, e.proj_symm_apply' (hv _ hz), v]
      congr 2
      exact max_eq_right (le_min hz.2 (hle y))
  · change L' (y, 0) = _
    simp only [L', if_pos (show (y, (0 : I)) ∈ A from Or.inl unitInterval.nonneg'),
      min_eq_left (show (0 : I) ≤ τ y from unitInterval.nonneg'), hL0]
  · change L' (y, s) = _
    by_cases hA : (y, s) ∈ A
    · simp only [L', if_pos hA, hLc y hy]
    · have hz : (y, s) ∈ A' := (hcov (y, s)).resolve_left hA
      simp only [L', if_neg hA, next]
      rw [hy, ← hy (τ y), ← hp (y, s), e.symm_apply_mk_proj (htop _ hz)]
      exact hLc y hy _

/-- **Homotopy lifting.** A homotopy of a compact metric space into the base of a locally trivial
map lifts with any given lift at time `0`, and the lift of a constant track is constant. -/
theorem exists_lift (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet) [PseudoMetricSpace Y]
    [CompactSpace Y] (h : C(Y × I, B)) (g : C(Y, E)) (hg : ∀ y, p (g y) = h (y, 0)) :
    ∃ L : C(Y × I, E), (∀ y s, p (L (y, s)) = h (y, s)) ∧ (∀ y, L (y, 0) = g y) ∧
      ∀ y, (∀ s, h (y, s) = h (y, 0)) → ∀ s, L (y, s) = g y := by
  classical
  choose e he using hp
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := fun b => h ⁻¹' (e b).baseSet) (fun b => (e b).open_baseSet.preimage h.continuous)
    fun z _ => mem_iUnion.2 ⟨h z, he (h z)⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  obtain ⟨t, -, ht, htcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := Y)) (half_pos hδ)
  obtain ⟨M, c, hc⟩ : ∃ (M : ℕ) (c : Fin M → Y), ∀ y, ∃ i, dist y (c i) < δ / 2 := by
    refine ⟨ht.toFinset.card, fun i => (ht.toFinset.equivFin.symm i : Y), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (htcov (mem_univ y))
    exact ⟨ht.toFinset.equivFin ⟨x, ht.mem_toFinset.2 hx⟩, by
      simpa only [Equiv.symm_apply_apply] using mem_ball.1 hxy⟩
  let φ : Fin M → Y → ℝ := fun i y => max 0 (δ / 2 - dist y (c i))
  have hφ0 : ∀ i y, 0 ≤ φ i y := fun i y => le_max_left _ _
  have hpos : ∀ y, 0 < ∑ i, φ i y := fun y => by
    obtain ⟨i, hi⟩ := hc y
    exact Finset.sum_pos' (fun i _ => hφ0 i y)
      ⟨i, Finset.mem_univ i, lt_max_of_lt_right (sub_pos.2 hi)⟩
  let S : ℕ → Y → ℝ := fun m y =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin M => (i : ℕ) < m), φ i y) / ∑ i, φ i y
  have hS0 : ∀ m y, 0 ≤ S m y := fun m y =>
    div_nonneg (Finset.sum_nonneg fun i _ => hφ0 i y) (hpos y).le
  have hS1 : ∀ m y, S m y ≤ 1 := fun m y => (div_le_one (hpos y)).2
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hφ0 i y)
  let τ : ℕ → ℕ → C(Y, I) := fun j m =>
    ⟨fun y => projIcc (0 : ℝ) 1 zero_le_one ((j + S m y) / (N + 1)), by
      refine continuous_projIcc.comp ((continuous_const.add ?_).div_const _)
      exact Continuous.div (by fun_prop) (by fun_prop) fun y => (hpos y).ne'⟩
  have key : ∀ j, j ≤ N → ∀ m, m ≤ M → (∃ L : C(Y × I, E),
      (∀ y s, p (L (y, s)) = h (y, min s (τ j 0 y))) ∧ (∀ y, L (y, 0) = g y) ∧
      ∀ y, (∀ s, h (y, s) = h (y, 0)) → ∀ s, L (y, s) = g y) →
      ∃ L : C(Y × I, E), (∀ y s, p (L (y, s)) = h (y, min s (τ j m y))) ∧
      (∀ y, L (y, 0) = g y) ∧ ∀ y, (∀ s, h (y, s) = h (y, 0)) → ∀ s, L (y, s) = g y := by
    intro j hj m hm hbase
    induction m with
    | zero => exact hbase
    | succ m ih =>
      obtain ⟨L, hL, hL0, hLc⟩ := ih (by omega)
      have hmono : ∀ y, τ j m y ≤ τ j (m + 1) y := fun y =>
        monotone_projIcc (zero_le_one (α := ℝ)) (by
        gcongr
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => by simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩)
          fun i _ _ => hφ0 i y) (hpos y).le)
      have hj0 : (0 : ℝ) ≤ j / (N + 1) := by positivity
      have hj1 : (j : ℝ) / (N + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast hj.trans N.le_succ
      let s₀ : I := ⟨j / (N + 1), hj0, hj1⟩
      obtain ⟨b, hb⟩ := hball (c ⟨m, by omega⟩, s₀) (mem_univ _)
      refine exists_lift_step (e b) h (τ j m) (τ j (m + 1)) hmono
        (K := closedBall (c ⟨m, by omega⟩) (δ / 2)) isClosed_closedBall ?_ ?_ g L hL hL0 hLc
      · intro y hy
        by_contra hyK
        refine hy (Subtype.ext (congrArg (fun r : ℝ => max 0 (min 1 ((j + r) / (N + 1)))) ?_))
        refine congrArg (· / _) (Finset.sum_subset (fun i hi => ?_) fun i hi hi' => ?_)
        · simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
          have hi'' : i = ⟨m, by omega⟩ := Fin.ext (show (i : ℕ) = m by omega)
          rw [mem_closedBall, not_le, ← hi''] at hyK
          exact max_eq_left (by linarith)
      · intro y hy s hs hs'
        refine hb ?_
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨(mem_closedBall.1 hy).trans_lt (half_lt_self hδ), ?_⟩
        have l1 : (j : ℝ) / (N + 1) ≤ τ j m y := by
          change _ ≤ max 0 (min 1 _)
          exact le_max_of_le_right (le_min hj1 (by gcongr; linarith [hS0 m y]))
        have l2 : (τ j (m + 1) y : ℝ) ≤ j / (N + 1) + 1 / (N + 1) := by
          change max 0 (min 1 _) ≤ _
          refine max_le (by positivity) ((min_le_right _ _).trans ?_)
          rw [← add_div]
          gcongr
          exact hS1 _ y
        have a1 : (τ j m y : ℝ) ≤ s := hs
        have a2 : (s : ℝ) ≤ τ j (m + 1) y := hs'
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> · simp only [s₀]; linarith
  have hSM : ∀ y, S M y = 1 := fun y => by
    rw [← div_self (hpos y).ne']
    exact congrArg (· / _) (Finset.sum_congr (Finset.filter_true_of_mem fun i _ => i.2)
      fun _ _ => rfl)
  have hS00 : ∀ y, S 0 y = 0 := fun y => by simp [S]
  have hjoin : ∀ j, τ j M = τ (j + 1) 0 := fun j => ContinuousMap.ext fun y => by
    simp only [τ, ContinuousMap.coe_mk, hSM, hS00, Nat.cast_succ, add_zero]
  have main : ∀ j, j ≤ N + 1 → ∃ L : C(Y × I, E),
      (∀ y s, p (L (y, s)) = h (y, min s (τ j 0 y))) ∧ (∀ y, L (y, 0) = g y) ∧
      ∀ y, (∀ s, h (y, s) = h (y, 0)) → ∀ s, L (y, s) = g y := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨g.comp ContinuousMap.fst, fun y s => ?_, fun y => rfl, fun y _ s => rfl⟩
      have h0 : τ 0 0 y = 0 := by
        simp [τ, hS00]
      rw [h0, min_eq_right (show (0 : I) ≤ s from unitInterval.nonneg')]
      exact hg y
    | succ j ih =>
      have := key j (by omega) M le_rfl (ih (by omega))
      rwa [hjoin] at this
  obtain ⟨L, hL, hL0, hLc⟩ := main (N + 1) le_rfl
  refine ⟨L, fun y s => ?_, hL0, hLc⟩
  have h1 : τ (N + 1) 0 y = 1 := by
    simp only [τ, ContinuousMap.coe_mk, hS00, add_zero, Nat.cast_succ]
    rw [div_self (by positivity)]
    exact projIcc_of_right_le _ le_rfl
  rw [hL, h1, min_eq_left (show s ≤ (1 : I) from unitInterval.le_one')]

end Bundle

namespace MilnorJoin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The projection of Milnor's bundle is locally trivial. -/
theorem exists_trivialization (b : Base G) :
    ∃ e : Bundle.Trivialization G (proj G), b ∈ e.baseSet :=
  (isPrincipalBundle_proj (G := G) b).imp fun _ h => h.1

/-- Two maps into the join with the same projection differ by a continuous map to the group. -/
theorem exists_smul_eq {Z : Type*} [TopologicalSpace Z] (a b : C(Z, Point G))
    (h : ∀ z, proj G (a z) = proj G (b z)) :
    ∃ d : C(Z, G), ∀ z, d z • b z = a z := by
  choose d hd using fun z => proj_eq_proj_iff.1 (h z)
  refine ⟨⟨d, continuous_iff_continuousAt.2 fun z => ?_⟩, hd⟩
  obtain ⟨i, hi⟩ := exists_weight_ne_zero (b z)
  have hO : IsOpen {w | (b w).weight i ≠ 0} := (isOpen_weight_ne_zero i).preimage b.continuous
  have hw : ∀ w, (b w).weight i = (a w).weight i := fun w => by rw [← hd w, smul_weight]
  have hc : ContinuousOn (fun w => (a w).coord i * ((b w).coord i)⁻¹)
      {w | (b w).weight i ≠ 0} :=
    ((continuousOn_coord i).comp a.continuous.continuousOn fun w hw' => by
        change (a w).weight i ≠ 0
        rw [← hw w]
        exact hw').mul
      ((continuousOn_coord i).comp b.continuous.continuousOn fun w hw' => hw').inv
  refine (hc.congr fun w hw' => ?_).continuousAt (hO.mem_nhds hi)
  rw [← hd w, smul_coord_of_ne hw', mul_inv_cancel_right]

variable {m : ℕ}

/-- Cubes of dimension `m + 1` are pairs of a cube of dimension `m` and a time. -/
theorem cons_mem_boundary {s : I} {y : Fin m → I}
    (h : (s = 0 ∨ s = 1) ∨ y ∈ Cube.boundary (Fin m)) :
    (Fin.cons s y : Fin (m + 1) → I) ∈ Cube.boundary (Fin (m + 1)) := by
  rcases h with h | ⟨i, hi⟩
  · exact ⟨0, by simpa using h⟩
  · exact ⟨i.succ, by simpa using hi⟩

/-- The time and the cube of a boundary point of a cube of dimension `m + 1`. -/
theorem of_mem_boundary {x : Fin (m + 1) → I} (h : x ∈ Cube.boundary (Fin (m + 1))) :
    (x 0 = 0 ∨ x 0 = 1) ∨ Fin.tail x ∈ Cube.boundary (Fin m) := by
  obtain ⟨i, hi⟩ := h
  induction i using Fin.cases with
  | zero => exact Or.inl hi
  | succ j => exact Or.inr ⟨j, hi⟩

/-- The track in the first coordinate of a generalized loop of dimension `m + 1`. -/
noncomputable def track {X : Type*} [TopologicalSpace X] {x : X} (f : Ω^ (Fin (m + 1)) X x) :
    C((Fin m → I) × I, X) :=
  ⟨fun z => f (Fin.cons z.2 z.1 : Fin (m + 1) → I), by fun_prop⟩

theorem track_eq {X : Type*} [TopologicalSpace X] {x : X} (f : Ω^ (Fin (m + 1)) X x)
    (y : Fin m → I) (s : I) (h : (s = 0 ∨ s = 1) ∨ y ∈ Cube.boundary (Fin m)) :
    track f (y, s) = x :=
  f.2 _ (cons_mem_boundary h)

/-- If every generalized loop of dimension `m` in `G` is null-homotopic, then the homotopy group
of dimension `m + 1` of `B G` is trivial. -/
theorem subsingleton_homotopyGroup_succ_base (m : ℕ)
    (hG : ∀ γ : Ω^ (Fin m) G 1, GenLoop.Homotopic γ GenLoop.const) (b : Base G) :
    Subsingleton (π_ (m + 1) (Base G) b) := by
  obtain ⟨e₀, rfl⟩ := surjective_proj (G := G) b
  rw [HomotopyGroup.subsingleton_iff]
  intro f
  obtain ⟨L, hL, hL0, hLc⟩ := Bundle.exists_lift exists_trivialization (track f)
    (ContinuousMap.const _ e₀) fun y => (track_eq f y 0 (Or.inl (Or.inl rfl))).symm
  have hside : ∀ y ∈ Cube.boundary (Fin m), ∀ s, L (y, s) = e₀ := fun y hy =>
    hLc y fun s => (track_eq f y s (Or.inr hy)).trans (track_eq f y 0 (Or.inr hy)).symm
  obtain ⟨d, hd⟩ := exists_smul_eq (L.comp (ContinuousMap.prodMk (.id _) (.const _ 1)))
    (ContinuousMap.const (Fin m → I) e₀) fun y => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.id_apply,
        ContinuousMap.const_apply, hL]
      exact track_eq f y 1 (Or.inl (Or.inr rfl))
  have hd1 : ∀ y ∈ Cube.boundary (Fin m), d y = 1 := fun y hy =>
    eq_one_of_smul_eq ((hd y).trans (hside y hy 1))
  obtain ⟨Γ⟩ := hG ⟨d, hd1⟩
  let P : C((Fin (m + 1) → I), Point G) :=
    ⟨fun x => if (x 0 : ℝ) ≤ 1 / 2 then L (Fin.tail x, projIcc 0 1 zero_le_one (2 * x 0))
      else Γ (projIcc 0 1 zero_le_one (2 * x 0 - 1), Fin.tail x) • e₀, by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        fun x hx => ?_
      rw [show (2 : ℝ) * x 0 = 1 by linarith, sub_self, projIcc_right, projIcc_left]
      change L (Fin.tail x, (1 : I)) = Γ ((0 : I), Fin.tail x) • e₀
      rw [Γ.apply_zero]
      exact (hd _).symm⟩
  have hP : ∀ x ∈ Cube.boundary (Fin (m + 1)), P x = e₀ := fun x hx => by
    change (if _ then _ else _) = _
    rcases of_mem_boundary hx with (h | h) | h
    · simp [h, hL0]
    · norm_num [h]
    · split_ifs
      · exact hside _ h _
      · rw [Γ.eq_fst _ h, show (⟨d, hd1⟩ : Ω^ (Fin m) G 1).1 (Fin.tail x) = 1 from hd1 _ h,
          one_smul]
  let r : C(I × (Fin (m + 1) → I), Base G) :=
    ⟨fun z => track f (Fin.tail z.2, projIcc 0 1 zero_le_one
      ((1 - (z.1 : ℝ)) * z.2 0 + z.1 * (2 * z.2 0))), by fun_prop⟩
  have := HomotopyGroup.subsingleton_of_contractibleSpace (N := Fin (m + 1)) e₀
  have hP0 := (HomotopyGroup.subsingleton_iff.1 this) ⟨P, hP⟩
  have hr : GenLoop.Homotopic f (GenLoop.map ⟨proj G, continuous_proj⟩ ⟨P, hP⟩) := by
    refine ⟨{ toContinuousMap := r, map_zero_left := fun x => ?_, map_one_left := fun x => ?_,
              prop' := fun t x hx => ?_ }⟩
    · change track f (Fin.tail x, _) = f x
      simp [projIcc_val, track]
    · change track f (Fin.tail x, _) = proj G (if _ then _ else _)
      split_ifs with h
      · rw [hL]; simp
      · rw [projIcc_of_right_le (x := _) zero_le_one (by push_cast; linarith [not_le.1 h])]
        refine (track_eq f _ _ (Or.inl (Or.inr rfl))).trans (Quotient.sound ?_)
        exact MulAction.orbitRel_apply.2 ⟨(Γ _)⁻¹, inv_smul_smul _ _⟩
    · change track f (Fin.tail x, _) = f x
      rw [show f x = _ from f.2 x hx]
      refine track_eq f _ _ ((of_mem_boundary hx).imp_left ?_)
      rintro (h | h)
      · left; simp [h]
      · right; exact projIcc_of_right_le _ (by
        change (1 : ℝ) ≤ (1 - (t : ℝ)) * (x 0 : ℝ) + (t : ℝ) * (2 * (x 0 : ℝ))
        rw [h]
        push_cast
        linarith [t.2.1])
  refine hr.trans ?_
  have := hP0.map ⟨proj G, continuous_proj⟩
  exact this

/-- If the homotopy group of dimension `m` of `G` is infinite, then so is that of dimension
`m + 1` of `B G`. -/
theorem infinite_homotopyGroup_succ_base (m : ℕ) [Nonempty (Fin m)] [Infinite (π_ m G 1)]
    (b : Base G) : Infinite (π_ (m + 1) (Base G) b) := by
  obtain ⟨e₀, rfl⟩ := surjective_proj (G := G) b
  have hnull := HomotopyGroup.subsingleton_iff.1
    (HomotopyGroup.subsingleton_of_contractibleSpace (N := Fin m) e₀)
  have cone : ∀ γ : Ω^ (Fin m) G 1, ∃ C : C((Fin (m + 1) → I), Point G),
      (∀ x, x 0 = 0 → C x = e₀) ∧
      (∀ x : Fin (m + 1) → I, Fin.tail x ∈ Cube.boundary (Fin m) → C x = e₀) ∧
      ∀ x : Fin (m + 1) → I, x 0 = 1 → C x = γ (Fin.tail x) • e₀ := by
    intro γ
    let γe : Ω^ (Fin m) (Point G) e₀ :=
      ⟨⟨fun y => γ y • e₀, by fun_prop⟩, fun y hy => by
        change γ y • e₀ = e₀
        rw [show γ y = 1 from γ.2 y hy, one_smul]⟩
    obtain ⟨H⟩ := (hnull γe).symm
    refine ⟨⟨fun x => H (x 0, Fin.tail x), by fun_prop⟩, fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · change H (x 0, _) = _
      rw [hx, H.apply_zero]; rfl
    · exact H.eq_fst _ hx
    · change H (x 0, _) = _
      rw [hx, H.apply_one]; rfl
  choose C hC0 hCs hC1 using cone
  let Φ : Ω^ (Fin m) G 1 → Ω^ (Fin (m + 1)) (Base G) (proj G e₀) := fun γ =>
    ⟨(ContinuousMap.mk (proj G) continuous_proj).comp (C γ), fun x hx => by
      change proj G (C γ x) = _
      rcases of_mem_boundary hx with (h | h) | h
      · rw [hC0 γ x h]
      · rw [hC1 γ x h]; exact proj_eq_proj_iff.2 ⟨γ _, rfl⟩
      · rw [hCs γ x h]⟩
  have hΦ : ∀ γ γ', GenLoop.Homotopic (Φ γ) (Φ γ') → GenLoop.Homotopic γ γ' := by
    intro γ γ' ⟨H⟩
    let h : C((I × (Fin m → I)) × I, Base G) :=
      ⟨fun z => H (z.1.1, (Fin.cons z.2 z.1.2 : Fin (m + 1) → I)), by fun_prop⟩
    have hb : ∀ u y s, ((s = 0 ∨ s = 1) ∨ y ∈ Cube.boundary (Fin m)) →
        h ((u, y), s) = proj G e₀ := fun u y s hys =>
      (H.eq_fst u (cons_mem_boundary hys)).trans ((Φ γ).2 _ (cons_mem_boundary hys))
    obtain ⟨L, hL, hL0, hLc⟩ := Bundle.exists_lift exists_trivialization h
      (ContinuousMap.const _ e₀) fun z => (hb z.1 z.2 0 (Or.inl (Or.inl rfl))).symm
    have hside : ∀ u, ∀ y ∈ Cube.boundary (Fin m), ∀ s, L ((u, y), s) = e₀ := fun u y hy =>
      hLc (u, y) fun s => (hb u y s (Or.inr hy)).trans (hb u y 0 (Or.inr hy)).symm
    obtain ⟨δ, hδ⟩ := exists_smul_eq (L.comp (ContinuousMap.prodMk (.id _) (.const _ 1)))
      (ContinuousMap.const (I × (Fin m → I)) e₀) fun z => by
        change proj G (L (z, 1)) = _
        rw [hL]; exact hb z.1 z.2 1 (Or.inl (Or.inr rfl))
    have hδ1 : ∀ u, ∀ y ∈ Cube.boundary (Fin m), δ (u, y) = 1 := fun u y hy =>
      eq_one_of_smul_eq ((hδ (u, y)).trans (hside u y hy 1))
    have side : ∀ (u : I) (α : Ω^ (Fin m) G 1),
        (∀ x, H (u, x) = Φ α x) →
        GenLoop.Homotopic ⟨⟨fun y => δ (u, y), by fun_prop⟩, hδ1 u⟩ α := by
      intro u α hα
      obtain ⟨ε, hε⟩ := exists_smul_eq
        ((C α).comp ⟨fun z : (Fin m → I) × I => (Fin.cons z.2 z.1 : Fin (m + 1) → I), by fun_prop⟩)
        (L.comp ⟨fun z : (Fin m → I) × I => ((u, z.1), z.2), by fun_prop⟩) fun z => by
          change proj G (C α _) = proj G (L _)
          rw [hL]
          exact (hα _).symm
      have hε0 : ∀ y, ε (y, 0) = 1 := fun y => by
        refine eq_one_of_smul_eq (x := e₀) ?_
        have := hε (y, 0)
        change _ • L ((u, y), 0) = C α (Fin.cons 0 y) at this
        rw [hL0, hC0 α _ (Fin.cons_zero _ _)] at this
        exact this
      have hεs : ∀ y ∈ Cube.boundary (Fin m), ∀ s, ε (y, s) = 1 := fun y hy s => by
        refine eq_one_of_smul_eq (x := e₀) ?_
        have := hε (y, s)
        change _ • L ((u, y), s) = C α (Fin.cons s y) at this
        rw [hside u y hy, hCs α _ (by rwa [Fin.tail_cons])] at this
        exact this
      refine ⟨{
        toFun := fun z => ε (z.2, z.1) * δ (u, z.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun y => by
          change ε (y, 0) * _ = δ (u, y)
          rw [hε0, one_mul]
        map_one_left := fun y => ?_
        prop' := fun t y hy => by
          change ε (y, t) * _ = δ (u, y)
          rw [hεs y hy, one_mul] }⟩
      change ε (y, 1) * δ (u, y) = α y
      refine smul_left_injective e₀ ?_
      have := hε (y, 1)
      change _ • L ((u, y), 1) = C α (Fin.cons 1 y) at this
      rw [hC1 α _ (Fin.cons_zero _ _), Fin.tail_cons,
        show L ((u, y), 1) = δ (u, y) • e₀ from (hδ (u, y)).symm] at this
      simpa only [mul_smul] using this
    refine (side 0 γ fun x => H.apply_zero x).symm.trans
      (GenLoop.Homotopic.trans ?_ (side 1 γ' fun x => H.apply_one x))
    refine ⟨{ toContinuousMap := δ, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl,
              prop' := fun t y hy => ?_ }⟩
    exact (hδ1 t y hy).trans (hδ1 0 y hy).symm
  refine Infinite.of_injective
    (fun z : π_ m G 1 => (Quotient.mk _ (Φ z.out) : π_ (m + 1) (Base G) (proj G e₀))) ?_
  intro z z' h
  rw [← z.out_eq, ← z'.out_eq]
  exact Quotient.sound (hΦ _ _ (Quotient.exact h))

end MilnorJoin

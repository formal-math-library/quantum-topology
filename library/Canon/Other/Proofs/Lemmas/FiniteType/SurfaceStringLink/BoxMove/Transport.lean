import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Component
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionUnique
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube

/-!
# Moves carried along the motion of a bar

While no component meets a moving bar away from the middles of the slots, a thin enough box about
the bar is crossed in straight slots at every time, so it carries an insertion along: the moves in
the thin boxes at the two ends are isotopic.

## Main results

* `Canon.SlabTangle.BarFamily.exists_room`
* `Canon.SlabTangle.BarFamily.eventually_crossesStraight`
* `Canon.SlabTangle.BarFamily.eventually_exists_insertions`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

theorem MoveData.mem_obstacles {d : MoveData n h N} {p : Fin (N + 2)} :
    p ∈ d.obstacles ↔ ∃ j, d.colour p = Sum.inr j := by
  simp [MoveData.obstacles, Sum.isRight_iff]

theorem MoveData.notMem_obstacles {d : MoveData n h N} {p : Fin (N + 2)} :
    p ∉ d.obstacles ↔ ∃ i, d.colour p = Sum.inl i := by
  rcases hd : d.colour p with i | j <;> simp [MoveData.mem_obstacles, hd]

/-- A positive embedding after the squeeze towards the bar is positive. -/
theorem isPositiveEmbedding_comp_barShrink {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) {δ : ℝ} (hδ : 0 < δ) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ barShrink δ) := by
  have e1 : barShrink δ = Skein.axisAffine ![1, δ, δ] !₂[0, 0, (1 - δ) / 2] := by
    funext x
    ext c
    fin_cases c <;> simp [barShrink, Skein.axisAffine]
    ring
  rw [e1]
  exact he.comp_axisAffine (fun c => by fin_cases c <;> simp [hδ]) _

namespace BarFamily

variable {d : MoveData n h N} (F : BarFamily d)

/-- Near its middle the parameter of a slot on its component is continuous. -/
theorem exists_height (p : Fin (N + 2)) : ∃ ε > (0 : ℝ), ∃ T : ℝ × ℝ → ℝ,
    ∀ q : ℝ × ℝ, |q.2 - 1 / 2| < ε → ContinuousAt T q ∧ T q ∈ Ioo (0 : ℝ) 1 ∧
      (F.tangle q.1).component (d.colour p) (T q) = F.chart q.1 !₂[((p : ℕ) : ℝ) + 1, 0, q.2] := by
  obtain ⟨ε, hε, hs⟩ := F.straight
  classical
  choose! T hT using fun (q : ℝ × ℝ) (hq : |q.2 - 1 / 2| < ε) => hs p q.1 q.2 hq
  refine ⟨ε, hε, T, fun q hq => ⟨?_, hT q hq⟩⟩
  have hev : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.2 - 1 / 2| < ε :=
    ((continuous_snd.sub continuous_const).abs.tendsto q).eventually_lt_const hq
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_nhds_of_unique_mapClusterPt
    (hev.mono fun q' hq' => Ioo_subset_Icc_self (hT q' hq').1) fun t ht hcl => ?_
  refine ((F.tangle q.1).component_injective (k := d.colour p) (l := d.colour p) ht
    (Ioo_subset_Icc_self (hT q hq).1)
    (Eq.trans (b := F.chart q.1 !₂[((p : ℕ) : ℝ) + 1, 0, q.2]) ?_ (hT q hq).2.symm)).2
  by_contra hne
  let g : (ℝ × ℝ) × ℝ → V × V := fun r =>
    ((F.tangle r.1.1).component (d.colour p) r.2, F.chart r.1.1 !₂[((p : ℕ) : ℝ) + 1, 0, r.1.2])
  have hg : Continuous g := by
    refine Continuous.prodMk ?_ ?_
    · exact (F.contDiff_component_uncurry _).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact F.smooth_chart.continuous.comp (f := fun r : (ℝ × ℝ) × ℝ =>
        (r.1.1, !₂[((p : ℕ) : ℝ) + 1, 0, r.1.2])) (by fun_prop)
  have hW : {r | (g r).1 ≠ (g r).2} ∈ 𝓝 (q, t) :=
    (isClosed_eq (continuous_fst.comp hg) (continuous_snd.comp hg)).isOpen_compl.mem_nhds hne
  rw [nhds_prod_eq, mem_prod_iff] at hW
  obtain ⟨A, hA, B, hB, hAB⟩ := hW
  obtain ⟨q', ⟨hqB, hqA⟩, hq'⟩ :=
    (((mapClusterPt_iff_frequently.1 hcl B hB).and_eventually hA).and_eventually hev).exists
  exact hAB (mk_mem_prod hqA hqB) (hT q' hq').2

/-- While the bar has no meetings, round it there is room in which the charts stay in the slab
and meet the components only in the lines through the middles of the slots. -/
theorem exists_room {a b : ℝ} (hm : ∀ q ∈ F.meetings, q.1 ∉ Icc a b) :
    ∃ η > (0 : ℝ), ∀ s ∈ Icc a b, ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), ∀ v u, |v| < η →
      |u - 1 / 2| < η → F.chart s !₂[x, v, u] 2 ∈ Ioo η (1 - η) ∧
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, F.chart s !₂[x, v, u] = (F.tangle s).component k t →
        ∃ p : Fin (N + 2), d.colour p = k ∧ x = (p : ℕ) + 1 ∧ v = 0) ∧
      ∀ p : Fin (N + 2), x = (p : ℕ) + 1 → v = 0 →
        ∃ t ∈ Ioo (0 : ℝ) 1, (F.tangle s).component (d.colour p) t = F.chart s !₂[x, v, u] := by
  obtain ⟨ε, hε, hstr⟩ := F.straight
  let P : ((ℝ × ℝ) × ℝ) → ℝ × ℝ × ℝ → Prop := fun z r =>
    r.1 ∈ Icc a b → r.2.1 ∈ Icc (0 : ℝ) (N + 2 + 1) → r.2.2 ∈ Icc (0 : ℝ) 1 →
      |z.1.2 - 1 / 2| < ε ∧ F.chart r.1 !₂[r.2.1, z.1.1, z.1.2] 2 ∈ Ioo z.2 (1 - z.2) ∧
      ∀ k, F.chart r.1 !₂[r.2.1, z.1.1, z.1.2] = (F.tangle r.1).component k r.2.2 →
        ∃ p : Fin (N + 2), d.colour p = k ∧ r.2.1 = (p : ℕ) + 1 ∧ z.1.1 = 0
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) (N + 2 + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hP : ∀ᶠ z in 𝓝 (((0 : ℝ), (1 / 2 : ℝ)), (0 : ℝ)),
      ∀ r ∈ Icc a b ×ˢ Icc (0 : ℝ) (N + 2 + 1) ×ˢ Icc (0 : ℝ) 1, P z r := by
    refine hK.eventually_forall_of_forall_eventually fun r₀ hr₀ => ?_
    obtain ⟨s₀, x₀, t₀⟩ := r₀
    obtain ⟨hs₀, hx₀, ht₀⟩ := hr₀
    let E : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ → V := fun w =>
      F.chart w.2.1 !₂[w.2.2.1, w.1.1.1, w.1.1.2]
    have hE : Continuous E := F.smooth_chart.continuous.comp
      (f := fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ => (w.2.1, !₂[w.2.2.1, w.1.1.1, w.1.1.2]))
      (by fun_prop)
    have hbar : E ((((0 : ℝ), 1 / 2), 0), s₀, x₀, t₀) = F.chart s₀ (barPoint x₀) := rfl
    have h1 : ∀ᶠ w in 𝓝 ((((0 : ℝ), (1 / 2 : ℝ)), (0 : ℝ)), s₀, x₀, t₀),
        |w.1.1.2 - 1 / 2| < ε ∧ E w 2 ∈ Ioo w.1.2 (1 - w.1.2) := by
      have hE2 : Continuous fun w => E w 2 := (by fun_prop : Continuous fun y : V => y 2).comp hE
      have hb := F.mem_slab s₀ x₀ hx₀
      have hz : Continuous fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ => w.1.2 := by fun_prop
      refine (Continuous.tendsto (by fun_prop : Continuous fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ =>
        |w.1.1.2 - 1 / 2|) _ |>.eventually_lt_const (by simpa using hε)).and ?_
      exact ((hz.tendsto _).eventually_lt (hE2.tendsto _) (hbar ▸ hb.1)).and
        ((hE2.tendsto _).eventually_lt ((continuous_const.sub hz).tendsto _)
          (by show E _ 2 < 1 - (0 : ℝ); rw [sub_zero, hbar]; exact hb.2))
    have h2 : ∀ k, ∀ᶠ w in 𝓝 ((((0 : ℝ), (1 / 2 : ℝ)), (0 : ℝ)), s₀, x₀, t₀),
        E w = (F.tangle w.2.1).component k w.2.2.2 → w.2.2.2 ∈ Icc (0 : ℝ) 1 →
          ∃ p : Fin (N + 2), d.colour p = k ∧ w.2.2.1 = (p : ℕ) + 1 ∧ w.1.1.1 = 0 := by
      intro k
      have hC : Continuous fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ =>
          (F.tangle w.2.1).component k w.2.2.2 :=
        (F.contDiff_component_uncurry k).continuous.comp
          (f := fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ => (w.2.1, w.2.2.2)) (by fun_prop)
      by_cases he : F.chart s₀ (barPoint x₀) = (F.tangle s₀).component k t₀
      swap
      · exact Filter.Eventually.mono
          ((isClosed_eq hE hC).isOpen_compl.mem_nhds (x := ((((0 : ℝ), 1 / 2), 0), s₀, x₀, t₀)) he)
          fun w hw hh => absurd hh hw
      by_cases hx : ∀ p : Fin (N + 2), x₀ ≠ (p : ℕ) + 1
      · exact absurd hs₀ (hm (s₀, x₀, k, t₀) ⟨hx₀, ht₀, hx, he⟩)
      push Not at hx
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := (F.tangle s₀).component_injective
        (Ioo_subset_Icc_self (F.root_mem p s₀)) ht₀ ((F.root_eq p s₀).trans he)
      obtain ⟨ε', hε', T, hT⟩ := F.exists_height p
      have hin : ∀ z ∈ uIcc (1 / 2 - ε' / 2) (1 / 2 + ε' / 2), |z - 1 / 2| < ε' := fun z hz => by
        rw [uIcc_of_le (by linarith)] at hz
        rw [abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      have hcont : ∀ s, ContinuousOn (fun z => T (s, z))
          (uIcc (1 / 2 - ε' / 2) (1 / 2 + ε' / 2)) := fun s z hz =>
        ((hT (s, z) (hin z hz)).1.comp (f := fun z => (s, z))
          (Continuous.prodMk_right s).continuousAt).continuousWithinAt
      have hroot : T (s₀, 1 / 2) = F.root p s₀ := by
        obtain ⟨-, hm', he'⟩ := hT (s₀, 1 / 2) (by simpa using hε')
        exact ((F.tangle s₀).component_injective (Ioo_subset_Icc_self hm')
          (Ioo_subset_Icc_self (F.root_mem p s₀)) (he'.trans (F.root_eq p s₀).symm)).2
      have hinjT : InjOn (fun z => T (s₀, z)) (Icc (1 / 2 - ε' / 2) (1 / 2 + ε' / 2)) :=
        fun z hz z' hz' hzz => by
        rw [← uIcc_of_le (show 1 / 2 - ε' / 2 ≤ 1 / 2 + ε' / 2 by linarith)] at hz hz'
        obtain ⟨-, -, e1⟩ := hT (s₀, z) (hin z hz)
        obtain ⟨-, -, e2⟩ := hT (s₀, z') (hin z' hz')
        have hh := (F.isPositiveEmbedding s₀).1.injective
          (e1.symm.trans ((congrArg _ hzz).trans e2))
        simpa using congrArg (fun y : V => y 2) hh
      have hlt : ∀ z, |z - 1 / 2| < ε' →
          ContinuousAt (fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ => T (w.2.1, z))
            ((((0 : ℝ), 1 / 2), 0), s₀, ((p : ℕ) : ℝ) + 1, F.root p s₀) := fun z hz =>
        (hT (s₀, z) hz).1.comp (f := fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ => (w.2.1, z))
          (by fun_prop)
      have hl := hlt _ (hin _ left_mem_uIcc)
      have hr := hlt _ (hin _ right_mem_uIcc)
      have ht : ContinuousAt (fun w : ((ℝ × ℝ) × ℝ) × ℝ × ℝ × ℝ => w.2.2.2)
          ((((0 : ℝ), 1 / 2), 0), s₀, ((p : ℕ) : ℝ) + 1, F.root p s₀) := by fun_prop
      have hle : (1 : ℝ) / 2 - ε' / 2 ≤ 1 / 2 + ε' / 2 := by linarith
      have hbtw : ∀ᶠ w in 𝓝 ((((0 : ℝ), (1 / 2 : ℝ)), (0 : ℝ)), s₀, ((p : ℕ) : ℝ) + 1,
          F.root p s₀), w.2.2.2 ∈
            uIcc (T (w.2.1, 1 / 2 - ε' / 2)) (T (w.2.1, 1 / 2 + ε' / 2)) := by
        have hc0 := hcont s₀
        rw [uIcc_of_le hle] at hc0
        rcases hc0.strictMonoOn_of_injOn_Icc' hle hinjT with hmo | hmo
        · filter_upwards [hl.eventually_lt ht (hroot ▸ hmo ⟨le_rfl, hle⟩
            ⟨by linarith, by linarith⟩ (by linarith)), ht.eventually_lt hr (hroot ▸ hmo
            ⟨by linarith, by linarith⟩ ⟨hle, le_rfl⟩ (by linarith))] with w w1 w2
          exact Icc_subset_uIcc ⟨w1.le, w2.le⟩
        · filter_upwards [hr.eventually_lt ht (hroot ▸ hmo
            ⟨by linarith, by linarith⟩ ⟨hle, le_rfl⟩ (by linarith)),
            ht.eventually_lt hl (hroot ▸ hmo ⟨le_rfl, hle⟩
            ⟨by linarith, by linarith⟩ (by linarith))] with w w1 w2
          exact Icc_subset_uIcc' ⟨w1.le, w2.le⟩
      filter_upwards [hbtw] with w hw hh _
      obtain ⟨z, hz, hzT⟩ := intermediate_value_uIcc (hcont w.2.1) hw
      obtain ⟨-, -, e1⟩ := hT (w.2.1, z) (hin z hz)
      have hpt := (F.isPositiveEmbedding w.2.1).1.injective
        (hh.trans ((congrArg _ hzT.symm).trans e1))
      exact ⟨p, rfl, by simpa using congrArg (fun y : V => y 0) hpt,
        by simpa using congrArg (fun y : V => y 1) hpt⟩
    filter_upwards [h1, eventually_all.2 h2] with w hw1 hw2 _ _ hw3
    exact ⟨hw1.1, hw1.2, fun k hk => hw2 k hk hw3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hP
  refine ⟨r / 2, by linarith, fun s hs x hx v u hv hu => ?_⟩
  have hd : dist ((v, u), r / 2) (((0 : ℝ), (1 / 2 : ℝ)), (0 : ℝ)) < r := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨⟨by linarith, by linarith⟩, by rw [abs_of_pos (by linarith)]; linarith⟩
  have h0 := hball hd (s, x, 0) ⟨hs, hx, left_mem_Icc.2 zero_le_one⟩ hs hx
    (left_mem_Icc.2 zero_le_one)
  refine ⟨h0.2.1, fun k t ht hk => (hball hd (s, x, t) ⟨hs, hx, ht⟩ hs hx ht).2.2 k hk,
    fun p hxp hv0 => ?_⟩
  obtain ⟨t, ht, hte⟩ := hstr p s u h0.1
  exact ⟨t, ht, by rw [hte, hxp, hv0]⟩

/-- While the bar has no meetings, every thin enough box is crossed in straight slots, away from
the ends of the arcs. -/
theorem eventually_crossesStraight {a b : ℝ} (hm : ∀ q ∈ F.meetings, q.1 ∉ Icc a b) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc a b,
      CrossesStraight (F.chart s ∘ barShrink δ) d.obstacles (F.tangle s)) ∧
      ∃ η > (0 : ℝ), ∀ s ∈ Icc a b, ∀ i t, t < η ∨ 1 - η < t →
        (F.tangle s).toFun i t = !₂[(i : ℝ) + 1, 0, t] ∧
        (F.tangle s).toFun i t ∉ (F.chart s ∘ barShrink δ) '' slotBox (N + 2) := by
  obtain ⟨η, hη, hroom⟩ := F.exists_room hm
  obtain ⟨δ₀, hδ₀, hv⟩ := F.vertical
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η / 3 by linarith)] with δ hδ
  have hthin : ∀ x ∈ slotMargin (N + 2), x 0 ∈ Icc (0 : ℝ) (N + 2 + 1) ∧ |δ * x 1| < η ∧
      |1 / 2 + δ * (x 2 - 1 / 2) - 1 / 2| < η := fun x ⟨h0, h1, h2⟩ => by
    have e1 : |x 1| ≤ 3 := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have e2 : |x 2 - 1 / 2| ≤ 3 := abs_le.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    refine ⟨by simpa using h0, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hδ.1]
      nlinarith [hδ.1, hδ.2]
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ.1]
      nlinarith [hδ.1, hδ.2]
  refine ⟨fun s hs => ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    min δ₀ η, lt_min hδ₀ hη, fun s hs i t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨e0, e1, e2⟩ := hthin x hx
    have h2 := (hroom s hs _ e0 _ _ e1 e2).1
    exact ⟨hη.trans h2.1, h2.2.trans (by linarith)⟩
  · obtain ⟨e0, e1, e2⟩ := hthin x hx
    obtain ⟨h2, hmeet, hline⟩ := hroom s hs _ e0 _ _ e1 e2
    refine ((F.tangle s).mem_fixedLines_iff_component
      ⟨hη.trans h2.1, h2.2.trans (by linarith)⟩).trans ⟨?_, ?_⟩
    · rintro ⟨j, t, ht, he⟩
      obtain ⟨p, hp, hx0, hx1⟩ := hmeet (Sum.inr j) t ht he.symm
      exact ⟨p, MoveData.mem_obstacles.2 ⟨j, hp⟩, hx0, by simpa [hδ.1.ne'] using hx1⟩
    · rintro ⟨p, hp, hx0, hx1⟩
      obtain ⟨j, hj⟩ := MoveData.mem_obstacles.1 hp
      obtain ⟨t, ht, he⟩ := hline p hx0 (by simp [hx1])
      exact ⟨j, t, Ioo_subset_Icc_self ht, hj ▸ he⟩
  · obtain ⟨e0, e1, e2⟩ := hthin x hx
    obtain ⟨-, hmeet, hline⟩ := hroom s hs _ e0 _ _ e1 e2
    refine (F.tangle s).mem_image_iff_component.trans ⟨?_, ?_⟩
    · rintro ⟨i, t, ht, he⟩
      obtain ⟨p, hp, hx0, hx1⟩ := hmeet (Sum.inl i) t ht he.symm
      exact ⟨p, MoveData.notMem_obstacles.2 ⟨i, hp⟩, hx0, by simpa [hδ.1.ne'] using hx1⟩
    · rintro ⟨p, hp, hx0, hx1⟩
      obtain ⟨i, hi⟩ := MoveData.notMem_obstacles.1 hp
      obtain ⟨t, ht, he⟩ := hline p hx0 (by simp [hx1])
      exact ⟨i, t, Ioo_subset_Icc_self ht, hi ▸ he⟩
  · exact hv s i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δ₀ η])
  · rintro ⟨x, hx, hxe⟩
    obtain ⟨e0, e1, e2⟩ := hthin x (slotBox_subset_slotMargin hx)
    have h2 := (hroom s hs _ e0 _ _ e1 e2).1
    rw [hv s i t (ht.imp (fun h => h.trans_le (min_le_left _ _))
      fun h => by linarith [min_le_left δ₀ η])] at hxe
    change F.chart s !₂[x 0, δ * x 1, 1 / 2 + δ * (x 2 - 1 / 2)] = _ at hxe
    rw [hxe] at h2
    simp only [Matrix.cons_val] at h2
    rcases ht with ht | ht
    · linarith [h2.1, min_le_right δ₀ η]
    · linarith [h2.2, min_le_right δ₀ η]

/-- While the bar has no meetings, one insertion in the thin boxes at the two ends gives isotopic
tangles. -/
theorem eventually_exists_insertions {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ q ∈ F.meetings, q.1 ∉ Icc a b) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ g : BraidGroup (N + 2), BraidGroup.toPerm g = 1 →
      ∀ X, IsInsertion d.obstacles g X → ∃ x y : SlabTangle n h,
        IsInserted (F.chart a ∘ barShrink δ) d.obstacles X (F.tangle a) x ∧
        IsInserted (F.chart b ∘ barShrink δ) d.obstacles X (F.tangle b) y ∧ x.IsIsotopic y := by
  filter_upwards [F.eventually_crossesStraight hm, self_mem_nhdsWithin] with δ hc hδ g hg X hX
  obtain ⟨hc, η, hη, hends⟩ := hc
  let σ : ℝ → ℝ := fun u => a + (b - a) * Real.smoothTransition u
  have hσ : ContDiff ℝ ∞ σ :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hσm : ∀ u, σ u ∈ Icc a b := fun u =>
    ⟨by nlinarith [Real.smoothTransition.nonneg u], by nlinarith [Real.smoothTransition.le_one u]⟩
  have hσ0 : σ 0 = a := by simp [σ, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hσ1 : σ 1 = b := by simp [σ, Real.smoothTransition.one_of_one_le le_rfl]
  have hsh : ContDiff ℝ ∞ (barShrink δ) :=
    contDiff_euclidean.2 fun c => by fin_cases c <;> simp [barShrink] <;> fun_prop
  obtain ⟨G, hGs, hGv, hG⟩ := exists_insertion_family (e := fun u => F.chart (σ u) ∘ barShrink δ)
    (Ψ := fun u => F.tangle (σ u))
    (F.smooth_chart.comp ((hσ.comp contDiff_fst).prodMk (hsh.comp contDiff_snd)))
    (fun u => isPositiveEmbedding_comp_barShrink (F.isPositiveEmbedding _) hδ)
    (fun i => (F.smooth_tangle i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd))
    hη (fun u => hends _ (hσm u)) (fun u => hc _ (hσm u)) hg hX
  exact ⟨G 0, G 1, hσ0 ▸ hG 0, hσ1 ▸ hG 1,
    .rel _ _ ⟨G, hGs, ⟨η, hη, hGv⟩, fun i t _ => ⟨rfl, rfl⟩⟩⟩

end BarFamily

end Canon.SlabTangle

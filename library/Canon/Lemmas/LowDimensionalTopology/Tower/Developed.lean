/-
The cells of labels in the slice of time one of a covered cone.
-/
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.ProperSpace
import Canon.Lemmas.LowDimensionalTopology.Tower.ChainOrbits
import Canon.Lemmas.LowDimensionalTopology.Tower.Labels

/-!
# The developed slice

An open cone with labels is covered by the translates of finitely many straight simplices, each
with its vertices in the cone or at one cusp.  Its slice at time one, with the cusps added, is
closed under limits of vectors with a common element in their labels, as only finitely many
translates come near them.  So the labels are finite in number up to translation, and they form
a family of labels: two different cusps have a sum in the cone, so their labels are incomparable.

## Main definitions

* `LowDimensionalTopology.Tower.IsStraightCover`, `LowDimensionalTopology.Tower.developedSlice`,
  `LowDimensionalTopology.Tower.cellLabel`.

## Main results

* `LowDimensionalTopology.Tower.IsStraightCover.mem_developedSlice_of_limit`: limits in a closed cell.
* `LowDimensionalTopology.Tower.IsStraightCover.finite_labels_one`: the number of labels.
* `LowDimensionalTopology.Tower.IsStraightCover.isLabelFamily`: the labels form a family of labels.
-/

open Set Filter Pointwise
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future : Set V} {t : ℕ}

/-- Straight simplices with vertices in the cone or at cusps, whose translates cover the cone. -/
structure IsStraightCover (ρ : G →* (V ≃L[ℝ] V)) (B : G → V →L[ℝ] ℝ) (future : Set V)
    (z : Fin t → Fin 4 → V) (P : Fin t → Finset (Fin 4)) (g₀ : Fin t → G) : Prop where
  /-- The vertices in `P a` are vectors of the cone. -/
  vertex_mem : ∀ a, ∀ i ∈ P a, z a i ∈ future
  /-- The others are vectors of cusps, at which the chosen element is least. -/
  cusp : ∀ a, ∀ i ∉ P a, z a i ∈ closure future ∧ z a i ≠ 0 ∧
    g₀ a ∈ labels B (z a i) ∧ (labels B (z a i)).Infinite
  /-- A simplex has at most one cusp. -/
  cusp_eq : ∀ a, ∀ i ∉ P a, ∀ j ∉ P a, z a i = z a j
  /-- Two cusps are on one ray or have a sum in the cone. -/
  cusp_add : ∀ a, ∀ i ∉ P a, ∀ b, ∀ j ∉ P b, ∀ g,
    ρ g (z b j) + z a i ∈ future ∨ ∃ c : ℝ, ρ g (z b j) = c • z a i
  /-- The translates cover the cone. -/
  covers : ∀ v ∈ future, ∃ g a, ∃ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) ∧ ρ g (∑ i, w i • z a i) = v

/-- The vectors of time one of the cone and of the cusps. -/
def developedSlice (ρ : G →* (V ≃L[ℝ] V)) (τ : V →L[ℝ] ℝ) (future : Set V)
    (z : Fin t → Fin 4 → V) (P : Fin t → Finset (Fin 4)) : Set V :=
  {v | τ v = 1 ∧ (v ∈ future ∨ ∃ g a, ∃ i ∉ P a, ∃ c : ℝ, 0 < c ∧ v = c • ρ g (z a i))}

omit [Group G] in
/-- The label of a vector, smaller for larger sets. -/
def cellLabel (B : G → V →L[ℝ] ℝ) (v : V) : (Set G)ᵒᵈ := OrderDual.toDual (labels B v)

omit [Group G] in
theorem action_mul_apply {H : Type*} [Group H] (σ : H →* (V ≃L[ℝ] V)) (g h : H) (v : V) :
    σ (g * h) v = σ g (σ h v) := by
  rw [map_mul]
  rfl

namespace IsLabelSpace

variable (hS : IsLabelSpace ρ B τ future)
include hS

theorem zero_notMem {v : V} (hv : τ v ≠ 0) : (0 : V) ∉ future := fun h0 => by
  have hev : ∀ᶠ c : ℝ in 𝓝[>] 0, c • v ∈ future ∧ c • -v ∈ future := by
    refine (Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds <;>
      exact (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (hS.isOpen.mem_nhds (by simpa using h0))
  obtain ⟨c, ⟨h1, h2⟩, hc⟩ := (hev.and self_mem_nhdsWithin).exists
  have hne : v ≠ 0 := fun h => hv (by simp [h])
  have e1 := hS.time_pos _ (subset_closure h1) (smul_ne_zero (ne_of_gt hc) hne)
  have e2 := hS.time_pos _ (subset_closure h2) (smul_ne_zero (ne_of_gt hc) (neg_ne_zero.2 hne))
  rw [map_smul, smul_eq_mul] at e1 e2
  rw [map_neg, mul_neg] at e2
  linarith

theorem map_closure (g : G) {v : V} (hv : v ∈ closure future) : ρ g v ∈ closure future :=
  MapsTo.closure (fun u hu => hS.map_future g u hu) (ρ g).continuous hv

theorem smul_closure {c : ℝ} (hc : 0 < c) {v : V} (hv : v ∈ closure future) :
    c • v ∈ closure future :=
  MapsTo.closure (fun u hu => hS.smul_mem u hu c hc) (continuous_const_smul c) hv

theorem sum_mem_future {ι : Type*} [Fintype ι] {z : ι → V} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, z i ∈ closure future) {i₀ : ι} (h0 : 0 < w i₀) (hi₀ : z i₀ ∈ future) :
    ∑ i, w i • z i ∈ future := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  refine Finset.induction_on (motive := fun s => w i₀ • z i₀ + ∑ i ∈ s, w i • z i ∈ future)
    (Finset.univ.erase i₀) (by simpa using hS.smul_mem _ hi₀ _ h0) fun j s hj ih => ?_
  rw [Finset.sum_insert hj, add_left_comm, add_comm]
  rcases (hw j).eq_or_lt with h | h
  · rw [← h, zero_smul, add_zero]
    exact ih
  · exact hS.add_mem _ ih _ (hS.smul_closure h (hz j))

/-- Time bounds the norm on the closed cone. -/
theorem exists_norm_le [FiniteDimensional ℝ V] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ closure future, ‖v‖ ≤ D * |τ v| := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hK : IsCompact (closure future ∩ Metric.sphere (0 : V) 1) :=
    (isCompact_sphere 0 1).inter_left isClosed_closure
  obtain ⟨D, hD⟩ : BddAbove ((fun v => |τ v|⁻¹) '' (closure future ∩ Metric.sphere (0 : V) 1)) :=
    hK.bddAbove_image ((continuous_abs.comp τ.continuous).continuousOn.inv₀ fun v hv =>
      abs_ne_zero.2 (hS.time_pos v hv.1 fun h => by simp [h] at hv).ne')
  refine ⟨max D 0, le_max_right _ _, fun v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | hne
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hne
  have := hD ⟨‖v‖⁻¹ • v, ⟨hS.smul_closure (inv_pos.2 hn) hv, by simp [norm_smul, hn.ne']⟩, rfl⟩
  simp only [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, mul_inv, inv_inv] at this
  have ht : 0 < |τ v| := abs_pos.2 (hS.time_pos v hv hne).ne'
  rw [← div_eq_mul_inv, div_le_iff₀ ht] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)

end IsLabelSpace

namespace IsStraightCover

variable {z : Fin t → Fin 4 → V} {P : Fin t → Finset (Fin 4)} {g₀ : Fin t → G}
  (hS : IsLabelSpace ρ B τ future) (hC : IsStraightCover ρ B future z P g₀)
include hS hC

omit hS in
theorem vertex_closure (a : Fin t) (i : Fin 4) : z a i ∈ closure future :=
  (em (i ∈ P a)).elim (fun h => subset_closure (hC.vertex_mem a i h)) fun h => (hC.cusp a i h).1

theorem mem_closure {x : V} (hx : x ∈ developedSlice ρ τ future z P) : x ∈ closure future := by
  rcases hx.2 with h | ⟨g, a, i, hi, c, hc, rfl⟩
  exacts [subset_closure h, hS.smul_closure hc (hS.map_closure g (hC.cusp a i hi).1)]

/-- Off the cone the slice has the cusps, whose labels are infinite. -/
theorem infinite_labels {g : G} {a : Fin t} {i : Fin 4} (hi : i ∉ P a) {c : ℝ} (hc : 0 < c) :
    (labels B (c • ρ g (z a i))).Infinite := by
  rw [labels_smul hc, hS.labels_map]
  exact (hC.cusp a i hi).2.2.2.smul_set

theorem nonempty_labels {x : V} (hx : x ∈ developedSlice ρ τ future z P) :
    (labels B x).Nonempty := by
  rcases hx.2 with h | ⟨g, a, i, hi, c, hc, rfl⟩
  exacts [(hS.finite_labels h).2, (hC.infinite_labels hS hi hc).nonempty]

theorem mem_future_of_finite {x : V} (hx : x ∈ developedSlice ρ τ future z P)
    (hfin : (labels B x).Finite) : x ∈ future := by
  rcases hx.2 with h | ⟨g, a, i, hi, c, hc, rfl⟩
  exacts [h, absurd hfin (hC.infinite_labels hS hi hc)]

/-- A cusp of the slice is the only vector of the slice whose label has that of the cusp. -/
theorem eq_of_labels_subset {x y : V} (hx : x ∈ developedSlice ρ τ future z P)
    (hy : y ∈ developedSlice ρ τ future z P) (hinf : (labels B x).Infinite)
    (hsub : labels B x ⊆ labels B y) : x = y := by
  obtain ⟨g, a, i, hi, c, hc, hxe⟩ := hx.2.resolve_left fun h => hinf (hS.finite_labels h).1
  obtain ⟨h, b, j, hj, d, hd, hye⟩ :=
    hy.2.resolve_left fun h => (hinf.mono hsub) (hS.finite_labels h).1
  rcases hC.cusp_add a i hi b j hj (g⁻¹ * h) with hsum | ⟨k, hk⟩
  · have hsum' : ρ h (z b j) + ρ g (z a i) ∈ future := by
      have := hS.map_future g _ hsum
      rwa [map_add, ← action_mul_apply, mul_inv_cancel_left] at this
    have hy' : labels B (ρ h (z b j)) = labels B y := by rw [hye, labels_smul hd]
    have hx' : labels B (ρ g (z a i)) = labels B x := by rw [hxe, labels_smul hc]
    have hfin := (hS.finite_labels hsum').1
    rw [labels_add (by rw [hy', hx', inter_eq_right.2 hsub]; exact hinf.nonempty), hy', hx',
      inter_eq_right.2 hsub] at hfin
    exact absurd hfin hinf
  · have hk' : ρ h (z b j) = k • ρ g (z a i) := by
      have := congrArg (ρ g) hk
      rwa [map_smul, ← action_mul_apply, mul_inv_cancel_left] at this
    have h1 := hx.1
    have h2 := hy.1
    rw [hxe, map_smul, smul_eq_mul] at h1
    rw [hye, hk', map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h2
    have hτ : τ (ρ g (z a i)) ≠ 0 := fun h0 => by simp [h0] at h1
    rw [hxe, hye, hk', smul_smul, mul_right_cancel₀ hτ (h1.trans h2.symm)]

/-- A translate of a vector of the slice gives one, on scaling to time one. -/
theorem map_mem {x : V} (hx : x ∈ developedSlice ρ τ future z P) (g : G) :
    0 < τ (ρ g x) ∧ (τ (ρ g x))⁻¹ • ρ g x ∈ developedSlice ρ τ future z P := by
  have hne : ρ g x ≠ 0 := by
    rw [ne_eq, EmbeddingLike.map_eq_zero_iff]
    exact fun h => by simpa [h] using hx.1
  have hpos := hS.time_pos _ (hS.map_closure g (hC.mem_closure hS hx)) hne
  refine ⟨hpos, by simp [hpos.ne'], ?_⟩
  rcases hx.2 with h | ⟨h, a, i, hi, c, hc, hxe⟩
  · exact .inl (hS.smul_mem _ (hS.map_future g x h) _ (inv_pos.2 hpos))
  · refine .inr ⟨g * h, a, i, hi, _, mul_pos (inv_pos.2 hpos) hc, ?_⟩
    rw [mul_smul, action_mul_apply, ← map_smul (ρ g) c, ← hxe]

/-- **Limits in a cell.**  Only finitely many translates of simplices meet the vectors with a given
element in their labels, so their limits are in the translates. -/
theorem exists_cover_of_limit {a : G} {v : V}
    (hv : v ∈ closure {u | τ u = 1 ∧ u ∈ future ∧ a ∈ labels B u}) :
    ∃ (g : G) (k : Fin t) (w : Fin 4 → ℝ), g⁻¹ * a ∈ nearElements B (z k) (P k) (g₀ k) ∧
      (∀ i, 0 ≤ w i) ∧ ρ g (∑ i, w i • z k i) = v := by
  obtain ⟨u₀, hu₀⟩ := closure_nonempty_iff.1 ⟨v, hv⟩
  have h0 : (0 : V) ∉ future := hS.zero_notMem (by rw [hu₀.1]; norm_num : τ u₀ ≠ 0)
  have hne : ∀ k i, z k i ≠ 0 := fun k i => (em (i ∈ P k)).elim
    (fun h he => h0 (he ▸ hC.vertex_mem k i h)) fun h => (hC.cusp k i h).2.1
  have hτ : ∀ (g : G) (k : Fin t) (i : Fin 4), 0 < τ (ρ g (z k i)) := fun g k i =>
    hS.time_pos _ (hS.map_closure g (hC.vertex_closure k i))
      (by rw [ne_eq, EmbeddingLike.map_eq_zero_iff]; exact hne k i)
  let K : G × Fin t → Set V := fun q => (fun w : Fin 4 → ℝ => ρ q.1 (∑ i, w i • z q.2 i)) ''
    {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i * τ (ρ q.1 (z q.2 i)) = 1}
  let Q : Set (G × Fin t) :=
    ⋃ k, (fun d => (a * d⁻¹, k)) '' nearElements B (z k) (P k) (g₀ k)
  have hQ : Q.Finite := finite_iUnion fun k =>
    (finite_nearElements fun i hi c => hS.finite_le _ (hC.vertex_mem k i hi) c).image _
  have hK : ∀ q, IsCompact (K q) := fun q => by
    refine ((isCompact_univ_pi (s := fun i => Icc 0 (τ (ρ q.1 (z q.2 i)))⁻¹)
      fun _ => isCompact_Icc).of_isClosed_subset ?_ fun w hw i _ => ⟨hw.1 i, ?_⟩).image
      (by fun_prop)
    · simp only [Set.ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).mul continuous_const) continuous_const)
    · rw [← one_div, le_div_iff₀ (hτ q.1 q.2 i), ← hw.2]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hw.1 j) (hτ q.1 q.2 j).le)
        (Finset.mem_univ i)
  have hsub : {u | τ u = 1 ∧ u ∈ future ∧ a ∈ labels B u} ⊆ ⋃ q ∈ Q, K q := by
    rintro u ⟨hu1, hu, hau⟩
    obtain ⟨g, k, w, hw, hwu⟩ := hC.covers u hu
    have hpos : ∃ i ∈ P k, 0 < w i := by
      by_contra hcon
      push Not at hcon
      have hz : ∀ i, i ∈ P k → w i = 0 := fun i hi => le_antisymm (hcon i hi) (hw i)
      by_cases hall : ∀ i, w i = 0
      · rw [← hwu] at hu1
        simp [hall] at hu1
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        have hjP : j ∉ P k := fun h => hj (hz j h)
        have hsum : ∑ i, w i • z k i = (∑ i, w i) • z k j := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ P k
          · simp [hz i hi]
          · rw [hC.cusp_eq k i hi j hjP]
        have hc : 0 < ∑ i, w i :=
          (lt_of_le_of_ne (hw j) (Ne.symm hj)).trans_le
            (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j))
        rw [hsum, map_smul] at hwu
        exact hC.infinite_labels hS hjP hc (hwu ▸ (hS.finite_labels hu).1)
    have hnear := (nonempty_labels_sum (fun i hi => (hC.cusp k i hi).2.2.1)
      (fun i hi c => hS.finite_le _ (hC.vertex_mem k i hi) c) hw hpos).2
    rw [← hwu, hS.labels_map, mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hau
    refine mem_biUnion (x := (g, k)) (mem_iUnion.2 ⟨k, g⁻¹ * a, hnear hau, ?_⟩) ⟨w, ⟨hw, ?_⟩, hwu⟩
    · simp
    · rw [← hu1, ← hwu]; simp
  obtain ⟨q, hq, w, hw, hwv⟩ := mem_iUnion₂.1
    (closure_minimal hsub (hQ.isClosed_biUnion fun q _ => (hK q).isClosed) hv)
  obtain ⟨k, d, hd, rfl⟩ := mem_iUnion.1 hq
  exact ⟨_, k, w, by simpa using hd, hw.1, hwv⟩

/-- **Limits in a closed cell** are in the slice. -/
theorem mem_developedSlice_of_limit {a : G} {v : V}
    (hv : v ∈ closure {u | τ u = 1 ∧ u ∈ future ∧ a ∈ labels B u}) :
    v ∈ developedSlice ρ τ future z P ∧ a ∈ labels B v := by
  have h1 : τ v = 1 :=
    closure_minimal (t := {u | τ u = 1}) (fun u hu => hu.1)
      (isClosed_eq τ.continuous continuous_const) hv
  refine ⟨⟨h1, ?_⟩, closure_minimal (fun u hu => hu.2.2) (isClosed_setOf_mem_labels a) hv⟩
  obtain ⟨g, k, w, -, hw, hwv⟩ := hC.exists_cover_of_limit hS hv
  by_cases hpos : ∃ i ∈ P k, 0 < w i
  · obtain ⟨i, hi, hi0⟩ := hpos
    exact .inl (hwv ▸ hS.map_future g _
      (hS.sum_mem_future hw (hC.vertex_closure k) hi0 (hC.vertex_mem k i hi)))
  · push Not at hpos
    obtain ⟨j, hjP⟩ : ∃ j, j ∉ P k := by
      by_contra hall
      push Not at hall
      have : ∀ i, w i = 0 := fun i => le_antisymm (hpos i (hall i)) (hw i)
      rw [← hwv] at h1
      simp [this] at h1
    have hsum : ∑ i, w i • z k i = (∑ i, w i) • z k j := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ P k
      · simp [le_antisymm (hpos i hi) (hw i)]
      · rw [hC.cusp_eq k i hi j hjP]
    refine .inr ⟨g, k, j, hjP, ∑ i, w i, ?_, by rw [← hwv, hsum, map_smul]⟩
    refine (Finset.sum_nonneg fun i _ => hw i).lt_of_ne fun h => ?_
    rw [← hwv, hsum, ← h] at h1
    simp at h1

/-- A cusp with a given element in its label is a limit of such vectors of the cone. -/
theorem mem_closure_of_mem_labels {o : V} (ho : o ∈ future) {a : G} (hao : a ∈ labels B o)
    {x : V} (hx : x ∈ developedSlice ρ τ future z P) (hax : a ∈ labels B x) :
    x ∈ closure {u | τ u = 1 ∧ u ∈ future ∧ a ∈ labels B u} := by
  let f : ℝ → V := fun c => (τ (c • o + x))⁻¹ • (c • o + x)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    have h : ContinuousAt f 0 :=
      ((τ.continuous.comp (by fun_prop)).continuousAt.inv₀ (by simp [hx.1])).smul (by fun_prop)
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [f, hx.1] using this
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : (0 : ℝ) < c)
  have hmem : c • o + x ∈ future := hS.add_mem _ (hS.smul_mem o ho c hc) _ (hC.mem_closure hS hx)
  have hne : c • o + x ≠ 0 := fun h =>
    hS.zero_notMem (by rw [hx.1]; norm_num : τ x ≠ 0) (h ▸ hmem)
  have hpos := hS.time_pos _ (subset_closure hmem) hne
  refine ⟨by simp only [f, map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne'],
    hS.smul_mem _ hmem _ (inv_pos.2 hpos), ?_⟩
  rw [labels_smul (inv_pos.2 hpos), labels_add ⟨a, by rwa [labels_smul hc], hax⟩, labels_smul hc]
  exact ⟨hao, hax⟩

open scoped Classical in
/-- **The number of labels** up to translation. -/
theorem finite_labels_one {o : V} (ho : o ∈ future) (ho1 : (1 : G) ∈ labels B o)
    {N : ℕ} (F : Fin t → Finset G) (hN : ∀ k, (F k).card ≤ N)
    (hF : ∀ k, nearElements B (z k) (P k) (g₀ k) ⊆ F k) :
    (labels B '' developedSlice ρ τ future z P ∩ {A | (1 : G) ∈ A}).Finite ∧
      (labels B '' developedSlice ρ τ future z P ∩ {A | (1 : G) ∈ A}).ncard ≤
        t * 2 ^ N * (N + 4) := by
  let cuspLabel : Fin t → Set G := fun k =>
    if h : ∃ j, j ∉ P k then labels B (z k h.choose) else ∅
  let S₁ : Finset (Set G) := Finset.univ.biUnion fun k : Fin t =>
    ((F k).powerset ×ˢ F k).image fun p => p.2⁻¹ • (p.1 : Set G)
  let S₂ : Finset (Set G) := Finset.univ.biUnion fun k : Fin t =>
    (F k).image fun d => d⁻¹ • cuspLabel k
  have hsub : labels B '' developedSlice ρ τ future z P ∩ {A | (1 : G) ∈ A} ⊆
      ((S₁ ∪ S₂ : Finset (Set G)) : Set (Set G)) := by
    rintro _ ⟨⟨x, hx, rfl⟩, h1⟩
    obtain ⟨g, k, w, hnear, hw, hwx⟩ :=
      hC.exists_cover_of_limit hS (hC.mem_closure_of_mem_labels hS ho ho1 hx h1)
    rw [mul_one] at hnear
    have hlab : labels B x = (g⁻¹)⁻¹ • labels B (∑ i, w i • z k i) := by
      rw [← hwx, hS.labels_map, inv_inv]
    rw [Finset.coe_union]
    by_cases hpos : ∃ i ∈ P k, 0 < w i
    · have hsub := (nonempty_labels_sum (fun i hi => (hC.cusp k i hi).2.2.1)
        (fun i hi c => hS.finite_le _ (hC.vertex_mem k i hi) c) hw hpos).2.trans (hF k)
      refine .inl (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2
        ⟨⟨(F k).filter (· ∈ labels B (∑ i, w i • z k i)), g⁻¹⟩, Finset.mem_product.2
          ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hF k hnear⟩, ?_⟩⟩)
      rw [hlab, Finset.coe_filter]
      congr 1
      exact Subset.antisymm (fun d hd => hd.2) fun d hd => ⟨hsub hd, hd⟩
    · push Not at hpos
      have hP : ∀ i ∈ P k, w i = 0 := fun i hi => le_antisymm (hpos i hi) (hw i)
      have hx1 := hx.1
      obtain ⟨j, hjP⟩ : ∃ j, j ∉ P k := by
        by_contra hall
        push Not at hall
        rw [← hwx] at hx1
        simp [fun i => hP i (hall i)] at hx1
      have hex : ∃ j, j ∉ P k := ⟨j, hjP⟩
      have hsum : ∑ i, w i • z k i = (∑ i, w i) • z k hex.choose := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ P k
        · simp [hP i hi]
        · rw [hC.cusp_eq k i hi _ hex.choose_spec]
      refine .inr (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2
        ⟨g⁻¹, hF k hnear, ?_⟩⟩)
      have hc : 0 < ∑ i, w i := (Finset.sum_nonneg fun i _ => hw i).lt_of_ne fun h => by
        rw [← hwx, hsum, ← h] at hx1
        simp at hx1
      simp only [cuspLabel, dif_pos hex]
      rw [hlab, hsum, labels_smul hc]
  refine ⟨(Finset.finite_toSet _).subset hsub,
    (ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [ncard_coe_finset]
  have h2 : N ≤ 2 ^ N * 4 := by nlinarith [N.lt_two_pow_self]
  refine (Finset.card_union_le _ _).trans ((add_le_add
    (Finset.card_biUnion_le_card_mul _ _ (2 ^ N * N) fun k _ => Finset.card_image_le.trans ?_)
    (Finset.card_biUnion_le_card_mul _ _ N fun k _ => Finset.card_image_le.trans (hN k))).trans ?_)
  · rw [Finset.card_product, Finset.card_powerset]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (hN k)) (hN k)
  · rw [Finset.card_univ, Fintype.card_fin, mul_add, mul_assoc t, mul_assoc t]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left t h2)

/-- **The labels of the slice** form a family of labels. -/
theorem isLabelFamily (htf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) {o : V} (ho : o ∈ future)
    (ho1 : (1 : G) ∈ labels B o) :
    IsLabelFamily (labels B '' developedSlice ρ τ future z P) where
  smul_mem := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, (hC.map_mem hS hx g).2,
      by rw [labels_smul (inv_pos.2 (hC.map_mem hS hx g).1), hS.labels_map]⟩
  nonempty := by
    rintro _ ⟨x, hx, rfl⟩
    exact hC.nonempty_labels hS hx
  finite_one := by
    let F : Fin t → Finset G := fun k => (finite_nearElements (z := z k) (g₀ := g₀ k)
      fun i hi c => hS.finite_le _ (hC.vertex_mem k i hi) c).toFinset
    exact (hC.finite_labels_one hS ho ho1 F
      (fun k => Finset.le_sup (f := fun k => (F k).card) (Finset.mem_univ k))
      fun k => (Finite.coe_toFinset _).ge).1
  eq_one := by
    rintro _ ⟨x, hx, rfl⟩ hfin g hg
    exact eq_one_of_image_mul_eq htf hfin (hC.nonempty_labels hS hx) hg
  eq_of_subset := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hinf hsub
    rw [hC.eq_of_labels_subset hS hx hy hinf hsub]

end IsStraightCover

end LowDimensionalTopology.Tower

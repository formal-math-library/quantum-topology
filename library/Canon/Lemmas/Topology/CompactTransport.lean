/-
Homotopy lifting for maps with transports that are continuous on compact test spaces.
-/
import Canon.Topology.Homotopy.SerreFibration
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.PartitionOfUnity

/-!
# Maps with compactly continuous transports are Serre fibrations

Let `p : E → B` be a map and `U` a subset of `B`.  A transport over `U` moves a point of the
preimage of `U` to every point of `U`, and does not move it when the point is that below it; it is
only asked to be continuous after composition with maps of compact Hausdorff spaces.  This is the
form in which realisations of simplicial sets have local trivialisations.  If every compact
subset `L` of `B` is covered by open sets whose traces on `L` have transports, `p` is a Serre
fibration: a homotopy of a cube is lifted over a subdivision of the time interval, and on each
step successively below the partial sums of a partition of unity of the cube.

## Main definitions

* `Topology.HasCompactTransport p U`: the transports.

## Main results

* `Topology.HasCompactTransport.mono`: restriction to a smaller set.
* `Topology.isSerreFibration_of_hasCompactTransport`: the lifting theorem.
-/

open Set Function Filter Metric
open scoped Topology unitInterval

namespace Topology

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- A transport over `U`: a point over a point of `U` is moved over any other point of `U`, and is
fixed over its own point, continuously on compact Hausdorff test spaces. -/
def HasCompactTransport (p : E → B) (U : Set B) : Prop :=
  ∃ τ : B → E → E, (∀ u ∈ U, ∀ e, p e ∈ U → p (τ u e) = u) ∧
    (∀ e, p e ∈ U → τ (p e) e = e) ∧
    ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (u : C(Z, B)) (e : C(Z, E)),
      (∀ z, u z ∈ U) → (∀ z, p (e z) ∈ U) → Continuous fun z => τ (u z) (e z)

/-- A transport restricts to smaller sets. -/
theorem HasCompactTransport.mono {p : E → B} {U U' : Set B} (h : HasCompactTransport p U)
    (hU : U' ⊆ U) : HasCompactTransport p U' := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  exact ⟨τ, fun u hu e he => h1 u (hU hu) e (hU he), fun e he => h2 e (hU he),
    fun Z _ _ _ u e hu he => h3 Z u e (fun z => hU (hu z)) fun z => hU (he z)⟩

/-- A lift given below one graph extends to below a larger graph that differs from it only over
a closed set which the homotopy keeps inside the domain of a transport. -/
private theorem exists_lift_graph_step {C : Type} [TopologicalSpace C] [CompactSpace C]
    [T2Space C] (p : C(E, B)) {U : Set B} (hU : HasCompactTransport p U) (H : C(C × ℝ, B))
    (q q' : C(C, ℝ)) (hq : ∀ c, 0 ≤ q c) (hqq : ∀ c, q c ≤ q' c) {T : Set C} (hT : IsClosed T)
    (hout : ∀ c ∉ T, q' c = q c)
    (hHU : ∀ c ∈ T, ∀ t, q c ≤ t → t ≤ q' c → H (c, t) ∈ U) {G : C × ℝ → E}
    (hG : ContinuousOn G {z | 0 ≤ z.2 ∧ z.2 ≤ q z.1})
    (hpG : ∀ z, 0 ≤ z.2 → z.2 ≤ q z.1 → p (G z) = H z) :
    ∃ G' : C × ℝ → E, ContinuousOn G' {z | 0 ≤ z.2 ∧ z.2 ≤ q' z.1} ∧
      (∀ z, 0 ≤ z.2 → z.2 ≤ q' z.1 → p (G' z) = H z) ∧
      ∀ z, z.2 ≤ q z.1 → G' z = G z := by
  classical
  obtain ⟨τ, hτp, hτid, hτc⟩ := hU
  set W : Set (C × ℝ) := {z | z.1 ∈ T ∧ q z.1 ≤ z.2 ∧ z.2 ≤ q' z.1} with hW
  have hWc : IsClosed W :=
    (hT.preimage continuous_fst).inter
      ((isClosed_le (q.continuous.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (q'.continuous.comp continuous_fst)))
  obtain ⟨M, hM⟩ := (isCompact_range q'.continuous).bddAbove
  have hWK : IsCompact W :=
    (isCompact_univ.prod (isCompact_Icc (a := 0) (b := M))).of_isClosed_subset
    hWc fun z hz => ⟨mem_univ _, (hq _).trans hz.2.1, hz.2.2.trans (hM (mem_range_self _))⟩
  have : CompactSpace W := isCompact_iff_compactSpace.1 hWK
  have hb : ContinuousOn (fun z : C × ℝ => G (z.1, q z.1)) W :=
    hG.comp (continuous_fst.prodMk (q.continuous.comp continuous_fst)).continuousOn
      fun z _ => ⟨hq _, le_rfl⟩
  have hU1 : ∀ z ∈ W, H z ∈ U := fun z hz => hHU z.1 hz.1 z.2 hz.2.1 hz.2.2
  have hU2 : ∀ z ∈ W, p (G (z.1, q z.1)) ∈ U := fun z hz => by
    rw [hpG (z.1, q z.1) (hq _) le_rfl]
    exact hHU z.1 hz.1 _ le_rfl (hqq _)
  have hnew : ContinuousOn (fun z : C × ℝ => τ (H z) (G (z.1, q z.1))) W :=
    continuousOn_iff_continuous_domRestrict.2 (hτc W
      ⟨W.domRestrict H, H.continuous.continuousOn.domRestrict⟩
      ⟨W.domRestrict fun z => G (z.1, q z.1), hb.domRestrict⟩
      (fun z => hU1 z z.2) fun z => hU2 z z.2)
  refine ⟨fun z => if z.2 ≤ q z.1 then G z else τ (H z) (G (z.1, q z.1)), ?_, fun z h0 hz => ?_,
    fun z hz => if_pos hz⟩
  · have hsub : {z : C × ℝ | 0 ≤ z.2 ∧ z.2 ≤ q' z.1} ⊆ {z | 0 ≤ z.2 ∧ z.2 ≤ q z.1} ∪ W := by
      rintro z ⟨h0, hz⟩
      by_cases h : z.2 ≤ q z.1
      · exact Or.inl ⟨h0, h⟩
      · refine Or.inr ⟨by_contra fun hT' => h ?_, (not_le.1 h).le, hz⟩
        rwa [hout _ hT'] at hz
    refine (ContinuousOn.union_of_isClosed (hG.congr fun z hz => if_pos hz.2)
      (hnew.congr fun z hz => ?_) ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (q.continuous.comp continuous_fst))) hWc).mono hsub
    by_cases h : z.2 ≤ q z.1
    · have hzq : (z.1, q z.1) = z := Prod.ext rfl (le_antisymm hz.2.1 h)
      have hid := hτid (G (z.1, q z.1)) (hU2 z hz)
      simp only [hzq] at hid
      rw [hpG z (by rw [← le_antisymm hz.2.1 h]; exact hq _) h] at hid
      simp [h, hzq, hid]
    · simp [h]
  · by_cases h : z.2 ≤ q z.1
    · simpa [h] using hpG z h0 h
    · have hzT : z.1 ∈ T := by_contra fun hT' => h (by rwa [hout _ hT'] at hz)
      have hzW : z ∈ W := ⟨hzT, (not_le.1 h).le, hz⟩
      simpa [h] using hτp _ (hU1 z hzW) _ (hU2 z hzW)

/-- A map whose restrictions over traces of open sets on compact sets have transports is a Serre
fibration. -/
theorem isSerreFibration_of_hasCompactTransport (p : C(E, B))
    (h : ∀ L : Set B, IsCompact L → ∀ x ∈ L,
      ∃ V : Set B, IsOpen V ∧ x ∈ V ∧ HasCompactTransport p (V ∩ L)) :
    ContinuousMap.IsSerreFibration p := by
  classical
  intro n g H hH
  set C := I^(Fin n)
  set H' : C(C × ℝ, B) :=
    H.comp ((ContinuousMap.id C).prodMap ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩) with hH'
  set L := range H with hL
  choose! V hVo hxV hVt using h L (isCompact_range H.continuous)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (C × I)))
    isCompact_univ (c := fun x : L => H ⁻¹' V x) (fun x => (hVo x x.2).preimage H.continuous)
    fun z _ => mem_iUnion.2 ⟨⟨H z, mem_range_self z⟩, hxV _ (mem_range_self z)⟩
  obtain ⟨s, -, hs, hcover⟩ := (isCompact_univ (X := C)).finite_cover_balls (half_pos hδ)
  obtain ⟨m, ⟨e⟩⟩ := hs.exists_equiv_fin
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_univ (X := C))
    (fun i => ball ((e.symm i : s) : C) (δ / 2)) (fun _ => isOpen_ball) fun c _ => by
      obtain ⟨y, hy, hcy⟩ := mem_iUnion₂.1 (hcover (mem_univ c))
      exact mem_iUnion.2 ⟨e ⟨y, hy⟩, by simpa using hcy⟩
  set r : ℕ → C(C, ℝ) := fun i => if hi : i < m then ρ ⟨i, hi⟩ else 0 with hr
  have hr0 : ∀ i c, 0 ≤ r i c := fun i c => by
    rw [hr]; dsimp only; split_ifs with hi
    · exact ρ.nonneg _ c
    · simp
  have hsum : ∀ c, ∑ i ∈ Finset.range m, r i c = 1 := fun c => by
    rw [← ρ.sum_eq_one (mem_univ c), finsum_eq_sum_of_fintype, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [hr]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
  suffices key : ∀ j : ℕ, j ≤ N + 1 → ∃ G : C × ℝ → E,
      ContinuousOn G {z | 0 ≤ z.2 ∧ z.2 ≤ (j : ℝ) / (N + 1)} ∧
      (∀ z, 0 ≤ z.2 → z.2 ≤ (j : ℝ) / (N + 1) → p (G z) = H' z) ∧ ∀ c, G (c, 0) = g c by
    obtain ⟨G, hGc, hpG, hG0⟩ := key (N + 1) le_rfl
    have h1 : ((N + 1 : ℕ) : ℝ) / (N + 1) = 1 := by push_cast; exact div_self (by positivity)
    refine ⟨⟨fun z => G (z.1, z.2), hGc.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun z => ⟨z.2.2.1, by rw [h1]; exact z.2.2.2⟩⟩, fun c => hG0 c, ?_⟩
    refine ContinuousMap.ext fun z => ?_
    have h2 := hpG (z.1, z.2) z.2.2.1 (by rw [h1]; exact z.2.2.2)
    simpa [hH', projIcc_val] using h2
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun z => g z.1, (g.continuous.comp continuous_fst).continuousOn, fun z h0 hz => ?_,
      fun _ => rfl⟩
    have hz0 : z.2 = 0 := le_antisymm (by simpa using hz) h0
    simp [hH', Prod.map, hz0, ← hH]
  | succ j ih =>
    intro hj
    obtain ⟨G, hGc, hpG, hG0⟩ := ih (Nat.le_of_succ_le hj)
    set a : ℝ := (j : ℝ) / (N + 1) with ha
    have hstep : ((j + 1 : ℕ) : ℝ) / (N + 1) = a + 1 / (N + 1) := by
      rw [ha]; push_cast; ring
    have hb1 : a + 1 / (N + 1 : ℝ) ≤ 1 := by
      rw [← hstep, div_le_one (by positivity)]; exact_mod_cast hj
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    set q : ℕ → C(C, ℝ) := fun k =>
      ContinuousMap.const C a + (1 / (N + 1) : ℝ) • ∑ i ∈ Finset.range k, r i with hq
    have hqa : ∀ k c, a ≤ q k c := fun k c => by
      simp only [hq, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul, le_add_iff_nonneg_right]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hr0 i c)
    have hqm : ∀ k ≤ m, ∀ c, q k c ≤ a + 1 / (N + 1) := fun k hk c => by
      simp only [hq, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul, add_le_add_iff_left]
      refine mul_le_of_le_one_right (by positivity) ((hsum c).symm ▸ ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun i _ _ => hr0 i c
    suffices slab : ∀ k ≤ m, ∃ G' : C × ℝ → E, ContinuousOn G' {z | 0 ≤ z.2 ∧ z.2 ≤ q k z.1} ∧
        (∀ z, 0 ≤ z.2 → z.2 ≤ q k z.1 → p (G' z) = H' z) ∧ ∀ c, G' (c, 0) = g c by
      obtain ⟨G', h1, h2, h3⟩ := slab m le_rfl
      have hqeq : ∀ c, q m c = ((j + 1 : ℕ) : ℝ) / (N + 1) := fun c => by
        rw [hstep]
        simp [hq, hsum c]
      simp only [hqeq] at h1 h2
      exact ⟨G', h1, h2, h3⟩
    intro k
    induction k with
    | zero =>
      intro _
      have hq0 : ∀ c, q 0 c = a := fun c => by simp [hq]
      simp only [hq0]
      exact ⟨G, hGc, hpG, hG0⟩
    | succ k ihk =>
      intro hk
      obtain ⟨G', h1, h2, h3⟩ := ihk (Nat.le_of_succ_le hk)
      have hq1 : ∀ c, q (k + 1) c = q k c + 1 / (N + 1) * r k c := fun c => by
        simp [hq, Finset.sum_range_succ, add_assoc]
      set y : C := ((e.symm ⟨k, hk⟩ : s) : C)
      obtain ⟨x, hx⟩ := hball (y, projIcc 0 1 zero_le_one a) (mem_univ _)
      have hHU : ∀ c ∈ tsupport (r k), ∀ t, q k c ≤ t → t ≤ q (k + 1) c →
          H' (c, t) ∈ V x ∩ L := by
        intro c hc t ht1 ht2
        refine ⟨hx ?_, mem_range_self _⟩
        have hcy : c ∈ ball y (δ / 2) := hρ ⟨k, hk⟩ (by simpa [hr, Nat.lt_of_succ_le hk] using hc)
        have hta : a ≤ t := (hqa k c).trans ht1
        have htb : t ≤ a + 1 / (N + 1) := ht2.trans (hqm _ hk c)
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨(mem_ball.1 hcy).trans (half_lt_self hδ), ?_⟩
        show dist (projIcc 0 1 zero_le_one t) (projIcc 0 1 zero_le_one a) < δ
        rw [projIcc_of_mem _ ⟨ha0.trans hta, htb.trans hb1⟩,
          projIcc_of_mem _ ⟨ha0, le_trans (le_add_of_nonneg_right (by positivity)) hb1⟩,
          Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith
      obtain ⟨G'', e1, e2, e3⟩ := exists_lift_graph_step p (hVt x x.2) H' (q k) (q (k + 1))
        (fun c => ha0.trans (hqa k c))
        (fun c => by rw [hq1]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hr0 k c)))
        (T := tsupport (r k)) isClosed_closure
        (fun c hc => by rw [hq1, image_eq_zero_of_notMem_tsupport hc, mul_zero, add_zero])
        hHU h1 h2
      exact ⟨G'', e1, e2, fun c => by rw [e3 (c, 0) (ha0.trans (hqa k c)), h3]⟩

end Topology

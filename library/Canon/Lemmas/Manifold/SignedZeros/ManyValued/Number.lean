/-
The signed number of zeros of a many-valued map.
-/
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Segment

/-!
# The number of zeros of a many-valued map

Let `F` be a continuous `N`-valued map on an open subset of an oriented manifold, with values in the
model space, and let its zeros form a compact set.  The smooth `N`-valued maps near `F` with regular
zeros have the same number of zeros near this set, counted with signs: the number of zeros of `F`.

## Main definitions

* `SignedZeros.HasManyNumber κ V F n`: the number of zeros of `F` in `V` is `n`.

## Main results

* `SignedZeros.IsOrientedAtlas.exists_adapted_regular`: approximation by smooth `N`-valued maps.
* `SignedZeros.IsOrientedAtlas.exists_hasManyNumber`,
  `SignedZeros.IsOrientedAtlas.hasManyNumber_unique`: the number exists and is unique.
* `SignedZeros.IsOrientedAtlas.hasManyNumber_iUnion`: it is additive.
* `SignedZeros.IsOrientedAtlas.exists_eventually_hasManyNumber`: homotopy invariance.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
  {κ : X → OpenPartialHomeomorph X E} {F : X → Fin N → E} {g : E → X → E} {K V V' : Set X} {x : X}
  {n n' : ℤ}

variable (κ) in
/-- **The number of zeros** in the open set `V` of the `N`-valued map `F` is `n`: near the zeros the
smooth `N`-valued maps close to `F` that have regular zeros have `n` zeros, with signs. -/
def HasManyNumber (V : Set X) (F : X → Fin N → E) (n : ℤ) : Prop :=
  ∃ (K : Set X) (ε : ℝ), IsCompact K ∧ K ⊆ V ∧ (∀ x ∈ V, ∀ k, F x k = 0 → x ∈ interior K) ∧
    0 < ε ∧ ∀ g : E → X → E, (∀ x ∈ K, IsAdapted κ F g x) →
      (∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0) →
      (∀ x ∈ K, ∀ k, ‖g (F x k) x - F x k‖ < ε) → manyCount κ F g K = n

/-- Points where the map has no zero do not matter. -/
theorem HasManyNumber.mono (h : HasManyNumber κ V F n) (hV : V ⊆ V')
    (h0 : ∀ x ∈ V', ∀ k, F x k = 0 → x ∈ V) : HasManyNumber κ V' F n := by
  obtain ⟨K, ε, hK, hKV, hz, hε, hn⟩ := h
  exact ⟨K, ε, hK, hKV.trans hV, fun x hx k hk => hz x (h0 x hx k hk) k hk, hε, hn⟩

omit [NormedSpace ℝ E] in
/-- A function that is locally constant near finitely many points, and fixes them. -/
theorem exists_eventually_eq_of_finite {S : Set E} (hS : S.Finite) :
    ∃ c : E → E, ∀ s ∈ S, ∀ᶠ w in 𝓝 s, c w = s := by
  classical
  obtain ⟨U, hU, hd⟩ := hS.t2_separation
  refine ⟨fun w => if h : ∃ s ∈ S, w ∈ U s then h.choose else 0, fun s hs => ?_⟩
  filter_upwards [(hU s).2.mem_nhds (hU s).1] with w hw
  have h : ∃ s ∈ S, w ∈ U s := ⟨s, hs, hw⟩
  rw [dif_pos h]
  exact by_contra fun hne => disjoint_left.1 (hd h.choose_spec.1 hs hne) h.choose_spec.2 hw

namespace IsOrientedAtlas

variable [FiniteDimensional ℝ E] [T2Space X] (hκ : IsOrientedAtlas κ)
include hκ

/-- **Approximation** of a continuous `N`-valued map by smooth ones with regular zeros. -/
theorem exists_adapted_regular (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x) {ε : ℝ}
    (hε : 0 < ε) : ∃ g : E → X → E, (∀ x ∈ K, IsAdapted κ F g x) ∧
      (∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0) ∧
        ∀ x ∈ K, ∀ k, ‖g (F x k) x - F x k‖ < ε := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  choose c hc using fun z : X => exists_eventually_eq_of_finite (finite_range (F z))
  have hball : ∀ z ∈ K, ∃ r, 0 < r ∧ closedBall (κ z z) r ⊆ (κ z).target ∧
      ∀ x ∈ (κ z).symm '' closedBall (κ z z) r, ∀ k,
        (∀ᶠ w in 𝓝 (F x k), c z w = c z (F x k)) ∧ ‖c z (F x k) - F x k‖ < ε / 2 := fun z hz => by
    have hzs := hκ.mem_source z
    have h1 (k : Fin N) : ∀ᶠ q in 𝓝 (F z k, z), c z q.1 = F z k ∧ ‖F z k - q.1‖ < ε / 2 := by
      have h2 : ∀ᶠ w in 𝓝 (F z k), ‖F z k - w‖ < ε / 2 :=
        (continuousAt_const.sub continuousAt_id).norm.eventually
          (gt_mem_nhds (by simpa using half_pos hε))
      exact (continuousAt_fst (p := (F z k, z))).eventually
        ((hc z _ (mem_range_self k)).and h2)
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
      ((κ z).open_target.mem_nhds ((κ z).map_source hzs)) ((κ z).tendsto_symm hzs
        ((hF z hz).eventually_exists_perm h1)))
    refine ⟨r, hr, fun p hp => (h hp).1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩ k
    obtain ⟨-, π, hπ⟩ := h hp
    have h2 := hπ (π.symm k)
    rw [π.apply_symm_apply] at h2
    have h3 : ∀ᶠ w in 𝓝 (F ((κ z).symm p) k), c z w = F z (π.symm k) :=
      (Continuous.prodMk_left _).continuousAt.eventually (h2.mono fun q hq => hq.1)
    refine ⟨?_, ?_⟩
    · filter_upwards [h3] with w hw using hw.trans h3.self_of_nhds.symm
    · rw [h3.self_of_nhds]
      exact h2.self_of_nhds.2
  choose! r hr using hball
  choose! ρ hρ using fun z (hz : z ∈ K) => hκ.exists_bump (hr z hz).1 (hr z hz).2.1
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover (fun z => {x | ρ z x = 1})
    fun z hz => (hρ z hz).2.2.1
  let S : X → ℝ := fun x => ∑ a ∈ T, ρ a x
  have hS : ∀ x ∈ K, 0 < S x := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
    have hxa' : ρ a x = 1 := hxa
    exact Finset.sum_pos' (fun b hb => ((hρ b (hTK b hb)).2.1 x).1) ⟨a, ha, by simp [hxa']⟩
  have hρs : ∀ x, ∀ a ∈ T, SmoothAt κ (ρ a) x := fun x a ha => (hρ a (hTK a ha)).1 x
  have hSc : ∀ x, SmoothAt κ S x := fun x => ContDiffAt.sum (hρs x)
  have hin : ∀ x, ∀ a ∈ T, x ∈ (κ a).symm '' closedBall (κ a a) (r a / 2) →
      x ∈ (κ a).symm '' closedBall (κ a a) (r a) := fun x a ha hx =>
    image_mono (closedBall_subset_closedBall (by linarith [(hr a (hTK a ha)).1])) hx
  let g₀ : E → X → E := fun w x => (S x)⁻¹ • ∑ a ∈ T, ρ a x • c a w
  have hg₀ : ∀ x ∈ K, IsAdapted κ F g₀ x := fun x hx k => by
    refine ⟨?_, ?_⟩
    · filter_upwards [(hκ.continuousAt (hSc x)).eventually (lt_mem_nhds (hS x hx))] with y hy
      refine ContDiffAt.smul (ContDiffAt.inv (hSc y) ?_)
        (ContDiffAt.sum fun a ha => ContDiffAt.smul (hρs y a ha) contDiffAt_const)
      rw [(κ y).left_inv (hκ.mem_source y)]
      exact hy.ne'
    · have h1 : ∀ᶠ q in 𝓝 (F x k, x), ∀ a ∈ T,
          ρ a q.2 • c a q.1 = ρ a q.2 • c a (F x k) := by
        refine (eventually_all_finset T).2 fun a ha => ?_
        by_cases h : x ∈ (κ a).symm '' closedBall (κ a a) (r a / 2)
        · filter_upwards [continuousAt_fst.eventually
            ((hr a (hTK a ha)).2.2 x (hin x a ha h) k).1] with q hq
          rw [hq]
        · have hL : IsClosed ((κ a).symm '' closedBall (κ a a) (r a / 2)) :=
            ((isCompact_closedBall _ _).image_of_continuousOn ((κ a).continuousOn_symm.mono
              ((closedBall_subset_closedBall (by linarith [(hr a (hTK a ha)).1])).trans
                (hr a (hTK a ha)).2.1))).isClosed
          filter_upwards [continuousAt_snd.eventually (hL.isOpen_compl.mem_nhds h)] with q hq
          rw [(hρ a (hTK a ha)).2.2.2 _ hq, zero_smul, zero_smul]
      filter_upwards [h1] with q hq
      exact congrArg ((S q.2)⁻¹ • ·) (Finset.sum_congr rfl hq)
  have hclose : ∀ x ∈ K, ∀ k, ‖g₀ (F x k) x - F x k‖ ≤ ε / 2 := fun x hx k => by
    have h1 : g₀ (F x k) x - F x k = (S x)⁻¹ • ∑ a ∈ T, ρ a x • (c a (F x k) - F x k) := by
      simp only [g₀, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [show (∑ a ∈ T, ρ a x) = S x from rfl, inv_smul_smul₀ (hS x hx).ne']
    have h2 : ∀ a ∈ T, ‖ρ a x • (c a (F x k) - F x k)‖ ≤ ρ a x * (ε / 2) := fun a ha => by
      rw [norm_smul, Real.norm_of_nonneg ((hρ a (hTK a ha)).2.1 x).1]
      by_cases h : x ∈ (κ a).symm '' closedBall (κ a a) (r a / 2)
      · exact mul_le_mul_of_nonneg_left ((hr a (hTK a ha)).2.2 x (hin x a ha h) k).2.le
          ((hρ a (hTK a ha)).2.1 _).1
      · simp [(hρ a (hTK a ha)).2.2.2 x h]
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg (hS x hx).le, inv_mul_le_iff₀ (hS x hx)]
    exact (norm_sum_le_of_le _ h2).trans_eq (Finset.sum_mul _ _ _).symm
  obtain ⟨v, hv, hvε⟩ := (Measure.dense_of_ae (hκ.ae_regular_many μ hK hF hg₀)).inter_nhds_nonempty
    (ball_mem_nhds (0 : E) (half_pos hε))
  refine ⟨fun w x => g₀ w x - v, fun x hx => (hg₀ x hx).sub_const v, fun x hx k h0 => ?_,
    fun x hx k => ?_⟩
  · rw [jacobianSign_sub_const]
    exact hv x hx k (sub_eq_zero.1 h0)
  · have h1 := norm_sub_le (g₀ (F x k) x - F x k) v
    have h2 := hclose x hx k
    have h3 := mem_ball_zero_iff.1 hvε
    rw [show g₀ (F x k) x - v - F x k = g₀ (F x k) x - F x k - v by abel]
    linarith

/-- The number of zeros is that of each close smooth map with regular zeros. -/
theorem hasManyNumber_of_adapted (hK : IsCompact K) (hKV : K ⊆ V)
    (hF : ∀ x ∈ K, IsManyContinuousAt F x) (h0 : ∀ x ∈ V, ∀ k, F x k = 0 → x ∈ interior K)
    (hg : ∀ x ∈ K, IsAdapted κ F g x)
    (hgr : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0) {m : ℝ} (hm : 0 < m)
    (hmF : ∀ x ∈ K \ interior K, ∀ k, m ≤ ‖F x k‖)
    (hgF : ∀ x ∈ K, ∀ k, ‖g (F x k) x - F x k‖ < m) :
    HasManyNumber κ V F (manyCount κ F g K) := by
  refine ⟨K, m, hK, hKV, h0, hm, fun g' hg' hgr' hgF' =>
    (hκ.manyCount_eq_of_segment hK hF hg hg' (fun x hx k s hs h => ?_) hgr hgr').symm⟩
  by_contra hxK
  have h1 := (convex_ball (F x k) m).add_smul_sub_mem (mem_ball_iff_norm.2 (hgF x hx k))
    (mem_ball_iff_norm.2 (hgF' x hx k)) hs
  rw [h, mem_ball_iff_norm, zero_sub, norm_neg] at h1
  exact h1.not_ge (hmF x ⟨hx, hxK⟩ k)

/-- **A compact set of zeros has a number.** -/
theorem exists_hasManyNumber (hV : IsOpen V) (hF : ∀ x ∈ V, IsManyContinuousAt F x)
    (hc : IsCompact {x ∈ V | ∃ k, F x k = 0}) : ∃ n, HasManyNumber κ V F n := by
  obtain ⟨K, hK, hZK, hKV⟩ := hκ.exists_isCompact_between hc hV fun x hx => hx.1
  have hz : ∀ x ∈ V, ∀ k, F x k = 0 → x ∈ interior K := fun x hx k hk => hZK ⟨hx, k, hk⟩
  obtain ⟨m, hm, hmF⟩ := exists_pos_le_norm_many (hK.diff isOpen_interior)
    (fun x hx => hF x (hKV hx.1)) fun x hx k hk => hx.2 (hz x (hKV hx.1) k hk)
  obtain ⟨g, hg, hgr, hgF⟩ := hκ.exists_adapted_regular hK (fun x hx => hF x (hKV hx)) hm
  exact ⟨_, hκ.hasManyNumber_of_adapted hK hKV (fun x hx => hF x (hKV hx)) hz hg hgr hm hmF hgF⟩

/-- **The number of zeros is unique.** -/
theorem hasManyNumber_unique (hF : ∀ x ∈ V, IsManyContinuousAt F x)
    (h : HasManyNumber κ V F n) (h' : HasManyNumber κ V F n') : n = n' := by
  obtain ⟨K, ε, hK, hKV, hKz, hε, hn⟩ := h
  obtain ⟨K', ε', hK', hKV', hKz', hε', hn'⟩ := h'
  have hFa : ∀ x ∈ K ∪ K', IsManyContinuousAt F x := fun x hx => hF x (union_subset hKV hKV' hx)
  obtain ⟨m, hm, hmF⟩ := exists_pos_le_norm_many
    ((hK.union hK').diff (isOpen_interior (s := K) |>.inter (isOpen_interior (s := K'))))
    (fun x hx => hFa x hx.1) fun x hx k h0 => hx.2
      ⟨hKz x (union_subset hKV hKV' hx.1) k h0, hKz' x (union_subset hKV hKV' hx.1) k h0⟩
  obtain ⟨g, hg, hgr, hgF⟩ := hκ.exists_adapted_regular (hK.union hK') hFa
    (lt_min (lt_min hε hε') hm)
  have hz : ∀ x ∈ K ∪ K', ∀ k, g (F x k) x = 0 → x ∈ interior K ∩ interior K' := fun x hx k h0 => by
    by_contra hx'
    have h1 := hgF x hx k
    rw [h0, zero_sub, norm_neg] at h1
    exact absurd (hmF x ⟨hx, hx'⟩ k) (not_le.2 (h1.trans_le (min_le_right _ _)))
  rw [← hn g (fun x hx => hg x (.inl hx)) (fun x hx => hgr x (.inl hx)) fun x hx k =>
      (hgF x (.inl hx) k).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
    ← hn' g (fun x hx => hg x (.inr hx)) (fun x hx => hgr x (.inr hx)) fun x hx k =>
      (hgF x (.inr hx) k).trans_le ((min_le_left _ _).trans (min_le_right _ _))]
  exact manyCount_congr_set fun x k h0 => ⟨fun hx => interior_subset (hz x (.inl hx) k h0).2,
    fun hx => interior_subset (hz x (.inr hx) k h0).1⟩

/-- **The numbers of zeros in disjoint sets add up.** -/
theorem hasManyNumber_iUnion {ι : Type*} [Fintype ι] {V : ι → Set X} {n : ι → ℤ}
    (hF : ∀ i, ∀ x ∈ V i, IsManyContinuousAt F x) (hV : Pairwise (Disjoint on V))
    (h : ∀ i, HasManyNumber κ (V i) F (n i)) : HasManyNumber κ (⋃ i, V i) F (∑ i, n i) := by
  choose K ε hK hKV hz hε hn using h
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_le hε
  have hKK : IsCompact (⋃ i, K i) := isCompact_iUnion hK
  refine ⟨⋃ i, K i, δ, hKK, iUnion_mono hKV, fun x hx k hk => ?_, hδ, fun g hg hgr hgF => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact interior_mono (subset_iUnion K i) (hz i x hi k hk)
  have hfin := hκ.finite_zeros_many hKK (fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact hF i x (hKV i hi)) hg hgr
  let S : Set X := {x | ∃ k, g (F x k) x = 0}
  have h1 (A : Set X) : manyCount κ F g A = manyCount κ F g (A ∩ S) :=
    manyCount_congr_set fun x k hk => (and_iff_left ⟨k, hk⟩).symm
  rw [h1, iUnion_inter, manyCount, finsum_mem_iUnion (fun i j hij => ((hV hij).mono
    (hKV i) (hKV j)).mono inter_subset_left inter_subset_left) fun i => hfin.subset
      (inter_subset_inter_left S (subset_iUnion K i)), finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => (h1 (K i)).symm.trans <| hn i g
    (fun x hx => hg x (mem_iUnion.2 ⟨i, hx⟩)) (fun x hx => hgr x (mem_iUnion.2 ⟨i, hx⟩))
    fun x hx k => (hgF x (mem_iUnion.2 ⟨i, hx⟩) k).trans_le (hδε i)

/-- **Homotopy invariance**: along a homotopy the number exists and does not change, if its zeros
are compact. -/
theorem exists_eventually_hasManyNumber {Ω : Set (ℝ × X)} {F : ℝ → X → Fin N → E} (hΩ : IsOpen Ω)
    (hF : ∀ q ∈ Ω, IsManyContinuousAt (fun q : ℝ × X => F q.1 q.2) q) {t₀ : ℝ}
    {I : Set ℝ} (ht₀ : t₀ ∈ I) (hc : IsCompact {q ∈ Ω | q.1 ∈ I ∧ ∃ k, F q.1 q.2 k = 0}) :
    ∃ n, ∀ᶠ t in 𝓝[I] t₀, HasManyNumber κ {x | (t, x) ∈ Ω} (F t) n := by
  have hFt : ∀ t x, (t, x) ∈ Ω → IsManyContinuousAt (F t) x := fun t x hx ε hε =>
    (Continuous.prodMk_right t).continuousAt.eventually (hF (t, x) hx ε hε)
  set Z := {q ∈ Ω | q.1 ∈ I ∧ ∃ k, F q.1 q.2 k = 0}
  have hZt : IsCompact {x | (t₀, x) ∈ Z} := by
    have h : IsCompact (Z ∩ Prod.fst ⁻¹' {t₀}) :=
      hc.inter_right (isClosed_singleton.preimage continuous_fst)
    convert h.image continuous_snd using 1
    ext x
    exact ⟨fun hx => ⟨(t₀, x), ⟨hx, rfl⟩, rfl⟩, by rintro ⟨⟨t, x⟩, ⟨hx, rfl⟩, rfl⟩; exact hx⟩
  obtain ⟨K, hK, hZK, hKΩ⟩ := hκ.exists_isCompact_between hZt
    (hΩ.preimage (f := fun x => (t₀, x)) (by fun_prop)) fun x hx => hx.1
  obtain ⟨m, hm, hmF⟩ := exists_pos_le_norm_many (hK.diff isOpen_interior)
    (fun x hx => hFt t₀ x (hKΩ hx.1)) fun x hx k h0 => hx.2 (hZK ⟨hKΩ hx.1, ht₀, k, h0⟩)
  obtain ⟨g, hg, hgr, hgF⟩ := hκ.exists_adapted_regular hK (fun x hx => hFt t₀ x (hKΩ hx))
    (show 0 < m / 4 by linarith)
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, (t, x) ∈ Ω ∧ ∃ π : Equiv.Perm (Fin N), ∀ k,
      (∀ᶠ p in 𝓝 (F t x (π k), x), g p.1 p.2 = g (F t₀ x k) p.2) ∧
        ‖F t x (π k) - F t₀ x k‖ < m / 4 :=
    hK.eventually_forall_of_forall_eventually fun x hx => (hΩ.eventually_mem (hKΩ hx)).and
      ((hF (t₀, x) (hKΩ hx)).eventually_exists_perm_pair (fun k => (hg x hx k).2) (by linarith))
  have h2 : ∀ᶠ t in 𝓝 t₀, t ∉ Prod.fst '' (Z ∩ Prod.snd ⁻¹' (interior K)ᶜ) := by
    refine ((hc.inter_right (isOpen_interior.isClosed_compl.preimage continuous_snd)).image
      continuous_fst).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨⟨t, x⟩, ⟨hx, hxK⟩, rfl⟩
    exact hxK (hZK hx)
  refine ⟨manyCount κ (F t₀) g K, ?_⟩
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with
    t ht1 ht2 ht
  have h3 : ∀ x ∈ K, ∃ π : Equiv.Perm (Fin N), ∀ k, g (F t x (π k)) =ᶠ[𝓝 x] g (F t₀ x k) :=
    fun x hx => by
      obtain ⟨-, π, hπ⟩ := ht1 x hx
      exact ⟨π, fun k => (Continuous.prodMk_right _).continuousAt.eventually (hπ k).1⟩
  have h4 : manyCount κ (F t) g K = manyCount κ (F t₀) g K :=
    finsum_mem_congr rfl fun x hx => by
      obtain ⟨π, hπ⟩ := h3 x hx
      rw [← Equiv.sum_comp π]
      exact Finset.sum_congr rfl fun k _ => hκ.zeroSign_congr (hπ k)
  rw [← h4]
  refine hκ.hasManyNumber_of_adapted hK (fun x hx => (ht1 x hx).1)
    (fun x hx => hFt t x (ht1 x hx).1) (fun x hx k h0 => ?_) (fun x hx l => ?_)
    (fun x hx l h0 => ?_) (half_pos hm) (fun x hx l => ?_) fun x hx l => ?_
  · by_contra hxK
    exact ht2 ⟨(t, x), ⟨⟨hx, ht, k, h0⟩, hxK⟩, rfl⟩
  · obtain ⟨-, π, hπ⟩ := ht1 x hx
    have h5 := (hπ (π.symm l)).1
    rw [π.apply_symm_apply] at h5
    have h6 : g (F t x l) =ᶠ[𝓝 x] g (F t₀ x (π.symm l)) :=
      (Continuous.prodMk_right _).continuousAt.eventually h5
    refine ⟨?_, ?_⟩
    · filter_upwards [h6.eventuallyEq_nhds, (hg x hx (π.symm l)).1] with y hy hy'
      exact (hκ.smoothAt_congr hy).2 hy'
    · filter_upwards [h5, continuousAt_snd.eventually h6] with p hp hp'
      exact hp.trans hp'.symm
  · obtain ⟨π, hπ⟩ := h3 x hx
    have h5 := hπ (π.symm l)
    rw [π.apply_symm_apply] at h5
    rw [hκ.jacobianSign_congr h5]
    exact hgr x hx _ (h5.eq_of_nhds.symm.trans h0)
  · obtain ⟨-, π, hπ⟩ := ht1 x hx.1
    have h5 := (hπ (π.symm l)).2
    rw [π.apply_symm_apply, norm_sub_rev] at h5
    have h6 := norm_sub_norm_le (F t₀ x (π.symm l)) (F t x l)
    linarith [hmF x hx (π.symm l)]
  · obtain ⟨-, π, hπ⟩ := ht1 x hx
    obtain ⟨h5, h6⟩ := hπ (π.symm l)
    rw [π.apply_symm_apply] at h5 h6
    rw [h5.self_of_nhds]
    have h7 := norm_sub_le (g (F t₀ x (π.symm l)) x - F t₀ x (π.symm l))
      (F t x l - F t₀ x (π.symm l))
    rw [sub_sub_sub_cancel_right] at h7
    linarith [hgF x hx (π.symm l)]

end IsOrientedAtlas

end SignedZeros

import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Unions of basins of a flow with a strictly increasing function

Let a flow on a compact space have finitely many rest points and a function increasing strictly
along all other orbits, and divide the rest points into two sets `K` and `K'` such that no orbit
comes from `K'` and goes to `K`. Then the basin of attraction of `K` is closed, no orbit comes
arbitrarily close to it from outside, and points outside come uniformly close to the basin of
repulsion of `K'`. Broken orbits are not needed: along a limit of orbits the function would rise
from a rest point of `K'` to a higher one without end.

## Main results

* `IsLyapunovFlow.exists_exit`: orbits leaving a rest point, in the limit;
* `IsLyapunovFlow.isClosed_basin`: the basin is closed;
* `IsLyapunovFlow.disjoint_closure_orbit`: positive orbits avoid it in the closure;
* `IsLyapunovFlow.exists_time_mapsTo`: the uniform time.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

variable {Y : Type*} [TopologicalSpace Y]

/-- A continuous flow with finitely many rest points `C` and a function increasing strictly along
the other orbits. -/
structure IsLyapunovFlow (ψ : ℝ → Y → Y) (g : Y → ℝ) (C : Set Y) : Prop where
  continuous : Continuous fun q : ℝ × Y => ψ q.1 q.2
  map_zero : ∀ y, ψ 0 y = y
  map_add : ∀ s t y, ψ (s + t) y = ψ s (ψ t y)
  continuous_height : Continuous g
  finite : C.Finite
  fixed : ∀ p ∈ C, ∀ t, ψ t p = p
  strictMono : ∀ y ∉ C, StrictMono fun t => g (ψ t y)

/-- The points whose orbits tend to a point of `K`. -/
def basin (ψ : ℝ → Y → Y) (K : Set Y) : Set Y :=
  {y | ∃ p ∈ K, Tendsto (fun t => ψ t y) atTop (𝓝 p)}

namespace IsLyapunovFlow

variable {ψ : ℝ → Y → Y} {g : Y → ℝ} {C K K' : Set Y} (hψ : IsLyapunovFlow ψ g C)
include hψ

/-- The reversed flow, with the negative of the function. -/
theorem reverse : IsLyapunovFlow (fun t => ψ (-t)) (fun y => -g y) C where
  continuous := hψ.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  map_zero y := by simp [hψ.map_zero]
  map_add s t y := by rw [neg_add, hψ.map_add]
  continuous_height := hψ.continuous_height.neg
  finite := hψ.finite
  fixed p hp t := hψ.fixed p hp (-t)
  strictMono y hy := fun _ _ hst => neg_lt_neg (hψ.strictMono y hy (neg_lt_neg hst))

/-- An orbit is continuous. -/
theorem continuous_orbit (y : Y) : Continuous fun t => ψ t y :=
  hψ.continuous.comp (continuous_id.prodMk continuous_const)

/-- The flow at one time is continuous. -/
theorem continuous_apply (t : ℝ) : Continuous (ψ t) :=
  hψ.continuous.comp (continuous_const.prodMk continuous_id)

/-- The flow preserves a basin. -/
theorem mem_basin_flow {y : Y} (hy : y ∈ basin ψ K) (s : ℝ) : ψ s y ∈ basin ψ K := by
  obtain ⟨p, hp, h⟩ := hy
  refine ⟨p, hp, ?_⟩
  simpa only [comp_def, hψ.map_add, id_eq] using
    h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)

/-- A rest point lies in the basin of a set containing it. -/
theorem subset_basin (hK : K ⊆ C) : K ⊆ basin ψ K := fun p hp =>
  ⟨p, hp, by simpa [hψ.fixed p (hK hp)] using tendsto_const_nhds⟩

/-- Along a non-constant orbit the function stays below its value at the limit. -/
theorem height_lt {y p : Y} (hy : y ∉ C) (h : Tendsto (fun t => ψ t y) atTop (𝓝 p)) :
    g y < g p := by
  have h1 : g y < g (ψ 1 y) := by
    have := hψ.strictMono y hy (zero_lt_one' ℝ)
    simpa only [hψ.map_zero] using this
  exact h1.trans_le ((hψ.strictMono y hy).monotone.ge_of_tendsto
    ((hψ.continuous_height.tendsto p).comp h) 1)

variable [CompactSpace Y] [T2Space Y]

/-- Orbits tend to rest points. -/
theorem exists_tendsto (y : Y) : ∃ p ∈ C, Tendsto (fun t => ψ t y) atTop (𝓝 p) :=
  exists_tendsto_atTop_of_strictMono hψ.continuous hψ.map_add hψ.continuous_height hψ.finite
    hψ.fixed hψ.strictMono y

/-- Orbits which start in `s` close to a rest point `b` and leave a neighbourhood `V` of it, staying
in `W` until then, have in the limit an orbit in `W` coming out of `b`. -/
theorem exists_exit {b : Y} (hb : b ∈ C) {V W : Set Y} (hV : IsOpen V) (hbV : b ∈ V)
    (hVC : ∀ p ∈ C, p ∈ closure V → p = b) (hW : IsClosed W) {s : Set Y} (hbs : b ∈ closure s)
    (hs : ∀ a ∈ s, ∃ T, 0 ≤ T ∧ ψ T a ∉ V ∧ ∀ t ∈ Icc 0 T, ψ t a ∈ W) :
    ∃ y ∈ W, y ∉ C ∧ Tendsto (fun t => ψ (-t) y) atTop (𝓝 b) := by
  choose! T hT0 hTV hTW using hs
  let S : Y → Set ℝ := fun a => Icc 0 (T a) ∩ (fun t => ψ t a) ⁻¹' Vᶜ
  let τ : Y → ℝ := fun a => sInf (S a)
  have hτ : ∀ a ∈ s, τ a ∈ S a := fun a ha =>
    (isCompact_Icc.inter_right (hV.isClosed_compl.preimage (hψ.continuous_orbit a))).sInf_mem
      ⟨T a, right_mem_Icc.2 (hT0 a ha), hTV a ha⟩
  have hbefore : ∀ a ∈ s, ∀ t, 0 ≤ t → t < τ a → ψ t a ∈ V := fun a ha t ht htτ => by
    by_contra h
    have hBdd : BddBelow (S a) := bddBelow_Icc.mono inter_subset_left
    exact (csInf_le hBdd ⟨⟨ht, htτ.le.trans (hτ a ha).1.2⟩, h⟩).not_gt htτ
  have hpos : ∀ a ∈ s ∩ V, 0 < τ a := fun a ha => by
    refine (hτ a ha.1).1.1.lt_of_ne fun h => (hτ a ha.1).2 ?_
    show ψ (τ a) a ∈ V
    rw [← h, hψ.map_zero]
    exact ha.2
  let e : Y → Y := fun a => ψ (τ a) a
  have he : ∀ a ∈ s ∩ V, e a ∈ W ∩ (closure V \ V) := fun a ha => by
    refine ⟨hTW a ha.1 _ (hτ a ha.1).1, ?_, (hτ a ha.1).2⟩
    refine map_mem_closure (hψ.continuous_orbit a) (s := Ico 0 (τ a)) ?_
      fun t ht => hbefore a ha.1 t ht.1 ht.2
    rw [closure_Ico (hpos a ha).ne]
    exact right_mem_Icc.2 (hpos a ha).le
  have hne : (𝓝[s ∩ V] b).NeBot := by
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hbV))]
    exact mem_closure_iff_nhdsWithin_neBot.1 hbs
  have hlong : ∀ t₀, ∀ᶠ a in 𝓝[s ∩ V] b, t₀ ≤ τ a := fun t₀ => by
    have h : ∀ᶠ a in 𝓝 b, ∀ t ∈ Icc 0 (max t₀ 0), ψ t a ∈ V :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
        ((hψ.continuous.comp continuous_swap).tendsto (b, t)).eventually
          (hV.mem_nhds (by simpa [hψ.fixed b hb t] using hbV))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with a ha has
    by_contra hlt
    exact (hτ a has.1).2 (ha (τ a) ⟨(hτ a has.1).1.1,
      (not_le.1 hlt).le.trans (le_max_left _ _)⟩)
  obtain ⟨y, hyK, hy⟩ := ((hW.inter (isClosed_closure.sdiff hV)).isCompact).exists_clusterPt
    (f := map e (𝓝[s ∩ V] b)) (le_principal_iff.2 (eventually_map.2
      (mem_of_superset self_mem_nhdsWithin fun a ha => he a ha)))
  have hback : ∀ t, 0 ≤ t → ψ (-t) y ∈ closure V := fun t ht => by
    refine (isClosed_closure.preimage (hψ.continuous_apply (-t))).closure_subset
      (mem_closure_iff_clusterPt.2 (hy.mono (le_principal_iff.2 (eventually_map.2 ?_))))
    filter_upwards [hlong t, self_mem_nhdsWithin] with a hat ha
    show ψ (-t) (ψ (τ a) a) ∈ closure V
    rw [← hψ.map_add]
    rcases ht.eq_or_lt with rfl | ht'
    · simpa using (he a ha).2.1
    · exact subset_closure (hbefore a ha.1 _ (by linarith) (by linarith))
  have hyC : y ∉ C := fun h => hyK.2.2 ((hVC y h hyK.2.1).symm ▸ hbV)
  obtain ⟨p, hp, hlim⟩ := hψ.reverse.exists_tendsto y
  refine ⟨y, hyK.1, hyC, ?_⟩
  rwa [← hVC p hp (isClosed_closure.mem_of_tendsto hlim ((eventually_ge_atTop 0).mono hback))]

omit [CompactSpace Y] in
/-- A rest point has a closed neighbourhood without other rest points and away from a compact
set not containing it. -/
theorem exists_isolating [CompactSpace Y] {b : Y} {S : Set Y} (hS : IsCompact S) (hbS : b ∉ S) :
    ∃ V, IsOpen V ∧ b ∈ V ∧ (∀ p ∈ C, p ∈ closure V → p = b) ∧ Disjoint (closure V) S := by
  have hcl : IsClosed (C \ {b} ∪ S) := (hψ.finite.sdiff.isClosed).union hS.isClosed
  obtain ⟨Z, hZ, hZc, hZsub⟩ := exists_mem_nhds_isClosed_subset
    (hcl.isOpen_compl.mem_nhds (show b ∈ (C \ {b} ∪ S)ᶜ by simp [hbS]))
  refine ⟨interior Z, isOpen_interior, mem_interior_iff_mem_nhds.2 hZ, fun p hp hpV => ?_, ?_⟩
  · by_contra hne
    exact hZsub (closure_minimal interior_subset hZc hpV) (Or.inl ⟨hp, hne⟩)
  · exact disjoint_left.2 fun p hp hpS =>
      hZsub (closure_minimal interior_subset hZc hp) (Or.inr hpS)

variable (hK : K ∪ K' = C) (hd : Disjoint (basin ψ K) (basin (fun t => ψ (-t)) K'))
include hK hd

omit [CompactSpace Y] [T2Space Y] in
/-- The two sets of rest points are disjoint. -/
theorem notMem_of_mem {p : Y} (hp : p ∈ K) : p ∉ K' := fun hp' =>
  disjoint_left.1 hd (hψ.subset_basin (hK ▸ subset_union_left) hp)
    (hψ.reverse.subset_basin (hK ▸ subset_union_right) hp')

/-- The basin of `K` is closed. -/
theorem isClosed_basin : IsClosed (basin ψ K) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  set A := basin ψ K
  have hinv : ∀ z ∈ closure A, ∀ t, ψ t z ∈ closure A := fun z hz t =>
    map_mem_closure (hψ.continuous_apply t) hz fun a ha => hψ.mem_basin_flow ha t
  obtain ⟨p, hp, hlim⟩ := hψ.exists_tendsto x
  by_contra hxA
  have hpK' : p ∈ K' := (hK.symm ▸ hp : p ∈ K ∪ K').resolve_left fun h => hxA ⟨p, h, hlim⟩
  have hne : (C ∩ (closure A ∩ K')).Nonempty :=
    ⟨p, hp, isClosed_closure.mem_of_tendsto hlim (.of_forall (hinv x hx)), hpK'⟩
  obtain ⟨b, ⟨hbC, hbA, hbK'⟩, hmax⟩ :=
    Set.exists_max_image _ g (hψ.finite.inter_of_left (closure A ∩ K')) hne
  obtain ⟨V, hV, hbV, hVC, -⟩ := hψ.exists_isolating (b := b) (isCompact_empty) (notMem_empty b)
  obtain ⟨y, hyW, hyC, hy⟩ := hψ.exists_exit hbC hV hbV hVC isClosed_closure hbA
    fun a ha => by
      obtain ⟨q, hq, hlq⟩ := ha
      have hqV : q ∉ closure V := fun h =>
        hψ.notMem_of_mem hK hd hq ((hVC q (hK ▸ Or.inl hq) h).symm ▸ hbK')
      obtain ⟨T, hT, hT0⟩ := ((hlq.eventually (isClosed_closure.isOpen_compl.mem_nhds hqV)).and
        (eventually_ge_atTop (0 : ℝ))).exists
      exact ⟨T, hT0, fun h => hT (subset_closure h),
        fun t _ => subset_closure (hψ.mem_basin_flow ⟨q, hq, hlq⟩ t)⟩
  obtain ⟨q, hq, hlq⟩ := hψ.exists_tendsto y
  rcases (hK.symm ▸ hq : q ∈ K ∪ K') with hqK | hqK
  · exact disjoint_left.1 hd ⟨q, hqK, hlq⟩ ⟨b, hbK', hy⟩
  · have h1 := hmax q ⟨hq, isClosed_closure.mem_of_tendsto hlq (.of_forall (hinv y hyW)), hqK⟩
    have h2 := hψ.height_lt hyC hlq
    have h3 := hψ.reverse.height_lt hyC hy
    linarith

/-- The closure of the positive orbits from a compact set outside the basin of `K` misses the
basin. -/
theorem disjoint_closure_orbit {S : Set Y} (hS : IsCompact S) (hSA : Disjoint S (basin ψ K)) :
    Disjoint (closure {z | ∃ t, 0 ≤ t ∧ ∃ x ∈ S, ψ t x = z}) (basin ψ K) := by
  set O := {z | ∃ t, 0 ≤ t ∧ ∃ x ∈ S, ψ t x = z}
  set A := basin ψ K
  have hfwd : ∀ z ∈ closure O, ∀ t, 0 ≤ t → ψ t z ∈ closure O := fun z hz t ht =>
    map_mem_closure (hψ.continuous_apply t) hz fun w ⟨u, hu, x, hx, he⟩ =>
      ⟨t + u, add_nonneg ht hu, x, hx, by rw [hψ.map_add, he]⟩
  have hbwd : ∀ z ∈ closure O ∩ A, ∀ t, 0 ≤ t → ψ (-t) z ∈ closure O := fun z hz t ht => by
    have hsub : O ⊆ (fun q : ℝ × Y => ψ q.1 q.2) '' (Icc 0 t ×ˢ S) ∪ ψ t '' O := by
      rintro w ⟨u, hu, x, hx, rfl⟩
      rcases le_total u t with h | h
      · exact Or.inl ⟨(u, x), ⟨⟨hu, h⟩, hx⟩, rfl⟩
      · exact Or.inr ⟨ψ (u - t) x, ⟨u - t, sub_nonneg.2 h, x, hx, rfl⟩,
          by rw [← hψ.map_add]; simp⟩
    have hc := (((isCompact_Icc (a := (0 : ℝ)) (b := t)).prod hS).image hψ.continuous).isClosed
    rcases (closure_mono hsub).trans (by rw [closure_union, hc.closure_eq]) hz.1 with h | h
    · obtain ⟨⟨u, x⟩, ⟨-, hx⟩, e⟩ := h
      exfalso
      refine disjoint_left.1 hSA hx ?_
      have := hψ.mem_basin_flow hz.2 (-u)
      rwa [← e, ← hψ.map_add, neg_add_cancel, hψ.map_zero] at this
    · refine closure_minimal ?_ (isClosed_closure.preimage (hψ.continuous_apply (-t))) h
      rintro _ ⟨w, hw, rfl⟩
      show ψ (-t) (ψ t w) ∈ closure O
      rw [← hψ.map_add, neg_add_cancel, hψ.map_zero]
      exact subset_closure hw
  refine disjoint_left.2 fun z hz hzA => ?_
  obtain ⟨p, hp, hlim⟩ := id hzA
  have hne : (C ∩ (closure O ∩ K)).Nonempty :=
    ⟨p, hK ▸ Or.inl hp, isClosed_closure.mem_of_tendsto hlim
      ((eventually_ge_atTop 0).mono (hfwd z hz)), hp⟩
  obtain ⟨b, ⟨hbC, hbO, hbK⟩, hmin⟩ :=
    Set.exists_min_image _ g (hψ.finite.inter_of_left (closure O ∩ K)) hne
  have hbS : b ∉ S := fun h =>
    disjoint_left.1 hSA h (hψ.subset_basin (hK ▸ subset_union_left) hbK)
  obtain ⟨V, hV, hbV, hVC, hVS⟩ := hψ.exists_isolating hS hbS
  obtain ⟨y, hyW, hyC, hy⟩ := hψ.reverse.exists_exit hbC hV hbV hVC
    (isClosed_closure (s := O)) hbO
    fun a ⟨u, hu, x, hx, he⟩ => by
      refine ⟨u, hu, fun h => ?_, fun t ht => subset_closure ⟨u - t, sub_nonneg.2 ht.2, x, hx, ?_⟩⟩
      · refine disjoint_left.1 hVS (subset_closure h) ?_
        rwa [← he, ← hψ.map_add, neg_add_cancel, hψ.map_zero]
      · rw [← he, ← hψ.map_add]
        congr 1
        ring
  simp only [neg_neg] at hy
  obtain ⟨q, hq, hlq⟩ := hψ.reverse.exists_tendsto y
  rcases (hK.symm ▸ hq : q ∈ K ∪ K') with hqK | hqK
  · have h1 := hmin q ⟨hq, isClosed_closure.mem_of_tendsto hlq
      ((eventually_ge_atTop 0).mono (hbwd y ⟨hyW, b, hbK, hy⟩)), hqK⟩
    have h2 := hψ.height_lt hyC hy
    have h3 := hψ.reverse.height_lt hyC hlq
    linarith
  · exact disjoint_left.1 hd ⟨b, hbK, hy⟩ ⟨q, hqK, hlq⟩

/-- A compact set outside the basin of `K` flows into any neighbourhood of the basin of repulsion
of `K'`, uniformly. -/
theorem exists_time_mapsTo {S U : Set Y} (hS : IsCompact S) (hSA : Disjoint S (basin ψ K))
    (hU : IsOpen U) (hBU : basin (fun t => ψ (-t)) K' ⊆ U) :
    ∃ R, ∀ u, R ≤ u → ∀ x ∈ S, ψ u x ∈ U := by
  set O := {z | ∃ t, 0 ≤ t ∧ ∃ x ∈ S, ψ t x = z}
  let tail : ℕ → Set Y := fun m => closure {z | ∃ t, (m : ℝ) ≤ t ∧ ∃ x ∈ S, ψ t x = z}
  by_contra! hcon
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m => tail m ∩ Uᶜ)
    (fun m => inter_subset_inter_left _ (closure_mono fun z ⟨t, ht, h⟩ =>
      ⟨t, le_trans (by norm_cast; omega) ht, h⟩))
    (fun m => by
      obtain ⟨u, hu, x, hx, h⟩ := hcon m
      exact ⟨ψ u x, subset_closure ⟨u, hu, x, hx, rfl⟩, h⟩)
    ((isClosed_closure.inter hU.isClosed_compl).isCompact)
    (fun m => isClosed_closure.inter hU.isClosed_compl)
  rw [mem_iInter] at hy
  have hbwd : ∀ t, 0 ≤ t → ψ (-t) y ∈ closure O := fun t ht => by
    obtain ⟨m, hm⟩ := exists_nat_ge t
    refine map_mem_closure (hψ.continuous_apply (-t)) (hy m).1 fun z ⟨u, hu, x, hx, he⟩ => ?_
    exact ⟨-t + u, by linarith, x, hx, by rw [hψ.map_add, he]⟩
  obtain ⟨q, hq, hlq⟩ := hψ.reverse.exists_tendsto y
  have hqO := isClosed_closure.mem_of_tendsto hlq ((eventually_ge_atTop 0).mono hbwd)
  have hqK : q ∈ K' := (hK.symm ▸ hq : q ∈ K ∪ K').resolve_left fun h =>
    disjoint_left.1 (hψ.disjoint_closure_orbit hK hd hS hSA) hqO
      (hψ.subset_basin (hK ▸ subset_union_left) h)
  exact (hy 0).2 (hBU ⟨q, hqK, hlq⟩)

end IsLyapunovFlow

end Canon

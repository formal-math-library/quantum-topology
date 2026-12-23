/-
Potentials under surgery on a bicollared surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.CoveringBasic

/-!
# Potentials and surgery

Cut a space `W` along a bicollared set and fill each side with one point in a chart that is simply
connected.  Potentials pass from `W` to the result.  When the group is nontrivial, the two sides
of the bicollar are in different components of the complement, and so are the two new points.
-/

open Filter Topology Set IsLocalCocycle

namespace NormalSurfaces

variable {W : Type*} [TopologicalSpace W] {T : Type*} [TopologicalSpace T] {G : Type*} [Group G]

/-- The middle of a bicollar is closed when the surface is compact. -/
theorem isClosed_range_middle [T2Space W] [CompactSpace T] {c : T × ℝ → W} (hc : Continuous c) :
    IsClosed (range fun v : T => c (v, 0)) :=
  (isCompact_range (hc.comp (continuous_id.prodMk continuous_const))).isClosed

/-- A function that is constant near each point of a preconnected set is constant on it. -/
theorem eq_of_forall_eventually_eq {Y : Type*} {f : W → Y} {s : Set W} (hs : IsPreconnected s)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = f x) {x y : W} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  exact hs.constant (fun z hz => ((continuousAt_const (y := f z)).congr
    ((h z hz).mono fun _ e => e.symm)).continuousWithinAt) hx hy

open Classical in
/-- **A bicollared set separates its sides** in a space with potentials for a nontrivial group. -/
theorem HasPotentials.not_joined_sides [T2Space W] [CompactSpace T] [PreconnectedSpace T]
    [Nontrivial G] (h : HasPotentials G W) {c : T × ℝ → W} (hc : IsOpenEmbedding c) (v : T)
    {U : Set W} (hU : IsPreconnected U) (hUm : Disjoint U (range fun v : T => c (v, 0))) :
    ¬(c (v, -1 / 2) ∈ U ∧ c (v, 1 / 2) ∈ U) := by
  rintro ⟨hneg, hpos⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  set band := c '' univ ×ˢ Ioo (-1 : ℝ) 1 with hband
  have hbo : IsOpen band := hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  set upper := c '' univ ×ˢ Ico (0 : ℝ) 1 with hupper
  let b : W → G := fun x => if x ∈ upper then a else 1
  have hloc : ∀ x ∈ band, x ∉ range (fun v : T => c (v, 0)) → ∀ᶠ y in 𝓝 x, b y = b x := by
    rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ hx
    have ht0 : t ≠ 0 := fun e => hx ⟨v, by rw [e]⟩
    rw [← hc.map_nhds_eq, eventually_map]
    rcases lt_or_gt_of_ne ht0 with h0 | h0
    · filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        (show (v, t) ∈ univ ×ˢ Iio (0 : ℝ) from ⟨mem_univ v, h0⟩)] with q hq
      simp only [b, hupper, hc.injective.mem_set_image]
      rw [if_neg fun e => not_le.2 (mem_Iio.1 hq.2) e.2.1, if_neg fun e => not_le.2 h0 e.2.1]
    · filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (v, t) ∈ univ ×ˢ Ioo (0 : ℝ) 1 from ⟨mem_univ v, h0, ht.2⟩)] with q hq
      simp only [b, hupper, hc.injective.mem_set_image]
      rw [if_pos ⟨mem_univ _, hq.2.1.le, hq.2.2⟩, if_pos ⟨mem_univ _, h0.le, ht.2⟩]
  let φ : W → W → G := fun x y => if x ∈ band ∧ y ∈ band then (b x)⁻¹ * b y else 1
  have hφ : IsLocalCocycle φ := by
    refine ⟨fun x => by by_cases hx : x ∈ band <;> simp [φ, hx], fun x => ?_⟩
    by_cases hx : x ∈ band
    · filter_upwards [hbo.mem_nhds hx] with y hy
      filter_upwards [hbo.mem_nhds hy] with z hz
      simp [φ, hx, hy, hz, mul_assoc]
    · have hxm : x ∉ range (fun v : T => c (v, 0)) := by
        rintro ⟨v, rfl⟩
        exact hx ⟨(v, 0), ⟨mem_univ v, by norm_num, by norm_num⟩, rfl⟩
      filter_upwards [(isClosed_range_middle hc.continuous).isOpen_compl.mem_nhds hxm] with y hy
      by_cases hyb : y ∈ band
      · filter_upwards [hbo.mem_nhds hyb, hloc y hyb hy] with z hz hz'
        simp [φ, hx, hyb, hz, hz']
      · exact Eventually.of_forall fun z => by simp [φ, hx, hyb]
  obtain ⟨k, hk⟩ := h φ hφ
  -- off the middle the potential is locally constant
  have hkU : k (c (v, -1 / 2)) = k (c (v, 1 / 2)) := by
    refine eq_of_forall_eventually_eq hU (fun x hx => ?_) hneg hpos
    have hxm : x ∉ range (fun v : T => c (v, 0)) := Set.disjoint_left.1 hUm hx
    by_cases hxb : x ∈ band
    · filter_upwards [hk x, hbo.mem_nhds hxb, hloc x hxb hxm] with y hy hyb hy'
      simp [hy, φ, hxb, hyb, hy']
    · filter_upwards [hk x] with y hy
      simp [hy, φ, hxb]
  -- on the band it jumps as `b` does
  have hband' : IsPreconnected band :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image c hc.continuous.continuousOn
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1, c (v, t) ∈ band := fun t ht =>
    ⟨(v, t), ⟨mem_univ v, ht⟩, rfl⟩
  have hjump : k (c (v, -1 / 2)) * (b (c (v, -1 / 2)))⁻¹ =
      k (c (v, 1 / 2)) * (b (c (v, 1 / 2)))⁻¹ := by
    refine eq_of_forall_eventually_eq (f := fun x => k x * (b x)⁻¹) hband' (fun x hx => ?_)
      (hmem _ (by norm_num)) (hmem _ (by norm_num))
    filter_upwards [hk x, hbo.mem_nhds hx] with y hy hyb
    simp [hy, φ, hx, hyb, mul_assoc]
  have hb1 : b (c (v, -1 / 2)) = 1 := if_neg fun e => by
    rw [hupper, hc.injective.mem_set_image] at e
    have := e.2.1
    norm_num at this
  have hb2 : b (c (v, 1 / 2)) = a := if_pos
    ⟨(v, 1 / 2), ⟨mem_univ v, by norm_num, by norm_num⟩, rfl⟩
  rw [hkU, hb1, hb2, inv_one, mul_one, left_eq_mul, inv_eq_one] at hjump
  exact ha hjump

open Classical in
/-- A local cocycle is trivialised on two disjoint simply connected charts. -/
theorem exists_trivial_on_charts {V C₀ C₁ : Type*} [TopologicalSpace V] [TopologicalSpace C₀]
    [SimplyConnectedSpace C₀] [LocallyPathConnectedSpace C₀] [TopologicalSpace C₁]
    [SimplyConnectedSpace C₁] [LocallyPathConnectedSpace C₁] {up : C₀ → V}
    (hup : IsOpenEmbedding up) {down : C₁ → V} (hdown : IsOpenEmbedding down)
    (hdisj : Disjoint (range up) (range down)) {φ : V → V → G} (hφ : IsLocalCocycle φ) :
    ∃ K : V → G, ∀ x ∈ range up ∪ range down, ∀ᶠ y in 𝓝 x, K x * φ x y * (K y)⁻¹ = 1 := by
  obtain ⟨k₀, hk₀⟩ := hasPotentials_of_simplyConnectedSpace _ (isLocalCocycle_comp hup hφ)
  obtain ⟨k₁, hk₁⟩ := hasPotentials_of_simplyConnectedSpace _ (isLocalCocycle_comp hdown hφ)
  let K : V → G := fun x =>
    if hx : x ∈ range up then k₀ hx.choose else if hy : x ∈ range down then k₁ hy.choose else 1
  have hKup : ∀ a, K (up a) = k₀ a := fun a => by
    have hx : up a ∈ range up := mem_range_self a
    simp only [K, dif_pos hx, hup.injective hx.choose_spec]
  have hKdown : ∀ a, K (down a) = k₁ a := fun a => by
    have hx : down a ∉ range up := fun h => Set.disjoint_left.1 hdisj h (mem_range_self a)
    have hy : down a ∈ range down := mem_range_self a
    simp only [K, dif_neg hx, dif_pos hy, hdown.injective hy.choose_spec]
  refine ⟨K, ?_⟩
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [← hup.map_nhds_eq, eventually_map]
    filter_upwards [hk₀ a] with b hb
    simp [hKup, hb]
  · rw [← hdown.map_nhds_eq, eventually_map]
    filter_upwards [hk₁ a] with b hb
    simp [hKdown, hb]

/-- What holds near the image of a point under a homeomorphism of subspaces holds near it. -/
theorem eventually_of_homeomorph {V : Type*} [TopologicalSpace V] {A : Set W} {B : Set V}
    (e : A ≃ₜ B) {x : W} (hx : x ∈ A) {p : V → Prop} (hp : ∀ᶠ z in 𝓝 (e ⟨x, hx⟩ : V), p z) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ A, p (e ⟨y, hy⟩) := by
  have h1 : ∀ᶠ y : A in 𝓝 ⟨x, hx⟩, p (e y) :=
    (continuous_subtype_val.comp e.continuous).continuousAt.eventually hp
  rw [Filter.Eventually, nhds_subtype_eq_comap, mem_comap] at h1
  obtain ⟨N, hN, hNs⟩ := h1
  filter_upwards [hN] with y hy hy'
  exact hNs (show (⟨y, hy'⟩ : A) ∈ _ from hy)

open Classical in
/-- **Potentials pass to the result of a surgery.**  `e` identifies the complement of the middle
of the bicollar with `V` without the two new points, and each side of the bicollar lands in a
simply connected chart about its new point. -/
theorem HasPotentials.surgery [T2Space W] [CompactSpace T] [PreconnectedSpace T] {V C₀ C₁ : Type*}
    [TopologicalSpace V] [T1Space V] [TopologicalSpace C₀] [SimplyConnectedSpace C₀]
    [LocallyPathConnectedSpace C₀] [TopologicalSpace C₁] [SimplyConnectedSpace C₁]
    [LocallyPathConnectedSpace C₁] (h : HasPotentials G W) {c : T × ℝ → W} (hc : IsOpenEmbedding c)
    {up : C₀ → V} (hup : IsOpenEmbedding up) {down : C₁ → V} (hdown : IsOpenEmbedding down)
    (hdisj : Disjoint (range up) (range down)) (p₀ : C₀) (p₁ : C₁)
    (e : ((range fun v : T => c (v, 0))ᶜ : Set W) ≃ₜ ({up p₀, down p₁}ᶜ : Set V))
    (hnear₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v (h : c (v, t) ∈ (range fun v : T => c (v, 0))ᶜ),
      (e ⟨c (v, t), h⟩ : V) ∈ range up)
    (hnear₁ : ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ v (h : c (v, t) ∈ (range fun v : T => c (v, 0))ᶜ),
      (e ⟨c (v, t), h⟩ : V) ∈ range down)
    (hback : ∀ r > (0 : ℝ),
      (∀ᶠ x in 𝓝 (up p₀), ∀ h : x ∈ ({up p₀, down p₁}ᶜ : Set V),
        (e.symm ⟨x, h⟩ : W) ∈ c '' univ ×ˢ Ioo 0 r) ∧
      ∀ᶠ x in 𝓝 (down p₁), ∀ h : x ∈ ({up p₀, down p₁}ᶜ : Set V),
        (e.symm ⟨x, h⟩ : W) ∈ c '' univ ×ˢ Ioo (-r) 0) :
    HasPotentials G V := by
  intro φ hφ
  obtain ⟨K, hK⟩ := exists_trivial_on_charts hup hdown hdisj hφ
  -- the cocycle made trivial on the charts
  let ψ : V → V → G := fun x y => K x * φ x y * (K y)⁻¹
  have hψ : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ψ x z = ψ x y * ψ y z := fun x => by
    filter_upwards [hφ.trans x] with y hy
    filter_upwards [hy] with z hz
    simp [ψ, hz, mul_assoc]
  have hψ1 : ∀ x ∈ range up ∪ range down, ∀ᶠ y in 𝓝 x, ψ x y = 1 := hK
  have hM : IsClosed (range fun v : T => c (v, 0)) := isClosed_range_middle hc.continuous
  let χ : W → W → G := fun x y =>
    if hx : x ∈ (range fun v : T => c (v, 0))ᶜ then
      if hy : y ∈ (range fun v : T => c (v, 0))ᶜ then ψ (e ⟨x, hx⟩) (e ⟨y, hy⟩) else 1
    else 1
  -- near the middle everything lands in the charts
  obtain ⟨r₀, hr₀, hr₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear₀
  obtain ⟨r₁, hr₁, hr₁'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hnear₁
  set strip := c '' univ ×ˢ Ioo r₁ r₀ with hstrip
  have hso : IsOpen strip := hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hMs : range (fun v : T => c (v, 0)) ⊆ strip := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(v, 0), ⟨mem_univ v, hr₁, hr₀⟩, rfl⟩
  have hland : ∀ x ∈ strip, ∀ hx : x ∈ (range fun v : T => c (v, 0))ᶜ,
      (e ⟨x, hx⟩ : V) ∈ range up ∪ range down := by
    rintro _ ⟨⟨v, t⟩, ⟨-, ht⟩, rfl⟩ hx
    rcases lt_trichotomy t 0 with h0 | h0 | h0
    · exact Or.inr (hr₁' ⟨ht.1, h0⟩ v hx)
    · exact absurd ⟨v, by rw [h0]⟩ hx
    · exact Or.inl (hr₀' ⟨h0, ht.2⟩ v hx)
  have hχ1 : ∀ x ∈ strip, ∀ᶠ y in 𝓝 x, χ x y = 1 := by
    intro x hxs
    by_cases hx : x ∈ (range fun v : T => c (v, 0))ᶜ
    · filter_upwards [eventually_of_homeomorph e hx (hψ1 _ (hland x hxs hx))] with y hy
      by_cases hy' : y ∈ (range fun v : T => c (v, 0))ᶜ
      · simp only [χ, dif_pos hx, dif_pos hy', hy hy']
      · simp only [χ, dif_pos hx, dif_neg hy']
    · exact Eventually.of_forall fun y => dif_neg hx
  have hχ : IsLocalCocycle χ := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ (range fun v : T => c (v, 0))ᶜ <;> simp [χ, ψ, hφ.self]
    by_cases hx : x ∈ (range fun v : T => c (v, 0))ᶜ
    · filter_upwards [hM.isOpen_compl.mem_nhds hx, eventually_of_homeomorph e hx (hψ _)]
        with y hy hy'
      filter_upwards [hM.isOpen_compl.mem_nhds hy, eventually_of_homeomorph e hy (hy' hy)]
        with z hz hz'
      simp only [χ, dif_pos hx, dif_pos hy, dif_pos hz, hz' hz]
    · have hxs : x ∈ strip := hMs (not_not.1 hx)
      filter_upwards [hso.mem_nhds hxs] with y hy
      filter_upwards [hχ1 y hy] with z hz
      simp [hz, show ∀ w, χ x w = 1 from fun w => dif_neg hx]
  obtain ⟨k, hk⟩ := h χ hχ
  have hstrip' : IsPreconnected strip :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image c hc.continuous.continuousOn
  have hkc : ∀ x ∈ strip, ∀ y ∈ strip, k x = k y := fun x hx y hy =>
    eq_of_forall_eventually_eq hstrip' (fun z hz => by
      filter_upwards [hk z, hχ1 z hz] with w hw hw'
      rw [hw, hw', mul_one]) hx hy
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ x ∈ strip, k x = κ := by
    rcases strip.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · exact ⟨1, by simp [h0]⟩
    · exact ⟨k x₀, fun x hx => hkc x hx x₀ hx₀⟩
  let k' : V → G := fun x =>
    if hx : x ∈ ({up p₀, down p₁}ᶜ : Set V) then k (e.symm ⟨x, hx⟩) else κ
  have hk' : IsPotential ψ k' := by
    intro x
    by_cases hx : x ∈ ({up p₀, down p₁}ᶜ : Set V)
    · have ho : IsOpen ({up p₀, down p₁}ᶜ : Set V) :=
        ((finite_singleton _).insert _).isClosed.isOpen_compl
      filter_upwards [eventually_of_homeomorph e.symm hx (hk _), ho.mem_nhds hx] with y hyN hy
      have h2 := hyN hy
      have hχψ : χ (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩) = ψ x y := by
        simp only [χ, dif_pos (e.symm ⟨x, hx⟩).2, dif_pos (e.symm ⟨y, hy⟩).2, Subtype.coe_eta,
          Homeomorph.apply_symm_apply]
      simp only [k', dif_pos hx, dif_pos hy, h2, hχψ]
    · have hr : 0 < min r₀ (-r₁) := lt_min hr₀ (neg_pos.2 hr₁)
      have hback' : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ ({up p₀, down p₁}ᶜ : Set V),
          (e.symm ⟨y, hy⟩ : W) ∈ strip := by
        have hup' := (hback _ hr).1
        have hdown' := (hback _ hr).2
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not] at hx
        rcases hx with rfl | rfl
        · filter_upwards [hup'] with y hy hy'
          exact image_mono (prod_mono subset_rfl (Ioo_subset_Ioo hr₁.le (min_le_left _ _)))
            (hy hy')
        · filter_upwards [hdown'] with y hy hy'
          exact image_mono (prod_mono subset_rfl (Ioo_subset_Ioo
            (by linarith [min_le_right r₀ (-r₁)]) hr₀.le)) (hy hy')
      have hxc : x ∈ range up ∪ range down := by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_not] at hx
        rcases hx with rfl | rfl
        exacts [Or.inl (mem_range_self _), Or.inr (mem_range_self _)]
      filter_upwards [hψ1 x hxc, hback'] with y hy hy'
      rw [hy, mul_one]
      by_cases hy'' : y ∈ ({up p₀, down p₁}ᶜ : Set V)
      · simp only [k', dif_neg hx, dif_pos hy'', hκ _ (hy' hy'')]
      · simp only [k', dif_neg hx, dif_neg hy'']
  refine ⟨fun x => k' x * K x, fun x => ?_⟩
  filter_upwards [hk' x] with y hy
  simp [hy, ψ, mul_assoc]

end NormalSurfaces

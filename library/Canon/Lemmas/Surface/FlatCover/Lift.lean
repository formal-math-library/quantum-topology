/-
The flat structure on the universal cover lifted from a flat model of the surface.
-/
import Canon.Lemmas.Surface.FlatCover.Downstairs
import Canon.Lemmas.Surface.FlatCover.LiftBasic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# The lift of a flat model to the universal cover

Let `p : X → S` be the quotient by a deck group `G` with `X` simply connected.  The polar
coordinates of each star of a flat model of `S` lift to a strip, and a whole turn moves the lift
by a deck transformation, trivial at a singular point: the peripheral deck transformation of the
special point.  The special points of `X` are the pairs of a special point of `S` and a coset of
the group of its peripheral deck transformation.

* `Surface.FlatModel.starLift`, `starDeck`, `starCentre`: the lifts of the stars.
* `Surface.FlatModel.cover`: the structure on `X`.
* `Surface.FlatModel.exists_quarter_eq`: the points over a star are in the quarters.
-/

open Complex Filter Topology Set
open scoped Real

namespace Surface

/-- The angle of a point of a quarter disc off the vertical edge is less than `π / 2`. -/
theorem arg_mem_Ico_of_mem_quarterDisc {r : ℝ} {z : ℂ} (hz : z ∈ quarterDisc r) (h : 0 < z.re) :
    arg z ∈ Ico 0 (π / 2) :=
  ⟨arg_nonneg_iff.2 hz.2.1, (arg_lt_pi_div_two_iff).2 (Or.inl h)⟩

/-- Every angle is the angle of a quarter disc turned by some quarter turns. -/
theorem exists_mem_quarterDisc_angle {r s θ : ℝ} (hs : s ∈ Ioo 0 r) :
    ∃ (k : ℤ) (z : ℂ), z ∈ quarterDisc r ∧ 0 < z.re ∧ ‖z‖ = s ∧ k * (π / 2) + arg z = θ := by
  have hpi : 0 < π / 2 := by positivity
  set k := ⌊θ / (π / 2)⌋
  set a := θ - k * (π / 2) with ha
  have h0 : 0 ≤ a := sub_nonneg.2 ((le_div_iff₀ hpi).1 (Int.floor_le _))
  have h1 : a < π / 2 := by
    have : θ < ((k : ℝ) + 1) * (π / 2) :=
      (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (θ / (π / 2)))
    rw [ha]; linarith
  refine ⟨k, s * (Complex.cos a + Complex.sin a * I), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [← ofReal_cos, ← ofReal_sin] using
        mul_nonneg hs.1.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1.le⟩)
    · simpa [← ofReal_cos, ← ofReal_sin] using
        mul_nonneg hs.1.le (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))
    · rw [← exp_mul_I]
      exact mul_ne_zero (ofReal_ne_zero.2 hs.1.ne') (exp_ne_zero _)
    · rw [← exp_mul_I, norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one,
        Real.norm_of_nonneg hs.1.le]
      exact hs.2
  · simpa [← ofReal_cos, ← ofReal_sin] using
      mul_pos hs.1 (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)
  · rw [← exp_mul_I, norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one,
      Real.norm_of_nonneg hs.1.le]
  · rw [arg_mul_cos_add_sin_mul_I hs.1 ⟨by linarith, by linarith⟩, ha]
    ring

namespace FlatModel

variable {X S G : Type} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
  (M : FlatModel S) {p : X → S} (hp : IsQuotientCoveringMap p G)

include hp

/-- The polar coordinates of a star lift to the strip, and a whole turn moves the lift by a deck
transformation, which is trivial at a singular point. -/
theorem exists_starLift_strip (q : M.Special) : ∃ (L : ℝ × ℝ → X) (δ : G) (c : Option X),
    ContinuousOn L (Ioo 0 M.radius ×ˢ univ) ∧
    EqOn (p ∘ L) (Function.uncurry (M.star q)) (Ioo 0 M.radius ×ˢ univ) ∧
    (∀ s ∈ Ioo 0 M.radius, ∀ θ, L (s, θ + M.prongs q * π) = δ • L (s, θ)) ∧
    c.map p = M.point q ∧
    ∀ x, c = some x → δ = 1 ∧ Tendsto L (𝓝[>] 0 ×ˢ ⊤) (𝓝 x) ∧
      ∀ s ∈ Ioo 0 M.radius, insert x (L '' (Ioo 0 s ×ˢ univ)) ∈ 𝓝 x := by
  have hc := hp.toContinuousConstSMul
  set Ω := Ioo 0 M.radius ×ˢ (univ : Set ℝ) with hΩ
  have hr := M.radius_pos
  have ha : ((M.radius / 2, 0) : ℝ × ℝ) ∈ Ω := ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  have hconv : Convex ℝ Ω := (convex_Ioo _ _).prod convex_univ
  obtain ⟨x₀, hx₀⟩ := hp.surjective (Function.uncurry (M.star q) (M.radius / 2, 0))
  obtain ⟨L, hL, hpL, -⟩ := hp.exists_lift_convex hconv (isOpen_Ioo.prod isOpen_univ)
    (M.continuousOn_star q) ha hx₀
  have hshift : MapsTo (fun z : ℝ × ℝ => (z.1, z.2 + M.prongs q * π)) Ω Ω :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : G, EqOn (fun z => L (z.1, z.2 + M.prongs q * π)) (fun z => δ • L z) Ω := by
    refine hp.exists_smul_eqOn hconv.isPreconnected hL (hL.comp (by fun_prop) hshift)
      (fun z hz => ?_) ha
    change p (L z) = p (L (z.1, z.2 + M.prongs q * π))
    rw [show p (L z) = _ from hpL hz, show p (L _) = _ from hpL (hshift hz)]
    exact (M.star_eq_iff q q z.1 hz.1 z.1 hz.1 _ _).2 ⟨rfl, rfl, 1, by push_cast; ring⟩
  rcases hq : M.point q with - | x
  · exact ⟨L, δ, none, hL, hpL, fun s hs θ => hδ (show (s, θ) ∈ Ω from ⟨hs, mem_univ _⟩), rfl,
      fun x h => by simp at h⟩
  -- at a singular point the lift is a sheet over a neighbourhood
  obtain ⟨y, rfl⟩ := hp.surjective x
  obtain ⟨φ, hyφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph y
  have htarget : φ.target ∈ 𝓝 (p y) := by
    rw [hφ]; exact φ.open_target.mem_nhds (φ.map_source hyφ)
  obtain ⟨s₀, hs₀, hsub⟩ : ∃ s₀ ∈ Ioo 0 M.radius, ∀ t ∈ Ioo 0 s₀, ∀ θ, M.star q t θ ∈ φ.target := by
    obtain ⟨A, hA, B, hB, h⟩ := mem_prod_iff.1 (M.tendsto_point q _ hq htarget)
    rw [mem_top] at hB
    obtain ⟨u, hu, huA⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hA
    refine ⟨min u (M.radius / 2), ⟨lt_min hu (by linarith), by
      exact (min_le_right _ _).trans_lt (by linarith)⟩, fun t ht θ => ?_⟩
    exact h (show (t, θ) ∈ A ×ˢ B from
      ⟨huA ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, hB ▸ mem_univ _⟩)
  set Ω₀ := Ioo 0 s₀ ×ˢ (univ : Set ℝ) with hΩ₀
  have hΩsub : Ω₀ ⊆ Ω := prod_mono (Ioo_subset_Ioo le_rfl hs₀.2.le) subset_rfl
  have ha₀ : ((s₀ / 2, 0) : ℝ × ℝ) ∈ Ω₀ :=
    ⟨⟨by linarith [hs₀.1], by linarith [hs₀.1]⟩, mem_univ _⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : G, EqOn L (fun z => γ • φ.symm (Function.uncurry (M.star q) z)) Ω₀ := by
    refine hp.exists_smul_eqOn ((convex_Ioo _ _).prod convex_univ).isPreconnected
      (φ.continuousOn_symm.comp ((M.continuousOn_star q).mono hΩsub)
        (fun z hz => hsub _ hz.1 _)) (hL.mono hΩsub) (fun z hz => ?_) ha₀
    rw [Function.comp_apply, Function.comp_apply, show p (L z) = _ from hpL (hΩsub hz), hφ]
    exact φ.right_inv (hsub _ hz.1 _)
  have hy : φ.symm (p y) = y := by rw [hφ, φ.left_inv hyφ]
  have hδ1 : δ = 1 := by
    have h1 := hδ (hΩsub ha₀)
    have h2 := hγ (show ((s₀ / 2, 0 + M.prongs q * π) : ℝ × ℝ) ∈ Ω₀ from ⟨ha₀.1, mem_univ _⟩)
    have h3 : M.star q (s₀ / 2) (0 + M.prongs q * π) = M.star q (s₀ / 2) 0 := by
      have hmem : s₀ / 2 ∈ Ioo 0 M.radius := (hΩsub ha₀).1
      exact ((M.star_eq_iff q q _ hmem _ hmem _ _).2 ⟨rfl, rfl, 1, by push_cast; ring⟩).symm
    simp only [Function.uncurry_apply_pair, h3] at h2
    refine hp.eq_one_of_smul_eq (e := L (s₀ / 2, 0)) ?_
    exact h1.symm.trans (h2.trans (hγ ha₀).symm)
  refine ⟨L, δ, some (γ • y), hL, hpL, fun s hs θ => hδ (show (s, θ) ∈ Ω from ⟨hs, mem_univ _⟩),
    by simp [hp.map_smul], fun x hx => ?_⟩
  obtain rfl := Option.some.inj hx
  refine ⟨hδ1, ?_, fun s hs => ?_⟩
  · have h1 : Tendsto (fun z => γ • φ.symm (Function.uncurry (M.star q) z)) (𝓝[>] 0 ×ˢ ⊤)
        (𝓝 (γ • y)) := by
      have h2 := ((φ.continuousAt_symm (mem_of_mem_nhds htarget)).tendsto.comp
        (M.tendsto_point q _ hq)).const_smul γ
      rwa [hy] at h2
    refine h1.congr' ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hs₀.1) univ_mem] with z hz
    exact (hγ hz).symm
  · have hmin : min s s₀ ∈ Ioo 0 M.radius :=
      ⟨lt_min hs.1 hs₀.1, (min_le_right _ _).trans_lt hs₀.2⟩
    have h1 := φ.symm.image_mem_nhds (show p y ∈ φ.symm.source by simpa using mem_of_mem_nhds htarget)
      (inter_mem htarget (M.mem_nhds_point q _ hq _ hmin))
    rw [hy] at h1
    have h2 := (Homeomorph.smul γ).isOpenMap.image_mem_nhds h1
    refine mem_of_superset h2 ?_
    rintro _ ⟨_, ⟨v, ⟨-, rfl | ⟨z, hz, rfl⟩⟩, rfl⟩, rfl⟩
    · exact Or.inl (by simp [hy])
    · exact Or.inr ⟨z, ⟨⟨hz.1.1, hz.1.2.trans_le (min_le_left _ _)⟩, mem_univ _⟩,
        hγ ⟨⟨hz.1.1, hz.1.2.trans_le (min_le_right _ _)⟩, mem_univ _⟩⟩

/-- The lift of a star may be taken independent of the angle outside the strip. -/
theorem exists_starLift (q : M.Special) : ∃ (L : ℝ × ℝ → X) (δ : G) (c : Option X),
    ContinuousOn L (Ioo 0 M.radius ×ˢ univ) ∧
    EqOn (p ∘ L) (Function.uncurry (M.star q)) (Ioo 0 M.radius ×ˢ univ) ∧
    (∀ s ∈ Ioo 0 M.radius, ∀ θ, L (s, θ + M.prongs q * π) = δ • L (s, θ)) ∧
    c.map p = M.point q ∧
    (∀ x, c = some x → δ = 1 ∧ Tendsto L (𝓝[>] 0 ×ˢ ⊤) (𝓝 x) ∧
      ∀ s ∈ Ioo 0 M.radius, insert x (L '' (Ioo 0 s ×ˢ univ)) ∈ 𝓝 x) ∧
    ∀ s ∉ Ioo 0 M.radius, ∀ θ θ', L (s, θ) = L (s, θ') := by
  classical
  obtain ⟨L, δ, c, hL, hpL, hshift, hc, hx⟩ := M.exists_starLift_strip hp q
  set L' : ℝ × ℝ → X := fun z => if z.1 ∈ Ioo 0 M.radius then L z else L (0, 0) with hL'
  have heq : EqOn L' L (Ioo 0 M.radius ×ˢ univ) := fun z hz => if_pos hz.1
  refine ⟨L', δ, c, hL.congr heq, fun z hz => (congrArg p (heq hz)).trans (hpL hz),
    fun s hs θ => ?_, hc, fun x hcx => ⟨(hx x hcx).1, ?_, fun s hs => ?_⟩,
    fun s hs θ θ' => by simp only [hL', if_neg hs]⟩
  · simp only [hL', if_pos hs]
    exact hshift s hs θ
  · refine (hx x hcx).2.1.congr' ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT M.radius_pos) univ_mem] with z hz
    exact (heq hz).symm
  · rw [show L' '' (Ioo 0 s ×ˢ univ) = L '' (Ioo 0 s ×ˢ univ) from
      image_congr fun z hz => heq ⟨⟨hz.1.1, hz.1.2.trans hs.2⟩, mem_univ _⟩]
    exact (hx x hcx).2.2 s hs

/-- A lift of the polar coordinates of a star. -/
noncomputable def starLift (q : M.Special) : ℝ × ℝ → X :=
  (M.exists_starLift hp q).choose

/-- The deck transformation of a whole turn around a special point. -/
noncomputable def starDeck (q : M.Special) : G :=
  (M.exists_starLift hp q).choose_spec.choose

/-- The centre of the lifted star at a singular point. -/
noncomputable def starCentre (q : M.Special) : Option X :=
  (M.exists_starLift hp q).choose_spec.choose_spec.choose

/-- The properties of the lifts of the stars. -/
theorem starLift_spec (q : M.Special) :
    ContinuousOn (M.starLift hp q) (Ioo 0 M.radius ×ˢ univ) ∧
    EqOn (p ∘ M.starLift hp q) (Function.uncurry (M.star q)) (Ioo 0 M.radius ×ˢ univ) ∧
    (∀ s ∈ Ioo 0 M.radius, ∀ θ,
      M.starLift hp q (s, θ + M.prongs q * π) = M.starDeck hp q • M.starLift hp q (s, θ)) ∧
    (M.starCentre hp q).map p = M.point q ∧
    (∀ x, M.starCentre hp q = some x → M.starDeck hp q = 1 ∧
      Tendsto (M.starLift hp q) (𝓝[>] 0 ×ˢ ⊤) (𝓝 x) ∧
      ∀ s ∈ Ioo 0 M.radius, insert x (M.starLift hp q '' (Ioo 0 s ×ˢ univ)) ∈ 𝓝 x) ∧
    ∀ s ∉ Ioo 0 M.radius, ∀ θ θ', M.starLift hp q (s, θ) = M.starLift hp q (s, θ') :=
  (M.exists_starLift hp q).choose_spec.choose_spec.choose_spec

/-- The lift of a star projects to the star. -/
theorem map_starLift (q : M.Special) {s : ℝ} (hs : s ∈ Ioo 0 M.radius) (θ : ℝ) :
    p (M.starLift hp q (s, θ)) = M.star q s θ :=
  (M.starLift_spec hp q).2.1 (show (s, θ) ∈ Ioo 0 M.radius ×ˢ univ from ⟨hs, mem_univ _⟩)

/-- Several whole turns move the lift by the power of the deck transformation of one. -/
theorem starLift_add_mul (q : M.Special) {s : ℝ} (hs : s ∈ Ioo 0 M.radius) (θ : ℝ) (m : ℤ) :
    M.starLift hp q (s, θ + m * (M.prongs q * π)) =
      M.starDeck hp q ^ m • M.starLift hp q (s, θ) := by
  have h := (M.starLift_spec hp q).2.2.1 s hs
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + ((n + 1 : ℤ) : ℝ) * (M.prongs q * π) =
      θ + ((n : ℤ) : ℝ) * (M.prongs q * π) + M.prongs q * π by push_cast; ring, h, ih,
      ← mul_smul, ← zpow_one_add, add_comm]
  | pred n ih =>
    have h1 := h (θ + ((-n - 1 : ℤ) : ℝ) * (M.prongs q * π))
    rw [show θ + ((-n - 1 : ℤ) : ℝ) * (M.prongs q * π) + M.prongs q * π =
      θ + ((-n : ℤ) : ℝ) * (M.prongs q * π) by push_cast; ring, ih] at h1
    rw [← inv_smul_eq_iff.2 h1, ← mul_smul, ← zpow_neg_one, ← zpow_add]
    congr 2
    ring

/-- At a singular point a whole turn is trivial. -/
theorem starDeck_eq_one {q : M.Special} {x : S} (h : M.point q = some x) :
    M.starDeck hp q = 1 := by
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 ((M.starLift_spec hp q).2.2.2.1.trans h)
  exact ((M.starLift_spec hp q).2.2.2.2.1 y hy).1

/-- The special points of the cover: cosets of the peripheral deck transformations. -/
def LiftSpecial : Type :=
  Σ q : M.Special, G ⧸ Subgroup.zpowers (M.starDeck hp q)

/-- The quarters of the lifted stars. -/
noncomputable def liftQuarter (i : M.LiftSpecial hp) (k : ℤ) (z : ℂ) : X :=
  i.2.out • M.starLift hp i.1 (‖z‖, k * (π / 2) + arg z)

/-- The lifted special point, absent over a puncture. -/
noncomputable def liftPoint (i : M.LiftSpecial hp) : Option X :=
  (M.starCentre hp i.1).map (i.2.out • ·)

/-- Each deck transformation is the representative of its coset times a power of the peripheral
deck transformation. -/
theorem exists_out_mul_zpow_eq (q : M.Special) (γ : G) :
    ∃ m : ℤ, (QuotientGroup.mk γ : G ⧸ Subgroup.zpowers (M.starDeck hp q)).out *
      M.starDeck hp q ^ m = γ := by
  obtain ⟨⟨h, m, hm⟩, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers (M.starDeck hp q)) γ
  refine ⟨-m, ?_⟩
  rw [hh, zpow_neg]
  change γ * h * _ = γ
  rw [← show M.starDeck hp q ^ m = h from hm, mul_inv_cancel_right]

/-- Every point over a point of a star is in a quarter of a lifted star. -/
theorem exists_quarter_eq {q : M.Special} {r s θ : ℝ} (hs : s ∈ Ioo 0 r) (hr : r ≤ M.radius)
    {x : X} (hx : p x = M.star q s θ) :
    ∃ (i : M.LiftSpecial hp) (k : ℤ) (z : ℂ), i.1 = q ∧ z ∈ quarterDisc r ∧ 0 < z.re ∧ ‖z‖ = s ∧
      M.liftQuarter hp i k z = x := by
  have hs' : s ∈ Ioo 0 M.radius := ⟨hs.1, hs.2.trans_le hr⟩
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 (hx.trans (M.map_starLift hp q hs' θ).symm)
  obtain ⟨m, hm⟩ := M.exists_out_mul_zpow_eq hp q γ
  obtain ⟨k, z, hz, hre, hn, hang⟩ :=
    exists_mem_quarterDisc_angle (r := r) (θ := θ + m * (M.prongs q * π)) hs
  refine ⟨⟨q, QuotientGroup.mk γ⟩, k, z, rfl, hz, hre, hn, ?_⟩
  change (QuotientGroup.mk γ : G ⧸ Subgroup.zpowers (M.starDeck hp q)).out • M.starLift hp q _ = x
  rw [hn, hang, M.starLift_add_mul hp q hs', ← mul_smul, hm]
  exact hγ

/-- The projection of a lifted quarter is a quarter. -/
theorem map_liftQuarter (i : M.LiftSpecial hp) (k : ℤ) {z : ℂ} (hz : z ∈ quarterDisc M.radius) :
    p (M.liftQuarter hp i k z) = M.quarter i.1 k z := by
  rw [liftQuarter, hp.map_smul]
  exact M.map_starLift hp i.1 ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2⟩ _

/-- The lifted quarters are natural. -/
theorem liftQuarter_natural (i : M.LiftSpecial hp) (k : ℤ) :
    IsNatural (liftCharts p M.charts) (fun w => M.liftQuarter hp i k (w / I ^ k))
      ((fun z => I ^ k * z) '' quarterDisc M.radius) := by
  have := hp.toContinuousConstSMul
  have hmaps : MapsTo (fun w => w / I ^ k) ((fun z => I ^ k * z) '' quarterDisc M.radius)
      (quarterDisc M.radius) := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [mul_div_cancel_left₀, zpow_ne_zero, I_ne_zero] using hz
  refine IsNatural.of_comp hp.isCoveringMap.isLocalHomeomorph ?_ ?_
  · have hquarter : ContinuousOn (M.liftQuarter hp i k) (quarterDisc M.radius) := by
      refine ContinuousOn.const_smul ?_ _
      refine (M.starLift_spec hp i.1).1.comp (continuousOn_id.norm.prodMk fun z hz => ?_)
        fun z hz => ⟨⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2⟩, mem_univ _⟩
      refine (continuousAt_const.add (continuousAt_arg ?_)).continuousWithinAt
      rcases hz.1.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => hz.2.2.1 (Complex.ext h.symm h')
    exact hquarter.comp (continuous_id.div_const _).continuousOn hmaps
  · intro z hz
    obtain ⟨e, he, σ, c, hsrc, hev⟩ := M.star_natural i.1 k z hz
    have key : ∀ w ∈ (fun z => I ^ k * z) '' quarterDisc M.radius,
        p (M.liftQuarter hp i k (w / I ^ k)) =
          M.star i.1 ‖w / I ^ k‖ (k * (π / 2) + arg (w / I ^ k)) :=
      fun w hw => M.map_liftQuarter hp i k (hmaps hw)
    refine ⟨e, he, σ, c, by simpa [key z hz] using hsrc, ?_⟩
    filter_upwards [hev, eventually_mem_nhdsWithin] with w hw hwU
    simpa [key w hwU] using hw

/-- The lift of a flat model to the universal cover, given that no power of a whole turn around a
puncture is trivial. -/
noncomputable def cover [SimplyConnectedSpace X] [T2Space S] [Countable G]
    [LocallyCompactSpace X]
    (hδ : ∀ q, M.point q = none → ∀ m : ℤ, M.starDeck hp q ^ m = 1 → m = 0) :
    FlatCover G X where
  charts := liftCharts p M.charts
  compatible := compatible_liftCharts hp.continuous M.compatible
  smul_natural γ f U h := by
    have := hp.toContinuousConstSMul
    refine IsNatural.of_comp hp.isCoveringMap.isLocalHomeomorph (h.continuousOn.const_smul γ) ?_
    convert h.comp using 1
    exact funext fun z => hp.map_smul γ
  Special := M.LiftSpecial hp
  countable_special := by
    have := M.finite_special
    have : ∀ q : M.Special, Countable (G ⧸ Subgroup.zpowers (M.starDeck hp q)) :=
      fun _ => Quotient.countable
    exact inferInstanceAs (Countable (Σ q : M.Special, G ⧸ Subgroup.zpowers (M.starDeck hp q)))
  point := M.liftPoint hp
  period i := (M.point i.1).elim 0 fun _ => 2 * M.prongs i.1
  period_eq_zero_iff i := by
    have h : (M.starCentre hp i.1).map p = M.point i.1 := (M.starLift_spec hp i.1).2.2.2.1
    rw [← h, liftPoint]
    rcases M.starCentre hp i.1 with - | x
    · simp
    · simp [(M.prongs_pos i.1).ne']
  six_le_period i h := by
    rcases hq : M.point i.1 with - | x
    · simp [hq] at h
    · simp only [Option.elim_some]
      linarith [M.three_le_prongs i.1 x hq]
  even_period i := by
    rcases M.point i.1 with - | x
    · exact ⟨0, rfl⟩
    · exact ⟨M.prongs i.1, by simp [two_mul]⟩
  radius := M.radius
  radius_pos := M.radius_pos
  quarter := M.liftQuarter hp
  quarter_natural := M.liftQuarter_natural hp
  quarter_glue i k t ht ht' := by
    rw [liftQuarter, liftQuarter, arg_ofReal_of_nonneg ht.le]
    rw [show arg ((t : ℂ) * I) = π / 2 from arg_eq_pi_div_two_iff.2 ⟨by simp, by simpa using ht⟩]
    congr 2
    refine Prod.ext (by simp) ?_
    push_cast; ring
  quarter_periodic i k := by
    funext z
    rcases hq : M.point i.1 with - | x
    · simp
    · have h1 := M.starDeck_eq_one hp hq
      rw [Option.elim_some, liftQuarter, liftQuarter]
      congr 1
      by_cases hz : ‖z‖ ∈ Ioo 0 M.radius
      · rw [show ((k + ((2 * M.prongs i.1 : ℕ) : ℤ) : ℤ) : ℝ) * (π / 2) + arg z =
          k * (π / 2) + arg z + ((1 : ℤ) : ℝ) * (M.prongs i.1 * π) by push_cast; ring,
          M.starLift_add_mul hp i.1 hz, h1, one_zpow, one_smul]
      · exact (M.starLift_spec hp i.1).2.2.2.2.2 _ hz _ _
  quarter_injective i j k k' z z' hz hz' hre hre' e := by
    have he := congrArg p e
    rw [M.map_liftQuarter hp i k hz, M.map_liftQuarter hp j k' hz'] at he
    obtain ⟨q, a⟩ := i
    obtain ⟨q', a'⟩ := j
    have hn : ‖z‖ ∈ Ioo 0 M.radius := ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2⟩
    obtain ⟨hqq, hnorm, m, hm⟩ := (M.star_eq_iff q q' _ hn _
      ⟨norm_pos_iff.2 hz'.2.2.1, hz'.2.2.2⟩ _ _).1 he
    subst hqq
    have hα := arg_mem_Ico_of_mem_quarterDisc hz hre
    have hα' := arg_mem_Ico_of_mem_quarterDisc hz' hre'
    have hpi : 0 < π / 2 := by positivity
    have hkk : k' - k - 2 * M.prongs q * m = 0 := by
      have h1 : ((k' - k - 2 * M.prongs q * m : ℤ) : ℝ) * (π / 2) = arg z - arg z' := by
        push_cast; linear_combination hm
      have h2 : |((k' - k - 2 * M.prongs q * m : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [hα.1, hα.2, hα'.1, hα'.2]
      have h3 : |k' - k - 2 * (M.prongs q : ℤ) * m| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.1 h3
    have harg : arg z' = arg z := by
      have : ((k' - k - 2 * M.prongs q * m : ℤ) : ℝ) = 0 := by exact_mod_cast hkk
      push_cast at this
      linear_combination hm - (π / 2) * this
    have hzz : z = z' := ext_norm_arg hnorm harg.symm
    change a.out • M.starLift hp q _ = a'.out • M.starLift hp q _ at e
    rw [← hnorm, hm, M.starLift_add_mul hp q hn, ← mul_smul] at e
    have hout : a.out = a'.out * M.starDeck hp q ^ m := by
      refine (inv_mul_eq_one.1 (hp.eq_one_of_smul_eq (g := (a'.out * M.starDeck hp q ^ m)⁻¹ * a.out)
        (e := M.starLift hp q (‖z‖, k * (π / 2) + arg z)) ?_)).symm
      rw [mul_smul, e, inv_smul_smul]
    have haa : a = a' := by
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' a', eq_comm, QuotientGroup.eq]
      exact ⟨m, by rw [hout, inv_mul_cancel_left]⟩
    subst haa
    refine ⟨rfl, hzz, ?_⟩
    rcases hq : M.point q with - | x
    · have : M.starDeck hp q ^ m = 1 := mul_eq_left.1 hout.symm
      rw [hδ q hq m this] at hkk
      simp
      omega
    · simp only [Option.elim_some]
      exact ⟨m, by push_cast; linarith⟩
  mem_nhds_point i x hx s hs := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have := hp.toContinuousConstSMul
    have h1 := (Homeomorph.smul i.2.out).isOpenMap.image_mem_nhds
      (((M.starLift_spec hp i.1).2.2.2.2.1 y hy).2.2 s hs)
    refine mem_of_superset h1 ?_
    rintro _ ⟨w, rfl | ⟨⟨t, θ⟩, ht, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨k, z, hz, -, hn, hang⟩ :=
        exists_mem_quarterDisc_angle (r := s) (θ := θ) (show t ∈ Ioo 0 s from ht.1)
      refine Or.inr (mem_iUnion.2 ⟨k, z, hz, ?_⟩)
      rw [liftQuarter, hn, hang]
      rfl
  tendsto_point i x hx k := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have := hp.toContinuousConstSMul
    refine ((((M.starLift_spec hp i.1).2.2.2.2.1 y hy).2.1).comp
      (Tendsto.prodMk ?_ tendsto_top)).const_smul i.2.out
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz =>
      norm_pos_iff.2 hz.2.2.1⟩
    exact (tendsto_norm_zero (E := ℂ)).mono_left nhdsWithin_le_nhds
  eventually_notMem_compact i hi K hK := by
    have hq : M.point i.1 = none := by
      rw [← (M.starLift_spec hp i.1).2.2.2.1]
      rcases hc : M.starCentre hp i.1 with - | y
      · rfl
      · simp [liftPoint, hc] at hi
    obtain ⟨s, hs, h⟩ := M.eventually_notMem_compact i.1 hq _ (hK.image hp.continuous)
    refine ⟨min s M.radius, lt_min hs M.radius_pos, fun k z hz hmem => ?_⟩
    have hz' : z ∈ quarterDisc M.radius :=
      ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans_le (min_le_right _ _)⟩
    exact h ‖z‖ ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2.trans_le (min_le_left _ _)⟩ _
      ⟨_, hmem, M.map_liftQuarter hp i k hz'⟩
  smul_quarter γ i := by
    obtain ⟨q, a⟩ := i
    obtain ⟨m, hm⟩ := M.exists_out_mul_zpow_eq hp q (γ * a.out)
    refine ⟨⟨q, QuotientGroup.mk (γ * a.out)⟩, m * (2 * M.prongs q), ⟨m * M.prongs q, by ring⟩,
      ?_, fun k z hz => ?_⟩
    · change (M.starCentre hp q).map _ = ((M.starCentre hp q).map _).map _
      rcases hy : M.starCentre hp q with - | y
      · rfl
      · have h1 := congrArg (fun d : G => d ^ m) ((M.starLift_spec hp q).2.2.2.2.1 y hy).1
        simp only [one_zpow] at h1
        rw [h1, mul_one] at hm
        simp only [Option.map_some, Option.some.injEq]
        rw [hm, mul_smul]
    · change γ • a.out • M.starLift hp q _ = (QuotientGroup.mk (γ * a.out) :
        G ⧸ Subgroup.zpowers (M.starDeck hp q)).out • M.starLift hp q _
      rw [show ((k + m * (2 * M.prongs q) : ℤ) : ℝ) * (π / 2) + arg z =
          k * (π / 2) + arg z + m * (M.prongs q * π) by push_cast; ring,
        M.starLift_add_mul hp q ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2⟩, ← mul_smul, ← mul_smul, hm]
  exists_chart x hx := by
    have hpx : ∀ q, M.point q ≠ some (p x) := fun q hq => by
      obtain ⟨y, hy, hpy⟩ := Option.map_eq_some_iff.1 ((M.starLift_spec hp q).2.2.2.1.trans hq)
      obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 hpy.symm
      obtain ⟨m, hm⟩ := M.exists_out_mul_zpow_eq hp q γ
      have h1 := congrArg (fun d : G => d ^ m) ((M.starLift_spec hp q).2.2.2.2.1 y hy).1
      simp only [one_zpow] at h1
      rw [h1, mul_one] at hm
      refine hx ⟨q, QuotientGroup.mk γ⟩ ?_
      change (M.starCentre hp q).map _ = _
      rw [hy, Option.map_some]
      exact congrArg some ((congrArg (· • y) hm).trans hγ)
    obtain ⟨e, he, hxe⟩ := M.exists_chart (p x) hpx
    obtain ⟨E, hE, hxE, -⟩ := exists_mem_liftCharts hp.isCoveringMap.isLocalHomeomorph he hxe
    exact ⟨E, hE, hxE⟩
  notMem_source i x hx := by
    rintro E ⟨e, he, hsub, -⟩ hxE
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    refine M.notMem_source i.1 (p y) ?_ e he ?_
    · rw [← (M.starLift_spec hp i.1).2.2.2.1, hy]
      rfl
    · simpa [hp.map_smul] using hsub hxE
  exists_square := by
    obtain ⟨ρ₀, hρ₀, hle, h⟩ := M.exists_square
    refine ⟨ρ₀, hρ₀, fun ρ hρ x hx hstar => ?_⟩
    have hpx : ∀ q, M.point q ≠ some (p x) := fun q hq => by
      obtain ⟨y, hy, hpy⟩ := Option.map_eq_some_iff.1 ((M.starLift_spec hp q).2.2.2.1.trans hq)
      obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 hpy.symm
      obtain ⟨m, hm⟩ := M.exists_out_mul_zpow_eq hp q γ
      have h1 := congrArg (fun d : G => d ^ m) ((M.starLift_spec hp q).2.2.2.2.1 y hy).1
      simp only [one_zpow] at h1
      rw [h1, mul_one] at hm
      refine hx ⟨q, QuotientGroup.mk γ⟩ ?_
      change (M.starCentre hp q).map _ = _
      rw [hy, Option.map_some]
      exact congrArg some ((congrArg (· • y) hm).trans hγ)
    obtain ⟨f, hf0, hf, hinj⟩ := h ρ hρ (p x) hpx fun q t ht θ heq => by
      obtain ⟨i, k, z, -, hz, -, -, hiz⟩ :=
        M.exists_quarter_eq hp ht (by linarith [hρ.2]) heq.symm
      exact hstar i k z hz hiz
    have hsq : {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} = Ioo (-ρ) ρ ×ℂ Ioo (-ρ) ρ := by
      ext z; simp [Complex.mem_reProdIm, abs_lt]
    have hconv : Convex ℝ {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} := by
      rw [hsq]
      exact ((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm)
    have hopen : IsOpen {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} := by
      rw [hsq]
      exact (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
    obtain ⟨L, hL, hpL, hL0⟩ := hp.exists_lift_convex hconv hopen hf.continuousOn
      (a := 0) (by simpa using hρ.1) hf0.symm
    refine ⟨L, hL0, IsNatural.of_comp hp.isCoveringMap.isLocalHomeomorph hL ?_,
      fun z hz w hw e => hinj hz hw ?_, fun γ z w h1 h2 h3 h4 e => ?_⟩
    · intro z hz
      obtain ⟨e, he, σ, c, hsrc, hev⟩ := hf z hz
      refine ⟨e, he, σ, c, by rwa [hpL hz], ?_⟩
      filter_upwards [hev, eventually_mem_nhdsWithin] with w hw hwU
      rwa [hpL hwU]
    · rw [← hpL hz, ← hpL hw]
      exact congrArg p e
    · have hzw : z = w := hinj ⟨h1, h2⟩ ⟨h3, h4⟩ (by
        rw [← hpL ⟨h1, h2⟩, ← hpL ⟨h3, h4⟩, Function.comp_apply, Function.comp_apply, ← e,
          hp.map_smul])
      exact hp.eq_one_of_smul_eq (hzw ▸ e)
  exists_compact s hs := by
    obtain ⟨K, hK, hK'⟩ := M.exists_compact (min s M.radius) (lt_min hs M.radius_pos)
    obtain ⟨K', hK'c, hKK'⟩ := hp.exists_isCompact_image_superset hK
    refine ⟨K', hK'c, fun x => ?_⟩
    rcases hK' (p x) with hx | ⟨q, hq, t, ht, θ, -, hx⟩
    · obtain ⟨w, hw, hwx⟩ := hKK' hx
      obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1 hwx
      exact Or.inl ⟨γ, by rwa [show γ • x = w from hγ]⟩
    · obtain ⟨i, k, z, hi, hz, -, -, hiz⟩ :=
        M.exists_quarter_eq hp ht (min_le_right _ _) hx.symm
      refine Or.inr ⟨i, k, z, ?_, ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans_le (min_le_left _ _)⟩,
        hiz⟩
      have h := (M.starLift_spec hp i.1).2.2.2.1
      rw [show M.point i.1 = none by rw [hi, hq], Option.map_eq_none_iff] at h
      exact Option.map_eq_none_iff.2 h
  exists_nhds_disjoint := hp.disjoint
  finite_smul_inter _ hK := hp.finite_smul_inter hK

end FlatModel

end Surface

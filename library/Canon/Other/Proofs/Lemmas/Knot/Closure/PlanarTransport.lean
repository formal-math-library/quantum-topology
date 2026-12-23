import Canon.Other.Proofs.Lemmas.Knot.PlaneSum
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.WindowFamily
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension

/-!
# Planar closures under moves and changes of parameter

The closure condition of a plane sum is preserved by changes of parameter and by isotopies that
respect the two coordinate planes; and the part of a closure off the chosen half-space is one arc
between its two transverse crossings.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon.Knot

/-- The velocity of a knot has period one. -/
lemma periodic_velocity (K : Knot) : Periodic (deriv K.curve) 1 := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext K.periodic_curve)

lemma range_reparam (K : Knot) (h : CircleReparam) : range (K.reparam h).curve = range K.curve := by
  ext p
  simp only [mem_range, reparam_curve]
  exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨t, ht⟩ => ⟨h.symm.toFun t, by
    rw [show h.toFun (h.symm.toFun t) = t from h.toFun_symm t, ht]⟩⟩

lemma deriv_reparam (K : Knot) (h : CircleReparam) (t : ℝ) :
    deriv (K.reparam h).curve t = deriv h.toFun t • deriv K.curve (h.toFun t) :=
  ((K.contDiff_curve.differentiable (by simp) (h.toFun t)).hasDerivAt.scomp t
    (h.differentiable t).hasDerivAt).deriv

lemma deriv_move (K : Knot) (ψ : AmbientIsotopy) (t : ℝ) :
    deriv (K.move ψ).curve t = fderiv ℝ (ψ.toFun 1) (K.curve t) (deriv K.curve t) :=
  (((ψ.smooth_at 1).differentiable (by simp) (K.curve t)).hasFDerivAt.comp_hasDerivAt t
    (K.contDiff_curve.differentiable (by simp) t).hasDerivAt).deriv

lemma range_move (K : Knot) (ψ : AmbientIsotopy) :
    range (K.move ψ).curve = ψ.toFun 1 '' range K.curve := by
  rw [← range_comp]; rfl

/-- A planar closure does not depend on the parameters. -/
theorem isPlanarClosure_reparam {σ : ℝ} {K₁ K : Knot} (g h : CircleReparam)
    (H : Link.IsPlanarClosure σ K₁.1 K.1) :
    Link.IsPlanarClosure σ (K₁.reparam g).1 (K.reparam h).1 := by
  obtain ⟨hr, hd, hz, hm⟩ := isPlanarClosure_iff.1 H
  refine isPlanarClosure_iff.2 ⟨by rw [range_reparam, range_reparam, hr], fun s t e hpos => ?_,
    fun s hs => ?_, ?_⟩
  · rw [reparam_curve] at hpos
    rw [reparam_curve, reparam_curve] at e
    obtain ⟨c, hc, e'⟩ := hd _ _ e hpos
    refine ⟨deriv h.toFun t * c / deriv g.toFun s,
      div_pos (mul_pos (h.deriv_pos t) hc) (g.deriv_pos s), ?_⟩
    rw [deriv_reparam, deriv_reparam, e', smul_smul, smul_smul,
      div_mul_cancel₀ _ (g.deriv_pos s).ne']
  · rw [reparam_curve] at hs ⊢; exact hz _ hs
  · obtain ⟨s, hs⟩ := hm
    exact ⟨g.symm.toFun s, by rwa [reparam_curve,
      show g.toFun (g.symm.toFun s) = s from g.toFun_symm s]⟩

/-- A planar closure is carried to one by an isotopy whose end multiplies the first coordinate by
`e` and keeps the plane `z = 0`. -/
theorem isPlanarClosure_move {σ e : ℝ} {K₁ K : Knot} (ψ : AmbientIsotopy) (he : e * e = 1)
    (h0 : ∀ p, ψ.toFun 1 p 0 = e * p 0) (h2 : ∀ p, p 2 = 0 → ψ.toFun 1 p 2 = 0)
    (H : Link.IsPlanarClosure σ K₁.1 K.1) :
    Link.IsPlanarClosure (σ * e) (K₁.move ψ).1 (K.move ψ).1 := by
  obtain ⟨hr, hd, hz, hm⟩ := isPlanarClosure_iff.1 H
  have hs : ∀ x, σ * e * (e * x) = σ * x := fun x => by
    rw [← mul_assoc, mul_assoc σ, he, mul_one]
  have hset : ∀ J : Knot, range (J.move ψ).curve ∩ {p | 0 < σ * e * p 0} =
      ψ.toFun 1 '' (range J.curve ∩ {p | 0 < σ * p 0}) := fun J => by
    ext p
    simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq, move_curve_apply]
    constructor
    · rintro ⟨⟨t, rfl⟩, hp⟩
      rw [h0, hs] at hp
      exact ⟨_, ⟨⟨t, rfl⟩, hp⟩, rfl⟩
    · rintro ⟨q, ⟨⟨t, rfl⟩, hq⟩, rfl⟩
      exact ⟨⟨t, rfl⟩, by rwa [h0, hs]⟩
  refine isPlanarClosure_iff.2 ⟨by rw [hset, hset, hr], fun s t e' hpos => ?_, fun s hs' => ?_, ?_⟩
  · rw [move_curve_apply, h0, hs] at hpos
    have e'' := ψ.injective_at 1 e'
    obtain ⟨c, hc, hcd⟩ := hd _ _ e'' hpos
    exact ⟨c, hc, by rw [deriv_move, deriv_move, hcd, map_smul]; exact congrArg (fun q => c • fderiv ℝ (ψ.toFun 1) q _) e''.symm⟩
  · rw [move_curve_apply, h0, hs] at hs'
    exact h2 _ (hz s hs')
  · obtain ⟨s, hs'⟩ := hm
    exact ⟨s, by rwa [move_curve_apply, h0, hs]⟩

/-- Where a knot passes from `x < 0` through the plane, a knot with the same points and
directions in `x < 0` has a parameter with velocity on the same ray. -/
theorem exists_param_at_crossing {M₁ M : Knot} (h : Link.IsPlanarClosure (-1) M₁.1 M.1)
    {F : Filter ℝ} [F.NeBot] {b : ℝ} (hF : F ≤ 𝓝 b) (hneg : ∀ᶠ t in F, M.curve t 0 < 0) :
    ∃ (s : ℝ) (c : ℝ), 0 < c ∧ M₁.curve s = M.curve b ∧ deriv M.curve b = c • deriv M₁.curve s := by
  obtain ⟨hr, hd, -, -⟩ := isPlanarClosure_iff.1 h
  simp only [neg_mul, one_mul, neg_pos] at hr hd
  have hcl : IsClosed (range M₁.curve) :=
    (M₁.periodic_curve.compact_of_continuous one_ne_zero M₁.contDiff_curve.continuous).isClosed
  have hmem : ∀ᶠ t in F, M.curve t ∈ range M₁.curve := hneg.mono fun t ht =>
    (hr.symm.le ⟨mem_range_self t, ht⟩).1
  obtain ⟨s, hs⟩ := hcl.mem_of_tendsto
    ((M.contDiff_curve.continuous.tendsto b).mono_left hF) hmem
  obtain ⟨U, hU, τ, hτ, hτe⟩ := M₁.exists_local_parameter s
  have hc : ∀ u v : ℝ, (u : UnitAddCircle) = v →
      M₁.curve u = M₁.curve v ∧ deriv M₁.curve u = deriv M₁.curve v := fun u v e => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e)
    have hv : v = u + k := by simp at hk; linarith
    subst hv
    exact ⟨by simpa using ((M₁.periodic_curve.int_mul k) u).symm,
      by simpa using ((M₁.periodic_velocity.int_mul k) u).symm⟩
  rw [hs] at hU
  have hnear : ∀ᶠ t in F, M.curve t ∈ U ∧ M.curve t 0 < 0 :=
    (((M.contDiff_curve.continuous.tendsto b).eventually_mem hU).filter_mono hF).and hneg
  have heq : ∀ᶠ t in F, ‖deriv M₁.curve (τ (M.curve t))‖ • deriv M.curve t =
      ‖deriv M.curve t‖ • deriv M₁.curve (τ (M.curve t)) := by
    filter_upwards [hnear, hmem] with t ⟨htU, ht⟩ ⟨u, hu⟩
    have := hc _ _ (hτe u (hu ▸ htU))
    rw [hu] at this
    obtain ⟨c, hcp, e⟩ := hd (τ (M.curve t)) t this.1 ht
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hcp, smul_smul, mul_comm]
  have hτc : ContinuousAt τ (M.curve b) := ((hτ _ (mem_of_mem_nhds hU)).contDiffAt hU).continuousAt
  have hlim : Tendsto (fun t => deriv M₁.curve (τ (M.curve t))) F
      (𝓝 (deriv M₁.curve (τ (M.curve b)))) :=
    (((M₁.contDiff_curve.continuous_deriv (by simp)).continuousAt.comp
      (hτc.comp (M.contDiff_curve.continuous.continuousAt (x := b)))).tendsto).mono_left hF
  have hlim' : Tendsto (fun t => deriv M.curve t) F (𝓝 (deriv M.curve b)) :=
    ((M.contDiff_curve.continuous_deriv (by simp)).tendsto b).mono_left hF
  have key := tendsto_nhds_unique_of_eventuallyEq (hlim.norm.smul hlim') (hlim'.norm.smul hlim) heq
  have hsb : (τ (M.curve b) : UnitAddCircle) = s := by
    rw [← hs]; exact hτe s (hs ▸ mem_of_mem_nhds hU)
  obtain ⟨e1, e2⟩ := hc _ _ hsb
  rw [e2] at key
  have hn := norm_pos_iff.2 (M₁.deriv_curve_ne_zero s)
  refine ⟨s, ‖deriv M.curve b‖ / ‖deriv M₁.curve s‖,
    div_pos (norm_pos_iff.2 (M.deriv_curve_ne_zero b)) hn, hs, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]

/-- Strict sign to the right of a zero with non-zero velocity, and to the left with the opposite
one. -/
lemma eventually_sign {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a : ℝ} (h0 : f a = 0) :
    (0 < deriv f a → (∀ᶠ t in 𝓝[>] a, 0 < f t) ∧ ∀ᶠ t in 𝓝[<] a, f t < 0) ∧
    (deriv f a < 0 → (∀ᶠ t in 𝓝[>] a, f t < 0) ∧ ∀ᶠ t in 𝓝[<] a, 0 < f t) := by
  have hsl := hasDerivAt_iff_tendsto_slope.1 (hf a).hasDerivAt
  have hR : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono _ fun _ h => ne_of_gt h
  have hL : 𝓝[<] a ≤ 𝓝[≠] a := nhdsWithin_mono _ fun _ h => ne_of_lt h
  have hmul : ∀ t, t ≠ a → f t = slope f a t * (t - a) := fun t ht => by
    rw [slope_def_field, h0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.2 ht)]
  constructor <;> intro hd <;> constructor
  · filter_upwards [(hsl.eventually (lt_mem_nhds hd)).filter_mono hR,
      eventually_mem_nhdsWithin] with t h (ht : a < t)
    rw [hmul t ht.ne']; exact mul_pos h (sub_pos.2 ht)
  · filter_upwards [(hsl.eventually (lt_mem_nhds hd)).filter_mono hL,
      eventually_mem_nhdsWithin] with t h (ht : t < a)
    rw [hmul t ht.ne]; exact mul_neg_of_pos_of_neg h (sub_neg.2 ht)
  · filter_upwards [(hsl.eventually (gt_mem_nhds hd)).filter_mono hR,
      eventually_mem_nhdsWithin] with t h (ht : a < t)
    rw [hmul t ht.ne']; exact mul_neg_of_neg_of_pos h (sub_pos.2 ht)
  · filter_upwards [(hsl.eventually (gt_mem_nhds hd)).filter_mono hL,
      eventually_mem_nhdsWithin] with t h (ht : t < a)
    rw [hmul t ht.ne]; exact mul_pos_of_neg_of_neg h (sub_neg.2 ht)

/-- If `M` crosses the plane at `a` upwards and at `b` downwards and is in `x < 0` in between,
from `b` round to `a + 1`, then so does a planar closure of that side: it is in `x < 0` on the
corresponding arc and in `x ≥ 0` on the other. -/
theorem exists_closingArc {M₁ M : Knot} (h : Link.IsPlanarClosure (-1) M₁.1 M.1) {a b : ℝ}
    (hab : a < b) (hba : b < a + 1) (ha : M.curve a 0 = 0) (hb : M.curve b 0 = 0)
    (ha' : 0 < deriv M.curve a 0) (hb' : deriv M.curve b 0 < 0)
    (hout : ∀ t ∈ Ioo b (a + 1), M.curve t 0 < 0) (hin : ∀ t ∈ Icc a b, 0 ≤ M.curve t 0) :
    ∃ a₁ b₁, a₁ < b₁ ∧ b₁ < a₁ + 1 ∧ M₁.curve a₁ = M.curve a ∧ M₁.curve b₁ = M.curve b ∧
      0 < deriv M₁.curve a₁ 0 ∧ deriv M₁.curve b₁ 0 < 0 ∧
      (∀ t ∈ Icc a₁ b₁, 0 ≤ M₁.curve t 0) ∧ ∀ t ∈ Ioo b₁ (a₁ + 1), M₁.curve t 0 < 0 := by
  have hx : ∀ J : Knot, Differentiable ℝ fun t => J.curve t 0 := fun J =>
    (J.contDiff_curve_apply 0).differentiable (by simp)
  have hd : ∀ (J : Knot) t, deriv (fun u => J.curve u 0) t = deriv J.curve t 0 := fun J t =>
    (J.hasDerivAt_curve_apply t 0).deriv
  obtain ⟨s₁, c₁, hc₁, e₁, d₁⟩ := exists_param_at_crossing h (F := 𝓝[>] b) nhdsWithin_le_nhds
    (((eventually_sign (hx M) hb).2 (by rw [hd]; exact hb')).1)
  obtain ⟨s₂', c₂, hc₂, e₂, d₂⟩ := exists_param_at_crossing h (F := 𝓝[<] a) nhdsWithin_le_nhds
    (((eventually_sign (hx M) ha).1 (by rw [hd]; exact ha')).2)
  obtain ⟨s₂, hs₂, k, hk⟩ : ∃ s₂ ∈ Ico s₁ (s₁ + 1), ∃ k : ℤ, s₂ = s₂' - k := by
    refine ⟨s₂' - ⌊s₂' - s₁⌋, ⟨?_, ?_⟩, _, rfl⟩
    · linarith [Int.floor_le (s₂' - s₁)]
    · linarith [Int.lt_floor_add_one (s₂' - s₁)]
  have e₂' : M₁.curve s₂ = M.curve a := by
    rw [hk, ← e₂]; simpa using M₁.periodic_curve.sub_int_mul_eq (x := s₂') (n := k)
  have d₂' : deriv M.curve a = c₂ • deriv M₁.curve s₂ := by
    rw [hk, d₂]; simpa using
      congrArg (c₂ • ·) (M₁.periodic_velocity.sub_int_mul_eq (x := s₂') (n := k)).symm
  have h1' : deriv M₁.curve s₁ 0 < 0 := by
    rw [d₁] at hb'; simp at hb'; nlinarith
  have h2' : 0 < deriv M₁.curve s₂ 0 := by
    rw [d₂'] at ha'; simp at ha'; nlinarith
  have hne : s₁ < s₂ := by
    refine hs₂.1.lt_of_ne fun e => ?_
    rw [e] at h1'; linarith
  have x1 : M₁.curve s₁ 0 = 0 := by rw [e₁, hb]
  have x2 : M₁.curve s₂ 0 = 0 := by rw [e₂', ha]
  obtain ⟨hr, -, -, -⟩ := isPlanarClosure_iff.1 h
  simp only [neg_mul, one_mul, neg_pos] at hr
  -- the open half meets the closure in a preconnected set
  have hpre : IsPreconnected (range M₁.curve ∩ {p | p 0 < 0}) := by
    rw [hr]
    have : range M.curve ∩ {p | p 0 < 0} = M.curve '' Ioo b (a + 1) := by
      ext p
      constructor
      · rintro ⟨⟨t, rfl⟩, (hp : M.curve t 0 < 0)⟩
        obtain ⟨u, hu, e⟩ := M.periodic_curve.exists_mem_Ico one_pos t a
        rw [e] at hp ⊢
        refine mem_image_of_mem _ ⟨lt_of_not_ge fun h => ?_, hu.2⟩
        linarith [hin u ⟨hu.1, h⟩]
      · rintro ⟨t, ht, rfl⟩; exact ⟨mem_range_self t, hout t ht⟩
    rw [this]
    exact isPreconnected_Ioo.image _ M.contDiff_curve.continuous.continuousOn
  have hinj : ∀ u v, s₁ ≤ u → u < s₁ + 1 → s₁ ≤ v → v < s₁ + 1 →
      M₁.curve u = M₁.curve v → u = v := fun u v hu hu' hv hv' e => by
    obtain ⟨-, k, hk⟩ := M₁.1.eq_imp _ _ u v e
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    rw [hk, show k = 0 by omega]; simp
  -- the side splits at a point of the closed half-space between two points
  have split : ∀ m ∈ Icc s₁ (s₁ + 1), 0 ≤ M₁.curve m 0 →
      (∀ t ∈ Icc s₁ m, 0 ≤ M₁.curve t 0) ∨ ∀ t ∈ Icc m (s₁ + 1), 0 ≤ M₁.curve t 0 := by
    intro m hm hm0
    by_contra! hc
    obtain ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩ := hc
    have hcl : ∀ p q, IsClosed (M₁.curve '' Icc p q) := fun p q =>
      (isCompact_Icc.image M₁.contDiff_curve.continuous).isClosed
    obtain ⟨q, ⟨-, (hq : q 0 < 0)⟩, ⟨u', hu', rfl⟩, ⟨v', hv', e⟩⟩ :=
      isPreconnected_closed_iff.1 hpre _ _ (hcl s₁ m) (hcl m (s₁ + 1)) (fun p hp => by
        obtain ⟨⟨t, rfl⟩, -⟩ := hp
        obtain ⟨w, hw, e⟩ := M₁.periodic_curve.exists_mem_Ico one_pos t s₁
        rw [e]
        rcases le_total w m with h | h
        · exact Or.inl (mem_image_of_mem _ ⟨hw.1, h⟩)
        · exact Or.inr (mem_image_of_mem _ ⟨h, hw.2.le⟩))
      ⟨_, ⟨mem_range_self u, hu0⟩, mem_image_of_mem _ hu⟩
      ⟨_, ⟨mem_range_self v, hv0⟩, mem_image_of_mem _ hv⟩
    have hu'' : u' < s₁ + 1 := by
      refine lt_of_le_of_ne (hu'.2.trans hm.2) fun h => ?_
      rw [h, M₁.periodic_curve, x1] at hq; linarith
    have hv'' : v' < s₁ + 1 := by
      refine lt_of_le_of_ne hv'.2 fun h => ?_
      rw [← e, h, M₁.periodic_curve, x1] at hq; linarith
    have := hinj v' u' (hm.1.trans hv'.1) hv'' hu'.1 hu'' e
    rw [show u' = m from le_antisymm hu'.2 (this ▸ hv'.1)] at hq
    linarith
  obtain ⟨u₁, hu₁, hu₁'⟩ := ((((eventually_sign (hx M₁) x1).2 (by rw [hd]; exact h1')).1).and
    (Ioo_mem_nhdsGT hne)).exists
  have hafter : ∀ t ∈ Icc s₂ (s₁ + 1), 0 ≤ M₁.curve t 0 :=
    (split s₂ ⟨hne.le, hs₂.2.le⟩ x2.ge).resolve_left fun h =>
      absurd (h u₁ ⟨hu₁'.1.le, hu₁'.2.le⟩) hu₁.not_ge
  have hbetween : ∀ m ∈ Ioo s₁ s₂, M₁.curve m 0 < 0 := fun m hm => by
    by_contra! hm0
    rcases split m ⟨hm.1.le, hm.2.le.trans hs₂.2.le⟩ hm0 with h | h
    · obtain ⟨v, hv, hv'⟩ := ((((eventually_sign (hx M₁) x1).2 (by rw [hd]; exact h1')).1).and
        (Ioo_mem_nhdsGT hm.1)).exists
      exact absurd (h v ⟨hv'.1.le, hv'.2.le⟩) hv.not_ge
    · obtain ⟨v, hv, hv'⟩ := ((((eventually_sign (hx M₁) x2).1 (by rw [hd]; exact h2')).2).and
        (Ioo_mem_nhdsLT hm.2)).exists
      exact absurd (h v ⟨hv'.1.le, hv'.2.le.trans hs₂.2.le⟩) hv.not_ge
  have hshift : ∀ t, M₁.curve (t - 1) = M₁.curve t := fun t => by
    simpa using (M₁.periodic_curve (t - 1)).symm
  refine ⟨s₂ - 1, s₁, by linarith [hs₂.2], by linarith, by rw [hshift, e₂'], e₁, ?_, h1', ?_, ?_⟩
  · rwa [show deriv M₁.curve (s₂ - 1) = deriv M₁.curve s₂ by
      simpa using (M₁.periodic_velocity (s₂ - 1)).symm]
  · intro t ht
    have := hafter (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [M₁.periodic_curve] at this
  · intro t ht
    exact hbetween t ⟨ht.1, by linarith [ht.2]⟩

end Canon.Knot

import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Banded
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Mathlib.Topology.Separation.Lemmas

/-!
# The rim of a banded map

In the band of a banded map a suture that the map misses carries circles parallel to it, and in
the band of a suture that it crosses each point is joined to every level of the suture function by
a connected set on which the map is constant. So a circle of the rim in one part of the edge is
such a parallel circle or lies off the band.

## Main results

* `Canon.Sutured.Piece.IsBanded.exists_level`
* `Canon.Sutured.Piece.IsBanded.circle_cases`
* `Canon.Sutured.Piece.IsSheet.exists_halves`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {δ : ℝ} {e : N × ℝ → N} {x y : N} {t : ℝ}

namespace IsBandChart

theorem mem_edge (h : P.IsBandChart δ e) (hx : x ∈ P.sutures) (ht : t ∈ Icc (-δ) δ) :
    e (x, t) ∈ P.edge :=
  (h.bijOn.mapsTo (mk_mem_prod hx ht)).1

theorem exists_eq (h : P.IsBandChart δ e) (hy : y ∈ P.edge) (hs : |P.sign y| ≤ δ) :
    ∃ x ∈ P.sutures, y = e (x, P.sign y) := by
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := h.bijOn.surjOn ⟨hy, hs⟩
  exact ⟨x, hx, by rw [h.sign x hx t ht]⟩

theorem eq_of_eq (h : P.IsBandChart δ e) (hx : x ∈ P.sutures) (hy : y ∈ P.sutures)
    (ht : t ∈ Icc (-δ) δ) (he : e (x, t) = e (y, t)) : x = y :=
  congrArg Prod.fst (h.bijOn.injOn (mk_mem_prod hx ht) (mk_mem_prod hy ht) he)

theorem image_subset (h : P.IsBandChart δ e) {C : Set N} {J : Set ℝ} (hC : C ⊆ P.sutures)
    (hJ : J ⊆ Icc (-δ) δ) : e '' C ×ˢ J ⊆ P.edge := by
  rintro _ ⟨p, hp, rfl⟩
  exact h.mem_edge (hC hp.1) (hJ hp.2)

theorem isPreconnected_image (h : P.IsBandChart δ e) {C : Set N} {J : Set ℝ} (hC : C ⊆ P.sutures)
    (hJ : J ⊆ Icc (-δ) δ) (hCp : IsPreconnected C) (hJp : IsPreconnected J) :
    IsPreconnected (e '' C ×ˢ J) :=
  (hCp.prod hJp).image e (h.continuousOn.mono (prod_mono hC hJ))

theorem isCompact_image (h : P.IsBandChart δ e) {C : Set N} {J : Set ℝ} (hC : C ⊆ P.sutures)
    (hJ : J ⊆ Icc (-δ) δ) (hCc : IsCompact C) (hJc : IsCompact J) :
    IsCompact (e '' C ×ˢ J) :=
  (hCc.prod hJc).image_of_continuousOn (h.continuousOn.mono (prod_mono hC hJ))

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- In the band the images of neighbourhoods about a point are neighbourhoods. -/
theorem image_mem_nhdsWithin (h : P.IsBandChart δ e) (hx : x ∈ P.sutures) (ht : t ∈ Icc (-δ) δ)
    {S : Set ℝ} (hS : S ∈ 𝓝[Icc (-δ) δ] t) :
    e '' connectedComponentIn P.sutures x ×ˢ (S ∩ Icc (-δ) δ) ∈
      𝓝[{z | z ∈ P.edge ∧ |P.sign z| ≤ δ}] e (x, t) := by
  have : Nonempty N := ⟨x⟩
  have : Nonempty (N × ℝ) := ⟨(x, 0)⟩
  set D := P.sutures ×ˢ Icc (-δ) δ
  set g := invFunOn e D
  have hmem : ∀ z ∈ {z | z ∈ P.edge ∧ |P.sign z| ≤ δ}, g z ∈ D ∧ e (g z) = z := fun z hz =>
    ⟨invFunOn_mem (h.bijOn.surjOn hz), invFunOn_eq (h.bijOn.surjOn hz)⟩
  have hgc : ContinuousOn g {z | z ∈ P.edge ∧ |P.sign z| ≤ δ} :=
    (continuousOn_invFunOn (P.isCompact_sutures.prod isCompact_Icc) h.continuousOn
      h.bijOn.injOn).mono h.bijOn.surjOn
  have hg : g (e (x, t)) = (x, t) :=
    h.bijOn.injOn.leftInvOn_invFunOn (mk_mem_prod hx ht)
  obtain ⟨O, hO, hxO, hOC⟩ := P.isCurve_sutures.exists_nhds_subset_component hx
  have hnb : connectedComponentIn P.sutures x ×ˢ (S ∩ Icc (-δ) δ) ∈ 𝓝[D] (x, t) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod (mem_nhdsWithin.2 ⟨O, hO, hxO, fun z hz => hOC ⟨hz.2, hz.1⟩⟩)
      (inter_mem hS self_mem_nhdsWithin)
  have ht' : Tendsto g (𝓝[{z | z ∈ P.edge ∧ |P.sign z| ≤ δ}] e (x, t)) (𝓝[D] (x, t)) := by
    have hw : ContinuousWithinAt g {z | z ∈ P.edge ∧ |P.sign z| ≤ δ} (e (x, t)) :=
      hgc _ (h.bijOn.mapsTo (mk_mem_prod hx ht))
    have := hw.tendsto_nhdsWithin (t := D) fun z hz => (hmem z hz).1
    rwa [hg] at this
  filter_upwards [ht'.eventually_mem hnb, self_mem_nhdsWithin] with z hz hzb
  exact ⟨g z, hz, (hmem z hzb).2⟩

/-- Inside the band they are neighbourhoods in the edge. -/
theorem image_mem_nhdsWithin_edge (h : P.IsBandChart δ e) (hx : x ∈ P.sutures) (ht : |t| < δ)
    {S : Set ℝ} (hS : S ∈ 𝓝 t) :
    e '' connectedComponentIn P.sutures x ×ˢ (S ∩ Icc (-δ) δ) ∈ 𝓝[P.edge] e (x, t) := by
  have htI : t ∈ Icc (-δ) δ := abs_le.1 ht.le
  refine mem_of_superset ?_ subset_rfl
  have hband : {z | |P.sign z| < δ} ∈ 𝓝[P.edge] e (x, t) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt P.continuous_sign.abs continuous_const).mem_nhds
      (show |P.sign (e (x, t))| < δ by rwa [h.sign x hx t htI]))
  obtain ⟨O, hO, hxO, hOs⟩ := mem_nhdsWithin.1
    (h.image_mem_nhdsWithin hx htI (mem_nhdsWithin_of_mem_nhds hS))
  filter_upwards [hband, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO), self_mem_nhdsWithin]
    with z hz hzO hzE
  exact hOs ⟨hzO, hzE, (show |P.sign z| < δ from hz).le⟩

end IsBandChart

variable {φ : N → ℂ} {o : N → ℝ}

/-- On the band of a suture that the map misses the map depends on the suture function alone. -/
theorem IsBanded.apply_of_missed (h : P.IsBanded δ o e φ) (hx : x ∈ P.sutures)
    (hm : ∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) {U : ℝ → ℝ}
    (hU : ∀ y ∈ connectedComponentIn P.sutures x, ∀ t ∈ Icc (-δ) δ,
      φ (e (y, t)) = φ y * (Circle.exp (2 * π * U t) : ℂ))
    (hy : y ∈ connectedComponentIn P.sutures x) (ht : t ∈ Icc (-δ) δ) :
    φ (e (y, t)) = (Circle.exp (π + 2 * π * U t) : ℂ) := by
  rw [hU y hy t ht, (h.turning x hx).1 hm y hy, Circle.exp_add, Circle.coe_mul, Circle.coe_exp π,
    Complex.exp_pi_mul_I]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The levels of a surjective monotone map plus a continuous function on an interval form a
connected set over the interval. -/
private theorem isPreconnected_level {θ f : ℝ → ℝ} (hθ : Continuous θ) (hm : Monotone θ)
    (htop : Tendsto θ atTop atTop) (hbot : Tendsto θ atBot atBot) {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (v : ℝ) :
    IsPreconnected {p : ℝ × ℝ | p.2 ∈ Icc a b ∧ θ p.1 + f p.2 = v} ∧
      ∀ t ∈ Icc a b, ∃ s, θ s + f t = v := by
  have hfib : ∀ t ∈ Icc a b, ∃ s, θ s + f t = v := fun t _ => by
    obtain ⟨s, hs⟩ := hθ.surjective htop hbot (v - f t)
    exact ⟨s, by linarith⟩
  refine ⟨?_, hfib⟩
  set L := {p : ℝ × ℝ | p.2 ∈ Icc a b ∧ θ p.1 + f p.2 = v}
  have hL : IsCompact L := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hf).isBounded.subset_closedBall 0
    obtain ⟨s₁, hs₁⟩ := (hbot.eventually_lt_atBot (v - B - 1)).exists_forall_of_atBot
    obtain ⟨s₂, hs₂⟩ := (htop.eventually_gt_atTop (v + B + 1)).exists_forall_of_atTop
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
      (show L ⊆ Icc s₁ s₂ ×ˢ Icc a b from ?_)
    · have hc : ContinuousOn (fun p : ℝ × ℝ => θ p.1 + f p.2) (univ ×ˢ Icc a b) :=
        (hθ.comp continuous_fst).continuousOn.add
          (hf.comp continuous_snd.continuousOn fun p hp => hp.2)
      have := hc.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc)
        (isClosed_singleton (x := v))
      convert this using 1
      ext p
      simp [L]
    · rintro ⟨s, t⟩ ⟨ht, hs⟩
      have hft := hB (mem_image_of_mem f ht)
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hft
      refine ⟨⟨?_, ?_⟩, ht⟩
      · by_contra! hlt
        linarith [hs₁ s hlt.le]
      · by_contra! hlt
        linarith [hs₂ s hlt.le]
  refine isPreconnected_closed_iff.2 fun u w hu hw hcov ⟨p, hp, hpu⟩ ⟨q, hq, hqw⟩ => ?_
  by_contra hne
  have hKu : IsClosed (Prod.snd '' (L ∩ u)) := ((hL.inter_right hu).image continuous_snd).isClosed
  have hKw : IsClosed (Prod.snd '' (L ∩ w)) := ((hL.inter_right hw).image continuous_snd).isClosed
  obtain ⟨t, htI, ⟨p', ⟨hp', hpu'⟩, hpt⟩, q', ⟨hq', hqw'⟩, hqt⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hKu hKw (fun t ht => by
      obtain ⟨s, hs⟩ := hfib t ht
      exact (hcov (show (s, t) ∈ L from ⟨ht, hs⟩)).imp (fun h => ⟨_, ⟨⟨ht, hs⟩, h⟩, rfl⟩)
        fun h => ⟨_, ⟨⟨ht, hs⟩, h⟩, rfl⟩)
      ⟨p.2, hp.1, p, ⟨hp, hpu⟩, rfl⟩ ⟨q.2, hq.1, q, ⟨hq, hqw⟩, rfl⟩
  set F := {s : ℝ | θ s + f t = v}
  have hF : IsPreconnected F := (show F.OrdConnected from ⟨fun r hr r' hr' s hs => by
    have h1 : θ r + f t = v := hr
    have h2 : θ r' + f t = v := hr'
    show θ s + f t = v
    linarith [hm hs.1, hm hs.2]⟩).isPreconnected
  have hFL : MapsTo (fun s => (s, t)) F L := fun s hs => ⟨htI, hs⟩
  subst hpt
  obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1
    (hF.image (fun s => (s, p'.2)) (continuous_id.prodMk continuous_const).continuousOn) u w hu hw
    (hFL.image_subset.trans hcov) ⟨p', ⟨p'.1, hp'.2, rfl⟩, hpu'⟩
    ⟨q', ⟨q'.1, by rw [mem_ofPred_eq, ← hqt]; exact hq'.2, Prod.ext rfl hqt.symm⟩, hqw'⟩
  exact hne ⟨z, hFL.image_subset hz, hz'⟩

omit [T2Space N] in
/-- In the band of a crossed suture a point is joined to every level of the suture function in an
interval about its own by a connected set on which the map is constant. -/
theorem IsBanded.exists_level (h : P.IsBanded δ o e φ) (hφ : P.IsSheet φ) (hx : x ∈ P.sutures)
    (hc : ∃ z ∈ connectedComponentIn P.sutures x, φ z = 1)
    (hy : y ∈ connectedComponentIn P.sutures x) {a b : ℝ} (ha : -δ ≤ a) (hb : b ≤ δ)
    (ht : t ∈ Icc a b) :
    ∃ Q, IsPreconnected Q ∧ e (y, t) ∈ Q ∧
      Q ⊆ e '' connectedComponentIn P.sutures x ×ˢ Icc a b ∧
      (∀ z ∈ Q, φ z = φ (e (y, t))) ∧ ∀ τ ∈ Icc a b, ∃ z ∈ Q, P.sign z = τ := by
  obtain ⟨-, c, θ, hθ, hm, hθe⟩ := h.turning x hx
  obtain ⟨U, hU, -, -, -, -, -, hUe⟩ := h.band x hx
  set p := fun s => (c.symm (Circle.exp s) : N)
  have hp : Continuous p :=
    continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
  have hpC : ∀ s, p s ∈ connectedComponentIn P.sutures x := fun s => (c.symm (Circle.exp s)).2
  have hps : ∀ s, p s ∈ P.sutures := fun s => connectedComponentIn_subset _ _ (hpC s)
  -- the angle grows by a positive amount over a full turn
  obtain ⟨z, hz, hz1⟩ := hc
  obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective (c ⟨z, hz⟩)
  have hpz : p s₀ = z := by simp only [p, hs₀, c.symm_apply_apply]
  set D := θ (s₀ + 2 * π) - θ s₀
  have hshift : ∀ s, θ (s + 2 * π) = θ s + D := fun s => by
    have hcount : (range fun u => θ (u + 2 * π) - θ u).Countable :=
      (Set.countable_range fun i : ℤ => (i : ℝ) * (2 * π)).mono <| by
        rintro _ ⟨u, rfl⟩
        obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (show Circle.exp (θ (u + 2 * π)) =
          Circle.exp (θ u) from Subtype.ext (by rw [hθe, hθe, Circle.exp_add_two_pi]))
        exact ⟨i, by linarith⟩
    have : θ (s + 2 * π) - θ s = D := hcount.isTotallyDisconnected _ subset_rfl
      (isPreconnected_range ((hθ.comp (continuous_add_const _)).sub hθ)) (mem_range_self s)
      (mem_range_self s₀)
    linarith
  have hD : 0 < D := by
    refine (sub_nonneg.2 (hm (by linarith [Real.two_pi_pos]))).lt_of_ne fun h0 => ?_
    -- else the angle is constant, and a crossing is not isolated
    have hconst : ∀ s ∈ Icc s₀ (s₀ + 2 * π), φ (p s) = 1 := fun s hs => by
      rw [← hθe, le_antisymm (by linarith [hm hs.2]) (hm hs.1), hθe]
      show φ (p s₀) = 1
      rw [hpz, hz1]
    have hfin : (P.rim φ ∩ (P.sutures \ P.filled)).Finite :=
      P.finite_inter (isCurve_rim hφ).1 P.isCurve_sutures_diff_filled (isCurve_rim hφ).2.2
    have hinj : InjOn p (Ico s₀ (s₀ + 2 * π)) := fun r hr r' hr' he => by
      obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 (c.symm.injective (Subtype.ext he))
      have h1 : (-1 : ℝ) < m := by nlinarith [hr.1, hr.2, hr'.1, hr'.2, Real.pi_pos]
      have h2 : (m : ℝ) < 1 := by nlinarith [hr.1, hr.2, hr'.1, hr'.2, Real.pi_pos]
      have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      obtain rfl : m = 0 := by omega
      simpa using hm'
    refine (Ico_infinite (show s₀ < s₀ + 2 * π by linarith [Real.two_pi_pos]))
      (Set.Finite.of_finite_image (hfin.subset ?_) hinj)
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hconst s (Ico_subset_Icc_self hs)
    exact ⟨⟨(hps s).1, h1⟩, hps s, fun hf => hφ.ne_one_of_filled _ hf h1⟩
  have hn : ∀ (n : ℕ) s, θ (s + n * (2 * π)) = θ s + n * D := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro s
      rw [show s + ((n + 1 : ℕ) : ℝ) * (2 * π) = s + n * (2 * π) + 2 * π by push_cast; ring,
        hshift, ih]
      push_cast
      ring
  have htop : Tendsto θ atTop atTop := tendsto_atTop_atTop.2 fun v => by
    obtain ⟨n, hn'⟩ := exists_nat_ge ((v - θ 0) / D)
    rw [div_le_iff₀ hD] at hn'
    exact ⟨0 + n * (2 * π), fun s hs => le_trans (by rw [hn]; linarith) (hm hs)⟩
  have hbot : Tendsto θ atBot atBot := tendsto_atBot_atBot.2 fun v => by
    obtain ⟨n, hn'⟩ := exists_nat_ge ((θ 0 - v) / D)
    rw [div_le_iff₀ hD] at hn'
    refine ⟨0 - n * (2 * π), fun s hs => (hm hs).trans ?_⟩
    have := hn n (0 - n * (2 * π))
    rw [sub_add_cancel] at this
    linarith
  -- the level through the point
  obtain ⟨s, hs⟩ := Circle.exp_surjective (c ⟨y, hy⟩)
  have hpy : p s = y := by simp only [p, hs, c.symm_apply_apply]
  have hab : Icc a b ⊆ Icc (-δ) δ := Icc_subset_Icc ha hb
  set v := θ s + 2 * π * U t
  obtain ⟨hL, hfib⟩ := isPreconnected_level hθ hm htop hbot (f := fun τ => 2 * π * U τ)
    (continuousOn_const.mul (hU.mono hab)) v
  have hcont : ContinuousOn (fun q : ℝ × ℝ => e (p q.1, q.2))
      {q : ℝ × ℝ | q.2 ∈ Icc a b ∧ θ q.1 + 2 * π * U q.2 = v} :=
    h.chart.continuousOn.comp ((hp.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨hps _, hab hq.1⟩
  have hval : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-δ) δ →
      φ (e (p q.1, q.2)) = (Circle.exp (θ q.1 + 2 * π * U q.2) : ℂ) := fun q hq => by
    rw [hUe _ (hpC _) _ hq, Circle.exp_add, Circle.coe_mul, hθe]
  refine ⟨_, hL.image _ hcont, ⟨(s, t), ⟨ht, rfl⟩, show e (p s, t) = e (y, t) by rw [hpy]⟩,
    ?_, ?_, fun τ hτ => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(p q.1, q.2), ⟨hpC _, hq.1⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [hval q (hab hq.1), hq.2, ← hpy, hval (s, t) (hab ht)]
  · obtain ⟨r, hr⟩ := hfib τ hτ
    exact ⟨_, ⟨(r, τ), ⟨hτ, hr⟩, rfl⟩, h.chart.sign _ (hps r) τ (hab hτ)⟩

/-- The range of an injective loop in the rim is a component of it. -/
theorem IsSheet.range_eq_component (hφ : P.IsSheet φ) {γ : Circle → N} (hγ : Continuous γ)
    (hi : Injective γ) (hr : range γ ⊆ P.rim φ) :
    range γ = connectedComponentIn (P.rim φ) (γ 1) := by
  have hc : IsCompact (P.rim φ) := P.isCompact_edge.inter_right
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  obtain ⟨κ, hκi, hκ⟩ := exists_circle_range_eq hc hφ.hasArcs_rim (hr (mem_range_self 1))
  have hsub : range γ ⊆ range κ := hκ ▸ (isPreconnected_range hγ).subset_connectedComponentIn
    (mem_range_self 1) hr
  rw [← hκ]
  refine hsub.antisymm ?_
  choose g hg using fun z => hsub (mem_range_self z)
  have hgc : Continuous g := by
    rw [(κ.continuous.isClosedEmbedding hκi).isInducing.continuous_iff,
      show κ ∘ g = γ from funext hg]
    exact hγ
  rintro _ ⟨w, rfl⟩
  obtain ⟨z, hz⟩ := surjective_of_injective_circle hgc
    (fun a b hab => hi (by rw [← hg a, hab, hg b])) w
  exact ⟨z, by rw [← hg z, hz]⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A side choice is constant along a suture, zero or one. -/
theorem IsSideChoice.eq_of_component (ho : P.IsSideChoice δ o) (hδ : 0 ≤ δ) (hx : x ∈ P.sutures)
    (hy : y ∈ connectedComponentIn P.sutures x) : o y = o x ∧ (o x = 0 ∨ o x = 1) := by
  have h01 : ∀ z ∈ P.sutures, o z = 0 ∨ o z = 1 := fun z hz =>
    ho.eq_zero_or_one hz.1 (by rw [hz.2, abs_zero]; exact hδ)
  have hcount : (o '' connectedComponentIn P.sutures x).Countable :=
    ((Set.toFinite ({0, 1} : Set ℝ)).countable).mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact h01 z (connectedComponentIn_subset _ _ hz))
  exact ⟨hcount.isTotallyDisconnected _ subset_rfl
    (isPreconnected_connectedComponentIn.image _ ho.contMDiff.continuous.continuousOn)
    (mem_image_of_mem _ hy) (mem_image_of_mem _ (mem_connectedComponentIn hx)), h01 x hx⟩

/-- A circle of the rim in the part of sign `σ` of the edge lies off the band or runs in it
parallel to a suture that the map misses, on the side chosen there. -/
theorem IsBanded.circle_cases (h : P.IsBanded δ o e φ) (hφ : P.IsSheet φ)
    (ho : P.IsSideChoice δ o) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : N}
    (hsub : ∀ y ∈ connectedComponentIn (P.rim φ) z, 0 ≤ σ * P.sign y) :
    (∀ y ∈ connectedComponentIn (P.rim φ) z, δ < |P.sign y|) ∨
      ∃ x ∈ P.sutures, ∃ t, (∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) ∧ 0 < σ * t ∧
        |t| < δ / 4 ∧ o x = (1 - σ) / 2 ∧
        connectedComponentIn (P.rim φ) z = e '' connectedComponentIn P.sutures x ×ˢ {t} := by
  by_cases hoff : ∀ y ∈ connectedComponentIn (P.rim φ) z, δ < |P.sign y|
  · exact Or.inl hoff
  push Not at hoff
  obtain ⟨y, hy, hys⟩ := hoff
  have hyR := connectedComponentIn_subset _ _ hy
  obtain ⟨x, hx, hyx⟩ := h.chart.exists_eq hyR.1 hys
  set t := P.sign y
  have htI : t ∈ Icc (-δ) δ := abs_le.1 hys
  have hxC := mem_connectedComponentIn hx
  have hδ := h.pos
  have hval : φ (e (x, t)) = 1 := hyx ▸ hyR.2
  by_cases hc : ∃ w ∈ connectedComponentIn P.sutures x, φ w = 1
  · obtain ⟨Q, hQ, hyQ, hQs, hQv, hQτ⟩ := h.exists_level hφ hx hc hxC le_rfl le_rfl htI
    obtain ⟨w, hw, hws⟩ := hQτ (-σ * δ) (by rcases hσ with rfl | rfl <;> constructor <;> linarith)
    have hwK : w ∈ connectedComponentIn (P.rim φ) z := by
      rw [connectedComponentIn_eq hy]
      refine hQ.subset_connectedComponentIn (hyx ▸ hyQ) (fun q hq => ?_) hw
      exact ⟨h.chart.image_subset (connectedComponentIn_subset _ _) subset_rfl (hQs hq),
        (hQv q hq).trans hval⟩
    have hneg := hsub w hwK
    rw [hws] at hneg
    rcases hσ with rfl | rfl <;> linarith
  · push Not at hc
    obtain ⟨U, hU, -, hU0, ho0, ho1, hint, hUe⟩ := h.band x hx
    have hall : ∀ q ∈ connectedComponentIn P.sutures x, φ (e (q, t)) = 1 := fun q hq => by
      rw [h.apply_of_missed hx hc hUe hq htI, ← h.apply_of_missed hx hc hUe hxC htI, hval]
    have hnint : ∀ n : ℤ, U t ≠ n := fun n hn => by
      have h1 := h.apply_of_missed hx hc hUe hxC htI
      rw [hval, hn, Circle.exp_add, (Circle.exp_eq_one.2 ⟨n, by ring⟩ :
        Circle.exp (2 * π * n) = 1), mul_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    refine Or.inr ⟨x, hx, t, hc, ?_, ?_, ?_, ?_⟩
    · refine (hsub y hy).lt_of_ne fun h0 => hnint 0 ?_
      have ht0 : t = 0 := by
        rcases mul_eq_zero.1 h0.symm with h' | h'
        · rcases hσ with rfl | rfl <;> norm_num at h'
        · exact h'
      rw [ht0, hU0, Int.cast_zero]
    · by_contra! hle
      obtain ⟨n, hn⟩ := hint t htI hle
      exact hnint n hn
    · have hσt := hsub y hy
      rcases (ho.eq_of_component hδ.le hx hxC).2 with h0 | h1
      · have htp : 0 < t := lt_of_not_ge fun hle =>
          hnint 0 (by rw [ho0 h0 t ⟨htI.1, hle⟩, Int.cast_zero])
        rcases hσ with rfl | rfl
        · simp [h0]
        · linarith
      · have htn : t < 0 := lt_of_not_ge fun hle =>
          hnint 0 (by rw [ho1 h1 t ⟨hle, htI.2⟩, Int.cast_zero])
        rcases hσ with rfl | rfl
        · linarith
        · rw [h1]; norm_num
    · obtain ⟨k⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hx
      set γ : Circle → N := fun u => e ((k.symm u : N), t)
      have hks : ∀ u, (k.symm u : N) ∈ P.sutures := fun u =>
        connectedComponentIn_subset _ _ (k.symm u).2
      have hγ : Continuous γ := h.chart.continuousOn.comp_continuous
        ((continuous_subtype_val.comp k.symm.continuous).prodMk continuous_const)
        fun u => ⟨hks u, htI⟩
      have hγi : Injective γ := fun u u' he =>
        k.symm.injective (Subtype.ext (h.chart.eq_of_eq (hks u) (hks u') htI he))
      have hr : range γ = e '' connectedComponentIn P.sutures x ×ˢ {t} := by
        ext q
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨(_, t), ⟨(k.symm u).2, rfl⟩, rfl⟩
        · rintro ⟨⟨w, τ⟩, ⟨hw, rfl : τ = t⟩, rfl⟩
          exact ⟨k ⟨w, hw⟩, by simp [γ]⟩
      have hrsub : range γ ⊆ P.rim φ := by
        rintro _ ⟨u, rfl⟩
        exact ⟨h.chart.mem_edge (hks u) htI, hall _ (k.symm u).2⟩
      have hym : y ∈ connectedComponentIn (P.rim φ) (γ 1) :=
        hφ.range_eq_component hγ hγi hrsub ▸ hr.symm ▸ ⟨(x, t), ⟨hxC, rfl⟩, hyx.symm⟩
      rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hym,
        ← hφ.range_eq_component hγ hγi hrsub, hr]

omit [T2Space N] in
/-- Near a point of the rim the parts of the edge where the imaginary part has one sign are
connected and reach the rim. -/
theorem IsSheet.exists_halves (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.rim φ) {O : Set N}
    (hO : O ∈ 𝓝 z) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧ (∀ y ∈ W, y ∈ P.edge → (φ y).im = 0 → φ y = 1) ∧
      ∀ a : ℝ, a ≠ 0 → IsPreconnected {y | y ∈ W ∧ y ∈ P.edge ∧ 0 < a * (φ y).im} ∧
        ∀ y ∈ W, y ∈ P.edge → 0 ≤ a * (φ y).im →
          y ∈ closure {y | y ∈ W ∧ y ∈ P.edge ∧ 0 < a * (φ y).im} := by
  obtain ⟨W, hW, hzW, hWO, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff))
    (hφ.transverse z hz.1 hz.2) (inter_mem hO ((isOpen_lt continuous_const
      (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show (0 : ℝ) < (φ z).re by simp [hz.2])))
  refine ⟨W, hW, hzW, fun y hy => (hWO hy).1, fun y hy hyE him =>
    hφ.eq_one_of_im_eq_zero (edge_subset_side hyE) him (hWO hy).2.le, fun a ha => ?_⟩
  set C : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ {t : ℝ | 0 < a * t}
  have hC : Convex ℝ C :=
    (convex_singleton 0).prod ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ a))
  have hS : W ∩ (fun y => (P.height y, Complex.imCLM (φ y))) ⁻¹' C =
      {y | y ∈ W ∧ y ∈ P.edge ∧ 0 < a * (φ y).im} := Set.ext fun y => Iff.rfl
  refine ⟨hS ▸ (hbox C hC).1, fun y hyW hyE hya => hS ▸ (hbox C hC).2 y hyW ?_⟩
  rw [closure_prod_eq, closure_singleton]
  refine ⟨hyE, ?_⟩
  have h' : (φ y).im ∈ closure {t : ℝ | 0 < a * t} := by
    refine mem_closure_of_tendsto (f := fun s => (φ y).im + s * a) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have : Tendsto (fun s => (φ y).im + s * a) (𝓝 (0 : ℝ)) (𝓝 ((φ y).im + 0 * a)) :=
        ((continuous_id.mul continuous_const).const_add ((φ y).im)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      show 0 < a * ((φ y).im + s * a)
      nlinarith [mul_pos hs (mul_self_pos.2 ha)]
  exact h'

end Canon.Sutured.Piece

end

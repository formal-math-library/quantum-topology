/-
The gluing of two collars extends to the punctured balls.
-/
import Canon.Lemmas.Bordism.StableInvariance.Profile
import Canon.Lemmas.FurtherTheory.Disorientation.Tubes
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Published5.SphereSum

/-!
# Balls glued along their collars

Two balls of a manifold are glued by the inversion on their collars, the shells between the radii
`1 / 2` and `2`. The gluing map extends to the two balls without their centres, so this is a gluing
along unit spheres as in `Published5.IsSelfSum.IsGluing`, once the charts of the balls are squeezed
into the balls of radius `2`.

## Main definitions

* `Links5.SphereSum.IsCollarGluing o₁ o ψ e`: the map `e` glues the collars of the balls `ψ false`
  and `ψ true`.

## Main results

* `Links5.SphereSum.IsCollarGluing.exists_isGluing`: **the gluing map extends to the punctured
  balls**.
-/

open Set Function Metric Filter EuclideanGeometry Manifold Published5
open FurtherTheory.Disorientation (norm_inversion isLocalDiffeomorphAt_inversion)
open scoped ContDiff Topology

noncomputable section

universe u

namespace Links5.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space can be squeezed into the ball of radius `2` so that the ball of radius `6 / 5` stays. -/
theorem exists_squeeze : ∃ σ : E3 → E3, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ ∧ Injective σ ∧
    (∀ v, ‖σ v‖ < 2) ∧ (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) σ ∧
    ∀ v, ‖v‖ ≤ 6 / 5 → σ v = v := by
  have hqd : ∀ t : ℝ, -1 < t → HasDerivAt (fun t : ℝ => 2 - 1 / (1 + t)) (1 / (1 + t) ^ 2) t :=
    fun t ht => by
      have h1 : (1 : ℝ) + t ≠ 0 := by linarith
      refine ((((hasDerivAt_id t).const_add 1).inv h1).const_sub 2 |>.congr_deriv ?_)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      · simp [div_eq_mul_inv]
      · simp
  obtain ⟨s, hs, hsd, hs0, hs1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 6 / 5) (b := 7 / 5) (f₀ := id) (f₁ := fun t => 2 - 1 / (1 + t)) (U₀ := univ)
    (U₁ := Ioi (-1)) (by norm_num)
    isOpen_univ isOpen_Ioi (subset_univ _) (fun t ht => lt_of_lt_of_le (by norm_num) (mem_Ici.1 ht))
    contDiff_id.contDiffOn
    (contDiffOn_const.sub (contDiffOn_const.div (by fun_prop) fun t (ht : -1 < t) => by linarith))
    (fun t _ => by simp) (fun t ht => by
      rw [(hqd t ht).deriv]
      have : (0 : ℝ) < 1 + t := by linarith [mem_Ioi.1 ht]
      positivity)
    (fun t ht => by
      have h1 : (0 : ℝ) < 1 + t := by linarith [ht.1]
      rw [id, le_sub_comm, div_le_iff₀ h1]
      nlinarith [ht.1, ht.2])
  have hsm : StrictMono s := strictMono_of_deriv_pos hsd
  have hspos : ∀ t, 0 < t → 0 < s t := fun t ht => by
    have h : s 0 = 0 := hs0 0 (by norm_num)
    exact h ▸ hsm ht
  have hs2 : ∀ t, s t < 2 := fun t => by
    refine (hsm.monotone (le_max_left t 2)).trans_lt ?_
    rw [hs1 _ (le_trans (by norm_num) (le_max_right t 2)), sub_lt_self_iff]
    have : (0 : ℝ) < 1 + max t 2 := by linarith [le_max_right t 2]
    positivity
  have hid : ∀ v : E3, ‖v‖ ≤ 6 / 5 → radialProfile (n := 2) s v = v := fun v hv => by
    rcases eq_or_ne v 0 with rfl | h0
    · simp [radialProfile]
    · simp [radialProfile, hs0 _ hv, div_self (norm_ne_zero_iff.2 h0)]
  have hev : radialProfile (n := 2) s =ᶠ[𝓝 0] id := by
    filter_upwards [closedBall_mem_nhds (0 : E3) (show (0 : ℝ) < 6 / 5 by norm_num)] with v hv
    exact hid v (mem_closedBall_zero_iff.1 hv)
  have hn : ∀ v : E3, v ≠ 0 → ‖radialProfile (n := 2) s v‖ = s ‖v‖ := fun v hv =>
    norm_radialProfile hv (hspos _ (norm_pos_iff.2 hv)).le
  have h0 : radialProfile (n := 2) s 0 = 0 := hid 0 (by norm_num)
  have hne : ∀ v : E3, v ≠ 0 → radialProfile (n := 2) s v ≠ 0 := fun v hv h =>
    (hspos _ (norm_pos_iff.2 hv)).ne ((norm_zero (E := E3) ▸ h ▸ hn v hv))
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (radialProfile (n := 2) s) := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph 0) hev.symm
    · exact isLocalDiffeomorphAt_radialProfile isOpen_univ hs.contDiffOn hv (mem_univ _) (hsd _)
        (hspos _ (norm_pos_iff.2 hv))
  refine ⟨radialProfile (n := 2) s, hd, fun a b h => ?_, fun v => ?_, fun v =>
    preservesAt_euclidean_of_eventuallyEq_id isPreconnected_univ (fun v _ => hd v)
      (mem_univ 0) hev (mem_univ v), hid⟩
  · rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · exact absurd (h.symm.trans h0) (hne b hb)
    · exact absurd (h.trans h0) (hne a ha)
    · exact injOn_radialProfile (hsm.strictMonoOn _) hspos ha hb h
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [h0, norm_zero]
      exact two_pos
    · rw [hn v hv]
      exact hs2 _

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Two balls `ψ false` and `ψ true` of `M₁` whose collars, the shells between the radii `1 / 2` and
`2`, are glued by the inversion in the unit sphere: the map `e` carries the part of `M₁` outside the
balls of radius `1 / 2` onto `M`. -/
structure IsCollarGluing (o₁ : Manifold.Orientation I₁ M₁) (o : Manifold.Orientation I M)
    (ψ : Bool → E3 → M₁) (e : M₁ → M) : Prop where
  isLocalDiffeomorph : ∀ b, IsLocalDiffeomorph (𝓡 3) I₁ ∞ (ψ b)
  injective : ∀ b, Injective (ψ b)
  reverses : (Orientation.euclidean 3).Preserves (-o₁) (ψ false)
  preserves : (Orientation.euclidean 3).Preserves o₁ (ψ true)
  disjoint : Disjoint (ψ false '' ball 0 2) (ψ true '' ball 0 2)
  exterior : ∀ p ∉ ⋃ b, ψ b '' closedBall 0 (1 / 2),
    IsLocalDiffeomorphAt I₁ I ∞ e p ∧ o₁.PreservesAt o e p
  image_compl : e '' (⋃ b, ψ b '' closedBall 0 (1 / 2))ᶜ = univ
  turn : ∀ x, 1 / 2 < ‖x‖ → ‖x‖ < 2 → e (ψ false x) = e (ψ true (inversion 0 1 x))
  eq_or : ∀ p ∉ ⋃ b, ψ b '' closedBall 0 (1 / 2), ∀ q ∉ ⋃ b, ψ b '' closedBall 0 (1 / 2),
    e p = e q → p = q ∨ ∃ b x, 1 / 2 < ‖x‖ ∧ ‖x‖ < 2 ∧ p = ψ b x ∧ q = ψ (!b) (inversion 0 1 x)

namespace IsCollarGluing

variable {o₁ : Manifold.Orientation I₁ M₁} {o : Manifold.Orientation I M}
  {ψ : Bool → E3 → M₁} {e : M₁ → M}

theorem turn' (h : IsCollarGluing o₁ o ψ e) (b : Bool) {x : E3} (h1 : 1 / 2 < ‖x‖) (h2 : ‖x‖ < 2) :
    e (ψ b x) = e (ψ (!b) (inversion 0 1 x)) := by
  cases b
  · exact h.turn x h1 h2
  · have h0 : 0 < ‖x‖ := by linarith
    have := h.turn (inversion 0 1 x)
      (by rw [norm_inversion, one_div]; exact (inv_lt_inv₀ two_pos h0).2 h2)
      (by rw [norm_inversion, inv_lt_comm₀ h0 two_pos, ← one_div]; exact h1)
    rw [inversion_inversion _ one_ne_zero] at this
    exact this.symm

/-- **The gluing, extended to the balls without their centres.** -/
theorem exists_isGluing [T2Space M₁] (h : IsCollarGluing o₁ o ψ e) :
    ∃ (σ : E3 → E3) (j : M₁ → M), IsSelfSum.IsGluing o₁ o (ψ false ∘ σ) (ψ true ∘ σ) j ∧
      (∀ x, ‖x‖ ≤ 6 / 5 → σ x = x) ∧ ∀ p ∉ ⋃ b, ψ b '' closedBall 0 (5 / 6), j p = e p := by
  classical
  obtain ⟨σ, hσd, hσi, hσ2, hσo, hσ⟩ := exists_squeeze
  set i : Bool → E3 → M₁ := fun b => ψ b ∘ σ with hi
  have hib : ∀ b x, ‖x‖ ≤ 6 / 5 → i b x = ψ b x := fun b x hx => congrArg (ψ b) (hσ x hx)
  have hψ : ∀ {b b' x y}, ‖x‖ < 2 → ‖y‖ < 2 → ψ b x = ψ b' y → b = b' ∧ x = y :=
    fun {b b' x y} hx hy hxy => by
      have hb : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact (disjoint_left.1 h.disjoint ⟨x, mem_ball_zero_iff.2 hx, rfl⟩
            ⟨y, mem_ball_zero_iff.2 hy, hxy.symm⟩).elim
        · exact (disjoint_left.1 h.disjoint ⟨y, mem_ball_zero_iff.2 hy, rfl⟩
            ⟨x, mem_ball_zero_iff.2 hx, hxy⟩).elim
        · rfl
      subst hb
      exact ⟨rfl, h.injective b hxy⟩
  have hii : ∀ {b b' x y}, i b x = i b' y → b = b' ∧ x = y := fun {b b' x y} hxy => by
    obtain ⟨hb, hs⟩ := hψ (hσ2 x) (hσ2 y) hxy
    exact ⟨hb, hσi hs⟩
  have hmem : ∀ {b x r}, r ≤ 6 / 5 → i b x ∈ ⋃ b, ψ b '' closedBall 0 r → ‖x‖ ≤ r :=
    fun {b x r} hr hx => by
      obtain ⟨b', y, hy, hxy⟩ := mem_iUnion.1 hx
      rw [mem_closedBall_zero_iff] at hy
      rw [← hib b' y (hy.trans hr)] at hxy
      obtain ⟨-, rfl⟩ := hii hxy
      exact hy
  have hball : ∀ {p r}, r ≤ 6 / 5 → p ∈ ⋃ b, ψ b '' closedBall 0 r → ∃ b x, ‖x‖ ≤ r ∧ p = i b x :=
    fun {p r} hr hp => by
      obtain ⟨b, x, hx, rfl⟩ := mem_iUnion.1 hp
      rw [mem_closedBall_zero_iff] at hx
      exact ⟨b, x, hx, (hib b x (hx.trans hr)).symm⟩
  let s : M₁ → M₁ := fun p => if h : ∃ bx : Bool × E3, bx.2 ≠ 0 ∧ ‖bx.2‖ < 1 ∧ p = i bx.1 bx.2 then
    i (!h.choose.1) (inversion 0 1 h.choose.2) else p
  have hs : ∀ b x, x ≠ 0 → ‖x‖ < 1 → s (i b x) = i (!b) (inversion 0 1 x) := fun b x h0 h1 => by
    have hex : ∃ bx : Bool × E3, bx.2 ≠ 0 ∧ ‖bx.2‖ < 1 ∧ i b x = i bx.1 bx.2 :=
      ⟨(b, x), h0, h1, rfl⟩
    obtain ⟨hb, hx⟩ := hii hex.choose_spec.2.2
    simp only [s, dif_pos hex, ← hb, ← hx]
  have hs' : ∀ p, (∀ b x, ‖x‖ < 1 → p ≠ i b x) → s p = p := fun p hp =>
    dif_neg fun ⟨bx, _, h1, hpx⟩ => hp bx.1 bx.2 h1 hpx
  -- the map is the old one outside the smaller balls
  have hje : ∀ p ∉ ⋃ b, ψ b '' closedBall 0 (5 / 6), e (s p) = e p := fun p hp => by
    by_cases hex : ∃ b x, ‖x‖ < 1 ∧ p = i b x
    · obtain ⟨b, x, hx, rfl⟩ := hex
      have h56 : 5 / 6 < ‖x‖ := not_le.1 fun hle => hp (mem_iUnion.2 ⟨b, x,
        mem_closedBall_zero_iff.2 hle, (hib b x (by linarith)).symm⟩)
      rw [hs b x (norm_pos_iff.1 (by linarith)) hx, hib _ _ (by
          rw [norm_inversion, inv_le_comm₀ (by linarith) (by norm_num)]
          linarith), hib b x (by linarith), ← h.turn' b (by linarith) (by linarith)]
    · push Not at hex
      rw [hs' p hex]
  have hC : IsClosed (⋃ b, ψ b '' closedBall (0 : E3) (5 / 6)) :=
    isClosed_iUnion_of_finite fun b =>
      ((isCompact_closedBall 0 _).image (h.isLocalDiffeomorph b).contMDiff.continuous).isClosed
  -- the points away from the two centres
  have hinv : ∀ {x : E3}, x ≠ 0 → inversion 0 1 x ≠ 0 := fun hx h0 =>
    hx ((inversion_eq_center one_ne_zero).1 h0)
  have hout : ∀ b x, 1 / 2 < ‖x‖ → i b x ∉ ⋃ b, ψ b '' closedBall 0 (1 / 2) := fun b x hx hm =>
    absurd (hmem (by norm_num) hm) hx.not_ge
  have hid : ∀ b, IsLocalDiffeomorph (𝓡 3) I₁ ∞ (i b) := fun b x =>
    IsLocalDiffeomorphAt.comp _ _ (hσd x) (h.isLocalDiffeomorph b (σ x))
  have hio : ∀ {o' : Manifold.Orientation I₁ M₁} {b}, (Orientation.euclidean 3).Preserves o' (ψ b) →
      (Orientation.euclidean 3).Preserves o' (i b) := fun {o' b} ho x =>
    (ho (σ x)).comp (hσo x) ((h.isLocalDiffeomorph b _).mdifferentiableAt (by simp))
      ((hσd x).mdifferentiableAt (by simp))
  have hloc : ∀ p, (∀ b, p ≠ i b 0) → IsLocalDiffeomorphAt I₁ I ∞ (e ∘ s) p ∧
      o₁.PreservesAt o (e ∘ s) p := fun p hp => by
    by_cases hpC : p ∈ ⋃ b, ψ b '' closedBall (0 : E3) (5 / 6)
    · obtain ⟨b, x, hx, rfl⟩ := hball (by norm_num) hpC
      have h0 : x ≠ 0 := fun h0 => hp b (h0 ▸ rfl)
      have hy : 1 / 2 < ‖inversion 0 1 x‖ := by
        rw [norm_inversion, lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)]
        linarith
      obtain ⟨h1, h2⟩ := h.exterior _ (hout (!b) _ hy)
      have hev : ((e ∘ i (!b)) ∘ inversion 0 1) =ᶠ[𝓝 x] (e ∘ s) ∘ i b := by
        filter_upwards [isOpen_compl_singleton.mem_nhds h0, isOpen_ball.mem_nhds
          (mem_ball_zero_iff.2 (by linarith : ‖x‖ < 1))] with z hz hz1
        exact (congrArg e (hs b z hz (mem_ball_zero_iff.1 hz1))).symm
      have h3 := IsLocalDiffeomorphAt.comp _ _ (hid (!b) _) h1
      have h4 := isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_inversion h0) h3) hev
      have h5 := isLocalDiffeomorphAt_of_comp_right (hid b x) h4
      refine ⟨h5, ?_⟩
      have h6 := h5.mdifferentiableAt (by simp)
      have h7 := (hid b x).mdifferentiableAt (by simp)
      have h8 := h1.mdifferentiableAt (by simp)
      have h9 := (hid (!b) (inversion 0 1 x)).mdifferentiableAt (by simp)
      have hneg : (Orientation.euclidean 3).PreservesAt (-Orientation.euclidean 3)
        (inversion 0 1) x := Orientation.preservesAt_neg_inversion _ h0
      cases b
      · have h10 := (h2.comp (hio h.preserves _) h8 h9).neg.comp hneg (h8.comp _ h9)
          (mdifferentiableAt_inversion h0)
        exact Orientation.preservesAt_neg_neg_iff.1
          ((hio h.reverses x).of_comp_right (h10.congr_of_eventuallyEq hev) h6 h7)
      · have h10 := (h2.neg.comp (hio h.reverses _) h8 h9).neg.comp hneg (h8.comp _ h9)
          (mdifferentiableAt_inversion h0)
        rw [Orientation.neg_neg] at h10
        exact (hio h.preserves x).of_comp_right (h10.congr_of_eventuallyEq hev) h6 h7
    · have hev : e =ᶠ[𝓝 p] e ∘ s := by
        filter_upwards [hC.isOpen_compl.mem_nhds hpC] with q hq
        exact (hje q hq).symm
      obtain ⟨h1, h2⟩ := h.exterior p fun hm => hpC
        (iUnion_mono (fun b => image_mono (closedBall_subset_closedBall (by norm_num))) hm)
      exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev, h2.congr_of_eventuallyEq hev⟩
  -- two points are identified when they lie opposite each other in the two balls
  let R : M₁ → M₁ → Prop := fun p q => ∃ b a, a ≠ 0 ∧ p = i b a ∧ q = i (!b) (inversion 0 1 a)
  have hRs : ∀ {p q}, R p q → R q p := fun {p q} ⟨b, a, ha, hp, hq⟩ =>
    ⟨!b, inversion 0 1 a, hinv ha, hq, by rw [inversion_inversion _ one_ne_zero, Bool.not_not, hp]⟩
  have hRR : ∀ {p q r}, R p q → R q r → p = r := by
    rintro p q r ⟨b, a, ha, hp, hq⟩ ⟨b', a', ha', hq', hr⟩
    obtain ⟨rfl, rfl⟩ := hii (hq'.symm.trans hq)
    rw [hr, hp, inversion_inversion _ one_ne_zero, Bool.not_not]
  have htrans : ∀ {p q r}, (p = q ∨ R p q) → (q = r ∨ R q r) → (p = r ∨ R p r) := by
    rintro p q r (rfl | h1) (rfl | h2)
    exacts [Or.inl rfl, Or.inr h2, Or.inr h1, Or.inl (hRR h1 h2)]
  have hsR : ∀ p, (∀ b, p ≠ i b 0) → (p = s p ∨ R p (s p)) ∧ ∀ b x, ‖x‖ < 1 → s p ≠ i b x :=
    fun p hp => by
      by_cases hex : ∃ b x, ‖x‖ < 1 ∧ p = i b x
      · obtain ⟨b, x, hx, rfl⟩ := hex
        have h0 : x ≠ 0 := fun h0 => hp b (h0 ▸ rfl)
        rw [hs b x h0 hx]
        refine ⟨Or.inr ⟨b, x, h0, rfl, rfl⟩, fun b' x' hx' he => ?_⟩
        obtain ⟨-, rfl⟩ := hii he
        rw [norm_inversion] at hx'
        exact absurd ((one_lt_inv₀ (norm_pos_iff.2 h0)).2 hx) hx'.not_gt
      · push Not at hex
        rw [hs' p hex]
        exact ⟨Or.inl rfl, hex⟩
  have hnot : ∀ {p}, (∀ b x, ‖x‖ < 1 → p ≠ i b x) → p ∉ ⋃ b, ψ b '' closedBall (0 : E3) (1 / 2) :=
    fun {p} hp hm => by
      obtain ⟨b, x, hx, rfl⟩ := hball (by norm_num) hm
      exact hp b x (by linarith) rfl
  have hj : ∀ p, (∀ b, p ≠ i b 0) → ∀ q, (∀ b, q ≠ i b 0) → (e (s p) = e (s q) ↔ p = q ∨ R p q) :=
    fun p hp q hq => by
      obtain ⟨hp1, hp2⟩ := hsR p hp
      obtain ⟨hq1, hq2⟩ := hsR q hq
      constructor
      · intro he
        refine htrans hp1 (htrans ?_ (hq1.imp Eq.symm hRs))
        refine (h.eq_or _ (hnot hp2) _ (hnot hq2) he).imp_right ?_
        rintro ⟨b, x, h1, h2, h3, h4⟩
        have h5 : 1 ≤ ‖x‖ := not_lt.1 fun hx =>
          hp2 b x hx (h3.trans (hib b x (by linarith)).symm)
        have h6 : ‖x‖ ≤ 1 := not_lt.1 fun hx => by
          have hx' : ‖inversion 0 1 x‖ < 1 := by
            rw [norm_inversion]
            exact inv_lt_one_of_one_lt₀ hx
          exact hq2 _ _ hx' (h4.trans (hib _ _ (by linarith)).symm)
        refine ⟨b, x, norm_pos_iff.1 (by linarith), h3.trans (hib _ _ (by linarith)).symm,
          h4.trans (hib _ _ ?_).symm⟩
        rw [norm_inversion, le_antisymm h6 h5]
        norm_num
      · rintro (rfl | ⟨b, a, ha, rfl, rfl⟩)
        · rfl
        have ha' := norm_pos_iff.2 ha
        have hfar : ∀ b x, 1 ≤ ‖x‖ → s (i b x) = i b x := fun b x hx => hs' _ fun b' x' hx' he =>
          absurd ((hii he).2 ▸ hx') hx.not_gt
        rcases lt_trichotomy ‖a‖ 1 with h1 | h1 | h1
        · rw [hs b a ha h1, hfar]
          rw [norm_inversion]
          exact (one_lt_inv₀ ha').2 h1 |>.le
        · have h2 : ‖inversion 0 1 a‖ = 1 := by rw [norm_inversion, h1, inv_one]
          rw [hfar _ _ h1.ge, hfar _ _ h2.ge, hib _ _ (by linarith), hib _ _ (by linarith),
            ← h.turn' b (by linarith) (by linarith)]
        · rw [hfar _ _ h1.le, hs _ _ (hinv ha), inversion_inversion _ one_ne_zero, Bool.not_not]
          rw [norm_inversion]
          exact inv_lt_one_of_one_lt₀ h1
  have hc : ∀ {p}, p ∈ ({i false 0, i true 0} : Set M₁)ᶜ → ∀ b, p ≠ i b 0 := fun {p} hp b hb =>
    hp (by cases b <;> simp [hb])
  refine ⟨σ, e ∘ s, ⟨⟨hid false, fun x y hxy => (hii hxy).2, hio h.reverses⟩,
    ⟨hid true, fun x y hxy => (hii hxy).2, hio h.preserves⟩, ?_, fun p => ?_, fun p hp => ?_, ?_,
    fun p hp q hq => ?_⟩, hσ, hje⟩
  · rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact absurd (hii hy).1 (by simp)
  · exact (hloc p (hc p.2)).1
  · exact (hloc p (hc hp)).2
  · have key : ∀ {p}, (∀ b x, ‖x‖ < 1 → p ≠ i b x) →
        e p ∈ (e ∘ s) '' ({i false 0, i true 0} : Set M₁)ᶜ := fun {p} hp => by
      refine ⟨p, ?_, congrArg e (hs' p hp)⟩
      rintro (h0 | h0)
      exacts [hp false 0 (by simp) h0, hp true 0 (by simp) h0]
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨p, hp, rfl⟩ : z ∈ e '' (⋃ b, ψ b '' closedBall 0 (1 / 2))ᶜ :=
      h.image_compl ▸ mem_univ z
    by_cases hex : ∃ b x, ‖x‖ < 1 ∧ p = i b x
    · obtain ⟨b, x, hx, rfl⟩ := hex
      have h1 : 1 / 2 < ‖x‖ := not_le.1 fun hle => hp (mem_iUnion.2 ⟨b, x,
        mem_closedBall_zero_iff.2 hle, (hib b x (by linarith)).symm⟩)
      rw [hib b x (by linarith), h.turn' b h1 (by linarith)]
      refine key fun b' y hy he => ?_
      rw [hib b' y (by linarith)] at he
      have h2 : ‖inversion 0 1 x‖ < 2 := by
        rw [norm_inversion, inv_lt_comm₀ (by linarith) two_pos]
        linarith
      obtain ⟨-, rfl⟩ := hψ h2 (by linarith) he
      rw [norm_inversion] at hy
      exact absurd ((one_lt_inv₀ (by linarith)).2 hx) hy.not_gt
    · push Not at hex
      exact key hex
  · rw [Function.comp_apply, Function.comp_apply, hj p (hc hp) q (hc hq)]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨b, a, ha, h1, h2⟩
      cases b
      · exact ⟨a, ha, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨_, hinv ha, Or.inr ⟨h2, by rw [inversion_inversion _ one_ne_zero, h1]⟩⟩
    · rintro ⟨a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨false, a, ha, h1, h2⟩
      · exact hRs ⟨false, a, ha, h1, h2⟩

end IsCollarGluing

end Links5.SphereSum

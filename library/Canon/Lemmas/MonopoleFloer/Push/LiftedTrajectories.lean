/-
Trajectories near a trajectory of the limit of smaller and smaller hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.EndLimits
import Canon.Lemmas.MonopoleFloer.Push.EqualLifts
import Canon.Lemmas.MonopoleFloer.Push.HillTrajectories
import Canon.Lemmas.MonopoleFloer.Push.NearbyIrreducible
import Canon.Lemmas.MonopoleFloer.Push.NearbyReducible
import Canon.Lemmas.MonopoleFloer.Push.Perturbation
import Canon.Lemmas.MonopoleFloer.Push.SlowPhases
import Canon.Lemmas.MonopoleFloer.Push.Subsequence

/-!
# Trajectories between lifts

When the hills are small, each rigid trajectory of the datum without hills is replaced by exactly
one trajectory between lifts of its ends, up to translations and gauge transformations.  The same
holds for trajectories in moduli spaces of dimension two at whose time zero a section vanishes.  An
unstable class is replaced by a trajectory from its first lift to its second one.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftable.exists_tendsToPath`: existence.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftable.eventually_mem_orbit`: uniqueness.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_tendsToPath_const`: unstable classes.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k}
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) (hk : D.IsHillFor 0 k)
  {x y : ∀ n, (P.datum n).BlownUpClass} {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
  {T : Set (ℝ → Tangent D.Slice)}

include ha hk

/-- The ends of trajectories which converge are lifts. -/
private theorem eventually_eq_of_tendsToPair {I : Set ℝ}
    (hI : I = Icc (1 / 4) (1 / 2) ∨ I = Ici (1 / 2)) (hx : P.IsLiftIn I x a) {l : Filter ℝ}
    [l.NeBot] {γ' : ℕ → ℝ → BlownUp D.Slice}
    (h : ∃ (c : ℕ → BlownUp D.Slice) (c₀ : BlownUp D.Slice), a.IsRepresentedBy _ _ _ c₀ ∧
      TendsToPair D.frame c c₀ ∧ ∀ᶠ n in atTop, (y n).IsRepresentedBy _ _ _ (c n) ∧
        Tendsto (fun t => (γ' n t).radius) l (𝓝 (c n).radius))
    (hr : I = Ici (1 / 2) ∧ (∃ c, a.IsRepresentedBy _ _ _ c ∧ 0 < c.radius) ∨
      ∀ᶠ n in atTop, ∀ᶠ t in l, (γ' n t).radius ^ 2 / P.radius n ^ 2 ∈ I) :
    ∀ᶠ n in atTop, y n = x n := by
  obtain ⟨c, c₀, hc₀, hc, h⟩ := h
  refine Push.IsLiftIn.eventually_eq ha hk hI ⟨c, c₀, hc₀, hc, ?_⟩ hx
  rcases hr with ⟨rfl, d, hd, h0⟩ | hr
  · rw [← (hd.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc₀).1] at h0
    filter_upwards [h, hc.tendsto_radius.eventually_const_le (half_lt_self h0),
      P.isPush.tendsto.eventually_le_const (half_pos h0)] with n h1 h2 h3
    have h4 := P.isPush.pos n
    refine ⟨h1.1, ?_⟩
    rw [mem_Ici, le_div_iff₀ (pow_pos h4 2)]
    nlinarith
  · filter_upwards [h, hr] with n h1 h2
    exact ⟨h1.1, (hI.elim (· ▸ isClosed_Icc) (· ▸ isClosed_Ici) : IsClosed I).mem_of_tendsto
      ((h1.2.pow 2).div_const _) h2⟩

/-- **Trajectories which converge** go from lifts to lifts. -/
private theorem eventually_isTrajectory {γ' : ℕ → ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ a b γ)
    (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ)
    (hγ' : ∀ᶠ n in atTop, ∃ a b : (P.datum n).BlownUpClass, IsTrajectory _ _ _ a b (γ' n))
    {I J : Set ℝ} (hI : I = Icc (1 / 4) (1 / 2) ∨ I = Ici (1 / 2))
    (hJ : J = Icc (1 / 4) (1 / 2) ∨ J = Ici (1 / 2)) (hx : P.IsLiftIn I x a)
    (hy : P.IsLiftIn J y b)
    (h₀ : I = Ici (1 / 2) ∧ (∃ c, a.IsRepresentedBy _ _ _ c ∧ 0 < c.radius) ∨
      ∀ᶠ n in atTop, ∀ᶠ t in atBot, (γ' n t).radius ^ 2 / P.radius n ^ 2 ∈ I)
    (h₁ : J = Ici (1 / 2) ∧ (∃ c, b.IsRepresentedBy _ _ _ c ∧ 0 < c.radius) ∨
      ∀ᶠ n in atTop, ∀ᶠ t in atTop, (γ' n t).radius ^ 2 / P.radius n ^ 2 ∈ J) :
    ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n) := by
  have h1 (n : ℕ) : ∃ a b : (P.datum n).BlownUpClass,
      (∃ a b : (P.datum n).BlownUpClass, IsTrajectory _ _ _ a b (γ' n)) →
        IsTrajectory _ _ _ a b (γ' n) := by
    by_cases h : ∃ a b : (P.datum n).BlownUpClass, IsTrajectory _ _ _ a b (γ' n)
    · obtain ⟨a, b, h⟩ := h
      exact ⟨a, b, fun _ => h⟩
    · exact ⟨x n, y n, fun h' => absurd h' h⟩
  choose x' y' h1 using h1
  replace hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x' n) (y' n) (γ' n) := hγ'.mono h1
  obtain ⟨h2, h3⟩ := h.exists_tendsToPair D.contMDiff_field D.field_ne_zero D.isTame P.isTame hγ hγ'
  filter_upwards [hγ', eventually_eq_of_tendsToPair ha hk hI hx h2 h₀,
    eventually_eq_of_tendsToPair ha hk hJ hy h3 h₁] with n h4 h5 h6
  rwa [h5, h6] at h4

omit ha hk in
/-- Lifts have representatives which tend to each representative of the class. -/
private theorem exists_tendsToPair {I : Set ℝ} (hx : P.IsLiftIn I x a) {c : BlownUp D.Slice}
    (hc : a.IsRepresentedBy _ _ _ c) : ∃ c' : ℕ → BlownUp D.Slice, TendsToPair D.frame c' c ∧
      ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ (c' n) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨d, c₀, hc₀, hd, h⟩ := hx
  obtain ⟨g, hg, rfl⟩ := CriticalClass.IsRepresentedBy.areGaugeEquivalent hu0 hc₀ hc
  exact ⟨fun n => (d n).gauge D.isLocalFrameOn D.field g,
    hd.gauge hu hu0 (h.mono fun n hn => hn.1.1.1.1) hc₀.1.1.1 hg,
    h.mono fun n hn => hn.1.gauge hu hu0 (P.isTame n) hg⟩

omit ha in
/-- Trajectories near one in the boundary stay on the inner slope. -/
private theorem eventually_mem_Ioo (hγ : IsTrajectory _ _ _ a b γ) (h0 : ∀ t, (γ t).radius = 0)
    (hr : ∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈ Ioo (k (1 / 4)) (k (1 / 2)))
    (hx : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a) (hy : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) y b)
    {γ' : ℕ → ℝ → BlownUp D.Slice}
    (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) : ∀ᶠ n in atTop, ∀ t,
      0 < (γ' n t).radius ∧ (γ' n t).radius ^ 2 / P.radius n ^ 2 ∈ Ioo (1 / 4) (1 / 2) := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨d, hd, h₁⟩ := hγ.2.2.2.2
  obtain ⟨c', hc', hxc⟩ := exists_tendsToPair hx hc
  obtain ⟨d', hd', hyd⟩ := exists_tendsToPair hy hd
  obtain ⟨g, η, hg, -, hη⟩ := P.exists_phase hk hγ hγ' h h₀ h₁ hc' hd' hxc hyd
  obtain ⟨s₁, h₁, s₂, h₂, h3⟩ := Push.exists_mem_Icc hk P hγ (hγ'.mono fun n hn =>
    hn.gauge D.contMDiff_field D.field_ne_zero (P.isTame n) (hg n).1) hη h0 hr hx
  exact h3.mono fun n hn t => ⟨(hn t).1, h₁.trans_le (hn t).2.1, (hn t).2.2.trans_lt h₂⟩

/-- **The equations along trajectories which are replaced** by others between lifts: the radii of
those which exist and of those which are unique have different properties. -/
private theorem exists_isReplacedAlong (h : P.IsLiftable x y a b γ T) : ∃ R R',
    (IsReplacedAlong D.frame D.field 1 D.perturbation T γ (fun n => (P.datum n).perturbation) R ∧
      (∀ i ρ, R i ρ → ∀ t, 0 ≤ ρ t) ∧ ∀ γ' : ℕ → ℝ → BlownUp D.Slice,
        MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ → (∀ᶠ n in atTop,
          (R n fun t => (γ' n t).radius) ∧
            ∃ a b : (P.datum n).BlownUpClass, IsTrajectory _ _ _ a b (γ' n)) →
          ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) ∧
    IsReplacedAlong D.frame D.field 1 D.perturbation T γ (fun n => (P.datum n).perturbation) R' ∧
      ∀ γ' : ℕ → ℝ → BlownUp D.Slice,
        MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ →
        (∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) →
          ∀ᶠ n in atTop, ∀ τ, R' n fun t => (γ' n (t + τ)).radius := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨C, K, -, -, hkp⟩ := hk.exists_isHillProfile
  obtain ⟨hγ, ⟨rfl, h0, hx, hy⟩ | ⟨rfl, h0, hr, hx, hy⟩⟩ := h
  · have haS : a ∉ stableClasses _ _ _ := fun h =>
      (h0 0).ne' (radius_eq_zero_of_isTrajectory hγ (.inl h) 0)
    have hbS {c : BlownUp D.Slice} (hc : b.IsRepresentedBy _ _ _ c) (h1 : c.radius = 0) :
        b ∈ stableClasses _ _ _ := ⟨c, hc, h1, (le_of_not_gt fun h =>
      (h0 0).ne' (radius_eq_zero_of_isTrajectory hγ (.inr ⟨c, hc, h1, h⟩) 0)).lt_of_ne'
        ((ha.1 _ hc.1).rate_ne_zero hu hu0 D.isTame h1)⟩
    obtain ⟨hR', hR⟩ := (P.tendsToPerturbation hkp).isReplacedAlong hu hu0 D.isTame hkp hγ h0
      (fun c hc h1 => (hx.neg_rate_mem hk hkp ha hc h1).1 haS)
      fun c hc h1 => (hy.neg_rate_mem hk hkp ha hc h1).2 (hbS hc h1)
    refine ⟨_, _, ⟨hR, fun i ρ h t => (h.1 t).le, fun γ' hlim h => ?_⟩, hR',
      fun _ _ _ => .of_forall fun _ _ => trivial⟩
    obtain ⟨c, hc, -⟩ := hγ.2.2.2.1
    obtain ⟨d, hd, -⟩ := hγ.2.2.2.2
    rw [Push.IsFirstLift, if_neg haS] at hx
    have h1 : (∃ c, a.IsRepresentedBy _ _ _ c ∧ 0 < c.radius) ∨
        ∀ᶠ n in atTop, ∀ᶠ t in atBot, (γ' n t).radius ^ 2 / P.radius n ^ 2 ∈ Ici (1 / 2) :=
      hc.1.1.2.1.lt_or_eq.imp (fun h1 => ⟨c, hc, h1⟩) fun h1 => h.mono fun n hn =>
        (hn.1.2.1 ⟨c, hc, h1.symm⟩).mono fun t ht => ht.1.le
    have h2 {J : Set ℝ} := eventually_isTrajectory ha hk (y := y) (J := J) hγ hlim
      (h.mono fun n hn => hn.2) (.inr rfl) (hx := hx.mono Ioi_subset_Ici_self)
        (h₀ := h1.imp_left fun h => ⟨rfl, h⟩)
    rcases hd.1.1.2.1.lt_or_eq with h3 | h3
    · have hbS' : b ∉ stableClasses _ _ _ := fun ⟨c, hc, h4, _⟩ => h3.ne'
        ((hd.rate_eq hu hu0 D.isTame hc).1 ▸ h4)
      rw [Push.IsFirstLift, if_neg hbS'] at hy
      exact h2 (.inr rfl) (hy.mono Ioi_subset_Ici_self) (.inl ⟨rfl, d, hd, h3⟩)
    · rw [Push.IsFirstLift, if_pos (hbS hd h3.symm)] at hy
      exact h2 (.inl rfl) (hy.mono Ioo_subset_Icc_self) (.inr (h.mono fun n hn =>
        (hn.1.2.2 ⟨d, hd, h3.symm⟩).mono fun t ht => Ioo_subset_Icc_self ht))
  · have key {x : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass}
        (hx : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) x a) {l : Filter ℝ} [l.NeBot]
        (h : ∃ c, a.IsRepresentedBy _ _ _ c ∧ TendsToPoint D.frame l γ c) {c : BlownUp D.Slice}
        (hc : a.IsRepresentedBy _ _ _ c) :
        -rate D.isLocalFrameOn D.field D.perturbation c ∈ Ioo (k (1 / 4)) (k (1 / 2)) := by
      obtain ⟨c', hc', h1⟩ := h
      have h2 : c.radius = 0 := (hc'.rate_eq hu hu0 D.isTame hc).1.trans
        (tendsto_const_nhds_iff.1 (h1.2.1.congr h0)).symm
      have h3 : k '' Ioo (1 / 4) (1 / 2) ⊆ Icc (k (1 / 4)) (k (1 / 2)) := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨(hkp.strictMonoOn (by norm_num) hs.2.le hs.1).le,
          (hkp.strictMonoOn hs.2.le self_mem_Iic hs.2).le⟩
      obtain ⟨h4, h5⟩ := closure_minimal h3 isClosed_Icc (hx.neg_rate_mem_closure hkp
        (fun s hs => (by norm_num : (0 : ℝ) < 1 / 4).trans hs.1) hc)
      exact ⟨h4.lt_of_ne fun h => hk.rate_ne c hc.1 h2 (1 / 4) (by simp) (by rw [h, neg_neg]),
        h5.lt_of_ne fun h => hk.rate_ne c hc.1 h2 (1 / 2) (by simp) (by rw [← h, neg_neg])⟩
    have hstay (γ') := eventually_mem_Ioo hk hγ h0 hr hx hy (γ' := γ')
    rw [hkp.apply_quarter, hkp.apply_half] at hr key
    have hR := (P.tendsToPerturbation hkp).isReplacedAlong_of_radius_eq_zero hu hu0 D.isTame hkp hγ
      h0 hr fun c hc => hc.elim (key hx hγ.2.2.2.1) (key hy hγ.2.2.2.2)
    refine ⟨_, _, ⟨hR, fun i ρ h t => (h t).1.le, fun γ' hlim h => ?_⟩, hR,
      fun γ' hlim h => (hstay γ' hlim h).mono fun n hn τ t => hn (t + τ)⟩
    exact eventually_isTrajectory ha hk hγ hlim (h.mono fun n hn => hn.2) (.inl rfl) (.inl rfl)
      (hx.mono Ioo_subset_Icc_self) (hy.mono Ioo_subset_Icc_self)
      (.inr (h.mono fun n hn => .of_forall fun t => Ioo_subset_Icc_self (hn.1 t).2))
      (.inr (h.mono fun n hn => .of_forall fun t => Ioo_subset_Icc_self (hn.1 t).2))

omit hk in
/-- The trajectories that are replaced are regular. -/
private theorem isRegularWithin (h : P.IsLiftable x y a b γ T) :
    IsRegularWithin D.isLocalFrameOn D.field D.perturbation T γ :=
  ha.isRegularWithin D.contMDiff_field D.field_ne_zero D.isTame h.isTrajectory
    (h.cases.imp (fun h => ⟨h.2.1, h.1⟩) fun h => ⟨h.2.1, h.1⟩)

omit ha hk in
include hσ in
/-- The sections are transverse along the trajectories that are replaced. -/
private theorem isTransverseAt (h : P.IsLiftable x y a b γ T) (h0 : σ (γ 0) = 0) :
    IsTransverseAt D.isLocalFrameOn D.field D.perturbation (P.sections 0) T γ := by
  rw [P.sections_zero]
  obtain ⟨h1, h2⟩ := hσ.2 a b γ h.isTrajectory h0
  obtain ⟨rfl, -⟩ | ⟨rfl, hr, -⟩ := h.cases
  exacts [h1, h2 hr]

include hσ in
/-- **Trajectories are replaced** by others between lifts: rigid ones, and those in dimension two at
whose time zero a section vanishes. -/
theorem Push.IsLiftable.exists_tendsToPath (h : P.IsLiftable x y a b γ T) :
    (HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 1 →
      ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ →
        ∃ γ', MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ ∧
          ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) ∧
    (HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 2 → σ (γ 0) = 0 →
        ∃ γ', MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ ∧
          ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n) ∧ (P.cut n).1 (γ' n 0) = 0) := by
  obtain ⟨R, -, ⟨hR, hR0, key⟩, -⟩ := exists_isReplacedAlong ha hk h
  obtain ⟨h1, h2⟩ := hR.exists_tendsToPath D.contMDiff_field D.field_ne_zero D.isTame P.isTame
    (fun c hc => ha.1 c (hc.elim (·.1) (·.1))) h.isTrajectory (isRegularWithin ha h)
    (fun i => (P.isAdmissiblePerturbation i).1) hR0
  refine ⟨fun hd hne => ?_, fun hd h0 => ?_⟩
  · obtain ⟨γ', h3, h4⟩ := h1 hd hne
    exact ⟨γ', h3, key γ' h3 h4⟩
  · obtain ⟨γ', h3, h4⟩ := h2 P.isSectionFamily (by rwa [P.sections_zero])
      (isTransverseAt hσ h h0) P.tendsto_parameter hd
    exact ⟨γ', h3, (key γ' h3 (h4.mono fun n hn => ⟨hn.1, hn.2.2⟩)).and
      (h4.mono fun n hn => hn.2.1)⟩

omit ha hk in
/-- Lifts near some of the hills. -/
private theorem isLiftIn_comp {I : Set ℝ} (h : P.IsLiftIn I x a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (P.comp hφ).IsLiftIn I (fun i => x (φ i)) a := by
  obtain ⟨c, c₀, hc₀, hc, h⟩ := h
  exact ⟨fun i => c (φ i), c₀, hc₀, hc.comp hφ.tendsto_atTop, hφ.tendsto_atTop.eventually h⟩

include hσ in
/-- **The trajectories which replace a trajectory are unique**, up to gauge transformations and, for
rigid ones, up to translations. -/
theorem Push.IsLiftable.eventually_mem_orbit (h : P.IsLiftable x y a b γ T) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {γ₁ γ₂ : ℕ → ℝ → BlownUp D.Slice}
    (h₁ : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₁ γ)
    (h₂ : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₂ γ)
    (h₁₂ : ∀ᶠ i in atTop, IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ₁ i) ∧
      IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ₂ i)) :
    (HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 1 →
      ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ → ∀ᶠ i in atTop,
        γ₂ i ∈ unparametrisedOrbit D.isLocalFrameOn D.field (γ₁ i)) ∧
    (HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 2 → σ (γ 0) = 0 →
      (∀ᶠ i in atTop, (P.cut (φ i)).1 (γ₁ i 0) = 0 ∧ (P.cut (φ i)).1 (γ₂ i 0) = 0) →
        ∀ᶠ i in atTop, γ₂ i ∈ gaugeOrbit D.isLocalFrameOn D.field (γ₁ i)) := by
  have h' : (P.comp hφ).IsLiftable (fun i => x (φ i)) (fun i => y (φ i)) a b γ T :=
    ⟨h.isTrajectory, h.cases.imp
      (fun h => ⟨h.1, h.2.1, isLiftIn_comp h.2.2.1 hφ, isLiftIn_comp h.2.2.2 hφ⟩) fun h =>
        ⟨h.1, h.2.1, h.2.2.1, isLiftIn_comp h.2.2.2.1 hφ, isLiftIn_comp h.2.2.2.2 hφ⟩⟩
  obtain ⟨-, R, -, hR, key⟩ := exists_isReplacedAlong ha hk h'
  have h3 : ∀ j : Fin 2, MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (![γ₁, γ₂] j) γ :=
    Fin.forall_fin_two.2 ⟨h₁, h₂⟩
  have h4 : ∀ j : Fin 2, ∀ᶠ i in atTop,
      IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (![γ₁, γ₂] j i) :=
    Fin.forall_fin_two.2 (eventually_and.1 h₁₂)
  obtain ⟨h5, h6⟩ := hR.eventually_mem_orbit D.contMDiff_field D.field_ne_zero D.isTame
    (P.comp hφ).isTame (fun c hc => ha.1 c (hc.elim (·.1) (·.1))) h.isTrajectory
    (isRegularWithin ha h) h3 (fun j => (h4 j).mono fun i hi => ⟨⟨_, _, hi⟩, .inl rfl⟩)
    fun j => key _ (h3 j) (h4 j)
  exact ⟨h5, fun hd h0 hz => h6 P.isSectionFamily (by rwa [P.sections_zero])
    (isTransverseAt hσ h h0) (P.tendsto_parameter.comp hφ.tendsto_atTop) hd
      (Fin.forall_fin_two.2 (eventually_and.1 hz))⟩

/-- **Unstable classes are replaced** by a trajectory from the first lift to the second one, which
is unique up to translations and gauge transformations. -/
theorem Push.exists_tendsToPath_const (hx : P.IsFirstLift x a) (hy : P.IsSecondLift y a)
    {c : BlownUp D.Slice} (hc : a.IsRepresentedBy _ _ _ c) :
    (∃ γ', MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' (fun _ => c) ∧
      ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) ∧
    ∀ (φ : ℕ → ℕ) (γ₁ γ₂ : ℕ → ℝ → BlownUp D.Slice), StrictMono φ →
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₁ (fun _ => c) →
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ₂ (fun _ => c) → (∀ᶠ i in atTop,
        IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ₁ i) ∧
        IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ₂ i)) →
      ∀ᶠ i in atTop, γ₂ i ∈ unparametrisedOrbit D.isLocalFrameOn D.field (γ₁ i) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨C, K, hC, -, hkp⟩ := hk.exists_isHillProfile
  obtain ⟨h0, h1⟩ : c.radius = 0 ∧ a ∉ stableClasses _ _ _ := by
    obtain ⟨c', hc', h0, h1⟩ := hy.1
    have h2 := hc'.rate_eq hu hu0 D.isTame hc
    exact ⟨h2.1.trans h0, fun ⟨d, hd, _, h3⟩ =>
      h3.not_gt ((hd.rate_eq hu hu0 D.isTame hc').2 ▸ h1)⟩
  have key (P : D.Push p σ k) := (P.tendsToPerturbation hkp).exists_tendsToPath_const hu hu0
    D.isTame hkp hC P.isTame (fun c hc => ha.1 c hc.1) (fun i => (P.isAdmissiblePerturbation i).1)
      hc h0 ((hx.neg_rate_mem hk hkp ha hc h0).1 h1)
  constructor
  · obtain ⟨⟨γ', h2, h3⟩, -⟩ := key P
    rw [Push.IsFirstLift, if_neg h1] at hx
    exact ⟨γ', h2, eventually_isTrajectory ha hk hc.isTrajectory_const h2
      (h3.mono fun n hn => hn.2.2) (.inr rfl) (.inl rfl) (hx.mono Ioi_subset_Ici_self)
      (hy.2.mono Ioo_subset_Icc_self) (.inr (h3.mono fun n hn => hn.1.mono fun t ht => ht.1.le))
      (.inr (h3.mono fun n hn => hn.2.1.mono fun t ht => Ioo_subset_Icc_self ht))⟩
  · intro φ γ₁ γ₂ hφ h₁ h₂ h₁₂
    have h3 {γ' : ℕ → ℝ → BlownUp D.Slice}
        (h : ∀ᶠ i in atTop, IsTrajectory _ _ _ (x (φ i)) (y (φ i)) (γ' i)) :
        ∀ᶠ i in atTop, (∃ a b : (P.datum (φ i)).BlownUpClass, IsTrajectory _ _ _ a b (γ' i)) ∧
          (∀ t, 0 < (γ' i t).radius) ∧ ∃ t, (γ' i t).radius ^ 2 / P.radius (φ i) ^ 2 = 1 / 2 := by
      filter_upwards [h, Push.exists_radius_eq (P := P.comp hφ) (isLiftIn_comp hx hφ)
        ⟨hy.1, isLiftIn_comp hy.2 hφ⟩ h] with i hi ⟨t, ht⟩
      refine ⟨⟨_, _, hi⟩, hi.radius_pos hu hu0 (P.isTame (φ i)) (t₀ := t)
        ((hi.2.1 t).2.1.lt_of_ne fun h => ?_), t, ht⟩
      norm_num [← h] at ht
    exact (key (P.comp hφ)).2 (γ' := ![γ₁, γ₂]) (Fin.forall_fin_two.2 ⟨h₁, h₂⟩)
      (Fin.forall_fin_two.2 ((eventually_and.1 h₁₂).imp h3 h3))

end FurtherProofs.MonopoleKnot.SliceDatum

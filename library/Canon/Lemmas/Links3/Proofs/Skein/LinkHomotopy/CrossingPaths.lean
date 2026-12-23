/-
The crossings of a family of transverse multicurves move along continuous paths.
-/
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless
import Mathlib.Topology.UnitInterval

/-!
# Crossings in a family of transverse multicurves

In a smooth family of transverse multicurves the crossings of two curves form a closed set of
times and pairs of parameters. Through each crossing passes a continuous path of crossings over any
compact interval of times, and only one.

## Main results

* `Published3.Links.MarkedLink.isClosed_crossingSet`: limits of crossings are crossings.
* `Published3.Links.MarkedLink.exists_crossingPath`: the path of crossings.
* `Published3.Links.MarkedLink.crossingPath_unique`: there is only one.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {n : ℕ}

/-- The crossings of the curves `i` and `j` of a family: the time and the two parameters. -/
def crossingSet (isArc : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) (i j : Fin n) :
    Set (ℝ × ℝ × ℝ) :=
  {q | q.2.1 ∈ innerDomain (isArc i) ∧ q.2.2 ∈ innerDomain (isArc j) ∧
    Φ j q.1 q.2.2 = Φ i q.1 q.2.1 ∧ ¬(i = j ∧ ∃ k : ℤ, q.2.2 = q.2.1 + k)}

variable {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve S isArc fun i => Φ i s) {i j : Fin n}

/-- The parameters of a curve form a closed set. -/
theorem isClosed_paramDomain (a : Bool) : IsClosed (paramDomain a) := by
  cases a
  · exact isClosed_univ
  · exact isClosed_Icc

include hΦ hT

/-- Limits of crossings are crossings. -/
theorem isClosed_crossingSet : IsClosed (crossingSet isArc Φ i j) := by
  refine isClosed_of_closure_subset fun q₀ hq₀ => ?_
  obtain ⟨s₀, t₀, u₀⟩ := q₀
  set Z := crossingSet isArc Φ i j with hZ
  have hne : (𝓝[Z] (s₀, t₀, u₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq₀
  have hs : Tendsto (fun q : ℝ × ℝ × ℝ => q.1) (𝓝[Z] (s₀, t₀, u₀)) (𝓝 s₀) :=
    continuous_fst.continuousWithinAt
  have ht : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (𝓝[Z] (s₀, t₀, u₀)) (𝓝 t₀) :=
    continuous_snd.fst.continuousWithinAt
  have hu : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2) (𝓝[Z] (s₀, t₀, u₀)) (𝓝 u₀) :=
    continuous_snd.snd.continuousWithinAt
  have hmem : ∀ᶠ q in 𝓝[Z] (s₀, t₀, u₀), q ∈ Z := self_mem_nhdsWithin
  have htd : t₀ ∈ paramDomain (isArc i) := (isClosed_paramDomain _).mem_of_tendsto ht <| by
    filter_upwards [hmem] with q hq using innerDomain_subset _ hq.1
  have hud : u₀ ∈ paramDomain (isArc j) := (isClosed_paramDomain _).mem_of_tendsto hu <| by
    filter_upwards [hmem] with q hq using innerDomain_subset _ hq.2.1
  have he : Φ j s₀ u₀ = Φ i s₀ t₀ := by
    refine tendsto_nhds_unique ((((hΦ j).continuousOn (s₀, u₀) ⟨trivial, hud⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds hu, ?_⟩)).congr' ?_)
      (((hΦ i).continuousOn (s₀, t₀) ⟨trivial, htd⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds ht, ?_⟩))
    · filter_upwards [hmem] with q hq using ⟨trivial, innerDomain_subset _ hq.2.1⟩
    · filter_upwards [hmem] with q hq using hq.2.2.1
    · filter_upwards [hmem] with q hq using ⟨trivial, innerDomain_subset _ hq.1⟩
  -- the two places cannot tend to one
  have hsame : ∀ k : ℤ, i = j → u₀ = t₀ + k → (isArc i = true → k = 0) → False := by
    rintro k rfl rfl hk
    obtain ⟨ε, hε, hinj⟩ := exists_injOn_family hΦ hT (i := i) (s₀ := s₀) htd
    have huk : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2 - k) (𝓝[Z] (s₀, t₀, t₀ + k)) (𝓝 t₀) := by
      simpa using hu.sub_const (k : ℝ)
    obtain ⟨q, hq, h1, h2, h3⟩ := (hmem.and ((hs.eventually_mem (ball_mem_nhds _ hε)).and
      ((ht.eventually_mem (ball_mem_nhds _ hε)).and
        (huk.eventually_mem (ball_mem_nhds _ hε))))).exists
    have hd : q.2.2 - k ∈ paramDomain (isArc i) := by
      cases hA : isArc i
      · trivial
      · simpa [hk hA, hA] using innerDomain_subset _ hq.2.1
    have hper : Φ i q.1 (q.2.2 - k) = Φ i q.1 q.2.2 := by
      cases hA : isArc i
      · simpa [sub_eq_add_neg] using ((hT q.1).periodic hA).int_mul (-k) q.2.2
      · simp [hk hA]
    have := hinj q.1 h1 ⟨h2, innerDomain_subset _ hq.1⟩ ⟨h3, hd⟩
      (hq.2.2.1.symm.trans hper.symm)
    exact hq.2.2.2 ⟨rfl, k, by linarith⟩
  rcases mem_innerDomain_or_eq_endParam htd with hti | ⟨hia, a, rfl⟩
  · rcases mem_innerDomain_or_eq_endParam hud with huj | ⟨hja, b, rfl⟩
    · refine ⟨hti, huj, he, fun ⟨e, k, hk⟩ => hsame k e hk fun hA => ?_⟩
      subst e
      rw [hA] at hti huj
      have hk' : u₀ = t₀ + k := hk
      have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hti.1, huj.2]
      have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [hti.2, huj.1]
      rw [Int.cast_lt] at h1 h2
      omega
    · exact absurd (he ▸ (hT s₀).end_mem_marked hja b) ((hT s₀).notMem_marked hti)
  · obtain ⟨hja, b, rfl⟩ := ((hT s₀).mem_marked_iff (i := j) hud).1
      (he.symm ▸ (hT s₀).end_mem_marked hia a)
    by_cases hab : i = j ∧ a = b
    · exact (hsame 0 hab.1 (by simp [hab.2]) fun _ => rfl).elim
    have h3 : Tendsto (fun q : ℝ × ℝ × ℝ => q) (𝓝[Z] (s₀, endParam a, endParam b))
        (𝓝[{q | q.2.1 ∈ innerDomain true ∧ q.2.2 ∈ innerDomain true}]
          (s₀, endParam a, endParam b)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds, by
        filter_upwards [hmem] with q hq using ⟨hia ▸ hq.1, hja ▸ hq.2.1⟩⟩
    obtain ⟨q, hq, hq'⟩ := (hmem.and (h3.eventually
      (eventually_not_meets_at_end hΦ hT hia hja hab he.symm))).exists
    exact absurd hq.2.2.1.symm hq'

/-- Through a crossing passes a path of crossings near its time, and near the crossing there are no
others. -/
theorem exists_local_crossingPath {s₀ t₀ u₀ : ℝ} (h : (s₀, t₀, u₀) ∈ crossingSet isArc Φ i j) :
    ∃ τ : ℝ → ℝ × ℝ, τ s₀ = (t₀, u₀) ∧
      (∀ᶠ s in 𝓝 s₀, ContinuousAt τ s ∧ (s, τ s) ∈ crossingSet isArc Φ i j) ∧
      ∀ᶠ q in 𝓝 (s₀, t₀, u₀), q ∈ crossingSet isArc Φ i j → q.2 = τ q.1 := by
  obtain ⟨ht, hu, he, hne⟩ := h
  obtain ⟨τ, hτ, hτ0, hcross, huniq⟩ := exists_crossing_param hΦ hT ht hu he hne
  refine ⟨τ, hτ0, ?_, huniq.mono fun q hq hZ => hq hZ.2.2.1⟩
  filter_upwards [hcross, eventually_not_samePlace hτ.continuousAt hτ0 hne,
    (hτ.of_le (m := 1) (by simp)).eventually (by simp)] with s h1 h2 h3
  exact ⟨h3.continuousAt, h1.1, h1.2.1, h1.2.2, h2⟩

omit hΦ in
/-- The parameters of a crossing may be changed by periods. -/
theorem add_int_mem_crossingSet {s t u : ℝ} {m k : ℤ} (hm : isArc i = true → m = 0)
    (hk : isArc j = true → k = 0) (h : (s, t, u) ∈ crossingSet isArc Φ i j) :
    (s, t + m, u + k) ∈ crossingSet isArc Φ i j := by
  have hin : ∀ (l : Fin n) (x : ℝ) (m : ℤ), (isArc l = true → m = 0) → x ∈ innerDomain (isArc l) →
      x + m ∈ innerDomain (isArc l) ∧ Φ l s (x + m) = Φ l s x := fun l x m hm hx => by
    cases hl : isArc l
    · exact ⟨trivial, by simpa using ((hT s).periodic hl).int_mul m x⟩
    · simpa [hm hl, hl] using hx
  obtain ⟨ht, hu, he, hne⟩ := h
  refine ⟨(hin i t m hm ht).1, (hin j u k hk hu).1, ?_, fun ⟨e, l, hl⟩ => hne ⟨e, m + l - k, ?_⟩⟩
  · exact (hin j u k hk hu).2.trans (he.trans (hin i t m hm ht).2.symm)
  · have hl' : u + k = t + m + l := hl
    push_cast
    linarith

omit hΦ hT in
/-- Each interior parameter has a translate in the unit interval. -/
theorem exists_add_int_mem_Icc {t : ℝ} (ht : t ∈ innerDomain (isArc i)) :
    ∃ m : ℤ, (isArc i = true → m = 0) ∧ t + m ∈ Icc (0 : ℝ) 1 := by
  cases hi : isArc i
  · refine ⟨-⌊t⌋, by simp, ?_, ?_⟩
    · push_cast; linarith [Int.floor_le t]
    · push_cast; linarith [Int.lt_floor_add_one t]
  · rw [hi] at ht
    exact ⟨0, by simp, by simpa using Ioo_subset_Icc_self ht⟩

/-- Over short intervals of times there are paths through all crossings. -/
private theorem eventually_exists_path (s₀ : ℝ) : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, s₀, s₀),
    ∀ y, x.1 ∈ Icc x.2.1 x.2.2 → (x.1, y) ∈ crossingSet isArc Φ i j →
      ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ x.1 = y ∧
        ∀ s ∈ Icc x.2.1 x.2.2, (s, γ s) ∈ crossingSet isArc Φ i j := by
  have key : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (s₀, s₀, s₀), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      x.1 ∈ Icc x.2.1 x.2.2 → (x.1, y) ∈ crossingSet isArc Φ i j →
      ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ x.1 = y ∧
        ∀ s ∈ Icc x.2.1 x.2.2, (s, γ s) ∈ crossingSet isArc Φ i j := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun y₀ _ => ?_
    have hq : Tendsto (fun z : (ℝ × ℝ × ℝ) × ℝ × ℝ => (z.1.1, z.2)) (𝓝 ((s₀, s₀, s₀), y₀))
        (𝓝 (s₀, y₀)) := (continuous_fst.fst.prodMk continuous_snd).tendsto _
    by_cases hy : (s₀, y₀) ∈ crossingSet isArc Φ i j
    · obtain ⟨τ, hτ0, hτ, hu⟩ := exists_local_crossingPath hΦ hT hy
      obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hτ
      have hle : s₀ - δ ≤ s₀ + δ := by linarith
      have hc : Continuous fun s => τ (projIcc _ _ hle s) :=
        continuous_iff_continuousAt.2 fun s =>
          (hball (by rw [Real.closedBall_eq_Icc]; exact (projIcc _ _ hle s).2)).1.comp
            (continuous_subtype_val.comp (continuous_projIcc (h := hle))).continuousAt
      filter_upwards [hq.eventually hu,
        continuous_fst.snd.fst.continuousAt.eventually_mem (closedBall_mem_nhds s₀ hδ),
        continuous_fst.snd.snd.continuousAt.eventually_mem (closedBall_mem_nhds s₀ hδ)]
        with z h1 h2 h3 hz hzy
      rw [Real.closedBall_eq_Icc] at h2 h3 hball
      have hI : ∀ s ∈ Icc z.1.2.1 z.1.2.2, s ∈ Icc (s₀ - δ) (s₀ + δ) := fun s hs =>
        ⟨h2.1.trans hs.1, hs.2.trans h3.2⟩
      refine ⟨_, hc, ?_, fun s hs => ?_⟩
      · simp only [projIcc_of_mem _ (hI _ hz)]
        exact (h1 hzy).symm
      · simp only [projIcc_of_mem _ (hI _ hs)]
        exact (hball (hI s hs)).2
    · filter_upwards [hq.eventually ((isClosed_crossingSet hΦ hT).isOpen_compl.mem_nhds hy)]
        with z hz _ h using absurd h hz
  filter_upwards [key] with x hx y hxI hy
  obtain ⟨m, hm, hm'⟩ := exists_add_int_mem_Icc hy.1
  obtain ⟨k, hk, hk'⟩ := exists_add_int_mem_Icc hy.2.1
  obtain ⟨γ, hγ, h1, h2⟩ := hx (y.1 + m, y.2 + k) ⟨hm', hk'⟩ hxI
    (add_int_mem_crossingSet hT hm hk hy)
  refine ⟨fun s => ((γ s).1 + (-m : ℤ), (γ s).2 + (-k : ℤ)), by fun_prop, ?_, fun s hs =>
    add_int_mem_crossingSet hT (fun h => by simp [hm h]) (fun h => by simp [hk h]) (h2 s hs)⟩
  simp [h1]

/-- **Through each crossing passes a path of crossings**, over the unit interval of times. -/
theorem exists_crossingPath {s₁ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ}
    (hy : (s₁, y) ∈ crossingSet isArc Φ i j) :
    ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ s₁ = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (s, γ s) ∈ crossingSet isArc Φ i j := by
  -- the statement over the interval from `a` to `b`
  let E : ℝ → ℝ → Prop := fun a b => ∀ s₁ ∈ Icc a b, ∀ y, (s₁, y) ∈ crossingSet isArc Φ i j →
    ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ s₁ = y ∧
      ∀ s ∈ Icc a b, (s, γ s) ∈ crossingSet isArc Φ i j
  suffices h : E 0 1 from h s₁ hs₁ y hy
  have glue : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → E a b → E b c → E a c := by
    intro a b c hab hbc h1 h2 s₁ hs₁ y hy
    have key : ∀ γ₁ γ₂ : ℝ → ℝ × ℝ, Continuous γ₁ → Continuous γ₂ → γ₁ b = γ₂ b →
        (∀ s ∈ Icc a b, (s, γ₁ s) ∈ crossingSet isArc Φ i j) →
        (∀ s ∈ Icc b c, (s, γ₂ s) ∈ crossingSet isArc Φ i j) →
        Continuous (fun s => if s ≤ b then γ₁ s else γ₂ s) ∧
          ∀ s ∈ Icc a c, (s, if s ≤ b then γ₁ s else γ₂ s) ∈ crossingSet isArc Φ i j := by
      refine fun γ₁ γ₂ c1 c2 hb m1 m2 => ⟨c1.if_le c2 continuous_id continuous_const
        fun s hs => by rw [show s = b from hs, hb], fun s hs => ?_⟩
      split_ifs with h
      · exact m1 s ⟨hs.1, h⟩
      · exact m2 s ⟨(not_le.1 h).le, hs.2⟩
    rcases le_total s₁ b with h | h
    · obtain ⟨γ₁, c1, e1, m1⟩ := h1 s₁ ⟨hs₁.1, h⟩ y hy
      obtain ⟨γ₂, c2, e2, m2⟩ := h2 b ⟨le_rfl, hbc⟩ _ (m1 b ⟨hab, le_rfl⟩)
      obtain ⟨k1, k2⟩ := key γ₁ γ₂ c1 c2 e2.symm m1 m2
      exact ⟨_, k1, by rw [if_pos h, e1], k2⟩
    · obtain ⟨γ₂, c2, e2, m2⟩ := h2 s₁ ⟨h, hs₁.2⟩ y hy
      obtain ⟨γ₁, c1, e1, m1⟩ := h1 b ⟨hab, le_rfl⟩ _ (m2 b ⟨le_rfl, hbc⟩)
      obtain ⟨k1, k2⟩ := key γ₁ γ₂ c1 c2 e1 m1 m2
      refine ⟨_, k1, ?_, k2⟩
      split_ifs with h'
      · rw [le_antisymm h' h, e1, ← le_antisymm h' h, e2]
      · exact e2
  have hloc : ∀ s₀ : unitInterval, ∃ ε > 0, ∀ a ∈ ball (s₀ : ℝ) ε, ∀ b ∈ ball (s₀ : ℝ) ε,
      E a b := fun s₀ => by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_exists_path hΦ hT (i := i) (j := j) (s₀ : ℝ))
    refine ⟨ε, hε, fun a ha b hb s₁ hs₁ y hy => h (s₁, a, b) ?_ y hs₁ hy⟩
    have hsb : s₁ ∈ ball (s₀ : ℝ) ε := (convex_ball (s₀ : ℝ) ε).ordConnected.out ha hb hs₁
    simp only [mem_ball, Prod.dist_eq, max_lt_iff] at ha hb hsb ⊢
    exact ⟨hsb, ha, hb⟩
  choose ε hε hE using hloc
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s₀ : unitInterval => {s : unitInterval | (s : ℝ) ∈ ball (s₀ : ℝ) (ε s₀)})
    (fun s₀ => isOpen_ball.preimage continuous_subtype_val)
    fun s _ => mem_iUnion.2 ⟨s, mem_ball_self (hε s)⟩
  have hall : ∀ k, E 0 (t k) := fun k => by
    induction k with
    | zero =>
      obtain ⟨s₀, hs₀⟩ := htc 0
      have h0 := hs₀ ⟨le_rfl, htm (Nat.le_succ 0)⟩
      have := hE s₀ _ h0 _ h0
      rwa [ht0] at this ⊢
    | succ k ih =>
      obtain ⟨s₀, hs₀⟩ := htc k
      exact glue (t k).2.1 (htm (Nat.le_succ k)) ih
        (hE s₀ _ (hs₀ ⟨le_rfl, htm (Nat.le_succ k)⟩) _ (hs₀ ⟨htm (Nat.le_succ k), le_rfl⟩))
  simpa [hN N le_rfl] using hall N

/-- Two paths of crossings which agree at one time agree at every time. -/
theorem crossingPath_unique {γ γ' : ℝ → ℝ × ℝ} (hγ : Continuous γ) (hγ' : Continuous γ')
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (s, γ s) ∈ crossingSet isArc Φ i j)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, (s, γ' s) ∈ crossingSet isArc Φ i j)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (he : γ s₁ = γ' s₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    γ s = γ' s := by
  have hc : IsClopen {s : unitInterval | γ s = γ' s} := by
    refine ⟨isClosed_eq (hγ.comp continuous_subtype_val) (hγ'.comp continuous_subtype_val),
      isOpen_iff_mem_nhds.2 fun s₀ hs₀ => ?_⟩
    obtain ⟨τ, -, -, hu⟩ := exists_local_crossingPath hΦ hT (h s₀ s₀.2)
    have h1 : Tendsto (fun s : unitInterval => ((s : ℝ), γ s)) (𝓝 s₀) (𝓝 ((s₀ : ℝ), γ s₀)) :=
      (continuous_subtype_val.prodMk (hγ.comp continuous_subtype_val)).tendsto s₀
    have h2 : Tendsto (fun s : unitInterval => ((s : ℝ), γ' s)) (𝓝 s₀) (𝓝 ((s₀ : ℝ), γ s₀)) := by
      rw [show γ s₀ = γ' s₀ from hs₀]
      exact (continuous_subtype_val.prodMk (hγ'.comp continuous_subtype_val)).tendsto s₀
    filter_upwards [h1.eventually hu, h2.eventually hu] with s e1 e2
    exact (e1 (h s s.2)).trans (e2 (h' s s.2)).symm
  exact eq_univ_iff_forall.1 ((isClopen_iff.1 hc).resolve_left
    (nonempty_iff_ne_empty.1 ⟨⟨s₁, hs₁⟩, he⟩)) ⟨s, hs⟩

end Published3.Links.MarkedLink

/-
Small pushes that keep three families of curves and finitely many points apart.
-/
import Canon.Lemmas.FloerAnalysis.IND.Push

/-!
# Small pushes

A push along a field transverse to families of curves moves, for small times, each family and any
finite set of points off one another to opposite sides.

## Main definitions

* `FloerAnalysis.TransverseField.PushApart`: pushes to opposite sides of two sets are apart.
* `FloerAnalysis.TransverseField.IsSmallTime`: this holds for three families and a set of points.

## Main results

* `FloerAnalysis.TransverseField.exists_isSmallTime`: small times are such.
-/

noncomputable section

namespace FloerAnalysis

namespace TransverseField

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Pushes of `A` and of `B` to opposite sides by times up to `|s|` are apart. -/
def PushApart (Φ : ℝ → S → S) (A B : Set S) (s : ℝ) : Prop :=
  ∀ t t' : ℝ, |t| ≤ |s| → |t'| ≤ |s| → t * t' ≤ 0 → ¬ (t = 0 ∧ t' = 0) →
    ∀ p ∈ A, ∀ q ∈ B, Φ t p ≠ Φ t' q

variable {Φ : ℝ → S → S} {A B : Set S} {s : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The two sets may be exchanged. -/
theorem PushApart.symm (h : PushApart Φ A B s) : PushApart Φ B A s :=
  fun t t' ht ht' hts h0 p hp q hq e =>
    h t' t ht' ht (by rwa [mul_comm]) (fun h' => h0 ⟨h'.2, h'.1⟩) q hq p hp e.symm

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point and the push of another are apart. -/
theorem PushApart.ne (h : PushApart Φ A B s) (h0 : ∀ p, Φ 0 p = p) {t : ℝ} (ht : t ≠ 0)
    (hts : |t| ≤ |s|) {p q : S} (hp : p ∈ A) (hq : q ∈ B) : p ≠ Φ t q := fun e =>
  h 0 t (by simp) hts (by simp) (fun h' => ht h'.2) p hp q hq (by rwa [h0])

/-- The time `s` is not zero and keeps each of the three families, and each of them and the
points of `W`, apart. -/
structure IsSmallTime (Φ : ℝ → S → S) (a b c : Fin d → Circle → S) (W : Set S) (s : ℝ) : Prop where
  /-- The time is not zero. -/
  ne_zero : s ≠ 0
  /-- The first family. -/
  first : PushApart Φ (⋃ k, range (a k)) (⋃ k, range (a k)) s
  /-- The second family. -/
  second : PushApart Φ (⋃ k, range (b k)) (⋃ k, range (b k)) s
  /-- The third family. -/
  third : PushApart Φ (⋃ k, range (c k)) (⋃ k, range (c k)) s
  /-- The points and the curves. -/
  points : PushApart Φ W ((⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) s

variable [RiemannSurface S] {V : S → ℂ}

/-- A family is apart from itself for small times. -/
theorem eventually_pushApart_self (hΦ : IsPush Φ V) {c : Fin d → Circle → S}
    (hc : IsCurveFamily c) {sc : Fin d → ℝ} (hV : PointsTo c sc V) :
    ∀ᶠ s in 𝓝 (0 : ℝ), PushApart Φ (⋃ k, range (c k)) (⋃ k, range (c k)) s := by
  obtain ⟨ε, hε, hsep⟩ := hΦ.exists_separation hc hV
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs t t' ht ht' htt h0 p hp q hq
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨l, w, rfl⟩ := mem_iUnion.1 hq
  exact hsep t t' (ht.trans_lt hs) (ht'.trans_lt hs) htt h0 k l u w

/-- A point and a family are apart for small times. -/
theorem eventually_pushApart_point (hΦ : IsPush Φ V) {c : Fin d → Circle → S}
    (hc : IsCurveFamily c) {sc : Fin d → ℝ} (hV : PointsTo c sc V) (q : S) :
    ∀ᶠ s in 𝓝 (0 : ℝ), PushApart Φ {q} (⋃ k, range (c k)) s := by
  by_cases hq : q ∈ ⋃ k, range (c k)
  · filter_upwards [eventually_pushApart_self hΦ hc hV] with s hs t t' ht ht' htt h0 p hp
    rw [mem_singleton_iff] at hp
    exact hs t t' ht ht' htt h0 p (hp ▸ hq)
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 0, ∀ u ∈ (univ : Set Circle), ∀ k, Φ x.1 q ≠ Φ x.2 (c k u) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      eventually_all.2 fun k => by
        have h₁ : Continuous fun z : (ℝ × ℝ) × Circle => Φ z.1.1 q :=
          hΦ.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)
        have h₂ : Continuous fun z : (ℝ × ℝ) × Circle => Φ z.1.2 (c k z.2) :=
          hΦ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
            ((hc.continuous k).comp continuous_snd))
        exact (isOpen_ne_fun h₁ h₂).mem_nhds (x := ((0 : ℝ × ℝ), u)) (by
          show Φ 0 q ≠ Φ 0 (c k u)
          rw [hΦ.apply_zero, hΦ.apply_zero]
          exact fun e => hq (e ▸ mem_iUnion.2 ⟨k, mem_range_self u⟩))
  obtain ⟨ε, hε, hεx⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs t t' ht ht' _ _ p hp r hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [mem_singleton_iff] at hp
  obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hr
  subst hp
  exact hεx (y := (t, t')) (by
    simpa [Prod.dist_eq] using max_lt (ht.trans_lt hs) (ht'.trans_lt hs)) u trivial k

/-- **Small times keep the families and finitely many points apart.** -/
theorem exists_isSmallTime (hΦ : IsPush Φ V) {a b c : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) {sa sb sc : Fin d → ℝ} (hVa : PointsTo a sa V)
    (hVb : PointsTo b sb V) (hVc : PointsTo c sc V) {W : Set S} (hW : W.Finite) :
    ∃ ε > 0, ∀ s : ℝ, s ≠ 0 → |s| < ε → IsSmallTime Φ a b c W s := by
  have hpt : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q ∈ W, PushApart Φ {q} (⋃ k, range (a k)) s ∧
      PushApart Φ {q} (⋃ k, range (b k)) s ∧ PushApart Φ {q} (⋃ k, range (c k)) s :=
    (eventually_all_finite hW).2 fun q _ => (eventually_pushApart_point hΦ ha hVa q).and
      ((eventually_pushApart_point hΦ hb hVb q).and (eventually_pushApart_point hΦ hc hVc q))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ((eventually_pushApart_self hΦ ha hVa).and
    ((eventually_pushApart_self hΦ hb hVb).and ((eventually_pushApart_self hΦ hc hVc).and hpt)))
  refine ⟨ε, hε, fun s hs0 hs => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h (show dist s 0 < ε by rwa [Real.dist_eq, sub_zero])
  refine ⟨hs0, h₁, h₂, h₃, fun t t' ht ht' htt h0 p hp q hq => ?_⟩
  obtain ⟨k₁, k₂, k₃⟩ := h₄ p hp
  rcases hq with hq | hq | hq
  exacts [k₁ t t' ht ht' htt h0 p rfl q hq, k₂ t t' ht ht' htt h0 p rfl q hq,
    k₃ t t' ht ht' htt h0 p rfl q hq]

end TransverseField

end FloerAnalysis

end

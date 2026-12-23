/-
Orientations of the critical points near hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.CrossingSigns
import Canon.Lemmas.MonopoleFloer.Push.GluedCrossings
import Canon.Lemmas.MonopoleFloer.Push.LimitDegrees
import Canon.Lemmas.MonopoleFloer.Push.LimitSegments
import Canon.Lemmas.MonopoleFloer.Push.NearbyIrreducible
import Canon.Lemmas.MonopoleFloer.Push.NearbyReducible
import Canon.Lemmas.MonopoleFloer.Push.NearbySigns
import Canon.Lemmas.MonopoleFloer.Push.OtherSections

/-!
# Orientations near hills

Orientations of the critical points of a datum give orientations of their lifts to the data with
hills, such that trajectories near hills have the signs of the trajectories to which they tend.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_forall_isOriented`: **orientations near
  hills**, for all sections at once.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_isOriented`: the same for one section.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {e : D.LimitPath → ℤ} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k}

/-- Gauge transformations as members of a group. -/
private theorem exists_coe_eq {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    ∃ g' : D.turns, (fun y => (g'.1 y : ℂ)) = g :=
  ⟨⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩, rfl⟩

/-- Trajectories start at a given representative, after a gauge transformation. -/
private theorem exists_gauge {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ a b γ) {A B : D.Point} (hA : a.IsRepresentedBy _ _ _ A.1)
    (hB : b.IsRepresentedBy _ _ _ B.1) : ∃ h ∈ gaugeGroup D.Slice, ∃ g : D.turns,
      TendsToPoint D.frame atBot
        (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field h) A.1 ∧
      TendsToPoint D.frame atTop
        (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field h) (g • B).1 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨-, hγ, -, ⟨c, hc, h₀⟩, d, hd, h₁⟩ := hγ
  obtain ⟨h, hh, h1⟩ := hc.areGaugeEquivalent D.field_ne_zero hA
  obtain ⟨g, hg, h2⟩ := hB.areGaugeEquivalent D.field_ne_zero
    (hd.gauge D.contMDiff_field D.field_ne_zero D.isTame hh)
  obtain ⟨g, rfl⟩ := exists_coe_eq hg
  refine ⟨h, hh, g, h1 ▸ h₀.gauge hn hh (fun t => (hγ t).1) hc.1.1.1, ?_⟩
  rw [Point.coe_smul, ← h2]
  exact h₁.gauge hn hh (fun t => (hγ t).1) hd.1.1.1

section Lifts

variable (hk : D.IsHillFor 0 k)
  (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (he : IsPathSign ρ e)

include hk hD he

/-- Lifts are joined to their limits. -/
private theorem exists_areJoined {I : Set ℝ} {x : ∀ n, (P.datum n).BlownUpClass}
    {a : D.BlownUpClass} (hx : P.IsLiftIn I x a) {A : D.Point} (hA : a.IsRepresentedBy _ _ _ A.1)
    {m : ℝ} {S : D.PlacedTerm} (hS : S.1.2 = D.pointTerm A.1 + m • D.normalTerm A.1)
    (hm : 0 < A.1.radius ∧ m = 0 ∧ I ⊆ Ioi 0 ∨
      A.1.radius = 0 ∧ 0 < rate D.isLocalFrameOn D.field D.perturbation A.1 + m ∧
        I = Ioo (1 / 4) (1 / 2) ∨
      A.1.radius = 0 ∧ rate D.isLocalFrameOn D.field D.perturbation A.1 + m < 0 ∧
        I = Ioi (1 / 2)) :
    ∃ X : ∀ n, (P.datum n).Point, TendsToPair D.frame (fun n => (X n).1) A.1 ∧ ∀ᶠ n in atTop,
      (x n).IsRepresentedBy _ _ _ (X n).1 ∧ 0 < (X n).1.radius ∧
        ∃ ε, ε * ε = 1 ∧ AreJoined e S (P.placed n (X n)) ε := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨c, c₀, hc₀, hc, hcx⟩ := hx
  obtain ⟨g, hg, h1⟩ := hc₀.areGaugeEquivalent hu0 hA
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  have h2 (n : ℕ) : IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation A.1 :=
    (P.isCriticalPoint_iff n _).2 (P.isCriticalPoint_hill hk' A.2 n)
  classical
  let X (n : ℕ) : (P.datum n).Point :=
    if h : IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation
      ((c n).gauge (e := D.frame) D.isLocalFrameOn D.field g) then ⟨_, h⟩ else ⟨A.1, h2 n⟩
  have hX : ∀ᶠ n in atTop, (X n).1 = (c n).gauge (e := D.frame) D.isLocalFrameOn D.field g := by
    filter_upwards [hcx] with n hn
    have h3 := hn.1.gauge hu hu0 (P.isTame n) hg
    simp only [X, dif_pos h3.1]
  have h3 : TendsToPair D.frame (fun n => (X n).1) A.1 := by
    have h4 := hc.gauge (he := D.isLocalFrameOn) hu hu0 (hcx.mono fun n hn => hn.1.1.1.1)
      hc₀.1.1.1 hg
    rw [← h1] at h4
    exact ⟨fun m => (h4.tendsto_fieldNorm m).congr' (hX.mono fun n hn => by simp only [hn]),
      h4.tendsto_radius.congr' (hX.mono fun n hn => by simp only [hn])⟩
  have h4 : ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ (X n).1 ∧
      (X n).1.radius ^ 2 / P.radius n ^ 2 ∈ I := by
    filter_upwards [hcx, hX] with n hn h4
    rw [h4]
    exact ⟨hn.1.gauge hu hu0 (P.isTame n) hg, hn.2⟩
  refine ⟨X, h3, ?_⟩
  have h5 := P.eventually_isInvertible_line hk hD h3 (.of_forall fun n => (X n).2)
    (β := fun n => (P.placed n (X n)).1.2)
    (.of_forall fun n => isPointTerm_pointTerm (D := P.datum n) (X n)) (m := m) ?_
  · filter_upwards [h4, h5] with n hn h5
    refine ⟨hn.1, ?_, he.exists_areJoined fun z hz => hS ▸ h5 z hz⟩
    have h6 : 0 < (X n).1.radius ^ 2 / P.radius n ^ 2 := by
      obtain ⟨-, -, hI⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ := hm
      · exact hI hn.2
      · exact (by norm_num : (0 : ℝ) < 1 / 4).trans hn.2.1
      · exact (by norm_num : (0 : ℝ) < 1 / 2).trans hn.2
    refine (X n).2.1.2.1.lt_of_ne fun h7 => ?_
    rw [← h7] at h6
    simp at h6
  · obtain ⟨h6, h7, -⟩ | ⟨h6, h7, rfl⟩ | ⟨h6, h7, rfl⟩ := hm
    · exact .inl ⟨h6, h7⟩
    · exact .inr (.inl ⟨h6, h7, h4.mono fun n hn => hn.2⟩)
    · exact .inr (.inr ⟨h6, h7, h4.mono fun n hn => hn.2⟩)

end Lifts

/-- **Orientations with given signs** at finitely many lifts. -/
private theorem exists_isPlacedLift (hρ : D.IsLimitLine ρ) {ι : Type} {Q : Set ι} (hQ : Q.Finite)
    {l : ∀ n, ι → (P.datum n).BlownUpClass} (hl : ∀ᶠ n in atTop, InjOn (l n) Q) {A : ι → D.Point}
    {S : ι → D.PlacedTerm} {μ : ι → ℤ} (hμ : ∀ t, μ t * μ t = 1)
    (h : ∀ t ∈ Q, ∃ X : ∀ n, (P.datum n).Point, TendsToPair D.frame (fun n => (X n).1) (A t).1 ∧
      ∀ᶠ n in atTop, (l n t).IsRepresentedBy _ _ _ (X n).1 ∧ 0 < (X n).1.radius ∧
        ∃ ε, ε * ε = 1 ∧ AreJoined e (S t) (P.placed n (X n)) ε) :
    ∃ (d' : ∀ n, (P.datum n).OrientationData) (μ' : ∀ n, (P.datum n).BlownUpClass → ℤ),
      (∀ n, GivesSigns (D := P.datum n) (fun s t =>
        ρ (Sum.map (P.placed n) id s) (Sum.map (P.placed n) id t)) (d' n) (μ' n)) ∧
      ∀ t ∈ Q, P.IsPlacedLift e d' μ' (fun n => l n t) (A t) (S t) (μ t) := by
  choose X hX hX' using fun t : Q => h t t.2
  have := hQ.to_subtype
  have h1 (n : ℕ) : ∃ (d : (P.datum n).OrientationData) (m : (P.datum n).BlownUpClass → ℤ),
      GivesSigns (D := P.datum n) (fun s t =>
        ρ (Sum.map (P.placed n) id s) (Sum.map (P.placed n) id t)) d m ∧
      (InjOn (l n) Q → (∀ t : Q, (l n t).IsRepresentedBy _ _ _ (X t n).1 ∧ 0 < (X t n).1.radius ∧
        ∃ ε, ε * ε = 1 ∧ AreJoined e (S t) (P.placed n (X t n)) ε) →
          ∀ t : Q, (X t n).1 = d.representative (l n t) ∧
            ∃ ε, m (l n t) = μ t * ε ∧ ε * ε = 1 ∧ AreJoined e (S t) (P.placed n (X t n)) ε) := by
    have h2 (z : (P.datum n).BlownUpClass) : ∃ (r : BlownUp D.Slice) (m : ℤ),
        z.IsRepresentedBy _ _ _ r ∧ m * m = 1 ∧ (InjOn (l n) Q →
          (∀ t : Q, (l n t).IsRepresentedBy _ _ _ (X t n).1 ∧ 0 < (X t n).1.radius ∧
            ∃ ε, ε * ε = 1 ∧ AreJoined e (S t) (P.placed n (X t n)) ε) →
          ∀ t : Q, l n t = z → (X t n).1 = r ∧
            ∃ ε, m = μ t * ε ∧ ε * ε = 1 ∧ AreJoined e (S t) (P.placed n (X t n)) ε) := by
      by_cases hz : InjOn (l n) Q ∧ (∀ t : Q, (l n t).IsRepresentedBy _ _ _ (X t n).1 ∧
          0 < (X t n).1.radius ∧ ∃ ε, ε * ε = 1 ∧ AreJoined e (S t) (P.placed n (X t n)) ε) ∧
            ∃ t : Q, l n t = z
      · obtain ⟨hi, hQ, t, rfl⟩ := hz
        obtain ⟨h3, -, ε, h4, h5⟩ := hQ t
        refine ⟨(X t n).1, μ t * ε, h3, by linear_combination hμ t * (ε * ε) + h4,
          fun _ _ t' ht' => ?_⟩
        obtain rfl : t' = t := Subtype.ext (hi t'.2 t.2 ht')
        exact ⟨rfl, ε, rfl, h4, h5⟩
      · obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep z
        exact ⟨c, 1, ⟨hc, rfl⟩, one_mul 1, fun h3 h4 t ht => (hz ⟨h3, h4, t, ht⟩).elim⟩
    choose r m hr hm hrm using h2
    obtain ⟨d, rfl, hd'⟩ := exists_orientationData (D := P.datum n) (P.isAdmissiblePerturbation n)
      (IsLimitLine.isPointLine (D := P.datum n) (P.isAdmissiblePerturbation n) hρ) hr hm
    exact ⟨d, m, hd', fun h3 h4 t => hrm _ h3 h4 t rfl⟩
  choose d' μ' h2 h3 using h1
  refine ⟨d', μ', h2, fun t ht => ⟨X ⟨t, ht⟩, hX ⟨t, ht⟩, ?_⟩⟩
  filter_upwards [hl, eventually_all.2 hX'] with n h4 h5
  obtain ⟨h6, h7⟩ := h3 n h4 h5 ⟨t, ht⟩
  exact ⟨h6, (h5 ⟨t, ht⟩).2.1, h7⟩

/-- Gauge transforms of trajectories which are replaced. -/
private theorem isLiftable_gauge {x y : ∀ n, (P.datum n).BlownUpClass} {a b : D.BlownUpClass}
    {γ : ℝ → BlownUp D.Slice} {T : Set (ℝ → Tangent D.Slice)} (hl : P.IsLiftable x y a b γ T)
    {h : D.Slice → ℂ} (hh : h ∈ gaugeGroup D.Slice) :
    P.IsLiftable x y a b (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field h) T where
  isTrajectory := hl.isTrajectory.gauge D.contMDiff_field D.field_ne_zero D.isTame hh
  cases := by
    have h1 (t : ℝ) : rate D.isLocalFrameOn D.field D.perturbation
        ((γ t).gauge (e := D.frame) D.isLocalFrameOn D.field h) =
          rate D.isLocalFrameOn D.field D.perturbation (γ t) :=
      rate_gauge D.contMDiff_field D.field_ne_zero D.isTame hh (hl.isTrajectory.2.1 t).1
    simp only [h1]
    exact hl.cases

section Signs

variable (hk : D.IsHillFor 0 k)
  (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {Q : Set D.BlownUpClass} {i j : ∀ n, D.BlownUpClass → (P.datum n).BlownUpClass}
  (hL : P.IsLiftFamily Q i j) {a b : D.BlownUpClass} (ha : a ∈ Q) (hb : b ∈ Q)
  {y : ∀ n, (P.datum n).BlownUpClass}
  (hy : y = (fun n => i n b) ∨ b ∈ unstableClasses _ _ _ ∧ y = (fun n => j n b))
  {γ : ℝ → BlownUp D.Slice} {T : Set (ℝ → Tangent D.Slice)}
  (hl : P.IsLiftable (fun n => i n a) y a b γ T)

include hD hL ha hb hy hl

/-- The trajectories which are replaced lie off the boundary, or they start on the inner slope. -/
private theorem cases_of_isLiftable :
    T = univ ∧ (∀ t, 0 < (γ t).radius) ∧ ¬ (a ∈ stableClasses _ _ _ ∨ b ∈ unstableClasses _ _ _) ∧
      y = (fun n => i n b) ∨
    T = boundaryVariations ∧ (∀ t, (γ t).radius = 0) ∧
      (∀ t, -rate D.isLocalFrameOn D.field D.perturbation (γ t) ∈ Ioo (k (1 / 4)) (k (1 / 2))) ∧
      a ∈ stableClasses _ _ _ ∧ P.IsLiftIn (Ioo (1 / 4) (1 / 2)) (fun n => i n a) a ∧
      (b ∈ stableClasses _ _ _ ∧ y = (fun n => i n b) ∨
        b ∈ unstableClasses _ _ _ ∧ y = (fun n => j n b)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have h1 {a : D.BlownUpClass} (ha : a ∈ Q)
      (h : P.IsLiftIn (Ioo (1 / 4) (1 / 2)) (fun n => i n a) a) : a ∉ unstableClasses _ _ _ := by
    intro h2
    have h3 := hL.isFirstLift ha
    rw [Push.IsFirstLift, if_neg fun h => notMem_unstableClasses hu hu0 D.isTame h h2] at h3
    obtain ⟨n, hn⟩ := (h.eventually_ne h3 fun _ => Set.disjoint_left.2 fun x hx hx' =>
      (hx.2.trans hx').false).exists
    exact hn rfl
  obtain ⟨hT, hr, -, -⟩ | ⟨hT, h0, hr, hx, hy'⟩ := hl.cases
  · have h2 : ¬ (a ∈ stableClasses _ _ _ ∨ b ∈ unstableClasses _ _ _) := fun h =>
      (hr 0).ne' (radius_eq_zero_of_isTrajectory hl.isTrajectory h 0)
    exact .inl ⟨hT, hr, h2, hy.resolve_right fun h => h2 (.inr h.1)⟩
  · have h2 : a ∈ stableClasses _ _ _ := by
      by_contra h2
      exact h1 ha hx (mem_unstableClasses_of_radius_eq_zero hD hl.isTrajectory h0 h2)
    refine .inr ⟨hT, h0, hr, h2, hx, ?_⟩
    obtain h3 | h3 := mem_stableClasses_or hu hu0 D.isTame h0 hD.1 hl.isTrajectory.2.2.2.2
    · exact .inl ⟨h3, hy.resolve_right fun h => notMem_unstableClasses hu hu0 D.isTame h3 h.1⟩
    · exact .inr ⟨h3, (hy.resolve_left fun h => h1 hb (h ▸ hy') h3).2⟩

/-- The dimension of the moduli space of the trajectory. -/
private theorem hasDimension_or {l : ℕ}
    (hT : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ l) :
    HasDimension D.isLocalFrameOn D.field D.perturbation γ l ∧
        ¬ (a ∈ stableClasses _ _ _ ∨ b ∈ unstableClasses _ _ _) ∨
      HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ l ∧
        (∀ t, (γ t).radius = 0) ∧ a ∈ stableClasses _ _ _ := by
  obtain ⟨rfl, -, h, -⟩ | ⟨rfl, h0, -, h, -⟩ := cases_of_isLiftable hD hL ha hb hy hl
  · exact .inl ⟨hT, h⟩
  · exact .inr ⟨hT, h0, h⟩

variable (hρ : D.IsLimitLine ρ) {A : D.BlownUpClass → D.Point}
  (hA : ∀ a : D.BlownUpClass, a.IsRepresentedBy _ _ _ (A a).1) {g : D.turns}
  (h₀ : TendsToPoint D.frame atBot γ (A a).1) (h₁ : TendsToPoint D.frame atTop γ (g • A b).1)
  {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {μ κ : D.BlownUpClass → ℤ}
  (hκ : ∀ a ∈ unstableClasses _ _ _, ∀ h0 : (A a).1.radius = 0, κ a * κ a = 1 ∧
    ∀ g : D.turns, IsCrossingSign hD ρ (g • A a) h0 (κ a))
  {d' : ∀ n, (P.datum n).OrientationData} {μ' : ∀ n, (P.datum n).BlownUpClass → ℤ}
  (hi : ∀ a ∈ Q, P.IsPlacedLift e d' μ' (fun n => i n a) (A a) (placed hD (A a)) (μ a))
  (hj : ∀ a ∈ Q ∩ unstableClasses _ _ _, ∀ h0,
    P.IsPlacedLift e d' μ' (fun n => j n a) (A a) (raised hD (A a) h0) (-(κ a * μ a)))

include hk hρ hA h₀ h₁ hc hκ hi hj

/-- The equations near hills are controlled by an equation whose sign is known. -/
private theorem exists_controls {l m : ℕ} {ψ : Fin m → ExtendedPath D.Slice}
    {v : Fin l → D.spinc.pairs.jets} (hv0 : ∀ j, D.line c (v j) = 0)
    (hm : a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _ ∧ m = 1 ∧
        (∀ j, IsObstructingVector γ (ψ j)) ∨
      ¬ (a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _) ∧ m = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (placed hD (g • A b))) (.inl (placed hD (A a)))) (D.line c)
      (fun j => D.pathLp (ψ j)) v s) :
    ∃ (c₀ : ℝ →ᵇ D.ZeroTerm) (S : D.PlacedTerm) (r s₀ : ℤ),
      P.Controls k (fun n => i n a) y γ c c₀ ∧ Tendsto c₀ atTop (𝓝 (g • S).1.2) ∧
      Tendsto c₀ atBot (𝓝 (placed hD (A a)).1.2) ∧ P.IsPlacedLift e d' μ' y (A b) S r ∧
      (∀ j, D.line c₀ (v j) = 0) ∧
      HasKernelSign (ρ (.inl (g • S)) (.inl (placed hD (A a)))) (D.line c₀)
        (![] : Fin 0 → Lp PairSpace 2 D.metric.cylinder.volume) v s₀ ∧
      r * s₀ = (-1) ^ ((l + 1) * m) * (μ b * s) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hγ := hl.isTrajectory
  obtain ⟨h2, h3⟩ := tendsto_of_forall_isPointTerm hγ h₀ h₁ hc
  have hr₀ := tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1 (A a).2.1 h₀
  have hr₁ := tendsto_rate_of_isConfiguration hu hu0 hq hγ.2.1 (g • A b).2.1 h₁
  obtain ⟨-, hr, hab, rfl⟩ | ⟨-, h0, hr, ha', hx, hb' | hb'⟩ :=
    cases_of_isLiftable hD hL ha hb hy hl
  · obtain rfl : m = 0 := hm.elim (fun h => absurd (.inl h.1) hab) (·.2)
    rw [Subsingleton.elim (fun j => D.pathLp (ψ j)) ![], placed_smul] at hs
    refine ⟨c, placed hD (A b), μ b, s, fun h4 h5 h6 _ _ hi => ?_, placed_smul hD g (A b) ▸ h3, h2,
      hi b hb, hv0, hs, by simp⟩
    exact P.exists_norm_le_of_radius_pos hk hD hγ h4 h5 hc h6 hr (hL.isFirstLift ha)
      (hL.isFirstLift hb) hi
  · obtain ⟨hb', rfl⟩ := hb'
    obtain rfl : m = 0 := hm.elim (fun h => absurd h.2.1 (notMem_unstableClasses hu hu0 hq hb'))
      (·.2)
    rw [Subsingleton.elim (fun j => D.pathLp (ψ j)) ![], placed_smul] at hs
    obtain ⟨a', ha', -, ha''⟩ := ha'
    obtain ⟨b', hb', -, hb''⟩ := hb'
    rw [((hA a).rate_eq hu hu0 hq ha').2] at ha''
    rw [((hA b).rate_eq hu hu0 hq hb').2, ← rate_smul g] at hb''
    obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min ha'' hb'')
    refine ⟨c, placed hD (A b), μ b, s, fun h4 h5 h6 _ _ hi => ?_, placed_smul hD g (A b) ▸ h3, h2,
      hi b hb, hv0, hs, by simp⟩
    refine P.exists_norm_le_of_radius_eq_zero hk hγ h4 h5 hc h6 h0 hr hx (f := 0)
      continuous_const hε ?_ ?_ (fun t => by simp) hi
    · filter_upwards [hr₀.eventually_const_le (hε'.trans_le (min_le_left _ _))] with t ht
      rwa [Pi.zero_apply, add_zero]
    · filter_upwards [hr₁.eventually_const_le (hε'.trans_le (min_le_right _ _))] with t ht
      rwa [Pi.zero_apply, add_zero]
  · obtain ⟨hb', rfl⟩ := hb'
    obtain ⟨-, -, rfl, hψ⟩ := hm.resolve_right fun h => h.1 ⟨ha', hb'⟩
    have h4 : (A b).1.radius = 0 :=
      tendsto_nhds_unique h₁.2.1 (by simp only [h0, tendsto_const_nhds])
    obtain ⟨hκ1, hκ⟩ := hκ b hb' h4
    rw [show (fun j => D.pathLp (ψ j)) = ![D.pathLp (ψ 0)] from
      funext (Fin.forall_fin_one.2 rfl)] at hs
    obtain ⟨f, c₀, hf, hf0, hf1, hc₀, hv, hs'⟩ := HasKernelSign.exists_raised hD hρ hγ h0 h₀ h₁
      ha' hc (hψ 0) hv0 hs h4 (hκ g)
    rw [raised_smul] at hs'
    have h5 := tendsto_normalTerm hγ.2.1 (g • A b).2.1 fun ε hε => h₁.2.2 [] ε hε
    obtain ⟨a', ha', -, ha''⟩ := ha'
    rw [((hA a).rate_eq hu hu0 hq ha').2] at ha''
    obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min ha'' one_pos)
    refine ⟨c₀, raised hD (A b) h4, -(κ b * μ b), (-1) ^ l * (κ b * s), fun h4 h5 h6 _ _ hi => ?_,
      ?_, ?_, hj b ⟨hb, hb'⟩ h4, hv, hs', by
        rw [mul_one, pow_succ]
        linear_combination -((-1) ^ l * μ b * s) * hκ1⟩
    · refine P.exists_norm_le_of_radius_eq_zero hk hγ h4 h5 hc h6 h0 hr hx hf hε ?_ ?_ hc₀ hi
      · filter_upwards [hr₀.eventually_const_le (hε'.trans_le (min_le_left _ _)), hf0] with t ht ht'
        rwa [ht', add_zero]
      · have h7 := hr₁.add_const (1 - rate D.isLocalFrameOn D.field D.perturbation (g • A b).1)
        rw [add_sub_cancel] at h7
        filter_upwards [h7.eventually_const_le (hε'.trans_le (min_le_right _ _)), hf1] with t ht ht'
        rwa [ht']
    · rw [← raised_smul]
      exact (h3.add (h5.const_smul _)).congr' (hf1.mono fun t ht => by rw [hc₀, ht])
    · exact h2.congr' (hf0.mono fun t ht => by rw [hc₀, ht, zero_smul, add_zero])

variable {γ' : ℕ → ℝ → BlownUp D.Slice}
  (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (i n a) (y n) (γ' n))
  (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ) (he : IsPathSign ρ e)
  (hd' : ∀ n, GivesSigns (D := P.datum n) (fun s t =>
    ρ (Sum.map (P.placed n) id s) (Sum.map (P.placed n) id t)) (d' n) (μ' n))
  {d : D.OrientationData} (hAd : ∀ a, (A a).1 = d.representative a)
  (hd : GivesSigns (fun s t => ρ (Sum.map (placed hD) id s) (Sum.map (placed hD) id t)) d μ)

include hγ' h he hd' hAd hd

omit hc in
/-- The signs of rigid trajectories near hills are those of their limits. -/
private theorem isRigidSign_iff_of_isLiftable
    (hT : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 1) :
    ∀ᶠ n in atTop, ∀ t, (P.datum n).IsRigidSign (d' n) (i n a) (y n)
      (unparametrisedOrbit D.isLocalFrameOn D.field (γ' n)) t ↔
        D.IsRigidSign d a b (unparametrisedOrbit D.isLocalFrameOn D.field γ) t := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hγ := hl.isTrajectory
  obtain ⟨c, hc⟩ := exists_forall_isPointTerm hγ h₀ h₁
  obtain ⟨v, hv, hv0⟩ := exists_jet hD hγ h₀ h₁ hc
    (velocity_mem_decayingPaths hu hu0 hq hγ (hD.1 _ (A a).2) (hD.1 _ (g • A b).2) h₀ h₁)
    (pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1)
  obtain ⟨m, ψ, s, hm, hs, h1⟩ := exists_hasKernelSign_rigid hD hγ h₀ h₁ hc hd (hAd a)
    (g := g) (hAd b ▸ rfl) (hasDimension_or hD hL ha hb hy hl hT) hv
  obtain ⟨c₀, S, r, s₀, h2, h3, h4, h5, h6, h7, h8⟩ := exists_controls hk hD hL ha hb hy hl hρ hA h₀
    h₁ hc hκ hi hj (v := ![v]) (Fin.forall_fin_one.2 hv0) hm hs
  refine (Push.eventually_isRigidSign_iff hk hD hγ hc hγ' h h₀ h₁ h2 h3 h4 hρ he (hi a ha) h5 hd' hv
    (h6 0) h7).mono fun n hn t => ?_
  have h9 : r * s₀ = μ b * s := h8.trans
    ((congrArg (· * (μ b * s)) (Even.neg_one_pow (even_two_mul m))).trans (one_mul _))
  rw [hn, h1, mul_assoc, h9, mul_assoc]

omit hc in
/-- The signs of trajectories near hills at zeros of a section are those of their limits. -/
private theorem isCutSign_iff_of_isLiftable
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) (h0 : σ (γ 0) = 0)
    (h0' : ∀ᶠ n in atTop, (P.cut n).1 (γ' n 0) = 0)
    (hT : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ 2) :
    ∀ᶠ n in atTop, ∀ t, (P.datum n).IsCutSign (d' n) (i n a) (y n)
      (gaugeOrbit D.isLocalFrameOn D.field (γ' n)) t (P.cut n) ↔
        D.IsCutSign d a b (gaugeOrbit D.isLocalFrameOn D.field γ) t σ := by
  have hγ := hl.isTrajectory
  obtain ⟨c, hc⟩ := exists_forall_isPointTerm hγ h₀ h₁
  obtain ⟨m, ψ, s, w, v, hm, hw, hp, hs, h1⟩ := exists_hasKernelSign_cut hD hγ h₀ h₁ hc hd (hAd a)
    (g := g) (hAd b ▸ rfl) (hasDimension_or hD hL ha hb hy hl hT) hσ h0
  have hv0 (j : Fin 2) : D.line c (v j) = 0 := by
    obtain ⟨u, hu, hu0⟩ := exists_jet hD hγ h₀ h₁ hc (hw j).1 (hw j).2.1
    rw [← D.spinc.pairs.injective_jetValue (hu.trans (hw j).2.2.symm), hu0]
  obtain ⟨c₀, S, r, s₀, h2, h3, h4, h5, h6, h7, h8⟩ := exists_controls hk hD hL ha hb hy hl hρ hA h₀
    h₁ hc hκ hi hj hv0 hm hs
  refine (Push.eventually_isCutSign_iff hk hD hγ hc hγ' h h₀ h₁ h2 h3 h4 hρ he (hi a ha) h5 hd'
    (fun j => ⟨(hw j).1, (hw j).2.2⟩) hp h6 h7 h0').mono fun n hn t => ?_
  rw [hn, h1, mul_assoc, h8, pow_mul, pow_succ, neg_one_sq, one_mul, mul_left_comm, mul_assoc]

end Signs

/-- **Orientations near hills.**  The critical points of the data with hills can be oriented such
that trajectories have the signs of those to which they tend, for all sections at once. -/
theorem Push.exists_forall_isOriented
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (hk : D.IsHillFor 0 k)
    (d : D.OrientationData) {Q : Set D.BlownUpClass}
    {i j : ∀ n, D.BlownUpClass → (P.datum n).BlownUpClass} (hL : P.IsLiftFamily Q i j) :
    ∃ d' : ∀ n, (P.datum n).OrientationData, ∀ {p' : D.Slice} {σ' : BlownUp D.Slice → ℂ},
      IsGenericSection D.isLocalFrameOn D.field D.perturbation p' σ' →
      ∀ {S : lp (fun _ : ℕ => ℝ) 1 → BlownUp D.Slice → ℂ}
        (hS : IsSectionFamily D.isLocalFrameOn D.field p' S) (h0 : S 0 = σ')
        {κ : ℕ → lp (fun _ : ℕ => ℝ) 1} (hκ : Tendsto κ atTop (𝓝 0))
        (h : ∀ n, IsGenericSection (P.datum n).isLocalFrameOn (P.datum n).field
          (P.datum n).perturbation p' (S (κ n))),
        (P.withSections hS h0 hκ h).IsOriented d d' Q i j := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨ρ, hρ⟩ := D.exists_isLimitLine
  obtain ⟨e, he⟩ := exists_isPathSign hρ
  obtain ⟨μ, hμ, hd⟩ := exists_isGluingSign_point hD d (hρ.isPointLine hD)
  let A (a : D.BlownUpClass) : D.Point := ⟨d.representative a, (d.isOrientation a).1.choose⟩
  have hA (a : D.BlownUpClass) : a.IsRepresentedBy _ _ _ (A a).1 := (d.isOrientation a).1
  have h1 (a : D.BlownUpClass) : ∃ κ : ℤ, κ * κ = 1 ∧ (a ∈ unstableClasses _ _ _ →
      ∀ h0 : (A a).1.radius = 0, ∀ g : D.turns, IsCrossingSign hD ρ (g • A a) h0 κ) := by
    by_cases ha : a ∈ unstableClasses _ _ _
    · obtain ⟨c, hc, h0, hr⟩ := ha
      rw [← ((hc.rate_eq hu hu0 hq (hA a)).1)] at h0
      rw [← ((hc.rate_eq hu hu0 hq (hA a)).2)] at hr
      exact (exists_isCrossingSign hD hρ (A a) h0 hr).imp fun κ hκ => ⟨hκ.1, fun _ _ => hκ.2⟩
    · exact ⟨1, one_mul 1, fun h => (ha h).elim⟩
  choose κ hκ hκ' using h1
  classical
  let S (a : D.BlownUpClass) : D.PlacedTerm :=
    if h0 : (A a).1.radius = 0 then raised hD (A a) h0 else SliceDatum.placed hD (A a)
  have hS (a : D.BlownUpClass) (h0 : (A a).1.radius = 0) : S a = raised hD (A a) h0 := dif_pos h0
  have hr (a : D.BlownUpClass) (ha : a ∈ unstableClasses _ _ _) : (A a).1.radius = 0 := by
    obtain ⟨c, hc, h0, -⟩ := ha
    rw [← ((hc.rate_eq hu hu0 hq (hA a)).1)] at h0
    exact h0
  let Q' : Set (D.BlownUpClass ⊕ D.BlownUpClass) :=
    .inl '' Q ∪ .inr '' (Q ∩ unstableClasses _ _ _)
  have hQ : Q'.Finite :=
    (hL.finite.image _).union ((hL.finite.subset inter_subset_left).image _)
  let l (n : ℕ) : D.BlownUpClass ⊕ D.BlownUpClass → (P.datum n).BlownUpClass :=
    Sum.elim (i n) (j n)
  have hl : ∀ᶠ n in atTop, InjOn (l n) Q' := by
    filter_upwards [hL.eventually_injOn] with n ⟨h2, h3, h4⟩
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) hab
    · exact congrArg _ (h2 ha hb hab)
    · exact (h4 a ha b hb hab).elim
    · exact (h4 b hb a ha hab.symm).elim
    · exact congrArg _ (h3 ha hb hab)
  have hμ' : ∀ t, (Sum.elim μ fun a => -(κ a * μ a) : D.BlownUpClass ⊕ D.BlownUpClass → ℤ) t *
      (Sum.elim μ fun a => -(κ a * μ a) : D.BlownUpClass ⊕ D.BlownUpClass → ℤ) t = 1 := by
    rintro (a | a)
    · exact hμ a
    · simp only [Sum.elim_inr]
      linear_combination κ a * κ a * hμ a + hκ a
  obtain ⟨d', μ', hd', h2⟩ := exists_isPlacedLift (e := e) hρ hQ hl (A := Sum.elim A A)
    (S := Sum.elim (fun a => SliceDatum.placed hD (A a)) S) hμ' <| by
      rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · refine exists_areJoined hk hD he (hL.isFirstLift ha) (hA a) (m := 0)
          (by rw [zero_smul, add_zero]; rfl) ?_
        obtain h3 | h3 := (A a).2.1.2.1.eq_or_lt
        · have h4 := (hD.1 _ (A a).2).rate_ne_zero hu hu0 hq h3.symm
          obtain h5 | h5 := h4.lt_or_gt
          · refine .inr (.inr ⟨h3.symm, by rwa [add_zero], if_neg fun h => ?_⟩)
            exact notMem_unstableClasses hu hu0 hq h ⟨_, hA a, h3.symm, h5⟩
          · exact .inr (.inl ⟨h3.symm, by rwa [add_zero], if_pos ⟨_, hA a, h3.symm, h5⟩⟩)
        · refine .inl ⟨h3, rfl, ?_⟩
          split_ifs
          · exact fun x hx => (by norm_num : (0 : ℝ) < 1 / 4).trans hx.1
          · exact fun x hx => (by norm_num : (0 : ℝ) < 1 / 2).trans hx
      · have h3 := hr a ha.2
        exact exists_areJoined hk hD he (hL.isSecondLift ha).2 (hA a)
          (m := 1 - rate D.isLocalFrameOn D.field D.perturbation (A a).1)
            (congrArg (fun s : D.PlacedTerm => s.1.2) (hS a h3)) (.inr (.inl ⟨h3, by simp, rfl⟩))
  have hi (a : D.BlownUpClass) (ha : a ∈ Q) := h2 (.inl a) (.inl ⟨a, ha, rfl⟩)
  have hj (a : D.BlownUpClass) (ha : a ∈ Q ∩ unstableClasses _ _ _) (h0 : (A a).1.radius = 0) :
      P.IsPlacedLift e d' μ' (fun n => j n a) (A a) (raised hD (A a) h0) (-(κ a * μ a)) :=
    hS a h0 ▸ h2 (.inr a) (.inr ⟨a, ha, rfl⟩)
  have hk' {a : D.BlownUpClass} (ha : a ∈ unstableClasses _ _ _) (h0 : (A a).1.radius = 0) :=
    And.intro (hκ a) (hκ' a ha h0)
  have hg {γ : ℝ → BlownUp D.Slice} {f : D.Slice → ℂ} (hf : f ∈ gaugeGroup D.Slice) :
      gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field
        (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field f) =
          gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field γ :=
    gaugeOrbit_eq hu0 ⟨f, hf, rfl⟩
  have hg' {γ' γ} (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ) {f : D.Slice → ℂ}
      (hf : f ∈ gaugeGroup D.Slice) : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ'
        fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field f :=
    h.of_mem_gaugeOrbit hu0 (by rw [hg hf]; exact mem_gaugeOrbit_self hu0 γ)
  have hg'' {γ : ℝ → BlownUp D.Slice} {f : D.Slice → ℂ} (hf : f ∈ gaugeGroup D.Slice) :
      unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
        (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field f) =
          unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field γ :=
    unparametrisedOrbit_eq hu0 ⟨0, f, hf, by simp only [add_zero]⟩
  have hT' {x y} {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} {T : Set (ℝ → Tangent D.Slice)}
      (hl : P.IsLiftable x y a b γ T) {n : ℕ}
      (hT : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ n) {f : D.Slice → ℂ}
      (hf : f ∈ gaugeGroup D.Slice) : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T
        (fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field f) n := by
    refine hT.gauge hu hu0 hq hf hl.isTrajectory fun h v hv => ?_
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hl.cases
    · exact mem_univ _
    · exact hv
  refine ⟨d', fun {p' σ'} hσ {S} hS hS0 {κ'} hκS hP => ?_⟩
  set P' := P.withSections hS hS0 hκS hP
  have hL' : P'.IsLiftFamily Q i j := hL.withSections hS hS0 hκS hP
  refine ⟨fun {a b y γ γ' T} ha hb hy hl hT h hγ' => ?_,
    fun {a b y γ γ' T} ha hb hy hl hT h0 h hγ' => ?_, fun {a c γ'} ha hc h hγ' => ?_⟩
  · have hl : P.IsLiftable (fun n => i n a) y a b γ T := ⟨hl.isTrajectory, hl.cases⟩
    obtain ⟨f, hf, g, h₀, h₁⟩ := exists_gauge hl.isTrajectory (hA a) (hA b)
    have h3 := isRigidSign_iff_of_isLiftable hk hD hL ha hb hy (isLiftable_gauge hl hf) hρ hA h₀ h₁
      (fun a => hk') hi hj hγ' (hg' h hf) he hd' (d := d) (fun _ => rfl) hd (hT' hl hT hf)
    rwa [hg'' hf] at h3
  · have hl₀ : P.IsLiftable (fun n => i n a) y a b γ T := ⟨hl.isTrajectory, hl.cases⟩
    obtain ⟨f, hf, g, h₀, h₁⟩ := exists_gauge hl.isTrajectory (hA a) (hA b)
    have h3 := isCutSign_iff_of_isLiftable (P := P') hk hD hL' ha hb hy (isLiftable_gauge hl hf) hρ
      hA h₀ h₁ (fun a => hk') hi hj (hγ'.mono fun n hn => hn.1) (hg' h hf) he hd' (d := d)
        (fun _ => rfl) hd hσ ((hσ.1.1 _ _ hf (hl.isTrajectory.2.1 0).1).trans
          (mul_eq_zero_of_right _ h0)) (hγ'.mono fun n hn => hn.2) (hT' hl₀ hT hf)
    rwa [hg hf] at h3
  · have h3 := hr a ha.2
    obtain ⟨f, hf, hc'⟩ := hc.areGaugeEquivalent hu0 (hA a)
    have h6 : IsCrossingSign hD ρ (A a) h3 (κ a) := by
      have h7 : ∀ (x : D.Point) (_ : x = A a) (h0 : x.1.radius = 0),
          IsCrossingSign hD ρ x h0 (κ a) → IsCrossingSign hD ρ (A a) h3 (κ a) := by
        rintro x rfl h0 h
        exact @h
      exact @h7 ((1 : D.turns) • A a) (one_smul _ _) _ (@hκ' a ha.2 h3 1)
    have h4 := Push.eventually_isRigidSign_iff_of_crossing hk hD hγ' (hL.isFirstLift ha.1)
      (hL.isSecondLift ha) h3 (hA a) (hc' ▸ hg' h hf) hρ he h6 (hi a ha.1) (hj a ha h3) hd'
    have h5 : -(μ a * -(κ a * μ a) * κ a) = 1 := by
      linear_combination κ a * κ a * hμ a + hκ a
    rwa [Sum.elim_inl, h5] at h4

/-- **Orientations near hills** for the given sections. -/
theorem Push.exists_isOriented
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) (hk : D.IsHillFor 0 k)
    (d : D.OrientationData) {Q : Set D.BlownUpClass}
    {i j : ∀ n, D.BlownUpClass → (P.datum n).BlownUpClass} (hL : P.IsLiftFamily Q i j) :
    ∃ d' : ∀ n, (P.datum n).OrientationData, P.IsOriented d d' Q i j :=
  (Push.exists_forall_isOriented hD hk d hL).imp fun _ h =>
    h hσ P.isSectionFamily P.sections_zero P.tendsto_parameter P.isGenericSection

end FurtherProofs.MonopoleKnot.SliceDatum

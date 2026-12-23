/-
The critical classes near small hills are lifts of the classes of the datum without hills.
-/
import Canon.Lemmas.MonopoleFloer.Push.HillPoints
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Lifts of critical classes

When the hills are small, all critical points on and beyond their inner slopes are lifts of critical
points of the datum without hills: one for each class in a finite set, and one more for the unstable
ones.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_isLiftFamily`: the lifts.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {C K : ℝ}
  (hk : IsHillProfile k C K) (P : D.Push p σ k)
include hk

/-- Hills keep the critical points on the boundary and outside of them. -/
theorem isCriticalPoint_hill_iff {n : ℕ} {c : BlownUp D.Slice}
    (h : c.radius = 0 ∨ P.radius n ≤ c.radius) :
    IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) c ↔
      IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c :=
  P.isPush.isCriticalPoint_iff D.contMDiff_field D.field_ne_zero D.isTame hk h

/-- Hills which do not reach the irreducible critical points keep all critical points. -/
theorem isCriticalPoint_hill {c : BlownUp D.Slice}
    (h : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c) (n : ℕ) :
    IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) c :=
  (P.isCriticalPoint_hill_iff hk (h.1.2.1.eq_or_lt.imp Eq.symm (P.radius_le n c h))).2 h

/-- Sequences of critical points have classes. -/
theorem exists_isRepresentedBy (a : D.BlownUpClass) {c : ℕ → BlownUp D.Slice}
    (h : ∀ᶠ n in atTop, IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) (c n)) :
    ∃ x : ∀ n, (P.datum n).BlownUpClass, ∀ᶠ n in atTop, (x n).IsRepresentedBy _ _ _ (c n) := by
  have h1 (n : ℕ) : ∃ x : (P.datum n).BlownUpClass,
      IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) (c n) →
        x.IsRepresentedBy _ _ _ (c n) := by
    by_cases hn : IsCriticalPoint D.isLocalFrameOn D.field (P.hill n) (c n)
    · exact ⟨Quot.mk _ ⟨c n, (P.isCriticalPoint_iff n _).2 hn⟩, fun _ => ⟨_, rfl⟩⟩
    obtain ⟨⟨c₀, h₀⟩, -⟩ := Quot.exists_rep a
    exact ⟨Quot.mk _ ⟨c₀, (P.isCriticalPoint_iff n c₀).2 (P.isCriticalPoint_hill hk h₀ n)⟩,
      fun h => absurd h hn⟩
  choose x hx using h1
  exact ⟨x, h.mono hx⟩

variable (k) in
/-- The classes `x n` contain the critical points near hills which tend to points of the class `a`,
if the squares of their radii tend to numbers in `J` on the scale of the hills. -/
private def Collects (x : ∀ n, (P.datum n).BlownUpClass) (a : D.BlownUpClass) (J : Set ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ) (d : ℕ → BlownUp D.Slice) (c : BlownUp D.Slice), StrictMono φ →
    (∀ m, IsCriticalPoint D.isLocalFrameOn D.field (P.hill (φ m)) (d m)) →
    a.IsRepresentedBy _ _ _ c → TendsToPair D.frame d c → (c.radius = 0 → ∃ s ∈ J,
      k s = -rate D.isLocalFrameOn D.field D.perturbation c ∧
        Tendsto (fun m => (d m).radius ^ 2 / P.radius (φ m) ^ 2) atTop (𝓝 s)) →
    ∀ᶠ m in atTop, (x (φ m)).IsRepresentedBy _ _ _ (d m)

variable (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a : D.BlownUpClass} {c₀ : BlownUp D.Slice} (h₀ : a.IsRepresentedBy _ _ _ c₀)
include ha h₀

/-- Irreducible classes have lifts. -/
private theorem exists_collects_of_pos (hr : 0 < c₀.radius) (J : Set ℝ) :
    ∃ x, P.IsLiftIn (Ioi (1 / 2)) x a ∧ P.Collects k x a J := by
  obtain ⟨x, hx⟩ := P.exists_isRepresentedBy hk a (.of_forall (P.isCriticalPoint_hill hk h₀.1))
  have hδ := P.isPush.tendsto
  refine ⟨x, ⟨fun _ => c₀, c₀, h₀, tendsToPair_const (he := D.isLocalFrameOn) h₀.1.1.1, hx.and ?_⟩,
    fun φ d c hφ hd hc h _ => ?_⟩
  · filter_upwards [hδ.eventually_lt_const hr] with n hn
    have h2 := pow_pos (P.isPush.pos n) 2
    rw [mem_Ioi, lt_div_iff₀ h2]
    nlinarith [P.isPush.pos n]
  · have hr' := (h₀.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc).1
    have h2 : ∀ᶠ m in atTop, IsCriticalPoint D.isLocalFrameOn D.field D.perturbation (d m) := by
      filter_upwards [((hδ.comp hφ.tendsto_atTop).sub h.tendsto_radius).eventually_lt_const
        (show 0 - c.radius < 0 from sub_neg.2 (hr.trans_le hr'.ge))] with m hm
      exact (P.isCriticalPoint_hill_iff hk (.inr (sub_neg.1 hm).le)).1 (hd m)
    filter_upwards [h.eventually_isRepresentedBy D.contMDiff_field D.field_ne_zero D.isTame ha.1
      (hr'.symm ▸ hr) hc h2, hφ.tendsto_atTop.eventually hx] with m h3 h4
    obtain ⟨g, hg, h5⟩ := h₀.areGaugeEquivalent D.field_ne_zero h3
    exact h5 ▸ h4.gauge D.contMDiff_field D.field_ne_zero (P.isTame _) hg

/-- Classes on the boundary have lifts. -/
private theorem exists_collects_of_eq (hr : c₀.radius = 0) {J : Set ℝ} (hJ : IsOpen J)
    (hJ' : J ⊆ Ioo 0 1 \ {1 / 2}) (hinj : InjOn k J)
    (hs : -rate D.isLocalFrameOn D.field D.perturbation c₀ ∈ k '' J) :
    ∃ x, P.IsLiftIn J x a ∧ P.Collects k x a J := by
  obtain ⟨s, hs, hks⟩ := hs
  obtain ⟨c, hc, -, -⟩ := exists_isLift D.contMDiff_field D.field_ne_zero D.isTame ha.1 hk
    P.isPush h₀.1 hr (hJ' hs).1 (hJ' hs).2 hks
  obtain ⟨x, hx⟩ := P.exists_isRepresentedBy hk a hc.eventually_isCriticalPoint
  refine ⟨x, ⟨c, c₀, h₀, hc.tendsToPair, hx.and (hc.tendsto_div.eventually (hJ.mem_nhds hs))⟩,
    fun φ d c' hφ hd hc' h h' => ?_⟩
  obtain ⟨hr', hΛ⟩ := h₀.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc'
  obtain ⟨s', hs', hks', hlim⟩ := h' (hr'.trans hr)
  obtain rfl : s' = s := hinj hs' hs (by rw [hks', hks, hΛ])
  obtain ⟨g, hg, rfl⟩ := h₀.areGaugeEquivalent D.field_ne_zero hc'
  filter_upwards [((hc.comp hφ).gauge D.contMDiff_field D.field_ne_zero D.isTame hk
    (P.isPush.comp hφ) h₀.1.1.1 hg).eventually_areGaugeEquivalent D.contMDiff_field D.field_ne_zero
      D.isTame ha.1 hk (P.isPush.comp hφ) hc'.1 (hr'.trans hr) (hJ' hs).1 (hJ' hs).2 hks'
      ⟨.of_forall hd, h, hlim⟩,
    hφ.tendsto_atTop.eventually hx] with m h3 h4
  obtain ⟨g', hg', h5⟩ := h3
  exact h5 ▸ (h4.gauge D.contMDiff_field D.field_ne_zero (P.isTame _) hg).gauge D.contMDiff_field
    D.field_ne_zero (P.isTame _) hg'

omit hk ha h₀ in
variable {P} in
/-- Lifts with radii in a larger set. -/
theorem IsLiftIn.mono {I J : Set ℝ} {x : ∀ n, (P.datum n).BlownUpClass} (h : P.IsLiftIn I x a)
    (hIJ : I ⊆ J) : P.IsLiftIn J x a :=
  let ⟨c, c₀, h₀, hc, h⟩ := h
  ⟨c, c₀, h₀, hc, h.mono fun _ hn => ⟨hn.1, hIJ hn.2⟩⟩

omit hk ha h₀ in
variable {P} in
/-- Lifts of different classes are different, and so are lifts on different slopes. -/
theorem IsLiftIn.eventually_ne {I J : Set ℝ} {x y : ∀ n, (P.datum n).BlownUpClass}
    {b : D.BlownUpClass} (hx : P.IsLiftIn I x a) (hy : P.IsLiftIn J y b)
    (h : a = b → Disjoint I J) : ∀ᶠ n in atTop, x n ≠ y n := by
  obtain ⟨c, c₀, h₀, hc, hx⟩ := hx
  obtain ⟨d, d₀, h₀', hd, hy⟩ := hy
  by_contra hf
  simp only [not_eventually, not_not] at hf
  have hf := hf.and_eventually (hx.and hy)
  obtain ⟨g, hg, h2⟩ := hc.areGaugeEquivalent D.contMDiff_field D.field_ne_zero hd h₀.1.1.1
    h₀'.1.1.1 (hf.mono fun n ⟨h1, h2, h3⟩ =>
      ⟨h2.1.1.1.1, h2.1.areGaugeEquivalent D.field_ne_zero (h1 ▸ h3.1)⟩)
  obtain ⟨n, h3, h4, h5⟩ := hf.exists
  have hr := (h4.1.rate_eq D.contMDiff_field D.field_ne_zero (P.isTame n) (h3 ▸ h5.1)).1
  exact disjoint_left.1 (h ((h2 ▸ h₀.gauge D.contMDiff_field D.field_ne_zero D.isTame hg).unique
    h₀')) h4.2 (hr ▸ h5.2)

omit hk h₀ in
include ha in
/-- **Lifts**: finitely many classes have lifts, and near small hills there are no other classes on
and beyond the inner slope. -/
theorem exists_isLiftFamily (hk : D.IsHillFor 0 k) : ∃ Q i j, P.IsLiftFamily Q i j ∧
    (∀ a, a ∈ Q ↔ ∃ c, a.IsRepresentedBy _ _ _ c ∧ (c.radius = 0 →
      rate D.isLocalFrameOn D.field D.perturbation c ∈ Ioo (-k (1 / 2)) (-k (1 / 4)))) ∧
    ∀ᶠ n in atTop, ∀ x : (P.datum n).BlownUpClass,
      (∃ c, x.IsRepresentedBy _ _ _ c ∧ P.radius n / 2 ≤ c.radius) →
        x ∈ i n '' Q ∪ j n '' (Q ∩ unstableClasses _ _ _) := by
  obtain ⟨C, K, hC, -, hk'⟩ := hk.exists_isHillProfile
  set Q : Set D.BlownUpClass := {a | ∃ c, a.IsRepresentedBy _ _ _ c ∧ (c.radius = 0 →
    rate D.isLocalFrameOn D.field D.perturbation c ∈ Ioo (-k (1 / 2)) (-k (1 / 4)))} with hQ
  have hrate {a : D.BlownUpClass} {c c' : BlownUp D.Slice} (h : a.IsRepresentedBy _ _ _ c)
      (h' : a.IsRepresentedBy _ _ _ c') :=
    h.rate_eq D.contMDiff_field D.field_ne_zero D.isTame h'
  have hfin : Q.Finite := by
    refine (finite_criticalClass D.contMDiff_field D.field_ne_zero D.isTame ha.1
      (max |k (1 / 2)| |k (1 / 4)|)).subset ?_
    rintro a ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rcases hc.1.1.2.1.eq_or_lt with h0 | h0
    · obtain ⟨h1, h2⟩ := h h0.symm
      exact abs_le.2 ⟨by linarith [le_max_left |k (1 / 2)| |k (1 / 4)|, le_abs_self (k (1 / 2))],
        by linarith [le_max_right |k (1 / 2)| |k (1 / 4)|, neg_le_abs (k (1 / 4))]⟩
    · have h1 : rate D.isLocalFrameOn D.field D.perturbation c * c.radius = 0 :=
        congrArg (fun v => v.2.1) hc.1.2
      rw [(mul_eq_zero.1 h1).resolve_right h0.ne', abs_zero]
      exact (abs_nonneg _).trans (le_max_left _ _)
  have hs1 : Ioo (k (1 / 4)) (k (1 / 2)) ⊆ k '' Ioo (1 / 4) (1 / 2) :=
    intermediate_value_Ioo (by norm_num) hk'.contDiff.continuous.continuousOn
  have hs2 : Ioo 0 (k (1 / 2)) ⊆ k '' Ioo (1 / 2) 1 := hk'.eq_zero 1 le_rfl ▸
    intermediate_value_Ioo' (by norm_num) hk'.contDiff.continuous.continuousOn
  have hJ1 : Ioo (1 / 4) (1 / 2) ⊆ Ioo (0 : ℝ) 1 \ {1 / 2} := fun s hs =>
    ⟨⟨lt_of_le_of_lt (by norm_num) hs.1, hs.2.trans_le (by norm_num)⟩, hs.2.ne⟩
  have hJ2 : Ioo (1 / 2) 1 ⊆ Ioo (0 : ℝ) 1 \ {1 / 2} := fun s hs =>
    ⟨⟨lt_of_le_of_lt (by norm_num) hs.1, hs.2⟩, hs.1.ne'⟩
  have h1 : InjOn k (Ioo (1 / 4) (1 / 2)) := hk'.strictMonoOn.injOn.mono fun s hs => hs.2.le
  have h2 : InjOn k (Ioo (1 / 2) 1) := hk'.strictAntiOn.injOn.mono Ioo_subset_Icc_self
  have hSU {a : D.BlownUpClass} (h : a ∈ stableClasses _ _ _) (h' : a ∈ unstableClasses _ _ _) :
      False :=
    let ⟨_, hc, _, hΛ⟩ := h
    let ⟨_, hc', _, hΛ'⟩ := h'
    hΛ.not_gt ((hrate hc' hc).2.trans_lt hΛ')
  have hne (a : D.BlownUpClass) : ∃ x : ∀ n, (P.datum n).BlownUpClass, True := by
    obtain ⟨⟨c₀, h₀⟩, -⟩ := Quot.exists_rep a
    exact (P.exists_isRepresentedBy hk' a (.of_forall (P.isCriticalPoint_hill hk' h₀))).imp
      fun _ _ => trivial
  -- first lifts
  have hi (a : D.BlownUpClass) : ∃ x, a ∈ Q → P.IsFirstLift x a ∧ (a ∈ stableClasses _ _ _ →
      P.Collects k x a (Ioo (1 / 4) (1 / 2))) ∧ (a ∉ stableClasses _ _ _ →
        P.Collects k x a (Ioo (1 / 2) 1)) := by
    by_cases haQ : a ∈ Q
    · obtain ⟨c, hc, h⟩ := haQ
      rcases hc.1.1.2.1.eq_or_lt with h0 | h0
      · obtain ⟨h3, h4⟩ := h h0.symm
        rcases ((ha.1 c hc.1).rate_ne_zero D.contMDiff_field D.field_ne_zero D.isTame
          h0.symm).lt_or_gt with h5 | h5
        · obtain ⟨x, hx, hx'⟩ := P.exists_collects_of_eq hk' ha hc h0.symm isOpen_Ioo hJ2 h2
            (hs2 ⟨neg_pos.2 h5, neg_lt.2 h3⟩)
          have h6 : a ∉ stableClasses _ _ _ := (hSU · ⟨c, hc, h0.symm, h5⟩)
          exact ⟨x, fun _ => ⟨by rw [IsFirstLift, if_neg h6]; exact hx.mono Ioo_subset_Ioi_self,
            fun h => absurd h h6, fun _ => hx'⟩⟩
        · obtain ⟨x, hx, hx'⟩ := P.exists_collects_of_eq hk' ha hc h0.symm isOpen_Ioo hJ1 h1
            (hs1 ⟨lt_neg.2 h4, neg_lt.2 h3⟩)
          have h6 : a ∈ stableClasses _ _ _ := ⟨c, hc, h0.symm, h5⟩
          exact ⟨x, fun _ => ⟨by rwa [IsFirstLift, if_pos h6], fun _ => hx', fun h => absurd h6 h⟩⟩
      · obtain ⟨x, hx, hx'⟩ := P.exists_collects_of_pos hk' ha hc h0 (Ioo (1 / 2) 1)
        have h3 : a ∉ stableClasses _ _ _ := fun ⟨c', hc', hr', _⟩ =>
          h0.ne' ((hrate hc' hc).1.trans hr')
        exact ⟨x, fun _ => ⟨by rwa [IsFirstLift, if_neg h3], fun h => absurd h h3, fun _ => hx'⟩⟩
    · obtain ⟨x, -⟩ := hne a
      exact ⟨x, fun h => absurd h haQ⟩
  -- second lifts
  have hj (a : D.BlownUpClass) : ∃ x, a ∈ Q ∩ unstableClasses _ _ _ → P.IsSecondLift x a ∧
      P.Collects k x a (Ioo (1 / 4) (1 / 2)) := by
    by_cases haQ : a ∈ Q ∩ unstableClasses _ _ _
    · obtain ⟨⟨c, hc, h⟩, c', hc', hr, hΛ⟩ := id haQ
      have h0 : c.radius = 0 := (hrate hc' hc).1.trans hr
      obtain ⟨h3, h4⟩ := h h0
      obtain ⟨x, hx, hx'⟩ := P.exists_collects_of_eq hk' ha hc h0 isOpen_Ioo hJ1 h1
        (hs1 ⟨lt_neg.2 h4, neg_lt.2 h3⟩)
      exact ⟨x, fun _ => ⟨⟨haQ.2, hx⟩, hx'⟩⟩
    · obtain ⟨x, -⟩ := hne a
      exact ⟨x, fun h => absurd h haQ⟩
  choose i hi using hi
  choose j hj using hj
  refine ⟨Q, fun n a => i a n, fun n a => j a n,
    ⟨hfin, fun ha => (hi _ ha).1, fun ha => (hj _ ha).1, ?_⟩, fun _ => .rfl, ?_⟩
  · have h3 : ∀ᶠ n in atTop, ∀ a ∈ Q, ∀ b ∈ Q, i a n = i b n → a = b :=
      hfin.eventually_all.2 fun a ha => hfin.eventually_all.2 fun b hb => by
        by_cases hab : a = b
        · exact .of_forall fun _ _ => hab
        · exact (IsLiftIn.eventually_ne (hi a ha).1 (hi b hb).1 (absurd · hab)).mono
            fun n h h' => absurd h' h
    have h4 : ∀ᶠ n in atTop, ∀ a ∈ Q ∩ unstableClasses _ _ _, ∀ b ∈ Q ∩ unstableClasses _ _ _,
        j a n = j b n → a = b :=
      (hfin.inter_of_left _).eventually_all.2 fun a ha =>
        (hfin.inter_of_left _).eventually_all.2 fun b hb => by
          by_cases hab : a = b
          · exact .of_forall fun _ _ => hab
          · exact (IsLiftIn.eventually_ne (hj a ha).1.2 (hj b hb).1.2 (absurd · hab)).mono
              fun n h h' => absurd h' h
    have h5 : ∀ᶠ n in atTop, ∀ a ∈ Q, ∀ b ∈ Q ∩ unstableClasses _ _ _, i a n ≠ j b n :=
      hfin.eventually_all.2 fun a ha => (hfin.inter_of_left _).eventually_all.2 fun b hb => by
        refine IsLiftIn.eventually_ne (hi a ha).1 (hj b hb).1.2 ?_
        rintro rfl
        rw [if_neg fun h => hSU h hb.2]
        exact disjoint_left.2 fun s hs hs' => hs'.2.not_gt hs
    filter_upwards [h3, h4, h5] with n h3 h4 h5
    exact ⟨fun a ha b hb h => h3 a ha b hb h, fun a ha b hb h => h4 a ha b hb h, h5⟩
  · by_contra hf
    simp only [not_eventually, not_forall] at hf
    obtain ⟨φ, hφ, hf⟩ := extraction_of_frequently_atTop hf
    choose x hx hxn using hf
    choose c hc hr using hx
    obtain ⟨ψ, hψ, g, hg, c₀, h₀, hlim, hs⟩ := exists_tendsToPair_of_isCriticalPoint
      D.contMDiff_field D.field_ne_zero D.isTame ha.1 hk' (P.isPush.comp hφ)
      (fun m => (P.isCriticalPoint_iff _ _).1 (hc m).1)
      fun m => (half_pos (P.isPush.pos _)).trans_le (hr m)
    have hd (m : ℕ) := (hc (ψ m)).gauge D.contMDiff_field D.field_ne_zero (P.isTame _) (hg m)
    have key {y : ∀ n, (P.datum n).BlownUpClass} {J : Set ℝ}
        (h : P.Collects k y (Quot.mk _ ⟨c₀, h₀⟩) J) (h' : c₀.radius = 0 → ∃ s ∈ J,
          k s = -rate D.isLocalFrameOn D.field D.perturbation c₀ ∧ Tendsto (fun m =>
            (c (ψ m)).radius ^ 2 / P.radius (φ (ψ m)) ^ 2) atTop (𝓝 s)) :
        ∃ m, x (ψ m) = y (φ (ψ m)) := by
      obtain ⟨m, hm⟩ := (h (φ ∘ ψ) _ c₀ (hφ.comp hψ) (fun m => (P.isCriticalPoint_iff _ _).1
        (hd m).1) ⟨h₀, rfl⟩ hlim h').exists
      exact ⟨m, (hd m).unique hm⟩
    have ha₀ : MonopoleFloer.CriticalClass.IsRepresentedBy _ _ _ (Quot.mk _ ⟨c₀, h₀⟩) c₀ :=
      ⟨h₀, rfl⟩
    rcases h₀.1.2.1.eq_or_lt with h0 | h0
    · obtain ⟨s, hs, hks, hlim'⟩ := hs.resolve_left h0.not_lt
      have hne (r : ℝ) (h : r ∈ ({0, 1 / 4, 1 / 2} : Set ℝ)) : s ≠ r := fun h' =>
        hk.rate_ne c₀ h₀ h0.symm r h (by rw [← h', hks, neg_neg])
      have hs1 : 1 / 4 < s := by
        refine (ge_of_tendsto' hlim' fun m => ?_).lt_of_ne' (hne _ (by simp))
        have h1 := P.isPush.pos (φ (ψ m))
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hr (ψ m)]
      rcases (hne (1 / 2) (by simp)).lt_or_gt with h3 | h3
      · have h4 := hk'.strictMonoOn (by norm_num : (1 / 4 : ℝ) ∈ Iic (1 / 2)) h3.le hs1
        have h5 := hk'.strictMonoOn h3.le self_mem_Iic h3
        have h6 : Quot.mk _ ⟨c₀, h₀⟩ ∈ Q := ⟨c₀, ha₀, fun _ =>
            ⟨neg_lt.2 (hks.symm.trans_lt h5), lt_neg.2
            (h4.trans_eq hks)⟩⟩
        rcases ((ha.1 c₀ h₀).rate_ne_zero D.contMDiff_field D.field_ne_zero D.isTame
          h0.symm).lt_or_gt with h7 | h7
        · have h8 := (⟨h6, c₀, ha₀, h0.symm, h7⟩ : Quot.mk _ ⟨c₀, h₀⟩ ∈ Q ∩ unstableClasses _ _ _)
          obtain ⟨m, hm⟩ := key (hj _ h8).2 fun _ => ⟨s, ⟨hs1, h3⟩, hks, hlim'⟩
          exact hxn _ (.inr ⟨_, h8, hm.symm⟩)
        · obtain ⟨m, hm⟩ := key ((hi _ h6).2.1 ⟨c₀, ha₀, h0.symm, h7⟩) fun _ =>
            ⟨s, ⟨hs1, h3⟩, hks, hlim'⟩
          exact hxn _ (.inl ⟨_, h6, hm.symm⟩)
      · have h4 := hk'.strictAntiOn ⟨h3.le, hs.2.le⟩ (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1) hs.2
        have h5 := hk'.strictAntiOn (by norm_num : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1) ⟨h3.le, hs.2.le⟩ h3
        rw [hk'.eq_zero 1 le_rfl] at h4
        have h6 : Quot.mk _ ⟨c₀, h₀⟩ ∈ Q :=
          ⟨c₀, ha₀, fun _ => ⟨neg_lt.2 (hks.symm.trans_lt h5), by linarith [hk'.apply_quarter]⟩⟩
        obtain ⟨m, hm⟩ := key ((hi _ h6).2.2 (hSU · ⟨c₀, ha₀, h0.symm, by linarith⟩)) fun _ =>
          ⟨s, ⟨h3, hs.2⟩, hks, hlim'⟩
        exact hxn _ (.inl ⟨_, h6, hm.symm⟩)
    · have h6 : Quot.mk _ ⟨c₀, h₀⟩ ∈ Q := ⟨c₀, ha₀, fun h => absurd h h0.ne'⟩
      obtain ⟨m, hm⟩ := key ((hi _ h6).2.2 fun ⟨c', hc', hr', _⟩ =>
        h0.ne' ((hrate hc' ha₀).1.trans hr')) fun h => absurd h h0.ne'
      exact hxn _ (.inl ⟨_, h6, hm.symm⟩)

end FurtherProofs.MonopoleKnot.SliceDatum.Push

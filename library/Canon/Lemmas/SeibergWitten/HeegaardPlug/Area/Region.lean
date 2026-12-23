/-
Real periodic domains of an admissible diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Rational

/-!
# Real periodic domains

* `SeibergWitten.HeegaardPlug.IsBalancedAt`: the corner condition at a crossing.
* `SeibergWitten.HeegaardPlug.eq_zero_of_isAdmissibleDiagram`: an admissible diagram has no periodic
  domain with nonnegative real multiplicities but zero.
-/

open Filter Set Topology HeegaardFloer FloerAnalysis Metric

namespace SeibergWitten.HeegaardPlug

/-- The chart `Ψ` is the crossing of the two axes for the closed sets `A`, `B`, and the sums of
the values of `φ` at the middles of opposite quarters agree. -/
structure IsBalancedAt {X R : Type*} [TopologicalSpace X] [Add R] (A B : Set X) (φ : X → R)
    (Ψ : OpenPartialHomeomorph X ℂ) : Prop where
  /-- The values fill the unit disc. -/
  target_eq : Ψ.target = ball 0 1
  /-- The two sets are the axes. -/
  axes : ∀ x ∈ Ψ.source, (x ∈ A ↔ (Ψ x).im = 0) ∧ (x ∈ B ↔ (Ψ x).re = 0)
  /-- The two pairs of opposite quarters have the same sum. -/
  add_eq : φ (Ψ.symm ⟨1 / 4, 1 / 4⟩) + φ (Ψ.symm ⟨-1 / 4, -1 / 4⟩) =
    φ (Ψ.symm ⟨1 / 4, -1 / 4⟩) + φ (Ψ.symm ⟨-1 / 4, 1 / 4⟩)

variable {X : Type*} [TopologicalSpace X] {A B b : Set X} {φ : X → ℤ}

/-- A function that is constant on a quarter of a crossing chart. -/
theorem IsBalancedAt.eq_of_quarter {Ψ : OpenPartialHomeomorph X ℂ} (h : IsBalancedAt A B φ Ψ)
    (hφ : ContinuousOn φ (A ∪ B)ᶜ) {x : X} (hx : x ∈ Ψ.source) {w : ℂ} (hw : ‖w‖ < 1)
    (hre : 0 < (Ψ x).re * w.re) (him : 0 < (Ψ x).im * w.im) : φ x = φ (Ψ.symm w) := by
  set Q : Set ℂ := ball 0 1 ∩ ({v | 0 < v.re * w.re} ∩ {v | 0 < v.im * w.im})
  have hQ : Convex ℝ Q := by
    refine (convex_ball _ _).inter (Convex.inter ?_ ?_)
    · exact convex_halfSpace_gt (f := fun v : ℂ => v.re * w.re)
        ⟨fun a b => by simp [add_mul], fun a b => by simp [mul_assoc]⟩ 0
    · exact convex_halfSpace_gt (f := fun v : ℂ => v.im * w.im)
        ⟨fun a b => by simp [add_mul], fun a b => by simp [mul_assoc]⟩ 0
  have hsub : Ψ.symm '' Q ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hm
    have hvt : v ∈ Ψ.target := h.target_eq ▸ hv.1
    have ha := h.axes _ (Ψ.map_target hvt)
    rw [Ψ.right_inv hvt] at ha
    rcases hm with hm | hm
    · have h1 : 0 < v.im * w.im := hv.2.2
      rw [ha.1.1 hm, zero_mul] at h1
      exact h1.false
    · have h1 : 0 < v.re * w.re := hv.2.1
      rw [ha.2.1 hm, zero_mul] at h1
      exact h1.false
  have hx' : x ∈ Ψ.symm '' Q :=
    ⟨Ψ x, ⟨h.target_eq ▸ Ψ.map_source hx, hre, him⟩, Ψ.left_inv hx⟩
  refine eq_of_continuousOn_of_isPreconnected hφ (hQ.isPreconnected.image _
    (Ψ.continuousOn_symm.mono fun v hv => h.target_eq ▸ hv.1)) hsub hx' (mem_image_of_mem _
      ⟨by simpa using hw, ?_, ?_⟩)
  · exact mul_self_pos.2 (right_ne_zero_of_mul hre.ne')
  · exact mul_self_pos.2 (right_ne_zero_of_mul him.ne')

/-- A function that is continuous off two closed sets, vanishes on `b` and is balanced at every
crossing is a periodic domain. -/
theorem isPeriodicDomain_of_isBalancedAt (hA : IsClosed A) (hB : IsClosed B)
    (hφ : ContinuousOn φ (A ∪ B)ᶜ) (hb : ∀ y ∈ b, φ y = 0)
    (h : ∀ p ∈ A ∩ B, ∃ Ψ, p ∈ Ψ.source ∧ IsBalancedAt A B φ Ψ) :
    Manifold3.IsPeriodicDomain univ A B b φ := by
  refine isPeriodicDomain_of_isSplit (fun p => ?_) hb
  by_cases hpA : p ∈ A
  swap
  · exact ⟨_, hA.isOpen_compl, hpA, fun _ => 0, φ, continuousOn_const,
      hφ.mono fun x hx => not_or.2 ⟨hx.1, hx.2⟩, fun x _ => (zero_add _).symm⟩
  by_cases hpB : p ∈ B
  swap
  · exact ⟨_, hB.isOpen_compl, hpB, φ, fun _ => 0, hφ.mono fun x hx => not_or.2 ⟨hx.2, hx.1⟩,
      continuousOn_const, fun x _ => (add_zero _).symm⟩
  obtain ⟨Ψ, hp, h⟩ := h p ⟨hpA, hpB⟩
  have hn : ∀ s t : ℝ, |s| = 1 / 4 → |t| = 1 / 4 → ‖(⟨s, t⟩ : ℂ)‖ < 1 := fun s t hs ht =>
    (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp only [hs, ht]; norm_num)
  have n1 := hn (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  have n2 := hn (1 / 4) (-1 / 4) (by norm_num) (by norm_num)
  have n3 := hn (-1 / 4) (1 / 4) (by norm_num) (by norm_num)
  have n4 := hn (-1 / 4) (-1 / 4) (by norm_num) (by norm_num)
  have h0 := h.add_eq
  refine ⟨Ψ.source, Ψ.open_source, hp,
    fun x => if 0 < (Ψ x).im then φ (Ψ.symm ⟨1 / 4, 1 / 4⟩) else φ (Ψ.symm ⟨1 / 4, -1 / 4⟩),
    fun x => if 0 < (Ψ x).re then 0 else φ (Ψ.symm ⟨-1 / 4, 1 / 4⟩) - φ (Ψ.symm ⟨1 / 4, 1 / 4⟩),
    continuousOn_ite_pos (Complex.continuous_im.comp_continuousOn (Ψ.continuousOn.mono
      sdiff_subset)) (fun x hx e => hx.2 ((h.axes x hx.1).1.2 e)) _ _,
    continuousOn_ite_pos (Complex.continuous_re.comp_continuousOn (Ψ.continuousOn.mono
      sdiff_subset)) (fun x hx e => hx.2 ((h.axes x hx.1).2.2 e)) _ _, ?_⟩
  rintro x ⟨hxs, hxn⟩
  have him : (Ψ x).im ≠ 0 := fun e => hxn (Or.inl ((h.axes x hxs).1.2 e))
  have hre : (Ψ x).re ≠ 0 := fun e => hxn (Or.inr ((h.axes x hxs).2.2 e))
  rcases him.lt_or_gt with hi | hi <;> rcases hre.lt_or_gt with hr | hr
  · rw [h.eq_of_quarter hφ hxs n4 (by simp only; linarith) (by simp only; linarith)]
    simp only [hi.not_gt, hr.not_gt, if_false]
    linarith
  · rw [h.eq_of_quarter hφ hxs n2 (by simp only; linarith) (by simp only; linarith)]
    simp [hi.not_gt, hr]
  · rw [h.eq_of_quarter hφ hxs n3 (by simp only; linarith) (by simp only; linarith)]
    simp [hi, hr.not_gt]
  · rw [h.eq_of_quarter hφ hxs n1 (by simp only; linarith) (by simp only; linarith)]
    simp [hi, hr]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {α β : Fin d → Circle → S} {z : S}

/-- **Real periodic domains.**  On an admissible diagram every nonnegative real multiplicity that
vanishes at the base point and is balanced at the crossings is zero. -/
theorem eq_zero_of_isAdmissibleDiagram (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    (h : Manifold3.IsAdmissibleDiagram univ α β {z})
    {m : S → ℝ} (hm : ∀ p ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β,
      0 ≤ m p ∧ ∀ᶠ q in 𝓝 p, m q = m p)
    (hmz : m z = 0)
    (hx : ∀ p ∈ Manifold3.circleSet α ∩ Manifold3.circleSet β,
      ∃ Ψ, p ∈ Ψ.source ∧ IsBalancedAt (Manifold3.circleSet α) (Manifold3.circleSet β) m Ψ)
    {p : S} (hp : p ∉ Manifold3.circleSet α ∪ Manifold3.circleSet β) : m p = 0 := by
  have hC : (⋃ k, range (α k) ∪ range (β k)) = Manifold3.circleSet α ∪ Manifold3.circleSet β :=
    iUnion_union_distrib _ _
  set C := Manifold3.circleSet α ∪ Manifold3.circleSet β
  obtain ⟨T, hT, -, -, hmeet⟩ := FloerAnalysis.Diag.exists_finite_meetsEveryRegion hα hβ hαβ
    finite_empty (empty_disjoint _)
  obtain ⟨l, hl⟩ := exists_integral_functional (hT.image m)
  have hval : ∀ p ∉ C, m p ∈ m '' T := fun p hp => by
    obtain ⟨t, ht, htp⟩ := hmeet p (by rwa [Function.comp_def, Function.comp_def, hC])
    rw [Function.comp_def, Function.comp_def, hC] at htp
    refine ⟨t, ht, isPreconnected_connectedComponentIn.induction₂ (fun x y => m y = m x)
      (fun x hx => nhdsWithin_le_nhds (hm x (connectedComponentIn_subset _ _ hx)).2)
      (fun _ _ _ _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ h => h.symm)
      (mem_connectedComponentIn hp) htp⟩
  have hφ : ∀ p ∉ C, ((⌊l (m p)⌋ : ℤ) : ℚ) = l (m p) := fun p hp => by
    obtain ⟨k, hk⟩ := (hl _ (hval p hp)).2
    rw [hk, Int.floor_intCast]
  have hper := isPeriodicDomain_of_isBalancedAt (b := {z}) (φ := fun p => ⌊l (m p)⌋)
    (isClosed_iUnion_of_finite hα.isClosed_range) (isClosed_iUnion_of_finite hβ.isClosed_range)
    (fun x hx => ?_) (fun y hy => ?_) fun p hp => ?_
  · have h0 : ∀ y ∉ C, 0 ≤ l (m y) := fun y hy => by
      rcases (hm y hy).1.eq_or_lt with h1 | h1
      · rw [← h1, map_zero]
      · exact ((hl _ (hval y hy)).1 h1).le
    have h1 := h _ hper (fun y hy => Int.floor_nonneg.2 (h0 y hy.2)) p ⟨mem_univ _, hp⟩
    by_contra hne
    have h2 := (hl _ (hval p hp)).1 ((hm p hp).1.lt_of_ne' hne)
    rw [← hφ p hp, h1, Int.cast_zero] at h2
    exact h2.false
  · refine (continuousAt_const (y := ⌊l (m x)⌋)).congr ?_ |>.continuousWithinAt
    filter_upwards [(hm x hx).2] with y hy
    rw [hy]
  · rw [eq_of_mem_singleton hy, hmz, map_zero, Int.floor_zero]
  · obtain ⟨Ψ, hpΨ, hΨ⟩ := hx p hp
    refine ⟨Ψ, hpΨ, hΨ.target_eq, hΨ.axes, ?_⟩
    have hoff : ∀ s t : ℝ, |s| = 1 / 4 → |t| = 1 / 4 → Ψ.symm ⟨s, t⟩ ∉ C := by
      intro s t hs ht hmem
      have hw : (⟨s, t⟩ : ℂ) ∈ Ψ.target := by
        rw [hΨ.target_eq, mem_ball_zero_iff]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp only [hs, ht]; norm_num)
      have ha := hΨ.axes _ (Ψ.map_target hw)
      rw [Ψ.right_inv hw] at ha
      rcases hmem with h1 | h1
      · have h2 : t = 0 := ha.1.1 h1
        norm_num [h2] at ht
      · have h2 : s = 0 := ha.2.1 h1
        norm_num [h2] at hs
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_add, Int.cast_add, hφ _ (hoff _ _ (by norm_num) (by norm_num)),
      hφ _ (hoff _ _ (by norm_num) (by norm_num)), hφ _ (hoff _ _ (by norm_num) (by norm_num)),
      hφ _ (hoff _ _ (by norm_num) (by norm_num)), ← map_add, ← map_add, hΨ.add_eq]

end SeibergWitten.HeegaardPlug

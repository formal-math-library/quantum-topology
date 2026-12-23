/-
A time near the ends of several tangles which run along each other.
-/
import Canon.Lemmas.Skein.Wall.EndAffine

/-!
# A time near the ends of tangles which run along each other

Several parametrised tangles run along each other outside a closed set.  There is one function on
the points of `S × ℝ` which is, along the rectangles of each of them, a smooth function of the first
parameter, starts with positive speed from the ends outside the closed set and vanishes away from
them.

## Main results

* `Published3.Links.Tangles.exists_pushTime`.
-/

noncomputable section

open Set Filter Function Skein Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published3.Links.Tangles

/-- The parameter of a rectangle at the distance `x` from its end `b`. -/
def far (b : Bool) (x : ℝ) : ℝ := cond b (1 - x) x

@[simp] theorem far_far (b : Bool) (x : ℝ) : far b (far b x) = x := by
  cases b <;> simp [far]

theorem far_mem_Icc {b : Bool} {x : ℝ} : far b x ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc (0 : ℝ) 1 := by
  cases b
  · rfl
  · simp only [far, cond_true, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem continuous_far (b : Bool) : Continuous (far b) := by
  cases b
  exacts [continuous_id, continuous_const.sub continuous_id]

/-- A smooth function of the distance `x` from an end: it is `x` up to `η` and vanishes from `2 η`
on. -/
def shortTime (η x : ℝ) : ℝ := x * Real.smoothTransition (2 - x / η)

theorem contDiff_shortTime (η : ℝ) : ContDiff ℝ ∞ (shortTime η) :=
  contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const η)))

theorem shortTime_nonneg (η : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shortTime η x :=
  mul_nonneg hx (Real.smoothTransition.nonneg _)

theorem shortTime_of_le {η x : ℝ} (hη : 0 < η) (hx : x ≤ η) : shortTime η x = x := by
  rw [shortTime, Real.smoothTransition.one_of_one_le, mul_one]
  linarith [(div_le_one hη).2 hx]

theorem shortTime_of_ge {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ x) : shortTime η x = 0 := by
  rw [shortTime, Real.smoothTransition.zero_of_nonpos, mul_zero]
  linarith [(le_div_iff₀ hη).2 hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ι : Type*} [Finite ι] {N M : ι → ℕ} {c : ∀ i, Fin (N i) → ℝ × ℝ → S × ℝ}
  {a : ∀ i, Fin (M i) → ℝ × ℝ → S × ℝ}

/-- Near its ends a rectangle does not meet a closed set which does not meet the boundary. -/
theorem eventually_end_notMem {n m : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ} {al : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) cl al) {K : Set (S × ℝ)} (hK : IsClosed K)
    (hKb : ∀ p ∈ K, p.1 ∉ I.boundary S) (j : Fin m) (b : Bool) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p ∈ bandRect, far b p.1 ≤ η → al j p ∉ K := by
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hc : IsCompact ((fun p : ℝ × ℝ => far b p.1) '' (bandRect ∩ al j ⁻¹' K)) :=
    (hrect.of_isClosed_subset ((h.2.1 j).continuousOn.preimage_isClosed_of_isClosed
      hrect.isClosed hK) inter_subset_left).image ((continuous_far b).comp continuous_fst)
  have h0 : ∀ x ∈ (fun p : ℝ × ℝ => far b p.1) '' (bandRect ∩ al j ⁻¹' K), 0 < x := by
    rintro _ ⟨p, ⟨hp, hpK⟩, rfl⟩
    refine lt_of_le_of_ne (far_mem_Icc.2 hp.1).1 fun (e : 0 = far b p.1) => hKb _ hpK ?_
    have hb := (h.2.2.2.2.1 j p hp).2 (by
      rw [← far_far b p.1, ← e]
      cases b <;> simp [far])
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
    exact hb.1
  rcases ((fun p : ℝ × ℝ => far b p.1) '' (bandRect ∩ al j ⁻¹' K)).eq_empty_or_nonempty with e | hne
  · exact Eventually.of_forall fun η p hp _ hpK =>
      (e ▸ (⟨p, ⟨hp, hpK⟩, rfl⟩ : _ ∈ (fun p : ℝ × ℝ => far b p.1) '' (bandRect ∩ al j ⁻¹' K)) :
        far b p.1 ∈ (∅ : Set ℝ))
  · obtain ⟨x, hx, hmin⟩ := hc.exists_isLeast hne
    filter_upwards [eventually_lt_nhds (h0 x hx)] with η hη p hp hle hpK
    exact absurd (hmin ⟨p, ⟨hp, hpK⟩, rfl⟩) (not_le.2 (hle.trans_lt hη))

/-- **One time at the ends of several tangles.**  Parametrised tangles have the same points
outside a closed set `K`.  One of them, with the number `i₀`, has no end in `K` and runs along the
others outside `K`.  There is one function `T` of points which vanishes on `K` and on the annuli and
is along each rectangle a smooth function of the first parameter, which starts with positive speed
from the ends outside `K` and vanishes away from them. -/
theorem exists_pushTime [T2Space S] (i₀ : ι)
    (h : ∀ i, IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (c i) (a i)) {K : Set (S × ℝ)} (hK : IsClosed K)
    (hKb : ∀ p ∈ K, p ∈ bandSystemSet (c i₀) (a i₀) → p.1 ∉ I.boundary S)
    (hsub : ∀ i, bandSystemSet (c i) (a i) \ K ⊆ bandSystemSet (c i₀) (a i₀))
    (hrun : ∀ i x, ∀ s ∈ coreDom (n := N i₀) (m := M i₀) x, core (c i₀) (a i₀) x s ∉ K →
      (core (c i₀) (a i₀) x s).1 ∉ I.boundary S →
        RunsAlongAt (c i₀) (a i₀) (c i) (a i) x s) :
    ∃ (T : S × ℝ → ℝ) (τ : ∀ i, Fin (M i) → ℝ → ℝ),
      (∀ y ∈ K, T y = 0) ∧ (∀ i, ∀ y ∈ bandSet (c i), T y = 0) ∧
      (∀ i j, ∀ p ∈ bandRect, T (a i j p) = τ i j p.1) ∧ (∀ i j, ContDiff ℝ ∞ (τ i j)) ∧
      (∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ τ i j t) ∧
      (∀ i j b, τ i j (far b 0) = 0 ∧
        (a i j (far b 0, 0) ∉ K → 0 < (1 - 2 * far b 0) * deriv (τ i j) (far b 0)) ∧
        (a i j (far b 0, 0) ∈ K → deriv (τ i j) (far b 0) = 0)) ∧
      ∀ i j, ∃ W : Set (ℝ × ℝ), IsCompact W ∧ W ⊆ bandRect ∧ (∀ p ∈ W, a i j p ∉ K) ∧
        ∀ p ∈ bandRect, p ∉ W → τ i j p.1 = 0 := by
  -- the part of `K` on the chosen system
  set K₁ : Set (S × ℝ) := K ∩ bandSystemSet (c i₀) (a i₀) with hK₁
  have hK₁c : IsClosed K₁ := hK.inter (h i₀).isCompact.isClosed
  have hK₁b : ∀ p ∈ K₁, p.1 ∉ I.boundary S := fun p hp => hKb p hp.1 hp.2
  have hcore : ∀ x, ∀ s ∈ coreDom (n := N i₀) (m := M i₀) x,
      core (c i₀) (a i₀) x s ∈ bandSystemSet (c i₀) (a i₀) := by
    rintro (i | j) s hs
    · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, by norm_num, zero_le_one⟩, rfl⟩)
  -- the ends of the chosen system as ends of the others
  choose J B v w hv hw hw1 hvw hwin using fun (i : ι) (q : Fin (M i₀) × Bool) =>
    exists_end_affine_of_runsAlongAt (h i) (h i₀) hK₁c hK₁b
      (fun x s hs hnot => hrun i x s hs fun hk => hnot ⟨hk, hcore x s hs⟩) q.1 q.2
  set r : ι → Fin (M i₀) × Bool → ℝ := fun i q => min (w i q) (min (1 / 2) (1 / (2 * v i q)))
    with hr
  have hr0 : ∀ i q, 0 < r i q := fun i q =>
    lt_min (hw i q) (lt_min one_half_pos (by have := hv i q; positivity))
  -- a small width
  obtain ⟨η, ⟨h2, h5⟩, hη⟩ : ∃ η : ℝ, ((∀ i q, 2 * η ≤ r i q) ∧
      ∀ q : Fin (M i₀) × Bool, ∀ p ∈ bandRect, far q.2 p.1 ≤ 2 * η → a i₀ q.1 p ∉ K₁) ∧ 0 < η := by
    have two : Tendsto (fun η : ℝ => 2 * η) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact (((eventually_all.2 fun i => eventually_all.2 fun q =>
      two.eventually (eventually_le_nhds (hr0 i q))).and
      (eventually_all.2 fun q : Fin (M i₀) × Bool =>
        two.eventually (eventually_end_notMem (h i₀) hK₁c hK₁b q.1 q.2))).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h2w : ∀ i q, 2 * η ≤ w i q := fun i q => (h2 i q).trans (min_le_left _ _)
  have h2h : ∀ i : ι, ∀ q : Fin (M i₀) × Bool, 2 * η ≤ 1 / 2 := fun i q =>
    (h2 i q).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2v : ∀ i q, v i q * (2 * η) ≤ 1 / 2 := fun i q => by
    have := hv i q
    calc v i q * (2 * η) ≤ v i q * (1 / (2 * v i q)) := mul_le_mul_of_nonneg_left
          ((h2 i q).trans ((min_le_right _ _).trans (min_le_right _ _))) this.le
      _ = 1 / 2 := by field_simp
  -- the windows
  have hwinr : ∀ i (q : Fin (M i₀) × Bool), ∀ x ∈ Icc (0 : ℝ) (2 * η), ∀ t ∈ Icc (-1 : ℝ) 1,
      a i₀ q.1 (far q.2 x, t) = a i (J i q) (far (B i q) (v i q * x), t) :=
    fun i q x hx t ht => hwin i q x ⟨hx.1, hx.2.trans (h2w i q)⟩ t ht
  have hvx : ∀ i q, ∀ x ∈ Icc (0 : ℝ) (2 * η), v i q * x ∈ Icc (0 : ℝ) (1 / 2) := fun i q x hx =>
    ⟨mul_nonneg (hv i q).le hx.1, (mul_le_mul_of_nonneg_left hx.2 (hv i q).le).trans (h2v i q)⟩
  have hη2 : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * η) := ⟨le_rfl, by positivity⟩
  have hm0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hfar0 : ∀ {b : Bool} {x : ℝ}, x ∈ Icc (0 : ℝ) (1 / 2) → far b x ∈ Icc (0 : ℝ) 1 :=
    fun hx => far_mem_Icc.2 ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hfar_inj : ∀ {b b' : Bool}, far b 0 = far b' 0 → b = b' := fun {b b'} e => by
    cases b <;> cases b' <;> simp [far] at e ⊢
  have hqinj : ∀ i q q', J i q = J i q' → B i q = B i q' → q = q' := by
    intro i q q' e1 e2
    have e := hwinr i q 0 hη2 0 hm0
    have e' := hwinr i q' 0 hη2 0 hm0
    rw [mul_zero] at e e'
    rw [e1, e2, ← e'] at e
    obtain ⟨e3, e4⟩ := (h i₀).2.2.2.1 _ _ _ ⟨hfar0 ⟨le_rfl, one_half_pos.le⟩, hm0⟩ _
      ⟨hfar0 ⟨le_rfl, one_half_pos.le⟩, hm0⟩ e
    exact Prod.ext e3 (hfar_inj (congrArg Prod.fst e4))
  -- the time on the chosen system
  set θ : ℝ → ℝ := fun t => shortTime η t + shortTime η (1 - t) with hθ
  have hθf : ∀ b x, θ (far b x) = shortTime η x + shortTime η (1 - x) := fun b x => by
    cases b
    · rfl
    · simp only [hθ, far, cond_true, sub_sub_cancel, add_comm]
  set g : Fin (M i₀) × bandRect → S × ℝ := fun q => a i₀ q.1 q.2 with hg
  have hginj : Injective g := fun q q' e => by
    obtain ⟨e1, e2⟩ := (h i₀).2.2.2.1 q.1 q'.1 q.2 q.2.2 q'.2 q'.2.2 e
    exact Prod.ext e1 (Subtype.ext e2)
  set T : S × ℝ → ℝ := extend g (fun q => θ q.2.1.1) 0 with hT
  have hTg : ∀ j, ∀ p ∈ bandRect, T (a i₀ j p) = θ p.1 := fun j p hp =>
    hginj.extend_apply _ _ (j, ⟨p, hp⟩)
  have hTne : ∀ y, T y ≠ 0 → ∃ q : Fin (M i₀) × Bool, ∃ x ∈ Icc (0 : ℝ) (2 * η),
      ∃ t ∈ Icc (-1 : ℝ) 1, a i₀ q.1 (far q.2 x, t) = y := by
    intro y hy
    by_cases hyg : ∃ q, g q = y
    · obtain ⟨⟨j, p, hp⟩, rfl⟩ := hyg
      replace hy : θ p.1 ≠ 0 := (hTg j p hp).symm.trans_ne hy
      by_cases h0 : shortTime η p.1 = 0
      · refine ⟨(j, true), 1 - p.1, ⟨sub_nonneg.2 hp.1.2, ?_⟩, p.2, hp.2, ?_⟩
        · by_contra hlt
          exact hy (by simp only [hθ, h0, shortTime_of_ge hη (not_le.1 hlt).le, add_zero])
        · show a i₀ j (1 - (1 - p.1), p.2) = a i₀ j p
          rw [sub_sub_cancel]
      · refine ⟨(j, false), p.1, ⟨hp.1.1, ?_⟩, p.2, hp.2, rfl⟩
        by_contra hlt
        exact h0 (shortTime_of_ge hη (not_le.1 hlt).le)
    · exact absurd (extend_apply' _ _ _ hyg) hy
  -- the time on the other systems
  set τ : ∀ i, Fin (M i) → ℝ → ℝ := fun i j t =>
    ∑ q, if J i q = j then shortTime η (far (B i q) t / v i q) else 0 with hτ
  have hτ1 : ∀ i q x, x ≤ 1 / 2 → τ i (J i q) (far (B i q) x) = shortTime η (x / v i q) := by
    intro i q x hx
    rw [hτ]
    refine (Finset.sum_eq_single q (fun q' _ hne => ?_) (by simp)).trans (by simp)
    split_ifs with hJ
    · have hB : B i q' ≠ B i q := fun e => hne (hqinj i q' q hJ e)
      have e : far (B i q') (far (B i q) x) = 1 - x := by
        revert hB
        cases B i q <;> cases B i q' <;> simp [far]
      rw [e]
      refine shortTime_of_ge hη ((le_div_iff₀ (hv i q')).2 ?_)
      linarith [h2v i q', mul_comm (2 * η) (v i q')]
    · rfl
  have hτ0 : ∀ i j t, (∀ q, J i q = j → v i q * (2 * η) ≤ far (B i q) t) → τ i j t = 0 :=
    fun i j t hq => Finset.sum_eq_zero fun q _ => by
      split_ifs with hJ
      · exact shortTime_of_ge hη ((le_div_iff₀ (hv i q)).2 (by linarith [hq q hJ]))
      · rfl
  have hTτ : ∀ i j, ∀ p ∈ bandRect, T (a i j p) = τ i j p.1 := by
    intro i j p hp
    by_cases hq : ∃ q, J i q = j ∧ far (B i q) p.1 ≤ v i q * (2 * η)
    · obtain ⟨q, rfl, hle⟩ := hq
      have hvq := hv i q
      set x := far (B i q) p.1 / v i q with hx
      have hxv : v i q * x = far (B i q) p.1 := by rw [hx]; field_simp
      have hxI : x ∈ Icc (0 : ℝ) (2 * η) :=
        ⟨div_nonneg (far_mem_Icc.2 hp.1).1 hvq.le, (div_le_iff₀ hvq).2 (by linarith)⟩
      have e : a i (J i q) p = a i₀ q.1 (far q.2 x, p.2) := by
        rw [hwinr i q x hxI _ hp.2, hxv, far_far]
      have e1 := hTg q.1 (far q.2 x, p.2)
        ⟨far_mem_Icc.2 ⟨hxI.1, hxI.2.trans ((h2h i q).trans (by norm_num))⟩, hp.2⟩
      rw [e, e1, hθf, shortTime_of_ge hη (x := 1 - x) (by linarith [hxI.2, h2h i q]), add_zero,
        ← far_far (B i q) p.1, hτ1 i q _ (hle.trans (h2v i q))]
    · push Not at hq
      rw [hτ0 i j p.1 fun q hJ => (hq q hJ).le]
      by_contra hne
      obtain ⟨q, x, hx, t, ht, e⟩ := hTne _ hne
      rw [hwinr i q x hx t ht] at e
      obtain ⟨e1, e2⟩ := (h i).2.2.2.1 _ _ _ ⟨hfar0 (hvx i q x hx), ht⟩ p hp e
      have := hq q e1
      rw [← e2, far_far] at this
      exact absurd (mul_le_mul_of_nonneg_left hx.2 (hv i q).le) (not_le.2 this)
  -- near the ends of the chosen system there are no points of `K`
  have hK₁w : ∀ q : Fin (M i₀) × Bool, ∀ x ∈ Icc (0 : ℝ) (2 * η), ∀ t ∈ Icc (-1 : ℝ) 1,
      a i₀ q.1 (far q.2 x, t) ∉ K := by
    intro q x hx t ht hk
    have hp : ((far q.2 x, t) : ℝ × ℝ) ∈ bandRect :=
      ⟨hfar0 ⟨hx.1, hx.2.trans (h2h i₀ q)⟩, ht⟩
    exact h5 q _ hp (by rw [far_far]; exact hx.2) ⟨hk, Or.inr (mem_iUnion.2 ⟨q.1, _, hp, rfl⟩)⟩
  -- the ends outside `K` are those of the chosen system
  have hend : ∀ i j b, a i j (far b 0, 0) ∉ K ↔ ∃ q, J i q = j ∧ B i q = b := by
    intro i j b
    have hb0 : ((far b 0, 0) : ℝ × ℝ) ∈ bandRect := ⟨hfar0 ⟨le_rfl, one_half_pos.le⟩, hm0⟩
    constructor
    · intro hnot
      have hbd : a i j (far b 0, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
        ((h i).2.2.2.2.1 j _ hb0).2 (by cases b <;> simp [far])
      rcases hsub i ⟨Or.inr (mem_iUnion.2 ⟨j, _, hb0, rfl⟩), hnot⟩ with ⟨l, s, t, ht, e⟩ | hmem
      · rw [← e] at hbd
        exact absurd ((h i₀).1.2.2.2.2 l s t ht)
          ((I.prod 𝓘(ℝ, ℝ)).isBoundaryPoint_iff_not_isInteriorPoint _ |>.1 hbd)
      · obtain ⟨j₀, p, hp, e⟩ := mem_iUnion.1 hmem
        rw [← e] at hbd
        obtain ⟨b₀, hb₀⟩ : ∃ b₀, p.1 = far b₀ 0 := by
          rcases ((h i₀).2.2.2.2.1 j₀ p hp).1 hbd with e' | e'
          exacts [⟨false, e'⟩, ⟨true, by simp [far, e']⟩]
        have e1 := hwinr i (j₀, b₀) 0 hη2 p.2 hp.2
        rw [show ((far (j₀, b₀).2 0, p.2) : ℝ × ℝ) = p from Prod.ext hb₀.symm rfl, e,
          mul_zero] at e1
        obtain ⟨e2, e3⟩ := (h i).2.2.2.1 _ _ _ hb0 (far (B i (j₀, b₀)) 0, p.2)
          ⟨hfar0 ⟨le_rfl, one_half_pos.le⟩, hp.2⟩ e1
        exact ⟨(j₀, b₀), e2.symm, (hfar_inj (congrArg Prod.fst e3)).symm⟩
    · rintro ⟨q, rfl, rfl⟩
      have e := hwinr i q 0 hη2 0 hm0
      rw [mul_zero] at e
      rw [← e]
      exact hK₁w q 0 hη2 0 hm0
  refine ⟨T, τ, fun y hy => ?_, fun i y hy => ?_, hTτ, fun i j => ?_, fun i j t ht => ?_,
    fun i j b => ?_, fun i j => ⟨bandRect ∩ {p | ∃ q, J i q = j ∧
      far (B i q) p.1 ≤ v i q * (2 * η)}, ?_, inter_subset_left, ?_, ?_⟩⟩
  · by_contra hne
    obtain ⟨q, x, hx, t, ht, rfl⟩ := hTne y hne
    exact hK₁w q x hx t ht hy
  · by_contra hne
    obtain ⟨q, x, hx, t, ht, rfl⟩ := hTne y hne
    rw [hwinr i q x hx t ht] at hy
    exact Set.disjoint_left.1 (h i).2.2.2.2.2 hy
      (mem_iUnion.2 ⟨J i q, _, ⟨hfar0 (hvx i q x hx), ht⟩, rfl⟩)
  · refine ContDiff.sum fun q _ => ?_
    split_ifs
    · refine (contDiff_shortTime η).comp (ContDiff.div_const ?_ _)
      cases B i q
      exacts [contDiff_id, contDiff_const.sub contDiff_id]
    · exact contDiff_const
  · refine Finset.sum_nonneg fun q _ => ?_
    split_ifs
    · exact shortTime_nonneg η (div_nonneg (far_mem_Icc.2 ht).1 (hv i q).le)
    · exact le_rfl
  · have hd : ∀ d, HasDerivAt (fun x => τ i j (far b x)) d 0 →
        deriv (τ i j) (far b 0) = d * (1 - 2 * far b 0) := fun d hd => by
      have hf : HasDerivAt (far b) (1 - 2 * far b 0) (far b 0) := by
        cases b
        · exact (hasDerivAt_id (far false 0)).congr_deriv (by norm_num [far])
        · exact ((hasDerivAt_id (far true 0)).const_sub 1).congr_deriv (by norm_num [far])
      have := HasDerivAt.comp (far b 0) (h₂ := fun x => τ i j (far b x)) (by rwa [far_far]) hf
      simp only [comp_def, far_far] at this
      exact this.deriv
    by_cases hq : ∃ q, J i q = j ∧ B i q = b
    · obtain ⟨q, rfl, rfl⟩ := hq
      have hvq := hv i q
      have ev : (fun x => τ i (J i q) (far (B i q) x)) =ᶠ[𝓝 0] fun x => x / v i q := by
        filter_upwards [eventually_le_nhds (one_half_pos (α := ℝ)),
          eventually_le_nhds (mul_pos hη hvq)] with x h1 h2
        rw [hτ1 i q x h1, shortTime_of_le hη ((div_le_iff₀ hvq).2 h2)]
      have d := hd _ (((hasDerivAt_id (0 : ℝ)).div_const (v i q)).congr_of_eventuallyEq ev)
      refine ⟨by simpa using ev.self_of_nhds, fun _ => ?_,
        fun hk => absurd hk ((hend i _ _).2 ⟨q, rfl, rfl⟩)⟩
      rw [d]
      cases B i q <;> norm_num [far] <;> exact hvq
    · have ev : (fun x => τ i j (far b x)) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [eventually_le_nhds (one_half_pos (α := ℝ))] with x hx
        refine hτ0 i j _ fun q hJ => (h2v i q).trans ?_
        have hB : B i q ≠ b := fun e => hq ⟨q, hJ, e⟩
        have e : far (B i q) (far b x) = 1 - x := by
          revert hB
          cases B i q <;> cases b <;> simp [far]
        rw [e]
        linarith
      refine ⟨ev.self_of_nhds, fun hk => absurd ((hend i j b).1 hk) hq, fun _ => ?_⟩
      rw [hd 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ev), zero_mul]
  · refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [ofPred_exists, ofPred_and]
    refine isClosed_iUnion_of_finite fun q => IsClosed.inter ?_ (isClosed_le
      ((continuous_far _).comp continuous_fst) continuous_const)
    by_cases hJ : J i q = j <;> simp [hJ]
  · rintro p ⟨hp, q, rfl, hle⟩
    have hvq := hv i q
    set x := far (B i q) p.1 / v i q with hx
    have hxv : v i q * x = far (B i q) p.1 := by rw [hx]; field_simp
    have hxI : x ∈ Icc (0 : ℝ) (2 * η) :=
      ⟨div_nonneg (far_mem_Icc.2 hp.1).1 hvq.le, (div_le_iff₀ hvq).2 (by linarith)⟩
    have e : a i (J i q) p = a i₀ q.1 (far q.2 x, p.2) := by
      rw [hwinr i q x hxI _ hp.2, hxv, far_far]
    rw [e]
    exact hK₁w q x hxI _ hp.2
  · intro p hp hW
    exact hτ0 i j _ fun q hJ => le_of_lt (not_le.1 fun hle => hW ⟨hp, q, hJ, hle⟩)

end Published3.Links.Tangles

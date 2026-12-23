import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Targets for straightening a band of levels

Around a regular level of the height there are smooth closed functions that are constant near
each point of the curves in the band, equal to the horizontal position of its branch at the
level; and one chosen branch has an indicator of the same kind. Points of different branches have
targets far apart compared with their distances to the targets.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.Kontsevich

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Targets `T` for the horizontal positions in the band of half-width `η` around the level of the
parameter `s₀` of the component `i`, with the indicator `P` of the strand through that
parameter, which over the band stays within `ρ` of it. -/
structure IsStraightening (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (s₀ ρ η sep : ℝ)
    (T : Fin n → ℝ → ℂ) (P : Fin n → ℝ → ℝ) : Prop where
  pos : 0 < ρ ∧ 0 < η ∧ 0 < sep
  smooth : ∀ c, ContDiff ℝ ∞ (T c) ∧ ContDiff ℝ ∞ (P c)
  periodic : ∀ c, Periodic (T c) 1 ∧ Periodic (P c) 1
  slope : ∀ c s, |height (γ c s) - height (γ i s₀)| ≤ η → deriv (height ∘ γ c) s ≠ 0
  const : ∀ c s, |height (γ c s) - height (γ i s₀)| ≤ η →
    T c =ᶠ[𝓝 s] (fun _ => T c s) ∧ P c =ᶠ[𝓝 s] fun _ => P c s
  close : ∀ c s, |height (γ c s) - height (γ i s₀)| ≤ η → ‖horizontal (γ c s) - T c s‖ < sep
  apart : ∀ c s c' s', |height (γ c s) - height (γ i s₀)| ≤ η →
    |height (γ c' s') - height (γ i s₀)| ≤ η → height (γ c s) = height (γ c' s') →
    ‖T c s - T c' s'‖ < 3 * sep → c = c' ∧ ∃ k : ℤ, s' = s + k
  ind : ∀ c s, |height (γ c s) - height (γ i s₀)| ≤ η →
    (P c s = 1 ∧ T c s = horizontal (γ i s₀) ∧ c = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ) ∨
    (P c s = 0 ∧ 3 * sep ≤ ‖T c s - horizontal (γ i s₀)‖)
  strand : ∀ s, |s - s₀| ≤ ρ → |height (γ i s) - height (γ i s₀)| ≤ η → P i s = 1

/-- The distance on the circle of two parameters, as a chord. -/
def chordDist (r s : ℝ) : ℝ :=
  ‖Complex.exp (2 * Real.pi * Complex.I * s) - Complex.exp (2 * Real.pi * Complex.I * r)‖

/-- The chord between parameters does not see whole turns. -/
lemma chordDist_periodic (r : ℝ) : Periodic (chordDist r) 1 := fun s => by
  simp only [chordDist, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one,
    Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- The chord vanishes only between parameters that differ by an integer. -/
lemma chordDist_eq_zero {r s : ℝ} : chordDist r s = 0 ↔ ∃ k : ℤ, s = r + k := by
  rw [chordDist, norm_eq_zero, sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have h2 : (2 * Real.pi * Complex.I) * (s : ℂ) =
        (2 * Real.pi * Complex.I) * ((r + k : ℝ) : ℂ) := by
      push_cast; linear_combination h
    exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero h2
  · rintro rfl
    push_cast; ring

/-- The chord is continuous in the parameter. -/
lemma continuous_chordDist (r : ℝ) : Continuous (chordDist r) := by
  unfold chordDist; fun_prop

/-- The chord satisfies the triangle inequality. -/
lemma chordDist_triangle (r r' s : ℝ) : chordDist r r' ≤ chordDist r s + chordDist r' s := by
  unfold chordDist
  set A := Complex.exp (2 * Real.pi * Complex.I * r)
  set B := Complex.exp (2 * Real.pi * Complex.I * r')
  set S := Complex.exp (2 * Real.pi * Complex.I * s)
  calc ‖B - A‖ = ‖(S - A) - (S - B)‖ := by ring_nf
    _ ≤ _ := norm_sub_le _ _

/-- A periodic bump around `r`: `1` at chords up to `δ`, `0` from `2 δ` on. -/
def chordBump (δ r s : ℝ) : ℝ :=
  Real.smoothTransition ((4 * δ ^ 2 - chordDist r s ^ 2) / (3 * δ ^ 2))

/-- The bump is smooth. -/
lemma contDiff_chordBump (δ r : ℝ) : ContDiff ℝ ∞ (chordBump δ r) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * s) -
      Complex.exp (2 * Real.pi * Complex.I * r) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).sub contDiff_const
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (h.norm_sq ℝ)).div_const _)

/-- Near a regular root a function is injective, and a small chord means near. -/
lemma exists_root_neighbourhood {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {r : ℝ} (hr : deriv h r ≠ 0)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) : ∃ ρ ∈ Ioc 0 ρ₁, InjOn h (Icc (r - ρ) (r + ρ)) ∧
      ∃ δ > 0, ∀ s, chordDist r s < δ → ∃ k : ℤ, |s + k - r| < ρ := by
  have hd : Continuous (deriv h) := (contDiff_infty_iff_deriv.1 hh).2.continuous
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (hd.continuousAt.eventually_ne hr)
  set ρ := min (min ρ₁ (e / 2)) (1 / 4)
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, ⟨hρ, (min_le_left _ _).trans (min_le_left _ _)⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this hy hx hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hlt hh.continuous.continuousOn hxy
    refine hball ?_ hz0
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, hx.1, hy.2,
      (min_le_left _ _ : ρ ≤ min ρ₁ (e / 2)).trans (min_le_right _ _)]
  · obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := r + ρ) (b := r + 1 - ρ)).exists_isMinOn
      (nonempty_Icc.2 (by linarith [(min_le_right _ _ : ρ ≤ 1 / 4)]))
      (continuous_chordDist r).continuousOn
    have hpos : 0 < chordDist r x := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
      obtain ⟨k, rfl⟩ := chordDist_eq_zero.1 h0.symm
      have h1 : (0 : ℝ) < k := by linarith [hx.1]
      have h2 : (k : ℝ) < 1 := by linarith [hx.2]
      have h1' : 0 < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    refine ⟨chordDist r x, hpos, fun s hs => ?_⟩
    -- move `s` into the period from `r - ρ`
    set k := -⌊s - (r - ρ)⌋
    have h1 := Int.floor_le (s - (r - ρ))
    have h2 := Int.lt_floor_add_one (s - (r - ρ))
    refine ⟨k, ?_⟩
    have hk : (k : ℝ) = -(⌊s - (r - ρ)⌋ : ℝ) := by simp [k]
    by_contra hn
    rw [abs_lt, not_and_or, not_lt, not_lt] at hn
    rcases hn with hn | hn
    · have : chordDist r (r + 1 - ρ) ≤ chordDist r s := by
        have e1 : s + k = r - ρ := by linarith
        rw [show r + 1 - ρ = s + ((k + 1 : ℤ) : ℝ) * 1 by push_cast; linarith,
          (chordDist_periodic r).int_mul (k + 1) s]
      exact absurd (hmin ⟨by linarith [(min_le_right _ _ : ρ ≤ 1 / 4)], le_rfl⟩)
        (not_le.2 (this.trans_lt hs))
    · have hm : s + k ∈ Icc (r + ρ) (r + 1 - ρ) := ⟨by linarith, by linarith⟩
      have := hmin hm
      rw [mem_ofPred_eq, show s + (k : ℝ) = s + (k : ℝ) * 1 by rw [mul_one],
        (chordDist_periodic r).int_mul k s] at this
      exact absurd this (not_le.2 hs)

/-- Straightening data exist around every regular level, with the chosen strand as short as
asked. -/
theorem exists_isStraightening (hγ : IsLinkCurves γ) (i : Fin n) {s₀ ρ₀ : ℝ}
    (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) (hρ₀ : 0 < ρ₀)
    (hreg : ∀ c s, height (γ c s) = height (γ i s₀) → deriv (height ∘ γ c) s ≠ 0) :
    ∃ ρ η sep T P, ρ ≤ ρ₀ ∧ IsStraightening γ i s₀ ρ η sep T P := by
  classical
  set t₀ := height (γ i s₀)
  have hh : ∀ c, ContDiff ℝ ∞ (height ∘ γ c) := fun c => contDiff_euclidean.1 (hγ.smooth c) 2
  have hz : ∀ c, Continuous fun s => horizontal (γ c s) := fun c => by
    have := horizontalCLM.continuous.comp (hγ.smooth c).continuous
    rwa [show horizontalCLM ∘ γ c = fun s => horizontal (γ c s) from
      funext fun s => horizontalCLM_apply _] at this
  have hper : ∀ c (k : ℤ) s, γ c (s + k) = γ c s := fun c k s => by
    simpa using (hγ.periodic c).int_mul k s
  -- the roots in one period
  have hfin : ∀ c, {s ∈ Ico (0 : ℝ) 1 | height (γ c s) = t₀}.Finite := fun c => by
    refine Finite.subset (s := {s ∈ Icc (0 : ℝ) 1 | height (γ c s) = t₀}) ?_
      fun s hs => ⟨Ico_subset_Icc_self hs.1, hs.2⟩
    refine (isCompact_Icc.inter_right (isClosed_eq (hh c).continuous continuous_const)).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro x hx
    rw [inf_principal_eq_bot]
    filter_upwards [((hh c).differentiable (by simp) x).hasDerivAt.eventually_ne (c := t₀)
      (hreg c x hx.2)] with y hy hy'
    exact hy hy'.2
  set R : Finset (Fin n × ℝ) :=
    Finset.univ.biUnion fun c => (hfin c).toFinset.image (Prod.mk c)
  have hR : ∀ a : Fin n × ℝ, a ∈ R ↔ a.2 ∈ Ico (0 : ℝ) 1 ∧ height (γ a.1 a.2) = t₀ := by
    rintro ⟨c, s⟩; simp [R]
  have hi₀ : (i, s₀) ∈ R := (hR _).2 ⟨hs₀, rfl⟩
  -- mark every root in a period by the parameter in `Ico 0 1`
  have hroot : ∀ c s, height (γ c s) = t₀ → ∃ r, (c, r) ∈ R ∧ ∃ k : ℤ, s = r + k := by
    intro c s hs
    refine ⟨Int.fract s, (hR _).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩, ⌊s⌋, ?_⟩
    · rw [show Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) by simp [Int.fract, sub_eq_add_neg], hper]
      exact hs
    · rw [Int.fract]; ring
  have hdist : ∀ a ∈ R, ∀ b ∈ R, a ≠ b →
      0 < ‖horizontal (γ a.1 a.2) - horizontal (γ b.1 b.2)‖ := by
    intro a ha b hb hab
    refine norm_pos_iff.2 (sub_ne_zero.2 fun he => hab ?_)
    obtain ⟨ha1, ha2⟩ := (hR a).1 ha
    obtain ⟨hb1, hb2⟩ := (hR b).1 hb
    obtain ⟨e, k, hk⟩ := hγ.eq_imp a.1 b.1 a.2 b.2 (by
      have h2 : height (γ a.1 a.2) = height (γ b.1 b.2) := ha2.trans hb2.symm
      simp only [horizontal, Complex.mk.injEq] at he
      simp only [height] at h2
      ext j; fin_cases j
      exacts [he.1, he.2, h2])
    refine Prod.ext e ?_
    have h1 : (k : ℝ) < 1 := by linarith [hb1.2, ha1.1]
    have h2 : (-1 : ℝ) < k := by linarith [hb1.1, ha1.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    rw [hk, show k = 0 by omega]; simp
  -- separations
  obtain ⟨sep, hsep, hsepR⟩ : ∃ sep : ℝ, 0 < sep ∧ ∀ a ∈ R, ∀ b ∈ R, a ≠ b →
      5 * sep ≤ ‖horizontal (γ a.1 a.2) - horizontal (γ b.1 b.2)‖ := by
    set S := ((R ×ˢ R).filter fun q => q.1 ≠ q.2).image fun q =>
      ‖horizontal (γ q.1.1 q.1.2) - horizontal (γ q.2.1 q.2.2)‖
    refine ⟨(insert 1 S).min' (Finset.insert_nonempty _ _) / 5, ?_, fun a ha b hb hab => ?_⟩
    · refine div_pos ((Finset.lt_min'_iff _ _).2 fun y hy => ?_) (by norm_num)
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hy
        obtain ⟨q, ⟨⟨hq1, hq2⟩, hne⟩, rfl⟩ := hy
        exact hdist _ hq1 _ hq2 hne
    · rw [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
      refine Finset.min'_le _ _ (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_image.2 ⟨(a, b), by simp [ha, hb, hab], rfl⟩
  obtain ⟨ρ₁, hρ₁, hnear⟩ : ∃ ρ₁ > 0, ∀ s, |s - s₀| ≤ ρ₁ →
      ‖horizontal (γ i s) - horizontal (γ i s₀)‖ < sep := by
    obtain ⟨e, he, hb⟩ := Metric.continuousAt_iff.1 ((hz i).continuousAt (x := s₀)) sep hsep
    exact ⟨e / 2, by linarith, fun s hs => by
      simpa [dist_eq_norm] using hb (x := s) (by rw [Real.dist_eq]; linarith)⟩
  -- neighbourhoods of the roots
  have hnb : ∀ a : Fin n × ℝ, ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ (a ∈ R → ρ ≤ min ρ₀ ρ₁ ∧
      InjOn (height ∘ γ a.1) (Icc (a.2 - ρ) (a.2 + ρ)) ∧
      (∀ s, chordDist a.2 s < δ → ∃ k : ℤ, |s + k - a.2| < ρ)) := by
    intro a
    by_cases ha : a ∈ R
    · obtain ⟨ρ, hρ, hinj, δ, hδ, hsmall⟩ := exists_root_neighbourhood (hh a.1)
        (hreg a.1 a.2 ((hR a).1 ha).2) (lt_min hρ₀ hρ₁)
      exact ⟨ρ, δ, hρ.1, hδ, fun _ => ⟨hρ.2, hinj, hsmall⟩⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h ha⟩
  choose ρf δf hρf hδf hnbf using hnb
  obtain ⟨δ, hδ, hδR, hδsep⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ a ∈ R, δ ≤ δf a) ∧
      ∀ a ∈ R, ∀ b ∈ R, a.1 = b.1 → a ≠ b → 3 * δ ≤ chordDist a.2 b.2 := by
    set S := R.image δf ∪ ((R ×ˢ R).filter fun q => q.1.1 = q.2.1 ∧ q.1 ≠ q.2).image
      fun q => chordDist q.1.2 q.2.2 / 3
    refine ⟨(insert 1 S).min' (Finset.insert_nonempty _ _), ?_, fun a ha => ?_,
      fun a ha b hb hc hab => ?_⟩
    · refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product] at hy
        rcases hy with ⟨a, -, rfl⟩ | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hc, hab⟩, rfl⟩
        · exact hδf a
        · refine div_pos (lt_of_le_of_ne (norm_nonneg _) fun h0 => hab ?_) (by norm_num)
          obtain ⟨k, hk⟩ := chordDist_eq_zero.1 h0.symm
          refine Prod.ext hc ?_
          have ha' := ((hR a).1 ha).1
          have hb' := ((hR b).1 hb).1
          have h1 : (k : ℝ) < 1 := by linarith [hb'.2, ha'.1]
          have h2 : (-1 : ℝ) < k := by linarith [hb'.1, ha'.2]
          have h1' : k < 1 := by exact_mod_cast h1
          have h2' : -1 < k := by exact_mod_cast h2
          rw [hk, show k = 0 by omega]; simp
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ha)))
    · have := Finset.min'_le (insert 1 S) (chordDist a.2 b.2 / 3) (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, b), by simp [ha, hb, hc, hab], rfl⟩)))
      linarith
  set T : Fin n → ℝ → ℂ := fun c s => ∑ a ∈ R.filter fun a => a.1 = c,
    (chordBump δ a.2 s : ℂ) * horizontal (γ a.1 a.2)
  set P : Fin n → ℝ → ℝ := fun c s => if c = i then chordBump δ s₀ s else 0
  -- near a root the targets are the root's
  have hlocal : ∀ a ∈ R, ∀ s, chordDist a.2 s < δ →
      T a.1 s = horizontal (γ a.1 a.2) ∧ P a.1 s = (if a = (i, s₀) then 1 else 0) := by
    intro a ha s hs
    have hone : chordBump δ a.2 s = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by positivity)]
      nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * s) -
        Complex.exp (2 * Real.pi * Complex.I * a.2)), show 0 ≤ chordDist a.2 s from norm_nonneg _])
    have hzero : ∀ b ∈ R, b.1 = a.1 → b ≠ a → chordBump δ b.2 s = 0 := by
      intro b hb hc hne
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
          (by positivity))
      have := hδsep b hb a ha hc hne
      have := chordDist_triangle b.2 a.2 s
      nlinarith [show 0 ≤ chordDist b.2 s from norm_nonneg _]
    constructor
    · refine (Finset.sum_eq_single a (fun b hb hne => ?_) fun h => absurd ?_ h).trans
          (by simp [hone])
      · rw [Finset.mem_filter] at hb
        simp [hzero b hb.1 hb.2 hne]
      · simp [ha]
    · obtain ⟨c, r⟩ := a
      simp only [P, Prod.mk.injEq]
      by_cases hc : c = i
      · subst hc
        by_cases hr : r = s₀
        · subst hr; simpa using hone
        · simp [hr, hzero (c, s₀) hi₀ rfl (by simpa using Ne.symm hr)]
      · simp [hc]
  -- the band
  obtain ⟨η, hη, hband⟩ : ∃ η > 0, ∀ c s, |height (γ c s) - t₀| ≤ η →
      ∃ r, (c, r) ∈ R ∧ chordDist r s < δ ∧ deriv (height ∘ γ c) s ≠ 0 ∧
        ‖horizontal (γ c s) - horizontal (γ c r)‖ < sep := by
    set U : Fin n → Set ℝ := fun c => ⋃ r ∈ {r | (c, r) ∈ R}, {s | chordDist r s < δ ∧
      deriv (height ∘ γ c) s ≠ 0 ∧ ‖horizontal (γ c s) - horizontal (γ c r)‖ < sep}
    have hU : ∀ c, IsOpen (U c) := fun c => isOpen_biUnion fun r _ => by
      have hd : Continuous (deriv (height ∘ γ c)) :=
        (contDiff_infty_iff_deriv.1 (hh c)).2.continuous
      exact (isOpen_lt (continuous_chordDist r) continuous_const).inter
        ((isOpen_ne_fun hd continuous_const).inter
          (isOpen_lt ((hz c).sub continuous_const).norm continuous_const))
    set K : Set ℝ := ⋃ c, (fun s => height (γ c s)) '' (Icc (0 : ℝ) 1 \ U c)
    have hK : IsClosed K := isClosed_iUnion_of_finite fun c =>
      ((isCompact_Icc.diff (hU c)).image (hh c).continuous).isClosed
    have ht₀ : t₀ ∉ K := by
      simp only [K, mem_iUnion, mem_image, not_exists, not_and]
      rintro c s ⟨-, hsU⟩ hs
      obtain ⟨r, hr, k, rfl⟩ := hroot c s hs
      refine hsU (mem_iUnion₂.2 ⟨r, hr, ?_, hreg c _ hs, ?_⟩)
      · rw [show r + (k : ℝ) = r + (k : ℝ) * 1 by rw [mul_one],
          (chordDist_periodic r).int_mul k r, (chordDist_eq_zero (r := r)).2 ⟨0, by simp⟩]
        exact hδ
      · simp [hper, hsep]
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl t₀ ht₀
    refine ⟨e / 2, by linarith, fun c s hs => ?_⟩
    set k := -⌊s⌋
    have hs' : s + (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
      have h1 := Int.floor_le s
      have h2 := Int.lt_floor_add_one s
      simp only [k, Int.cast_neg]
      exact ⟨by linarith, by linarith⟩
    have hmem : s + (k : ℝ) ∈ U c := by
      by_contra hn
      refine hball (show height (γ c s) ∈ Metric.ball t₀ e from ?_)
        (mem_iUnion.2 ⟨c, s + k, ⟨hs', hn⟩, by simp only [hper]⟩)
      rw [Metric.mem_ball, Real.dist_eq]; linarith
    obtain ⟨r, hr, h1, h2, h3⟩ := mem_iUnion₂.1 hmem
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rwa [show s + (k : ℝ) = s + (k : ℝ) * 1 by rw [mul_one],
        (chordDist_periodic r).int_mul k s] at h1
    · rwa [← deriv_comp_add_const,
        show (fun x => (height ∘ γ c) (x + k)) = height ∘ γ c from
          funext fun x => congrArg height (hper c k x)] at h2
    · rwa [hper] at h3
  refine ⟨ρf (i, s₀), η, sep, T, P, (hnbf _ hi₀).1.trans (min_le_left _ _),
    ⟨⟨hρf _, hη, hsep⟩, fun c => ⟨?_, ?_⟩, fun c => ⟨?_, ?_⟩, fun c s hs => ?_, fun c s hs => ?_,
      fun c s hs => ?_, fun c s c' s' hs hs' he hT => ?_, fun c s hs => ?_, fun s hs hs' => ?_⟩⟩
  · exact ContDiff.sum fun a _ =>
      (Complex.ofRealCLM.contDiff.comp (contDiff_chordBump δ a.2)).mul contDiff_const
  · simp only [P]; split_ifs
    exacts [contDiff_chordBump δ s₀, contDiff_const]
  · intro s; simp [T, chordBump, chordDist_periodic _ s]
  · intro s; simp [P, chordBump, chordDist_periodic _ s]
  · exact (hband c s hs).choose_spec.2.2.1
  · obtain ⟨r, hr, hd, -, -⟩ := hband c s hs
    have hev : ∀ᶠ y in 𝓝 s, chordDist r y < δ :=
      (continuous_chordDist r).continuousAt.eventually (gt_mem_nhds hd)
    constructor <;> filter_upwards [hev] with y hy
    · rw [(hlocal _ hr y hy).1, (hlocal _ hr s hd).1]
    · rw [(hlocal _ hr y hy).2, (hlocal _ hr s hd).2]
  · obtain ⟨r, hr, hd, -, hn⟩ := hband c s hs
    rwa [(hlocal _ hr s hd).1]
  · obtain ⟨r, hr, hd, -, -⟩ := hband c s hs
    obtain ⟨r', hr', hd', -, -⟩ := hband c' s' hs'
    rw [(hlocal _ hr s hd).1, (hlocal _ hr' s' hd').1] at hT
    have hab : ((c, r) : Fin n × ℝ) = (c', r') := by
      by_contra hne
      linarith [hsepR _ hr _ hr' hne]
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨-, hinj, hsmall⟩ := hnbf _ hr
    obtain ⟨k, hk⟩ := hsmall s (hd.trans_le (hδR _ hr))
    obtain ⟨k', hk'⟩ := hsmall s' (hd'.trans_le (hδR _ hr))
    refine ⟨rfl, k - k', ?_⟩
    have hsk : s + (k : ℝ) = s' + (k' : ℝ) := by
      rw [abs_lt] at hk hk'
      refine hinj ⟨by simp only; linarith, by simp only; linarith⟩
        ⟨by simp only; linarith, by simp only; linarith⟩ ?_
      simp only [comp_apply, hper]; exact he
    push_cast; linarith
  · obtain ⟨r, hr, hd, -, -⟩ := hband c s hs
    obtain ⟨hTr, hPr⟩ := hlocal _ hr s hd
    by_cases ha : ((c, r) : Fin n × ℝ) = (i, s₀)
    · refine .inl ⟨by rw [hPr, if_pos ha], ?_⟩
      simp only [Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      exact ⟨hTr, rfl, (hnbf _ hr).2.2 s (hd.trans_le (hδR _ hr))⟩
    · exact .inr ⟨by rw [hPr, if_neg ha], by
        rw [hTr]; linarith [hsepR _ hr _ hi₀ ha]⟩
  · obtain ⟨r, hr, hd, -, hn⟩ := hband i s hs'
    obtain ⟨-, hPr⟩ := hlocal _ hr s hd
    rw [hPr, if_pos]
    by_contra hne
    have h1 := hnear s (hs.trans ((hnbf _ hi₀).1.trans (min_le_right _ _)))
    have h2 := hsepR _ hr _ hi₀ hne
    have h3 : ‖horizontal (γ i r) - horizontal (γ i s₀)‖ ≤
        ‖horizontal (γ i s) - horizontal (γ i r)‖ +
          ‖horizontal (γ i s) - horizontal (γ i s₀)‖ := by
      rw [← norm_neg (horizontal (γ i s) - horizontal (γ i r)), neg_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith

end Canon.Kontsevich

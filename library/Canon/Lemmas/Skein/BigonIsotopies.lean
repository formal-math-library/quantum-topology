/-
The crossing of two arcs of the bigon and its two smoothings, up to isotopy.
-/
import Canon.Lemmas.Skein.BigonCrossing
import Canon.Lemmas.Skein.BigonCaps
import Canon.Lemmas.Skein.BigonLevels

/-!
# The crossing of the bigon and its two smoothings, up to isotopy

The three stated tangles of `Canon.Lemmas.Skein.BigonCrossing` are isotopic to standard ones: the
crossing to two parallel arcs, the second above the first; the `∞`-smoothing to two parallel
arcs whose heights are exchanged between the two edges; the `0`-smoothing to the two caps.

Each isotopy is a straight-line homotopy of the curves and heights of the ribbons, or two of
them one after the other: `Skein.Bigon.isotopic_ribbonTangle_segment` turns such a homotopy into
an isotopy once every stage is a family of ribbons of a tangle, and
`Skein.Bigon.isRibbonFamily_segment` reduces that to the velocities, the crossings and the
heights of the ends.

## Main results

* `Skein.Bigon.mk_crossTangle`: the crossing is isotopic to two parallel arcs.
* `Skein.Bigon.mk_inftyTangle`: the `∞`-smoothing is isotopic to two parallel arcs.
* `Skein.Bigon.mk_zeroTangle`: the `0`-smoothing is isotopic to the two caps.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

open HalfPlaneCrossing (param param_zero param_one param_mem_Icc hasDerivAt_param smoothAbs_of_ge
  smoothAbs_of_le_neg)

/-! ### Straight-line homotopies of families of ribbons -/

section Segment

variable {m : ℕ} {L : Type*}

/-- Along the segments joining two pairs of reals whose differences exceed `1 / 2` in the same
direction, the difference exceeds `1 / 2` in absolute value. -/
theorem half_lt_abs_segment_sub {a b a' b' u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (b + 1 / 2 < a ∧ b' + 1 / 2 < a') ∨ (a + 1 / 2 < b ∧ a' + 1 / 2 < b')) :
    1 / 2 < |(1 - u) * a + u * a' - ((1 - u) * b + u * b')| := by
  rw [lt_abs]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · left
    have := convex_lt hu h h'
    linarith
  · right
    have := convex_lt hu h h'
    linarith

/-- A point of the segment joining two nonnegative reals, other than its second end, vanishes
only if the first end vanishes. -/
theorem eq_zero_of_segment_eq_zero {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu0 : 0 ≤ u)
    (hu1 : u < 1) (h : (1 - u) * a + u * b = 0) : a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  nlinarith [mul_pos (sub_pos.2 hu1) ha', mul_nonneg hu0 hb]

/-- A family of ribbons of a tangle, written with other functions that have the same values. -/
theorem IsRibbonFamily.congr {X Y H X' Y' H' : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (eX : X = X') (eY : Y = Y') (eH : H = H') : IsRibbonFamily X' Y' H' := by
  subst eX eY eH
  exact h

/-- The tangle of a family of ribbons depends only on the curves and the heights. -/
theorem ribbonTangle_congr {X Y H X' Y' H' : Fin m → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (h' : IsRibbonFamily X' Y' H') (eX : X = X') (eY : Y = Y') (eH : H = H')
    (σ : Fin m → Bool → L) : ribbonTangle X Y H h σ = ribbonTangle X' Y' H' h' σ := by
  subst eX eY eH
  rfl

/-- A smooth family of families of ribbons of tangles is an isotopy between tangles of ribbons
that have the curves and heights of its two ends. -/
theorem isotopic_ribbonTangle_of_eq {X Y H : ℝ → Fin m → ℝ → ℝ}
    {X₀ Y₀ H₀ X₁ Y₁ H₁ : Fin m → ℝ → ℝ}
    (hX : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hY : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hH : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => H p.1 j p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRibbonFamily (X u) (Y u) (H u))
    (h₀ : IsRibbonFamily X₀ Y₀ H₀) (h₁ : IsRibbonFamily X₁ Y₁ H₁)
    (eX₀ : X 0 = X₀) (eY₀ : Y 0 = Y₀) (eH₀ : H 0 = H₀) (eX₁ : X 1 = X₁) (eY₁ : Y 1 = Y₁)
    (eH₁ : H 1 = H₁) (σ : Fin m → Bool → L) :
    (ribbonTangle X₀ Y₀ H₀ h₀ σ).IsotopicB (ribbonTangle X₁ Y₁ H₁ h₁ σ) := by
  subst eX₀ eY₀ eH₀ eX₁ eY₁ eH₁
  exact isotopic_ribbonTangle hX hY hH h σ

/-- The straight-line homotopy between two functions that are smooth on `[0, 1]` is smooth in
both variables. -/
theorem contDiffOn_segment_prod {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (1 - p.1) * f p.2 + p.1 * g p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hf' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hf.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hg' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hg.comp contDiff_snd.contDiffOn fun p hp => hp.2
  exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul hf').add
    (contDiff_fst.contDiffOn.mul hg')

/-- The straight-line homotopy between two families of ribbons of tangles is an isotopy when
each of its stages is a family of ribbons of a tangle. -/
theorem isotopic_ribbonTangle_segment {X₀ Y₀ H₀ X₁ Y₁ H₁ : Fin m → ℝ → ℝ}
    (h₀ : IsRibbonFamily X₀ Y₀ H₀) (h₁ : IsRibbonFamily X₁ Y₁ H₁)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsRibbonFamily (fun j t => (1 - u) * X₀ j t + u * X₁ j t)
      (fun j t => (1 - u) * Y₀ j t + u * Y₁ j t) (fun j t => (1 - u) * H₀ j t + u * H₁ j t))
    (σ : Fin m → Bool → L) :
    (ribbonTangle X₀ Y₀ H₀ h₀ σ).IsotopicB (ribbonTangle X₁ Y₁ H₁ h₁ σ) :=
  isotopic_ribbonTangle_of_eq (X := fun u j t => (1 - u) * X₀ j t + u * X₁ j t)
    (Y := fun u j t => (1 - u) * Y₀ j t + u * Y₁ j t)
    (H := fun u j t => (1 - u) * H₀ j t + u * H₁ j t)
    (fun j => contDiffOn_segment_prod (h₀.contDiffOn_fst j) (h₁.contDiffOn_fst j))
    (fun j => contDiffOn_segment_prod (h₀.contDiffOn_snd j) (h₁.contDiffOn_snd j))
    (fun j => contDiffOn_segment_prod (h₀.contDiffOn_height j) (h₁.contDiffOn_height j)) h h₀ h₁
    (by funext j t; simp) (by funext j t; simp) (by funext j t; simp) (by funext j t; simp)
    (by funext j t; simp) (by funext j t; simp) σ

/-- **A stage of a straight-line homotopy of ribbons.**  Let two families of ribbons of tangles
have the ends of their ribbons on the same edges.  A stage of the straight-line homotopy
between them is a family of ribbons of a tangle as soon as its curves have nonzero velocity, its
heights differ by more than `1 / 2` where two curves cross, and so do the heights of two
distinct ends on the same edge. -/
theorem isRibbonFamily_segment {X₀ Y₀ H₀ X₁ Y₁ H₁ : Fin m → ℝ → ℝ}
    (h₀ : IsRibbonFamily X₀ Y₀ H₀) (h₁ : IsRibbonFamily X₁ Y₁ H₁) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (he0 : ∀ j, X₀ j 0 = X₁ j 0) (he1 : ∀ j, X₀ j 1 = X₁ j 1)
    (hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ d, d ≠ 0 ∧
        HasDerivWithinAt (fun t => (1 - u) * X₀ j t + u * X₁ j t) d (Icc 0 1) t) ∨
      (∃ d, d ≠ 0 ∧
        HasDerivWithinAt (fun t => (1 - u) * Y₀ j t + u * Y₁ j t) d (Icc 0 1) t))
    (hsep : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - u) * X₀ j t + u * X₁ j t = (1 - u) * X₀ j' t' + u * X₁ j' t' →
      (1 - u) * Y₀ j t + u * Y₁ j t = (1 - u) * Y₀ j' t' + u * Y₁ j' t' →
      (j = j' ∧ t = t') ∨
        1 / 2 < |(1 - u) * H₀ j t + u * H₁ j t - ((1 - u) * H₀ j' t' + u * H₁ j' t')|)
    (hend : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      (1 - u) * X₀ j t + u * X₁ j t = (1 - u) * X₀ j' t' + u * X₁ j' t' →
      (j = j' ∧ t = t') ∨
        1 / 2 < |(1 - u) * H₀ j t + u * H₁ j t - ((1 - u) * H₀ j' t' + u * H₁ j' t')|) :
    IsRibbonFamily (fun j t => (1 - u) * X₀ j t + u * X₁ j t)
      (fun j t => (1 - u) * Y₀ j t + u * Y₁ j t) (fun j t => (1 - u) * H₀ j t + u * H₁ j t) := by
  have hseg : ∀ {f g : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc 0 1) → ContDiffOn ℝ ∞ g (Icc 0 1) →
      ContDiffOn ℝ ∞ (fun t => (1 - u) * f t + u * g t) (Icc 0 1) := fun hf hg =>
    (contDiffOn_const.mul hf).add (contDiffOn_const.mul hg)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun j => hseg (h₀.contDiffOn_fst j) (h₁.contDiffOn_fst j),
    fun j => hseg (h₀.contDiffOn_snd j) (h₁.contDiffOn_snd j),
    fun j => hseg (h₀.contDiffOn_height j) (h₁.contDiffOn_height j), ?_, ?_, hvel, hsep, hend⟩
  · intro j t ht
    have a := h₀.mem_Icc j t ht
    have b := h₁.mem_Icc j t ht
    have hu' : 0 ≤ 1 - u := sub_nonneg.2 hu.2
    exact ⟨add_nonneg (mul_nonneg hu' a.1) (mul_nonneg hu.1 b.1), by
      nlinarith [mul_nonneg hu' (sub_nonneg.2 a.2), mul_nonneg hu.1 (sub_nonneg.2 b.2)]⟩
  · intro j t ht
    have a := h₀.mem_Icc j t ht
    have b := h₁.mem_Icc j t ht
    constructor
    · intro h
      rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · refine (h₁.boundary_iff j t ht).1 ?_
        simpa using h
      · refine (h₀.boundary_iff j t ht).1 ?_
        rcases h with h | h
        · exact Or.inl (eq_zero_of_segment_eq_zero a.1 b.1 hu.1 hu1 h)
        · right
          have := eq_zero_of_segment_eq_zero (sub_nonneg.2 a.2) (sub_nonneg.2 b.2) hu.1 hu1
            (by linarith)
          linarith
    · rintro (rfl | rfl)
      · rw [← he0 j]
        rcases (h₀.boundary_iff j 0 h0).2 (Or.inl rfl) with h | h
        · left
          rw [h]
          ring
        · right
          rw [h]
          ring
      · rw [← he1 j]
        rcases (h₀.boundary_iff j 1 h1).2 (Or.inr rfl) with h | h
        · left
          rw [h]
          ring
        · right
          rw [h]
          ring

end Segment

/-! ### The two ribbons -/

/-- The signs of the two ribbons: `-1` for the first ribbon and `1` for the second. -/
def eps : Fin 2 → ℝ := ![-1, 1]

/-- The sign of the first ribbon. -/
theorem eps_zero : eps 0 = -1 := rfl

/-- The sign of the second ribbon. -/
theorem eps_one : eps 1 = 1 := rfl

/-- Two distinct indices of ribbons are `0` and `1` in some order. -/
theorem fin_two_ne {j j' : Fin 2} (h : j ≠ j') : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) := by
  revert j j'
  decide

/-- The signs of the ribbons are not zero. -/
theorem eps_ne_zero (j : Fin 2) : eps j ≠ 0 := by
  fin_cases j <;> norm_num [eps]

/-- The signs of the two ribbons differ by more than `1 / 2`. -/
theorem half_lt_abs_eps_sub {j j' : Fin 2} (h : j ≠ j') : 1 / 2 < |eps j - eps j'| := by
  rcases fin_two_ne h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [eps]

/-- The two end points of the parameter interval lie in it. -/
theorem mem_Icc_of_mem_pair {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : t ∈ Icc (0 : ℝ) 1 := by
  rcases ht with rfl | rfl
  · exact left_mem_Icc.2 zero_le_one
  · exact right_mem_Icc.2 zero_le_one

/-- The cut-off sigmoid of the affine parameter is strictly increasing on `[0, 1]`. -/
theorem xi_param_lt {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : t < t') : xi (param (-8) 8 t) < xi (param (-8) 8 t') := by
  refine xi_lt_xi (param_mem_Icc (by norm_num) ht).1 ?_ (param_mem_Icc (by norm_num) ht').2
  unfold param
  linarith

/-- The stages of the straight-line homotopy from the cut-off sigmoid of the affine parameter to
the identity are injective on `[0, 1]`. -/
theorem segment_xi_injOn {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : (1 - u) * xi (param (-8) 8 t) + u * t = (1 - u) * xi (param (-8) 8 t') + u * t') :
    t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd h (convex_lt hu (xi_param_lt ht ht' hlt) hlt).ne
  · exact heq
  · exact absurd h (convex_lt hu (xi_param_lt ht' ht hgt) hgt).ne'

/-- The last stage of the straight-line homotopy from a function to the identity has
derivative `1`. -/
theorem hasDerivWithinAt_segment_one (f : ℝ → ℝ) (t : ℝ) :
    HasDerivWithinAt (fun t => (1 - 1) * f t + 1 * t) 1 (Icc 0 1) t := by
  refine (hasDerivWithinAt_id t _).congr (fun s _ => ?_) ?_ <;> simp

/-! ### The crossing -/

/-- The crossing with the heights of its two ribbons moved along straight lines towards the
constant heights `-1` and `1`: the stages are families of ribbons of tangles. -/
theorem isRibbonFamily_cross_heights (u : ℝ) :
    IsRibbonFamily (fun (_ : Fin 2) t => xi (param (-8) 8 t))
      (fun j t => eps j * param (-8) 8 t)
      (fun j t => (1 - u) * (eps j * (hill (param (-8) 8 t) + rise (param (-8) 8 t))) +
        u * eps j) := by
  have h8 : ∀ s ∈ ({-8, 8} : Set ℝ), s ∈ Icc (-8 : ℝ) 8 := by
    rintro s (rfl | rfl) <;> constructor <;> norm_num
  have hg : ∀ s ∈ ({-8, 8} : Set ℝ), hill s + rise s = 1 := by
    rintro s (rfl | rfl)
    · rw [hill_of_one_le (by norm_num), rise_neg_eight, zero_add]
    · rw [hill_of_one_le (by norm_num), rise_eight, zero_add]
  refine isRibbonFamily_xi (M := fun _ s => s) (W := fun j s => eps j * s)
    (G := fun j s => (1 - u) * (eps j * (hill s + rise s)) + u * eps j) (fun _ => contDiff_id)
    (fun j => contDiff_const.mul contDiff_id)
    (fun j => (contDiff_const.mul (contDiff_const.mul (contDiff_hill.add contDiff_rise))).add
      contDiff_const) ?_ ?_ ?_ ?_
  · intro j s hs
    constructor
    · rintro (h | h)
      · exact Or.inl (le_antisymm h hs.1)
      · exact Or.inr (le_antisymm hs.2 h)
    · rintro (rfl | rfl)
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
  · intro j s _
    right
    have hd : deriv (fun s : ℝ => eps j * s) s = eps j := by simp
    rw [hd]
    exact eps_ne_zero j
  · intro j j' s hs s' hs' e0 e1
    obtain rfl : s = s' := xi_injOn hs hs' e0
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      have hgap := half_lt_abs_eps_sub hj
      have hne : eps j - eps j' ≠ 0 := by
        intro h0
        rw [h0] at hgap
        norm_num at hgap
      have e1' : eps j * s = eps j' * s := e1
      have hs0 : s = 0 := by
        have h2 : (eps j - eps j') * s = 0 := by rw [sub_mul, e1', sub_self]
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h hne
        · exact h
      subst hs0
      have e : (1 - u) * (eps j * (hill 0 + rise 0)) + u * eps j -
          ((1 - u) * (eps j' * (hill 0 + rise 0)) + u * eps j') = eps j - eps j' := by
        rw [hill_zero, rise_of_abs_le (by norm_num)]
        ring
      show 1 / 2 < |(1 - u) * (eps j * (hill 0 + rise 0)) + u * eps j -
          ((1 - u) * (eps j' * (hill 0 + rise 0)) + u * eps j')|
      rw [e]
      exact hgap
  · intro j j' s hs s' hs' e0
    obtain rfl : s = s' := xi_injOn (h8 s hs) (h8 s' hs') e0
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      have e : (1 - u) * (eps j * (hill s + rise s)) + u * eps j -
          ((1 - u) * (eps j' * (hill s + rise s)) + u * eps j') = eps j - eps j' := by
        rw [hg s hs]
        ring
      show 1 / 2 < |(1 - u) * (eps j * (hill s + rise s)) + u * eps j -
          ((1 - u) * (eps j' * (hill s + rise s)) + u * eps j')|
      rw [e]
      exact half_lt_abs_eps_sub hj

/-- The curves of the crossing with the constant heights `-1` and `1` are the ribbons of a
tangle. -/
theorem isRibbonFamily_cross_flat :
    IsRibbonFamily (fun (_ : Fin 2) t => xi (param (-8) 8 t))
      (fun j t => eps j * param (-8) 8 t) (fun j _ => eps j) :=
  (isRibbonFamily_cross_heights 1).congr rfl rfl
    (by funext j t; ring)

variable {L : Type*} (σ : Fin 2 → Bool → L)

/-- The crossing is isotopic to the tangle of the same curves at the constant heights `-1` and
`1`. -/
theorem isotopic_crossTangle_flat :
    (crossTangle σ).IsotopicB (ribbonTangle _ _ _ isRibbonFamily_cross_flat σ) := by
  have hc : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f (param (-8) 8 p.2)) (Icc 0 1 ×ˢ Icc 0 1) := fun hf =>
    (hf.comp ((HalfPlaneCrossing.contDiff_param (-8) 8).comp contDiff_snd)).contDiffOn
  refine isotopic_ribbonTangle_of_eq (X := fun _ _ t => xi (param (-8) 8 t))
    (Y := fun _ j t => eps j * param (-8) 8 t)
    (H := fun u j t => (1 - u) * (eps j * (hill (param (-8) 8 t) + rise (param (-8) 8 t))) +
      u * eps j) (fun _ => hc contDiff_xi) (fun j => hc (contDiff_const.mul contDiff_id)) ?_
    (fun u _ => isRibbonFamily_cross_heights u) isRibbonFamily_cross isRibbonFamily_cross_flat
    ?_ ?_ ?_ rfl rfl ?_ σ
  · intro j
    have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => eps j * (hill (param (-8) 8 t) +
        rise (param (-8) 8 t))) (Icc 0 1) :=
      (contDiff_const.mul ((contDiff_hill.add contDiff_rise).comp
        (HalfPlaneCrossing.contDiff_param (-8) 8))).contDiffOn
    exact contDiffOn_segment_prod h1 contDiffOn_const
  · funext j t
    fin_cases j <;> rfl
  · funext j t
    fin_cases j <;> simp [eps]
  · funext j t
    fin_cases j
    · show (1 - 0) * (eps 0 * (hill _ + rise _)) + 0 * eps 0 = -hill _ - rise _
      rw [eps_zero]
      ring
    · show (1 - 0) * (eps 1 * (hill _ + rise _)) + 0 * eps 1 = hill _ + rise _
      rw [eps_one]
      ring
  · funext j t
    ring

/-- The curves of the crossing at the constant heights `-1` and `1` are isotopic to two parallel
arcs, the second above the first. -/
theorem isotopic_flat_levelTangle :
    (ribbonTangle _ _ _ isRibbonFamily_cross_flat σ).IsotopicB
      (ribbonTangle _ _ _
        (isRibbonFamily_level injective_levels₂ separated_flat₂ separated_flat₂) σ) := by
  refine isotopic_ribbonTangle_segment _ _ (fun u hu => ?_) σ
  have hgap : ∀ {j j' : Fin 2}, j ≠ j' → ∀ t t' : ℝ,
      1 / 2 < |(1 - u) * eps j + u * ((![0, 1] : Fin 2 → ℝ) j +
          ((![0, 1] : Fin 2 → ℝ) j - (![0, 1] : Fin 2 → ℝ) j) * t) -
        ((1 - u) * eps j' + u * ((![0, 1] : Fin 2 → ℝ) j' +
          ((![0, 1] : Fin 2 → ℝ) j' - (![0, 1] : Fin 2 → ℝ) j') * t'))| := by
    intro j j' hj t t'
    refine half_lt_abs_segment_sub hu ?_
    rcases fin_two_ne hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [eps]
  refine isRibbonFamily_segment isRibbonFamily_cross_flat
    (isRibbonFamily_level injective_levels₂ separated_flat₂ separated_flat₂) hu
    (fun j => ?_) (fun j => ?_) ?_ ?_ ?_
  · show xi (param (-8) 8 0) = 0
    rw [param_zero, xi_neg_eight]
  · show xi (param (-8) 8 1) = 1
    rw [param_one, xi_eight]
  · intro j t _
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_segment_one _ t⟩
    · right
      refine ⟨(1 - u) * (eps j * (8 - -8)),
        mul_ne_zero (sub_pos.2 hu1).ne' (mul_ne_zero (eps_ne_zero j) (by norm_num)), ?_⟩
      exact ((((hasDerivAt_param (-8) 8 t).const_mul (eps j)).const_mul (1 - u)).add_const
        _).hasDerivWithinAt
  · intro j j' t ht t' ht' e0 _
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, segment_xi_injOn hu ht ht' e0⟩
    · exact Or.inr (hgap hj t t')
  · intro j j' t ht t' ht' e0
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, segment_xi_injOn hu (mem_Icc_of_mem_pair ht) (mem_Icc_of_mem_pair ht') e0⟩
    · exact Or.inr (hgap hj t t')

/-- The crossing is isotopic to two parallel arcs, the second above the first. -/
theorem mk_crossTangle :
    (Quot.mk _ (crossTangle σ) : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) =
      Quot.mk _ (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂
        separated_flat₂ σ) := by
  rw [levelTangle_eq_ribbonTangle]
  exact (Quot.sound (isotopic_crossTangle_flat σ)).trans
    (Quot.sound (isotopic_flat_levelTangle σ))

/-! ### The `∞`-smoothing -/

/-- The `∞`-smoothing is isotopic to two parallel arcs of which the first is the higher one on
the left edge and the lower one on the right edge: a stage of the straight-line homotopy. -/
theorem isRibbonFamily_infty_segment
    (h₀ : IsRibbonFamily (fun (_ : Fin 2) t => xi (param (-8) 8 t))
      (fun j t => eps j * smoothAbs (param (-8) 8 t))
      (fun j t => eps j * orise (param (-8) 8 t))) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsRibbonFamily (fun (_ : Fin 2) t => (1 - u) * xi (param (-8) 8 t) + u * t)
      (fun j t => (1 - u) * (eps j * smoothAbs (param (-8) 8 t)) + u * (![0, 1] : Fin 2 → ℝ) j)
      (fun j t => (1 - u) * (eps j * orise (param (-8) 8 t)) +
        u * ((![1, 0] : Fin 2 → ℝ) j +
          ((![0, 1] : Fin 2 → ℝ) j - (![1, 0] : Fin 2 → ℝ) j) * t)) := by
  refine isRibbonFamily_segment h₀
    (isRibbonFamily_level injective_levels₂ separated_twist₂ separated_flat₂) hu
    (fun j => ?_) (fun j => ?_) ?_ ?_ ?_
  · show xi (param (-8) 8 0) = 0
    rw [param_zero, xi_neg_eight]
  · show xi (param (-8) 8 1) = 1
    rw [param_one, xi_eight]
  · intro j t _
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_segment_one _ t⟩
    · rcases lt_or_ge |param (-8) 8 t| 7 with h7 | h7
      · left
        have h2 := Real.sigmoid_pos (param (-8) 8 t)
        have h3 := Real.sigmoid_lt_one (param (-8) 8 t)
        have hpos : 0 < Real.sigmoid (param (-8) 8 t) * (1 - Real.sigmoid (param (-8) 8 t)) *
            (8 - -8) := mul_pos (mul_pos h2 (by linarith)) (by norm_num)
        have h1 : HasDerivAt (fun t => xi (param (-8) 8 t))
            (Real.sigmoid (param (-8) 8 t) * (1 - Real.sigmoid (param (-8) 8 t)) * (8 - -8)) t :=
          (hasDerivAt_xi h7).comp t (hasDerivAt_param (-8) 8 t)
        refine ⟨_, ?_, ((h1.const_mul (1 - u)).add
          ((hasDerivAt_id t).const_mul u)).hasDerivWithinAt⟩
        exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu1) hpos)
          (mul_nonneg hu.1 zero_le_one)).ne'
      · right
        have hd : deriv smoothAbs (param (-8) 8 t) ≠ 0 := by
          rcases le_abs.1 h7 with h' | h'
          · rw [HalfPlaneCrossing.deriv_smoothAbs_of_lt (by linarith)]
            exact one_ne_zero
          · rw [HalfPlaneCrossing.deriv_smoothAbs_of_lt_neg (by linarith)]
            norm_num
        have h1 : HasDerivAt (fun t => smoothAbs (param (-8) 8 t))
            (deriv smoothAbs (param (-8) 8 t) * (8 - -8)) t :=
          ((contDiff_smoothAbs.differentiable (by simp)) _).hasDerivAt.comp t
            (hasDerivAt_param (-8) 8 t)
        refine ⟨(1 - u) * (eps j * (deriv smoothAbs (param (-8) 8 t) * (8 - -8))),
          mul_ne_zero (sub_pos.2 hu1).ne' (mul_ne_zero (eps_ne_zero j)
            (mul_ne_zero hd (by norm_num))), ?_⟩
        exact (((h1.const_mul (eps j)).const_mul (1 - u)).add_const _).hasDerivWithinAt
  · intro j j' t ht t' ht' e0 e1
    obtain rfl : t = t' := segment_xi_injOn hu ht ht' e0
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · exfalso
      have h1 := one_le_smoothAbs (param (-8) 8 t)
      have h2 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1)
      have key : (1 - u) * (eps 0 * smoothAbs (param (-8) 8 t)) + u * (![0, 1] : Fin 2 → ℝ) 0 <
          (1 - u) * (eps 1 * smoothAbs (param (-8) 8 t)) + u * (![0, 1] : Fin 2 → ℝ) 1 := by
        norm_num [eps]
        nlinarith [hu.1, hu.2]
      rcases fin_two_ne hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key.ne e1
      · exact key.ne' e1
  · intro j j' t ht t' ht' e0
    obtain rfl : t = t' :=
      segment_xi_injOn hu (mem_Icc_of_mem_pair ht) (mem_Icc_of_mem_pair ht') e0
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      refine half_lt_abs_segment_sub hu ?_
      rcases fin_two_ne hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht with rfl | rfl <;>
        norm_num [eps, param_zero, param_one, orise_eight, orise_neg_eight]

variable {L : Type*} (σ : Fin 2 → Bool → L)

/-- The `∞`-smoothing is isotopic to two parallel arcs of which the first is the higher one
on the left edge and the lower one on the right edge. -/
theorem mk_inftyTangle :
    (Quot.mk _ (inftyTangle σ) : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) =
      Quot.mk _ (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂
        separated_flat₂ (inftyLabels σ)) := by
  have eX : (fun (j : Fin 2) t => xi ((![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t))) = fun _ t => xi (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> rfl
  have eY : (fun (j : Fin 2) t => (![fun s => -smoothAbs s, fun s => smoothAbs s] :
      Fin 2 → ℝ → ℝ) j (param (-8) 8 t)) = fun j t => eps j * smoothAbs (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> simp [eps]
  have eH : (fun (j : Fin 2) t => (![fun s => -orise s, fun s => orise s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t)) = fun j t => eps j * orise (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> simp [eps]
  have h₀ := isRibbonFamily_infty.congr eX eY eH
  have e : inftyTangle σ = ribbonTangle _ _ _ h₀ (inftyLabels σ) :=
    ribbonTangle_congr isRibbonFamily_infty h₀ eX eY eH _
  rw [e, levelTangle_eq_ribbonTangle]
  exact Quot.sound (isotopic_ribbonTangle_segment h₀ _
    (fun u hu => isRibbonFamily_infty_segment h₀ hu) _)

/-! ### The `0`-smoothing -/

/-- The left arcs of the stages of the straight-line homotopy from the `0`-smoothing to the two
caps stay in the left half of the strip. -/
theorem zero_segment_lt_half {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - u) * xi (eps 0 * smoothAbs (param (-8) 8 t)) + u * capX 0 t < 1 / 2 := by
  have h1 : xi (eps 0 * smoothAbs (param (-8) 8 t)) < 1 / 2 :=
    xi_lt_half (by rw [eps_zero]; linarith [smoothAbs_pos (param (-8) 8 t)])
  have h2 : capX 0 t < 1 / 2 := by
    have hpos : 0 < 1 + t * (1 - t) := by nlinarith [ht.1, ht.2]
    show t * (1 - t) / (1 + t * (1 - t)) < 1 / 2
    rw [div_lt_iff₀ hpos]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have := convex_lt hu h1 h2
  linarith

/-- The right arcs of the stages of the straight-line homotopy from the `0`-smoothing to the two
caps stay in the right half of the strip. -/
theorem half_lt_zero_segment {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 < (1 - u) * xi (eps 1 * smoothAbs (param (-8) 8 t)) + u * capX 1 t := by
  have h1 : 1 / 2 < xi (eps 1 * smoothAbs (param (-8) 8 t)) :=
    half_lt_xi (by rw [eps_one]; linarith [smoothAbs_pos (param (-8) 8 t)])
  have h2 : 1 / 2 < capX 1 t := by
    have hpos : 0 < 1 + t * (1 - t) := by nlinarith [ht.1, ht.2]
    show 1 / 2 < 1 / (1 + t * (1 - t))
    rw [lt_div_iff₀ hpos]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have := convex_lt hu h1 h2
  linarith

/-- The `0`-smoothing is isotopic to the two caps: a stage of the straight-line homotopy. -/
theorem isRibbonFamily_zero_segment
    (h₀ : IsRibbonFamily (fun (j : Fin 2) t => xi (eps j * smoothAbs (param (-8) 8 t)))
      (fun _ t => param (-8) 8 t) (fun j t => eps j * orise (param (-8) 8 t))) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsRibbonFamily
      (fun (j : Fin 2) t => (1 - u) * xi (eps j * smoothAbs (param (-8) 8 t)) + u * capX j t)
      (fun j t => (1 - u) * param (-8) 8 t + u * capY j t)
      (fun j t => (1 - u) * (eps j * orise (param (-8) 8 t)) + u * capH j t) := by
  have hs0 : smoothAbs (-8) = 8 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hs1 : smoothAbs 8 = 8 := smoothAbs_of_ge (by norm_num)
  have hne : ∀ {j j' : Fin 2}, j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (1 - u) * xi (eps j * smoothAbs (param (-8) 8 t)) + u * capX j t ≠
        (1 - u) * xi (eps j' * smoothAbs (param (-8) 8 t')) + u * capX j' t' := by
    intro j j' hj t ht t' ht' e
    have a := zero_segment_lt_half hu ht
    have a' := zero_segment_lt_half hu ht'
    have b := half_lt_zero_segment hu ht
    have b' := half_lt_zero_segment hu ht'
    rcases fin_two_ne hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  refine isRibbonFamily_segment h₀ isRibbonFamily_cap hu (fun j => ?_) (fun j => ?_) ?_ ?_ ?_
  · fin_cases j <;> simp [eps, capX, param_zero, hs0, xi_neg_eight, xi_eight]
  · fin_cases j <;> simp [eps, capX, param_one, hs1, xi_neg_eight, xi_eight]
  · intro j t _
    right
    refine ⟨(1 - u) * (8 - -8) + u * (16 * 1), ?_, ?_⟩
    · have e : (1 - u) * (8 - -8) + u * (16 * 1) = 16 := by ring
      rw [e]
      norm_num
    · exact (((hasDerivAt_param (-8) 8 t).const_mul (1 - u)).add
        ((((hasDerivAt_id t).const_mul 16).sub_const 8).const_mul u)).hasDerivWithinAt
  · intro j j' t ht t' ht' e0 e1
    by_cases hj : j = j'
    · refine Or.inl ⟨hj, ?_⟩
      have e1' : (1 - u) * param (-8) 8 t + u * (16 * t - 8) =
          (1 - u) * param (-8) 8 t' + u * (16 * t' - 8) := e1
      unfold param at e1'
      linarith
    · exact absurd e0 (hne hj t ht t' ht')
  · intro j j' t ht t' ht' e0
    by_cases hj : j = j'
    · subst hj
      by_cases htt : t = t'
      · exact Or.inl ⟨rfl, htt⟩
      · right
        refine half_lt_abs_segment_sub hu ?_
        fin_cases j <;> rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;>
          first
          | exact absurd rfl htt
          | norm_num [eps, capH, param_zero, param_one, orise_eight, orise_neg_eight]
    · exact absurd e0 (hne hj t (mem_Icc_of_mem_pair ht) t' (mem_Icc_of_mem_pair ht'))

/-- The `0`-smoothing is isotopic to the two caps. -/
theorem mk_zeroTangle :
    (Quot.mk _ (zeroTangle σ) : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) =
      Quot.mk _ (capTangle (zeroLabels σ)) := by
  have eX : (fun (j : Fin 2) t => xi ((![fun s => -smoothAbs s, fun s => smoothAbs s] :
      Fin 2 → ℝ → ℝ) j (param (-8) 8 t))) =
      fun j t => xi (eps j * smoothAbs (param (-8) 8 t)) := by
    funext j t
    fin_cases j <;> simp [eps]
  have eY : (fun (j : Fin 2) t => (![fun s => s, fun s => s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t)) = fun _ t => param (-8) 8 t := by
    funext j t
    fin_cases j <;> rfl
  have eH : (fun (j : Fin 2) t => (![fun s => -orise s, fun s => orise s] : Fin 2 → ℝ → ℝ) j
      (param (-8) 8 t)) = fun j t => eps j * orise (param (-8) 8 t) := by
    funext j t
    fin_cases j <;> simp [eps]
  have h₀ := isRibbonFamily_zero.congr eX eY eH
  have e : zeroTangle σ = ribbonTangle _ _ _ h₀ (zeroLabels σ) :=
    ribbonTangle_congr isRibbonFamily_zero h₀ eX eY eH _
  rw [e, capTangle]
  exact Quot.sound (isotopic_ribbonTangle_segment h₀ isRibbonFamily_cap
    (fun u hu => isRibbonFamily_zero_segment h₀ hu) _)

end Bigon

end Skein

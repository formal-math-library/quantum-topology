/-
A turn of a tangle diagram crossed by a strand: the word that a window of the plane reads when
a strand crosses one leg of a cap or of a cup.
-/
import Canon.Lemmas.Tangle.EventBirthWord
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.LevelCut

/-!
# A turn crossed by a strand

A window of the plane in which a tangle diagram consists of two branches: a branch with one
critical point of the height, a cap or a cup, and a strand that is steeper than this branch and
crosses it (`TangleB.IsCrossTurnWindow`).  When the crossing does not sit at the critical point,
the window reads a word of two slabs, a crossing on one leg and the cap or cup
(`TangleB.IsCrossTurnWindow.isWordIn_cap`, `TangleB.IsCrossTurnWindow.isWordIn_cup`); in any case
the levels other than those of the critical point and of the crossing are regular
(`TangleB.IsCrossTurnWindow.exists_isLevelWord`).
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-! ### Two plane curves over common levels -/

/-- Cauchy's mean value theorem between two points of an interval, in either order. -/
theorem exists_mul_eq_mul_of_hasDerivAt {f g f' g' : ℝ → ℝ} {p q : ℝ}
    (hf : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Icc p q, HasDerivAt g (g' t) t)
    {s t : ℝ} (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) :
    ∃ r ∈ Icc p q, (g s - g t) * f' r = (f s - f t) * g' r := by
  have key : ∀ s t, s ∈ Icc p q → t ∈ Icc p q → s < t →
      ∃ r ∈ Icc p q, (g s - g t) * f' r = (f s - f t) * g' r := by
    intro s t hs ht hlt
    have hsub : Icc s t ⊆ Icc p q := Icc_subset_Icc hs.1 ht.2
    obtain ⟨r, hr, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hlt
      (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hf x (hsub (Ioo_subset_Icc_self hx))) g g'
      (fun x hx => (hg x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hg x (hsub (Ioo_subset_Icc_self hx)))
    exact ⟨r, hsub (Ioo_subset_Icc_self hr), by linarith⟩
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact key s t hs ht hlt
  · exact ⟨s, hs, by simp⟩
  · obtain ⟨r, hr, h⟩ := key t s ht hs hgt
    exact ⟨r, hr, by linarith⟩

/-- A function whose derivative does not vanish on an interval is injective there. -/
theorem ne_of_hasDerivAt_ne_zero {f f' : ℝ → ℝ} {p q : ℝ}
    (hf : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (h0 : ∀ t ∈ Icc p q, f' t ≠ 0) {s t : ℝ}
    (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) (hne : s ≠ t) : f s ≠ f t := by
  obtain ⟨r, hr, h⟩ := exists_mul_eq_mul_of_hasDerivAt (g := id) (g' := fun _ => 1) hf
    (fun x _ => hasDerivAt_id x) hs ht
  intro he
  rw [he, sub_self, zero_mul] at h
  exact mul_ne_zero (sub_ne_zero.2 hne) (h0 r hr) h

/-- A continuous function without zeros on an interval that is positive at one point of the
interval is positive on the interval. -/
theorem pos_of_pos_of_forall_ne_zero {φ : ℝ → ℝ} {p q : ℝ} (hφ : ContinuousOn φ (Icc p q))
    (h0 : ∀ t ∈ Icc p q, φ t ≠ 0) {s t : ℝ} (hs : s ∈ Icc p q) (ht : t ∈ Icc p q)
    (h : 0 < φ s) : 0 < φ t := by
  by_contra hcon
  have hlt : φ t < 0 := lt_of_le_of_ne (not_lt.1 hcon) (h0 t ht)
  have hsub : uIcc s t ⊆ Icc p q := uIcc_subset_Icc hs ht
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc (hφ.mono hsub)
    (show (0 : ℝ) ∈ uIcc (φ s) (φ t) from mem_uIcc.2 (Or.inr ⟨hlt.le, h.le⟩))
  exact h0 r (hsub hr) hr0

/-- **The flatter branch moves further.**  Let two plane curves be given by their abscissas
`X₁`, `X₂` and heights `Z₁`, `Z₂` on two intervals of parameters, the first curve flatter than
the second at all pairs of parameters.  Between two pairs of points at the same heights, the
abscissa changes less along the second curve than along the first. -/
theorem abs_sub_lt_abs_sub_of_flat {X₁ Z₁ X₂ Z₂ X₁' Z₁' X₂' Z₂' : ℝ → ℝ} {p₁ q₁ p₂ q₂ : ℝ}
    (hX₁ : ∀ t ∈ Icc p₁ q₁, HasDerivAt X₁ (X₁' t) t)
    (hZ₁ : ∀ t ∈ Icc p₁ q₁, HasDerivAt Z₁ (Z₁' t) t)
    (hX₂ : ∀ t ∈ Icc p₂ q₂, HasDerivAt X₂ (X₂' t) t)
    (hZ₂ : ∀ t ∈ Icc p₂ q₂, HasDerivAt Z₂ (Z₂' t) t)
    (hflat : ∀ t ∈ Icc p₁ q₁, ∀ t' ∈ Icc p₂ q₂, |Z₁' t * X₂' t'| < |X₁' t * Z₂' t'|)
    {s t s' t' : ℝ} (hs : s ∈ Icc p₁ q₁) (ht : t ∈ Icc p₁ q₁) (hs' : s' ∈ Icc p₂ q₂)
    (ht' : t' ∈ Icc p₂ q₂) (hne : s ≠ t) (hlev : Z₁ s - Z₁ t = Z₂ s' - Z₂ t') :
    |X₂ s' - X₂ t'| < |X₁ s - X₁ t| := by
  obtain ⟨r, hr, e₁⟩ := exists_mul_eq_mul_of_hasDerivAt hX₁ hZ₁ hs ht
  obtain ⟨r', hr', e₂⟩ := exists_mul_eq_mul_of_hasDerivAt hX₂ hZ₂ hs' ht'
  have hfl := hflat r hr r' hr'
  rw [abs_mul, abs_mul] at hfl
  have hd : X₁ s ≠ X₁ t := by
    refine ne_of_hasDerivAt_ne_zero hX₁ (fun x hx h0 => ?_) hs ht hne
    have := hflat x hx s' hs'
    rw [h0, zero_mul, abs_zero] at this
    exact absurd this (not_lt.2 (abs_nonneg _))
  have ha : 0 < |X₁ s - X₁ t| := abs_pos.2 (sub_ne_zero.2 hd)
  by_contra hcon
  rw [not_lt] at hcon
  have a₁ : |Z₁ s - Z₁ t| * |X₁' r| = |X₁ s - X₁ t| * |Z₁' r| := by
    rw [← abs_mul, ← abs_mul, e₁]
  have a₂ : |Z₁ s - Z₁ t| * |X₂' r'| = |X₂ s' - X₂ t'| * |Z₂' r'| := by
    rw [hlev, ← abs_mul, ← abs_mul, e₂]
  have k1 : |X₂ s' - X₂ t'| * |Z₂' r'| * |X₁' r| = |X₁ s - X₁ t| * |Z₁' r| * |X₂' r'| := by
    rw [← a₂, ← a₁]
    ring
  have k2 : 0 < |X₁ s - X₁ t| * (|X₁' r| * |Z₂' r'| - |Z₁' r| * |X₂' r'|) :=
    mul_pos ha (sub_pos.2 hfl)
  have k3 : |X₁ s - X₁ t| * (|Z₂' r'| * |X₁' r|) ≤ |X₂ s' - X₂ t'| * (|Z₂' r'| * |X₁' r|) :=
    mul_le_mul_of_nonneg_right hcon (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  nlinarith [k1, k2, k3]

/-- Of two slopes, the second smaller in absolute value than the first, the first is the larger
one when it is positive and the smaller one when it is negative. -/
theorem div_lt_div_of_abs_mul_lt {x z x' z' : ℝ} (hz : z ≠ 0) (hz' : z' ≠ 0)
    (h : |z * x'| < |x * z'|) :
    (0 < x / z → x' / z' < x / z) ∧ (x / z < 0 → x / z < x' / z') := by
  have habs : |x' / z'| < |x / z| := by
    rw [abs_div, abs_div, div_lt_div_iff₀ (abs_pos.2 hz') (abs_pos.2 hz), ← abs_mul, ← abs_mul,
      mul_comm x' z]
    exact h
  constructor
  · intro hpos
    rw [abs_of_pos hpos] at habs
    exact (le_abs_self _).trans_lt habs
  · intro hneg
    rw [abs_of_neg hneg] at habs
    linarith [neg_le_abs (x' / z')]

/-! ### Windows with one or no point of a level -/

/-- A window without points of the level has the empty strand word. -/
theorem isStrandWord_nil_of_forall_notMem {T : TangleB a c} {x₀ x₁ z : ℝ}
    (h : ∀ j, j ∉ T.levelJets x₀ x₁ z) : T.IsStrandWord x₀ x₁ z [] :=
  ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj => absurd hj (h j)⟩,
    List.Pairwise.nil, fun _ hj => absurd hj List.not_mem_nil, rfl⟩

/-- A window with exactly one point of the level, a regular point of the height, has the strand
word of one letter, the direction of the point. -/
theorem isStrandWord_singleton_of_forall_eq {T : TangleB a c} {x₀ x₁ z : ℝ}
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.levelJets x₀ x₁ z)
    (huniq : ∀ j' ∈ T.levelJets x₀ x₁ z, j' = j) (hne : j.2.2.2 ≠ 0) {b : Bool}
    (hb : b = true ↔ j.2.2.2 < 0) : T.IsStrandWord x₀ x₁ z [b] := by
  refine ⟨[j], fun j' => ?_, List.pairwise_singleton _ _, fun j' hj' => ?_, ?_⟩
  · rw [List.mem_singleton]
    exact ⟨fun e => e ▸ hj, huniq j'⟩
  · rw [List.mem_singleton.1 hj']
    exact hne
  · have hb' : b = decide (j.2.2.2 < 0) := by
      cases b <;> simp_all
    rw [hb']
    rfl

/-! ### The window of a turn crossed by a strand -/

/-- **A turn crossed by a strand, in a window.**  In the window `[x₀, x₁] × [a', b']` the diagram
of `T` consists of two branches: the branch of parameters `(p₁, q₁)` on the component `κ₁`,
with one critical point of the height at the parameter `τ`, a nondegenerate maximum when `top`
holds and a minimum otherwise, before and after which the height is strictly monotone, and the
branch of parameters `(p₂, q₂)` on the component `κ₂`.  The first branch is flatter than the
second at all pairs of parameters, its ends lie beyond the window on the side away from the
critical point, the ends of the second branch lie beyond the window on its two sides, the
critical point lies in the window, and the two branches cross in the window at the parameters
`A` and `B`, at different depths. -/
structure IsCrossTurnWindow (T : TangleB a c) (x₀ x₁ a' b' : ℝ) (top : Bool)
    (κ₁ : Fin a ⊕ Fin c) (p₁ q₁ τ A : ℝ) (κ₂ : Fin a ⊕ Fin c) (p₂ q₂ B : ℝ) : Prop where
  /-- The critical parameter lies on the first branch. -/
  mem_turn : τ ∈ Ioo p₁ q₁
  /-- The first parameter of the crossing lies on the first branch. -/
  mem_cross₁ : A ∈ Ioo p₁ q₁
  /-- The second parameter of the crossing lies on the second branch. -/
  mem_cross₂ : B ∈ Ioo p₂ q₂
  /-- The parameters of the first branch are parameters of its component. -/
  subset₁ : Ioo p₁ q₁ ⊆ familyDomain κ₁
  /-- The parameters of the second branch are parameters of its component. -/
  subset₂ : Ioo p₂ q₂ ⊆ familyDomain κ₂
  /-- Every point of the tangle over the closed window lies on one of the two branches. -/
  cover : ∀ j ∈ T.jets, j.1.1 ∈ Icc x₀ x₁ → j.1.2.2 ∈ Icc a' b' →
    (∃ t ∈ Ioo p₁ q₁, j = (T.comp κ₁ t, deriv (T.comp κ₁) t)) ∨
      ∃ t ∈ Ioo p₂ q₂, j = (T.comp κ₂ t, deriv (T.comp κ₂) t)
  /-- The first branch lies over the open interval of abscissas of the window. -/
  fst_mem₁ : ∀ t ∈ Icc p₁ q₁, (T.comp κ₁ t).1 ∈ Ioo x₀ x₁
  /-- The second branch lies over the open interval of abscissas of the window. -/
  fst_mem₂ : ∀ t ∈ Icc p₂ q₂, (T.comp κ₂ t).1 ∈ Ioo x₀ x₁
  /-- The parameter `τ` is a critical point of the height. -/
  deriv_eq_zero : (deriv (T.comp κ₁) τ).2.2 = 0
  /-- The critical point is a nondegenerate maximum or minimum. -/
  deriv2 : if top then iteratedDeriv 2 (fun σ => (T.comp κ₁ σ).2.2) τ < 0
    else 0 < iteratedDeriv 2 (fun σ => (T.comp κ₁ σ).2.2) τ
  /-- Before the critical point the first branch goes towards its level. -/
  deriv_before : ∀ t ∈ Ico p₁ τ,
    if top then 0 < (deriv (T.comp κ₁) t).2.2 else (deriv (T.comp κ₁) t).2.2 < 0
  /-- After the critical point the first branch goes away from its level. -/
  deriv_after : ∀ t ∈ Ioc τ q₁,
    if top then (deriv (T.comp κ₁) t).2.2 < 0 else 0 < (deriv (T.comp κ₁) t).2.2
  /-- The first branch is flatter than the second. -/
  flat : ∀ t ∈ Icc p₁ q₁, ∀ t' ∈ Icc p₂ q₂,
    |(deriv (T.comp κ₁) t).2.2 * (deriv (T.comp κ₂) t').1| <
      |(deriv (T.comp κ₁) t).1 * (deriv (T.comp κ₂) t').2.2|
  /-- The ends of the first branch lie beyond the window, away from the critical point. -/
  ends₁ : if top then (T.comp κ₁ p₁).2.2 < a' ∧ (T.comp κ₁ q₁).2.2 < a'
    else b' < (T.comp κ₁ p₁).2.2 ∧ b' < (T.comp κ₁ q₁).2.2
  /-- The ends of the second branch lie beyond the window, on its two sides. -/
  ends₂ : ((T.comp κ₂ p₂).2.2 < a' ∧ b' < (T.comp κ₂ q₂).2.2) ∨
    ((T.comp κ₂ q₂).2.2 < a' ∧ b' < (T.comp κ₂ p₂).2.2)
  /-- The critical point lies in the window. -/
  turn_mem : (T.comp κ₁ τ).2.2 ∈ Ioo a' b'
  /-- The two branches cross at the parameters `A` and `B`. -/
  proj_eq : proj (T.comp κ₁ A) = proj (T.comp κ₂ B)
  /-- The crossing lies in the window. -/
  cross_mem : (T.comp κ₁ A).2.2 ∈ Ioo a' b'
  /-- The two points of the crossing have different depths. -/
  depth_ne : (T.comp κ₁ A).2.1 ≠ (T.comp κ₂ B).2.1

namespace IsCrossTurnWindow

variable {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {top : Bool} {κ₁ κ₂ : Fin a ⊕ Fin c}
  {p₁ q₁ τ A p₂ q₂ B : ℝ}

/-- The first branch is nowhere vertical. -/
theorem deriv_fst_ne_zero (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {t : ℝ} (ht : t ∈ Icc p₁ q₁) : (deriv (T.comp κ₁) t).1 ≠ 0 := by
  intro h0
  have := h.flat t ht B (Ioo_subset_Icc_self h.mem_cross₂)
  rw [h0, zero_mul, abs_zero] at this
  exact absurd this (not_lt.2 (abs_nonneg _))

/-- The second branch is nowhere horizontal. -/
theorem deriv_height_ne_zero₂ (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {t : ℝ} (ht : t ∈ Icc p₂ q₂) : (deriv (T.comp κ₂) t).2.2 ≠ 0 := by
  intro h0
  have := h.flat τ (Ioo_subset_Icc_self h.mem_turn) t ht
  rw [h0, mul_zero, abs_zero] at this
  exact absurd this (not_lt.2 (abs_nonneg _))

/-- Different parameters of the first branch have different abscissas. -/
theorem fst_ne (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {s t : ℝ}
    (hs : s ∈ Icc p₁ q₁) (ht : t ∈ Icc p₁ q₁) (hne : s ≠ t) :
    (T.comp κ₁ s).1 ≠ (T.comp κ₁ t).1 :=
  ne_of_hasDerivAt_ne_zero (f := fun σ => (T.comp κ₁ σ).1)
    (f' := fun σ => (deriv (T.comp κ₁) σ).1) (fun x _ => T.hasDerivAt_comp_fst κ₁ x)
    (fun _ hx => h.deriv_fst_ne_zero hx) hs ht hne

/-- Different parameters of the second branch have different heights. -/
theorem height_ne₂ (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {s t : ℝ}
    (hs : s ∈ Icc p₂ q₂) (ht : t ∈ Icc p₂ q₂) (hne : s ≠ t) :
    (T.comp κ₂ s).2.2 ≠ (T.comp κ₂ t).2.2 :=
  ne_of_hasDerivAt_ne_zero (f := fun σ => (T.comp κ₂ σ).2.2)
    (f' := fun σ => (deriv (T.comp κ₂) σ).2.2) (fun x _ => T.hasDerivAt_comp_height κ₂ x)
    (fun _ hx => h.deriv_height_ne_zero₂ hx) hs ht hne

/-- The horizontal velocity has one sign along the first branch: it is positive exactly when
the abscissa increases with the parameter. -/
theorem deriv_fst_pos_iff (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {s t r : ℝ} (hs : s ∈ Icc p₁ q₁) (ht : t ∈ Icc p₁ q₁) (hr : r ∈ Icc p₁ q₁) (hst : s < t) :
    0 < (deriv (T.comp κ₁) r).1 ↔ (T.comp κ₁ s).1 < (T.comp κ₁ t).1 := by
  obtain ⟨r₀, hr₀, e⟩ := exists_mul_eq_mul_of_hasDerivAt (f := fun σ => (T.comp κ₁ σ).1)
    (f' := fun σ => (deriv (T.comp κ₁) σ).1) (g := id) (g' := fun _ => 1)
    (fun x _ => T.hasDerivAt_comp_fst κ₁ x) (fun x _ => hasDerivAt_id x) ht hs
  simp only [id, mul_one] at e
  have hc : ContinuousOn (fun σ => (deriv (T.comp κ₁) σ).1) (Icc p₁ q₁) :=
    ((T.comp_contDiff κ₁).continuous_deriv (by simp)).fst.continuousOn
  have h0 : ∀ x ∈ Icc p₁ q₁, (fun σ => (deriv (T.comp κ₁) σ).1) x ≠ 0 :=
    fun x hx => h.deriv_fst_ne_zero hx
  constructor
  · intro hpos
    have := pos_of_pos_of_forall_ne_zero hc h0 hr hr₀ hpos
    nlinarith [mul_pos (sub_pos.2 hst) this]
  · intro hlt
    have h1 : 0 < (deriv (T.comp κ₁) r₀).1 := by
      by_contra hcon
      nlinarith [mul_nonneg (sub_pos.2 hst).le (neg_nonneg.2 (not_lt.1 hcon))]
    exact pos_of_pos_of_forall_ne_zero hc h0 hr₀ hr h1

/-- The vertical velocity has one sign along the second branch. -/
theorem deriv_height_neg_iff₂ (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {t : ℝ} (ht : t ∈ Icc p₂ q₂) :
    (deriv (T.comp κ₂) t).2.2 < 0 ↔ (deriv (T.comp κ₂) B).2.2 < 0 := by
  have hB : B ∈ Icc p₂ q₂ := Ioo_subset_Icc_self h.mem_cross₂
  have hc : ContinuousOn (fun σ => -(deriv (T.comp κ₂) σ).2.2) (Icc p₂ q₂) :=
    ((T.comp_contDiff κ₂).continuous_deriv (by simp)).snd.snd.neg.continuousOn
  have h0 : ∀ x ∈ Icc p₂ q₂, (fun σ => -(deriv (T.comp κ₂) σ).2.2) x ≠ 0 :=
    fun x hx => neg_ne_zero.2 (h.deriv_height_ne_zero₂ hx)
  constructor
  · intro hneg
    have := pos_of_pos_of_forall_ne_zero hc h0 ht hB (neg_pos.2 hneg)
    exact neg_pos.1 this
  · intro hneg
    have := pos_of_pos_of_forall_ne_zero hc h0 hB ht (neg_pos.2 hneg)
    exact neg_pos.1 this

/-- **The strand stays on the side of the crossing.**  At a common level of the two branches,
the point of the first branch lies on the right of the point of the second branch exactly when
it lies on the right of the crossing, and on its left exactly when it lies on the left of the
crossing. -/
theorem fst_lt_iff (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {s s' : ℝ}
    (hs : s ∈ Icc p₁ q₁) (hs' : s' ∈ Icc p₂ q₂)
    (hz : (T.comp κ₁ s).2.2 = (T.comp κ₂ s').2.2) :
    ((T.comp κ₂ s').1 < (T.comp κ₁ s).1 ↔ (T.comp κ₁ A).1 < (T.comp κ₁ s).1) ∧
      ((T.comp κ₁ s).1 < (T.comp κ₂ s').1 ↔ (T.comp κ₁ s).1 < (T.comp κ₁ A).1) := by
  have hA : A ∈ Icc p₁ q₁ := Ioo_subset_Icc_self h.mem_cross₁
  have hB : B ∈ Icc p₂ q₂ := Ioo_subset_Icc_self h.mem_cross₂
  have xA : (T.comp κ₁ A).1 = (T.comp κ₂ B).1 := (Prod.ext_iff.1 h.proj_eq).1
  have zA : (T.comp κ₁ A).2.2 = (T.comp κ₂ B).2.2 := (Prod.ext_iff.1 h.proj_eq).2
  by_cases hsA : s = A
  · have hs'B : s' = B := by
      by_contra hne
      exact h.height_ne₂ hs' hB hne (by rw [← hz, hsA, zA])
    rw [hsA, hs'B, ← xA]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have K : |(T.comp κ₂ s').1 - (T.comp κ₂ B).1| < |(T.comp κ₁ s).1 - (T.comp κ₁ A).1| :=
      abs_sub_lt_abs_sub_of_flat (X₁ := fun σ => (T.comp κ₁ σ).1)
      (Z₁ := fun σ => (T.comp κ₁ σ).2.2) (X₂ := fun σ => (T.comp κ₂ σ).1)
      (Z₂ := fun σ => (T.comp κ₂ σ).2.2) (X₁' := fun σ => (deriv (T.comp κ₁) σ).1)
      (Z₁' := fun σ => (deriv (T.comp κ₁) σ).2.2) (X₂' := fun σ => (deriv (T.comp κ₂) σ).1)
      (Z₂' := fun σ => (deriv (T.comp κ₂) σ).2.2) (fun x _ => T.hasDerivAt_comp_fst κ₁ x)
      (fun x _ => T.hasDerivAt_comp_height κ₁ x) (fun x _ => T.hasDerivAt_comp_fst κ₂ x)
      (fun x _ => T.hasDerivAt_comp_height κ₂ x) h.flat hs hA hs' hB hsA
      (show (T.comp κ₁ s).2.2 - (T.comp κ₁ A).2.2 = (T.comp κ₂ s').2.2 - (T.comp κ₂ B).2.2 by
        rw [hz, zA])
    have hv1 := le_abs_self ((T.comp κ₂ s').1 - (T.comp κ₂ B).1)
    have hv2 := neg_le_abs ((T.comp κ₂ s').1 - (T.comp κ₂ B).1)
    rcases lt_or_gt_of_ne (sub_ne_zero.2 (h.fst_ne hs hA hsA)) with hw | hw
    · rw [abs_of_neg hw] at K
      constructor <;> constructor <;> intro <;> linarith
    · rw [abs_of_pos hw] at K
      constructor <;> constructor <;> intro <;> linarith

/-- The two branches meet over the plane only at the crossing. -/
theorem eq_of_proj_eq (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {s s' : ℝ} (hs : s ∈ Icc p₁ q₁) (hs' : s' ∈ Icc p₂ q₂)
    (hp : proj (T.comp κ₁ s) = proj (T.comp κ₂ s')) : s = A ∧ s' = B := by
  have hA : A ∈ Icc p₁ q₁ := Ioo_subset_Icc_self h.mem_cross₁
  have hB : B ∈ Icc p₂ q₂ := Ioo_subset_Icc_self h.mem_cross₂
  have hx : (T.comp κ₁ s).1 = (T.comp κ₂ s').1 := (Prod.ext_iff.1 hp).1
  have hz : (T.comp κ₁ s).2.2 = (T.comp κ₂ s').2.2 := (Prod.ext_iff.1 hp).2
  obtain ⟨h1, h2⟩ := h.fst_lt_iff hs hs' hz
  have hsA : s = A := by
    by_contra hne
    rcases lt_or_gt_of_ne (h.fst_ne hs hA hne) with hlt | hgt
    · exact absurd (h2.2 hlt) (by rw [hx]; exact lt_irrefl _)
    · exact absurd (h1.2 hgt) (by rw [hx]; exact lt_irrefl _)
  refine ⟨hsA, ?_⟩
  by_contra hne
  refine h.height_ne₂ hs' hB hne ?_
  rw [← hz, hsA]
  exact (Prod.ext_iff.1 h.proj_eq).2

/-! ### The height along the first branch -/

/-- Different parameters of the first branch before the critical point have different
heights. -/
theorem height_ne_before (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {s t : ℝ} (hs : s ∈ Icc p₁ τ) (ht : t ∈ Icc p₁ τ) (hne : s ≠ t) :
    (T.comp κ₁ s).2.2 ≠ (T.comp κ₁ t).2.2 := by
  have hc : ContinuousOn (fun σ => (T.comp κ₁ σ).2.2) (Icc p₁ τ) :=
    (T.contDiff_comp_height κ₁).continuous.continuousOn
  cases top
  · have hanti : StrictAntiOn (fun σ => (T.comp κ₁ σ).2.2) (Icc p₁ τ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc p₁ τ) hc fun x hx => ?_
      rw [interior_Icc] at hx
      rw [T.deriv_comp_height]
      simpa using h.deriv_before x ⟨hx.1.le, hx.2⟩
    exact fun e => hne (hanti.injOn hs ht e)
  · have hmono : StrictMonoOn (fun σ => (T.comp κ₁ σ).2.2) (Icc p₁ τ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc p₁ τ) hc fun x hx => ?_
      rw [interior_Icc] at hx
      rw [T.deriv_comp_height]
      simpa using h.deriv_before x ⟨hx.1.le, hx.2⟩
    exact fun e => hne (hmono.injOn hs ht e)

/-- Different parameters of the first branch after the critical point have different
heights. -/
theorem height_ne_after (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {s t : ℝ} (hs : s ∈ Icc τ q₁) (ht : t ∈ Icc τ q₁) (hne : s ≠ t) :
    (T.comp κ₁ s).2.2 ≠ (T.comp κ₁ t).2.2 := by
  have hc : ContinuousOn (fun σ => (T.comp κ₁ σ).2.2) (Icc τ q₁) :=
    (T.contDiff_comp_height κ₁).continuous.continuousOn
  cases top
  · have hmono : StrictMonoOn (fun σ => (T.comp κ₁ σ).2.2) (Icc τ q₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc τ q₁) hc fun x hx => ?_
      rw [interior_Icc] at hx
      rw [T.deriv_comp_height]
      simpa using h.deriv_after x ⟨hx.1, hx.2.le⟩
    exact fun e => hne (hmono.injOn hs ht e)
  · have hanti : StrictAntiOn (fun σ => (T.comp κ₁ σ).2.2) (Icc τ q₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc τ q₁) hc fun x hx => ?_
      rw [interior_Icc] at hx
      rw [T.deriv_comp_height]
      simpa using h.deriv_after x ⟨hx.1, hx.2.le⟩
    exact fun e => hne (hanti.injOn hs ht e)

/-- The critical point is the highest point of the first branch for a maximum, and the lowest
for a minimum, and the only such point. -/
theorem height_turn (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {s : ℝ}
    (hs : s ∈ Icc p₁ q₁) (hne : s ≠ τ) :
    if top then (T.comp κ₁ s).2.2 < (T.comp κ₁ τ).2.2
      else (T.comp κ₁ τ).2.2 < (T.comp κ₁ s).2.2 := by
  have hc : ∀ u v : ℝ, ContinuousOn (fun σ => (T.comp κ₁ σ).2.2) (Icc u v) := fun u v =>
    (T.contDiff_comp_height κ₁).continuous.continuousOn
  have hτ := h.mem_turn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : Icc s τ ⊆ Icc p₁ q₁ := Icc_subset_Icc hs.1 hτ.2.le
    cases top
    · have hanti : StrictAntiOn (fun σ => (T.comp κ₁ σ).2.2) (Icc s τ) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc s τ) (hc s τ) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [T.deriv_comp_height]
        simpa using h.deriv_before x ⟨hs.1.trans hx.1.le, hx.2⟩
      simpa using hanti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    · have hmono : StrictMonoOn (fun σ => (T.comp κ₁ σ).2.2) (Icc s τ) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc s τ) (hc s τ) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [T.deriv_comp_height]
        simpa using h.deriv_before x ⟨hs.1.trans hx.1.le, hx.2⟩
      simpa using hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  · cases top
    · have hmono : StrictMonoOn (fun σ => (T.comp κ₁ σ).2.2) (Icc τ s) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc τ s) (hc τ s) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [T.deriv_comp_height]
        simpa using h.deriv_after x ⟨hx.1, hx.2.le.trans hs.2⟩
      simpa using hmono (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt
    · have hanti : StrictAntiOn (fun σ => (T.comp κ₁ σ).2.2) (Icc τ s) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc τ s) (hc τ s) fun x hx => ?_
        rw [interior_Icc] at hx
        rw [T.deriv_comp_height]
        simpa using h.deriv_after x ⟨hx.1, hx.2.le.trans hs.2⟩
      simpa using hanti (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt

/-- Away from the critical point the first branch goes down exactly after a maximum and
before a minimum. -/
theorem deriv_height_neg_iff₁ (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {s : ℝ} (hs : s ∈ Icc p₁ q₁) (hne : s ≠ τ) :
    (deriv (T.comp κ₁) s).2.2 < 0 ↔ if top then τ < s else s < τ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := h.deriv_before s ⟨hs.1, hlt⟩
    cases top
    · simpa [hlt] using h1
    · simp only [if_true] at h1 ⊢
      exact ⟨fun h2 => absurd h2 (not_lt.2 h1.le), fun h2 => absurd h2 (not_lt.2 hlt.le)⟩
  · have h1 := h.deriv_after s ⟨hgt, hs.2⟩
    cases top
    · simp only [Bool.false_eq_true, if_false] at h1 ⊢
      exact ⟨fun h2 => absurd h2 (not_lt.2 h1.le), fun h2 => absurd h2 (not_lt.2 hgt.le)⟩
    · simpa [hgt] using h1

/-- Away from the critical point the first branch is not horizontal. -/
theorem deriv_height_ne_zero₁ (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {s : ℝ} (hs : s ∈ Icc p₁ q₁) (hne : s ≠ τ) : (deriv (T.comp κ₁) s).2.2 ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := h.deriv_before s ⟨hs.1, hlt⟩
    cases top
    · exact ne_of_lt (by simpa using h1)
    · exact ne_of_gt (by simpa using h1)
  · have h1 := h.deriv_after s ⟨hgt, hs.2⟩
    cases top
    · exact ne_of_gt (by simpa using h1)
    · exact ne_of_lt (by simpa using h1)

/-- Every level of the window on the inner side of the critical point is attained on the first
branch before the critical point. -/
theorem exists_before (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {z : ℝ}
    (hz : z ∈ Icc a' b')
    (hz' : if top then z < (T.comp κ₁ τ).2.2 else (T.comp κ₁ τ).2.2 < z) :
    ∃ t ∈ Ioo p₁ τ, (T.comp κ₁ t).2.2 = z := by
  have hc : ContinuousOn (fun σ => (T.comp κ₁ σ).2.2) (Icc p₁ τ) :=
    (T.contDiff_comp_height κ₁).continuous.continuousOn
  have he := h.ends₁
  cases top
  · simp only [Bool.false_eq_true, if_false] at he hz'
    exact intermediate_value_Ioo' h.mem_turn.1.le hc ⟨hz', hz.2.trans_lt he.1⟩
  · simp only [if_true] at he hz'
    exact intermediate_value_Ioo h.mem_turn.1.le hc ⟨he.1.trans_le hz.1, hz'⟩

/-- Every level of the window on the inner side of the critical point is attained on the first
branch after the critical point. -/
theorem exists_after (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {z : ℝ}
    (hz : z ∈ Icc a' b')
    (hz' : if top then z < (T.comp κ₁ τ).2.2 else (T.comp κ₁ τ).2.2 < z) :
    ∃ t ∈ Ioo τ q₁, (T.comp κ₁ t).2.2 = z := by
  have hc : ContinuousOn (fun σ => (T.comp κ₁ σ).2.2) (Icc τ q₁) :=
    (T.contDiff_comp_height κ₁).continuous.continuousOn
  have he := h.ends₁
  cases top
  · simp only [Bool.false_eq_true, if_false] at he hz'
    exact intermediate_value_Ioo h.mem_turn.2.le hc ⟨hz', hz.2.trans_lt he.2⟩
  · simp only [if_true] at he hz'
    exact intermediate_value_Ioo' h.mem_turn.2.le hc ⟨he.2.trans_le hz.1, hz'⟩

/-- Every level of the window is attained on the second branch. -/
theorem exists_strand (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {z : ℝ}
    (hz : z ∈ Icc a' b') : ∃ t ∈ Ioo p₂ q₂, (T.comp κ₂ t).2.2 = z := by
  have hc : ContinuousOn (fun σ => (T.comp κ₂ σ).2.2) (Icc p₂ q₂) :=
    (T.contDiff_comp_height κ₂).continuous.continuousOn
  have hle : p₂ ≤ q₂ := (h.mem_cross₂.1.trans h.mem_cross₂.2).le
  rcases h.ends₂ with he | he
  · exact intermediate_value_Ioo hle hc ⟨he.1.trans_le hz.1, hz.2.trans_lt he.2⟩
  · exact intermediate_value_Ioo' hle hc ⟨he.1.trans_le hz.1, hz.2.trans_lt he.2⟩

/-! ### The levels of the window -/

/-- The points of the first branch are points of the tangle. -/
theorem mem_jets₁ (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {t : ℝ}
    (ht : t ∈ Ioo p₁ q₁) : (T.comp κ₁ t, deriv (T.comp κ₁) t) ∈ T.jets :=
  T.comp_mem_jets κ₁ (h.subset₁ ht)

/-- The points of the second branch are points of the tangle. -/
theorem mem_jets₂ (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {t : ℝ}
    (ht : t ∈ Ioo p₂ q₂) : (T.comp κ₂ t, deriv (T.comp κ₂) t) ∈ T.jets :=
  T.comp_mem_jets κ₂ (h.subset₂ ht)

/-- The window is not empty. -/
theorem lt (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) : x₀ < x₁ :=
  (h.fst_mem₁ τ (Ioo_subset_Icc_self h.mem_turn)).1.trans
    (h.fst_mem₁ τ (Ioo_subset_Icc_self h.mem_turn)).2

/-- No point of the tangle at a height of the window lies over the ends of the window. -/
theorem isClearLevel (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) {z : ℝ}
    (hz : z ∈ Icc a' b') : T.IsClearLevel x₀ x₁ z := by
  intro j hj hjz
  have key : j.1.1 ∈ Icc x₀ x₁ → j.1.1 ∈ Ioo x₀ x₁ := by
    intro hx
    rcases h.cover j hj hx (by rw [hjz]; exact hz) with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact h.fst_mem₁ t (Ioo_subset_Icc_self ht)
    · exact h.fst_mem₂ t (Ioo_subset_Icc_self ht)
  constructor
  · intro hx
    exact (key (by rw [hx]; exact left_mem_Icc.2 h.lt.le)).1.ne' hx
  · intro hx
    exact (key (by rw [hx]; exact right_mem_Icc.2 h.lt.le)).2.ne hx

/-- A point of a level of the window, in a part of the window, lies on one of the two
branches. -/
theorem exists_of_mem_levelJets (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {z y₀ y₁ : ℝ} (hz : z ∈ Icc a' b') (hy₀ : x₀ ≤ y₀) (hy₁ : y₁ ≤ x₁)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.levelJets y₀ y₁ z) :
    (∃ t ∈ Ioo p₁ q₁, (T.comp κ₁ t).2.2 = z ∧ j = (T.comp κ₁ t, deriv (T.comp κ₁) t)) ∨
      ∃ t ∈ Ioo p₂ q₂, (T.comp κ₂ t).2.2 = z ∧ j = (T.comp κ₂ t, deriv (T.comp κ₂) t) := by
  obtain ⟨hjets, hjz, hj0, hj1⟩ := hj
  rcases h.cover j hjets ⟨hy₀.trans hj0.le, hj1.le.trans hy₁⟩ (by rw [hjz]; exact hz) with
    ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact Or.inl ⟨t, ht, hjz, rfl⟩
  · exact Or.inr ⟨t, ht, hjz, rfl⟩

/-- **The regular levels of the window.**  Every level of the window other than the level of
the critical point and the level of the crossing is regular. -/
theorem exists_isLevelWord (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {z : ℝ} (hz : z ∈ Icc a' b') (hτ : z ≠ (T.comp κ₁ τ).2.2) (hA : z ≠ (T.comp κ₁ A).2.2) :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  have hmτ := h.mem_turn
  have hfin : (T.levelJets x₀ x₁ z).Finite := by
    have h1 : {t | t ∈ Icc p₁ τ ∧ (T.comp κ₁ t).2.2 = z}.Subsingleton := by
      rintro s ⟨hs, hsz⟩ t ⟨ht, htz⟩
      by_contra hne
      exact h.height_ne_before hs ht hne (hsz.trans htz.symm)
    have h2 : {t | t ∈ Icc τ q₁ ∧ (T.comp κ₁ t).2.2 = z}.Subsingleton := by
      rintro s ⟨hs, hsz⟩ t ⟨ht, htz⟩
      by_contra hne
      exact h.height_ne_after hs ht hne (hsz.trans htz.symm)
    have h3 : {t | t ∈ Icc p₂ q₂ ∧ (T.comp κ₂ t).2.2 = z}.Subsingleton := by
      rintro s ⟨hs, hsz⟩ t ⟨ht, htz⟩
      by_contra hne
      exact h.height_ne₂ hs ht hne (hsz.trans htz.symm)
    refine (((h1.finite.union h2.finite).image
      fun t => (T.comp κ₁ t, deriv (T.comp κ₁) t)).union
      (h3.finite.image fun t => (T.comp κ₂ t, deriv (T.comp κ₂) t))).subset ?_
    intro j hj
    rcases h.exists_of_mem_levelJets hz le_rfl le_rfl hj with ⟨t, ht, htz, rfl⟩ | ⟨t, ht, htz, rfl⟩
    · refine Or.inl ⟨t, ?_, rfl⟩
      rcases le_total t τ with hle | hle
      · exact Or.inl ⟨⟨ht.1.le, hle⟩, htz⟩
      · exact Or.inr ⟨⟨hle, ht.2.le⟩, htz⟩
    · exact Or.inr ⟨t, ⟨Ioo_subset_Icc_self ht, htz⟩, rfl⟩
  have hreg : ∀ j ∈ T.levelJets x₀ x₁ z, j.2.2.2 ≠ 0 := by
    intro j hj
    rcases h.exists_of_mem_levelJets hz le_rfl le_rfl hj with ⟨t, ht, htz, rfl⟩ | ⟨t, ht, htz, rfl⟩
    · refine h.deriv_height_ne_zero₁ (Ioo_subset_Icc_self ht) fun e => hτ ?_
      rw [← htz, e]
    · exact h.deriv_height_ne_zero₂ (Ioo_subset_Icc_self ht)
  have hinj : ∀ j ∈ T.levelJets x₀ x₁ z, ∀ j' ∈ T.levelJets x₀ x₁ z, j.1.1 = j'.1.1 → j = j' := by
    have hmix : ∀ t ∈ Ioo p₁ q₁, ∀ t' ∈ Ioo p₂ q₂, (T.comp κ₁ t).2.2 = z →
        (T.comp κ₂ t').2.2 = z → (T.comp κ₁ t).1 ≠ (T.comp κ₂ t').1 := by
      intro t ht t' ht' htz ht'z hx
      have := (h.eq_of_proj_eq (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht')
        (Prod.ext hx (htz.trans ht'z.symm))).1
      exact hA (by rw [← htz, this])
    intro j hj j' hj' hx
    rcases h.exists_of_mem_levelJets hz le_rfl le_rfl hj with ⟨t, ht, htz, rfl⟩ | ⟨t, ht, htz, rfl⟩
    · rcases h.exists_of_mem_levelJets hz le_rfl le_rfl hj' with
        ⟨t', ht', ht'z, rfl⟩ | ⟨t', ht', ht'z, rfl⟩
      · have : t = t' := by
          by_contra hne
          exact h.fst_ne (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') hne hx
        rw [this]
      · exact absurd hx (hmix t ht t' ht' htz ht'z)
    · rcases h.exists_of_mem_levelJets hz le_rfl le_rfl hj' with
        ⟨t', ht', ht'z, rfl⟩ | ⟨t', ht', ht'z, rfl⟩
      · exact absurd hx.symm (hmix t' ht' t ht ht'z htz)
      · have : t = t' := by
          by_contra hne
          exact h.height_ne₂ (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') hne
            (htz.trans ht'z.symm)
        rw [this]
  obtain ⟨l, hl⟩ := T.exists_isStrandWord hfin hreg hinj
  exact ⟨l, h.isClearLevel hz, hl⟩

/-! ### The level of the critical point -/

/-- The critical point is a turning point of the diagram, when the crossing does not sit at
it. -/
theorem isTurn (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) (hA : A ≠ τ)
    {s : Bool} (hs : s = true ↔ 0 < (deriv (T.comp κ₁) τ).1) :
    T.IsTurn ((T.comp κ₁ τ).1, (T.comp κ₁ τ).2.2) top s := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  refine ⟨κ₁, τ, h.subset₁ h.mem_turn, rfl, h.deriv_eq_zero, h.deriv2, h.deriv_fst_ne_zero hτ,
    hs, fun j hj hp => ?_⟩
  have hx : j.1.1 = (T.comp κ₁ τ).1 := (Prod.ext_iff.1 hp).1
  have hz : j.1.2.2 = (T.comp κ₁ τ).2.2 := (Prod.ext_iff.1 hp).2
  rcases h.cover j hj (by rw [hx]; exact Ioo_subset_Icc_self (h.fst_mem₁ τ hτ))
    (by rw [hz]; exact Ioo_subset_Icc_self h.turn_mem) with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have : t = τ := by
      by_contra hne
      exact h.fst_ne (Ioo_subset_Icc_self ht) hτ hne hx
    rw [this]
  · exact absurd (h.eq_of_proj_eq hτ (Ioo_subset_Icc_self ht) hp.symm).1.symm hA

/-- The level of the critical point consists of the critical point and of one point of the
second branch. -/
theorem exists_turn_level (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) :
    ∃ r ∈ Ioo p₂ q₂, (T.comp κ₂ r).2.2 = (T.comp κ₁ τ).2.2 ∧
      ∀ y₀ y₁, x₀ ≤ y₀ → y₁ ≤ x₁ → ∀ j ∈ T.levelJets y₀ y₁ (T.comp κ₁ τ).2.2,
        j.1.1 = (T.comp κ₁ τ).1 ∨ j = (T.comp κ₂ r, deriv (T.comp κ₂) r) := by
  have hzm := Ioo_subset_Icc_self h.turn_mem
  obtain ⟨r, hr, hrz⟩ := h.exists_strand hzm
  refine ⟨r, hr, hrz, fun y₀ y₁ hy₀ hy₁ j hj => ?_⟩
  rcases h.exists_of_mem_levelJets hzm hy₀ hy₁ hj with ⟨t, ht, htz, rfl⟩ | ⟨t, ht, htz, rfl⟩
  · left
    have : t = τ := by
      by_contra hne
      have h1 := h.height_turn (Ioo_subset_Icc_self ht) hne
      cases top
      · exact absurd htz (ne_of_gt (by simpa using h1))
      · exact absurd htz (ne_of_lt (by simpa using h1))
    rw [this]
  · right
    have : t = r := by
      by_contra hne
      exact h.height_ne₂ (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hr) hne
        (htz.trans hrz.symm)
    rw [this]

/-- When the crossing lies on the left of the critical point, the level of the critical point
carries the strand on its left and nothing on its right. -/
theorem isStrandWord_turn_of_lt
    (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hL : (T.comp κ₁ A).1 < (T.comp κ₁ τ).1) {t : Bool}
    (ht : t = true ↔ (deriv (T.comp κ₂) B).2.2 < 0) :
    T.IsStrandWord x₀ (T.comp κ₁ τ).1 (T.comp κ₁ τ).2.2 [t] ∧
      T.IsStrandWord (T.comp κ₁ τ).1 x₁ (T.comp κ₁ τ).2.2 [] := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  have hx := h.fst_mem₁ τ hτ
  obtain ⟨r, hr, hrz, hlev⟩ := h.exists_turn_level
  have hr' := Ioo_subset_Icc_self hr
  have hlt : (T.comp κ₂ r).1 < (T.comp κ₁ τ).1 := (h.fst_lt_iff hτ hr' hrz.symm).1.2 hL
  constructor
  · refine isStrandWord_singleton_of_forall_eq (j := (T.comp κ₂ r, deriv (T.comp κ₂) r))
      ⟨h.mem_jets₂ hr, hrz, (h.fst_mem₂ r hr').1, hlt⟩ (fun j hj => ?_)
      (h.deriv_height_ne_zero₂ hr') (ht.trans (h.deriv_height_neg_iff₂ hr').symm)
    rcases hlev x₀ _ le_rfl hx.2.le j hj with e | e
    · exact absurd e (ne_of_lt hj.2.2.2)
    · exact e
  · refine isStrandWord_nil_of_forall_notMem fun j hj => ?_
    rcases hlev _ x₁ hx.1.le le_rfl j hj with e | e
    · exact absurd e (ne_of_gt hj.2.2.1)
    · rw [e] at hj
      exact lt_asymm hj.2.2.1 hlt

/-- When the crossing lies on the right of the critical point, the level of the critical point
carries nothing on its left and the strand on its right. -/
theorem isStrandWord_turn_of_gt
    (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hR : (T.comp κ₁ τ).1 < (T.comp κ₁ A).1) {t : Bool}
    (ht : t = true ↔ (deriv (T.comp κ₂) B).2.2 < 0) :
    T.IsStrandWord x₀ (T.comp κ₁ τ).1 (T.comp κ₁ τ).2.2 [] ∧
      T.IsStrandWord (T.comp κ₁ τ).1 x₁ (T.comp κ₁ τ).2.2 [t] := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  have hx := h.fst_mem₁ τ hτ
  obtain ⟨r, hr, hrz, hlev⟩ := h.exists_turn_level
  have hr' := Ioo_subset_Icc_self hr
  have hlt : (T.comp κ₁ τ).1 < (T.comp κ₂ r).1 := (h.fst_lt_iff hτ hr' hrz.symm).2.2 hR
  constructor
  · refine isStrandWord_nil_of_forall_notMem fun j hj => ?_
    rcases hlev x₀ _ le_rfl hx.2.le j hj with e | e
    · exact absurd e (ne_of_lt hj.2.2.2)
    · rw [e] at hj
      exact lt_asymm hj.2.2.2 hlt
  · refine isStrandWord_singleton_of_forall_eq (j := (T.comp κ₂ r, deriv (T.comp κ₂) r))
      ⟨h.mem_jets₂ hr, hrz, hlt, (h.fst_mem₂ r hr').2⟩ (fun j hj => ?_)
      (h.deriv_height_ne_zero₂ hr') (ht.trans (h.deriv_height_neg_iff₂ hr').symm)
    rcases hlev _ x₁ hx.1.le le_rfl j hj with e | e
    · exact absurd e (ne_of_gt hj.2.2.1)
    · exact e

/-! ### The level of the crossing -/

/-- A point of the tangle over the crossing is one of its two points. -/
theorem eq_or_eq_of_proj_eq (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hp : proj j.1 = proj (T.comp κ₁ A)) : j.1 = T.comp κ₁ A ∨ j.1 = T.comp κ₂ B := by
  have hAm := Ioo_subset_Icc_self h.mem_cross₁
  have hBm := Ioo_subset_Icc_self h.mem_cross₂
  have hx : j.1.1 = (T.comp κ₁ A).1 := (Prod.ext_iff.1 hp).1
  have hz : j.1.2.2 = (T.comp κ₁ A).2.2 := (Prod.ext_iff.1 hp).2
  rcases h.cover j hj (by rw [hx]; exact Ioo_subset_Icc_self (h.fst_mem₁ A hAm))
    (by rw [hz]; exact Ioo_subset_Icc_self h.cross_mem) with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · left
    have : t = A := by
      by_contra hne
      exact h.fst_ne (Ioo_subset_Icc_self ht) hAm hne hx
    rw [this]
  · right
    have : t = B := by
      by_contra hne
      refine h.height_ne₂ (Ioo_subset_Icc_self ht) hBm hne ?_
      rw [hz]
      exact (Prod.ext_iff.1 h.proj_eq).2
    rw [this]

/-- The crossing, when the first branch has the larger slope there. -/
theorem isCross_of_pos (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hA : A ≠ τ) (hpos : 0 < (deriv (T.comp κ₁) A).1 / (deriv (T.comp κ₁) A).2.2)
    {p d t : Bool} (hp : p = true ↔ (T.comp κ₁ A).2.1 < (T.comp κ₂ B).2.1)
    (hd : d = true ↔ (deriv (T.comp κ₁) A).2.2 < 0)
    (ht : t = true ↔ (deriv (T.comp κ₂) B).2.2 < 0) :
    T.IsCross ((T.comp κ₁ A).1, (T.comp κ₁ A).2.2) p d t := by
  have hAm := Ioo_subset_Icc_self h.mem_cross₁
  have hBm := Ioo_subset_Icc_self h.mem_cross₂
  have hz := h.deriv_height_ne_zero₁ hAm hA
  have hz' := h.deriv_height_ne_zero₂ hBm
  exact ⟨(T.comp κ₁ A, deriv (T.comp κ₁) A), h.mem_jets₁ h.mem_cross₁,
    (T.comp κ₂ B, deriv (T.comp κ₂) B), h.mem_jets₂ h.mem_cross₂, rfl, h.proj_eq.symm,
    h.depth_ne, fun j hj hp' => h.eq_or_eq_of_proj_eq hj hp', hz, hz',
    (div_lt_div_of_abs_mul_lt hz hz' (h.flat A hAm B hBm)).1 hpos, hp, hd, ht⟩

/-- The crossing, when the second branch has the larger slope there. -/
theorem isCross_of_neg (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hA : A ≠ τ) (hneg : (deriv (T.comp κ₁) A).1 / (deriv (T.comp κ₁) A).2.2 < 0)
    {p d t : Bool} (hp : p = true ↔ (T.comp κ₂ B).2.1 < (T.comp κ₁ A).2.1)
    (hd : d = true ↔ (deriv (T.comp κ₁) A).2.2 < 0)
    (ht : t = true ↔ (deriv (T.comp κ₂) B).2.2 < 0) :
    T.IsCross ((T.comp κ₁ A).1, (T.comp κ₁ A).2.2) p t d := by
  have hAm := Ioo_subset_Icc_self h.mem_cross₁
  have hBm := Ioo_subset_Icc_self h.mem_cross₂
  have hz := h.deriv_height_ne_zero₁ hAm hA
  have hz' := h.deriv_height_ne_zero₂ hBm
  exact ⟨(T.comp κ₂ B, deriv (T.comp κ₂) B), h.mem_jets₂ h.mem_cross₂,
    (T.comp κ₁ A, deriv (T.comp κ₁) A), h.mem_jets₁ h.mem_cross₁, h.proj_eq.symm, rfl,
    h.depth_ne.symm, fun j hj hp' => (h.eq_or_eq_of_proj_eq hj hp').symm, hz', hz,
    (div_lt_div_of_abs_mul_lt hz hz' (h.flat A hAm B hBm)).2 hneg, hp, ht, hd⟩

/-- The level of the crossing consists of the crossing and of one more point of the first
branch, on the other side of the critical point, where the branch has the other direction. -/
theorem exists_cross_level (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hA : A ≠ τ) :
    ∃ A' ∈ Ioo p₁ q₁, (T.comp κ₁ A').2.2 = (T.comp κ₁ A).2.2 ∧
      ((T.comp κ₁ A).1 < (T.comp κ₁ τ).1 → (T.comp κ₁ A).1 < (T.comp κ₁ A').1) ∧
      ((T.comp κ₁ τ).1 < (T.comp κ₁ A).1 → (T.comp κ₁ A').1 < (T.comp κ₁ A).1) ∧
      ((deriv (T.comp κ₁) A').2.2 < 0 ↔ ¬(deriv (T.comp κ₁) A).2.2 < 0) ∧
      (deriv (T.comp κ₁) A').2.2 ≠ 0 ∧
      ∀ y₀ y₁, x₀ ≤ y₀ → y₁ ≤ x₁ → ∀ j ∈ T.levelJets y₀ y₁ (T.comp κ₁ A).2.2,
        j.1.1 = (T.comp κ₁ A).1 ∨ j = (T.comp κ₁ A', deriv (T.comp κ₁) A') := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  have hmτ := h.mem_turn
  have hAm := Ioo_subset_Icc_self h.mem_cross₁
  have hBm := Ioo_subset_Icc_self h.mem_cross₂
  have hzc := Ioo_subset_Icc_self h.cross_mem
  have hzA := h.height_turn hAm hA
  -- the other point of the level, on the other side of the critical point
  obtain ⟨A', hA', hz', hside⟩ : ∃ A' ∈ Ioo p₁ q₁, (T.comp κ₁ A').2.2 = (T.comp κ₁ A).2.2 ∧
      ((A < τ ∧ τ < A') ∨ (A' < τ ∧ τ < A)) := by
    rcases lt_or_gt_of_ne hA with hlt | hgt
    · obtain ⟨A', hA', hz'⟩ := h.exists_after hzc hzA
      exact ⟨A', ⟨hmτ.1.trans hA'.1, hA'.2⟩, hz', Or.inl ⟨hlt, hA'.1⟩⟩
    · obtain ⟨A', hA', hz'⟩ := h.exists_before hzc hzA
      exact ⟨A', ⟨hA'.1, hA'.2.trans hmτ.2⟩, hz', Or.inr ⟨hA'.2, hgt⟩⟩
  have hA'm := Ioo_subset_Icc_self hA'
  have hne' : A' ≠ τ := by
    rcases hside with hs | hs
    · exact ne_of_gt hs.2
    · exact ne_of_lt hs.1
  refine ⟨A', hA', hz', ?_, ?_, ?_, h.deriv_height_ne_zero₁ hA'm hne', ?_⟩
  · intro hL
    rcases hside with hs | hs
    · have h1 := (h.deriv_fst_pos_iff hAm hτ hτ hs.1).2 hL
      exact hL.trans ((h.deriv_fst_pos_iff hτ hA'm hτ hs.2).1 h1)
    · have h1 := (h.deriv_fst_pos_iff hτ hAm hτ hs.2).not.2 (not_lt.2 hL.le)
      have h2 := (h.deriv_fst_pos_iff hA'm hτ hτ hs.1).not.1 h1
      exact hL.trans (lt_of_le_of_ne (not_lt.1 h2) (h.fst_ne hA'm hτ hne').symm)
  · intro hR
    rcases hside with hs | hs
    · have h1 := (h.deriv_fst_pos_iff hAm hτ hτ hs.1).not.2 (not_lt.2 hR.le)
      have h2 := (h.deriv_fst_pos_iff hτ hA'm hτ hs.2).not.1 h1
      exact (lt_of_le_of_ne (not_lt.1 h2) (h.fst_ne hA'm hτ hne')).trans hR
    · have h1 := (h.deriv_fst_pos_iff hτ hAm hτ hs.2).2 hR
      exact ((h.deriv_fst_pos_iff hA'm hτ hτ hs.1).1 h1).trans hR
  · rw [h.deriv_height_neg_iff₁ hA'm hne', h.deriv_height_neg_iff₁ hAm hA]
    rcases hside with hs | hs
    · cases top
      · simp [hs.1, not_lt.2 hs.2.le]
      · simp [hs.2, not_lt.2 hs.1.le]
    · cases top
      · simp [hs.1, not_lt.2 hs.2.le]
      · simp [hs.2, not_lt.2 hs.1.le]
  · intro y₀ y₁ hy₀ hy₁ j hj
    rcases h.exists_of_mem_levelJets hzc hy₀ hy₁ hj with ⟨t, ht, htz, rfl⟩ | ⟨t, ht, htz, rfl⟩
    · have htm := Ioo_subset_Icc_self ht
      by_cases htA : t = A
      · left
        rw [htA]
      · right
        have : t = A' := by
          by_contra hne
          rcases hside with hs | hs
          · rcases le_total t τ with hle | hle
            · exact h.height_ne_before ⟨htm.1, hle⟩ ⟨hAm.1, hs.1.le⟩ htA htz
            · exact h.height_ne_after ⟨hle, htm.2⟩ ⟨hs.2.le, hA'm.2⟩ hne (htz.trans hz'.symm)
          · rcases le_total t τ with hle | hle
            · exact h.height_ne_before ⟨htm.1, hle⟩ ⟨hA'm.1, hs.1.le⟩ hne (htz.trans hz'.symm)
            · exact h.height_ne_after ⟨hle, htm.2⟩ ⟨hs.2.le, hAm.2⟩ htA htz
        rw [this]
    · left
      have : t = B := by
        by_contra hne
        refine h.height_ne₂ (Ioo_subset_Icc_self ht) hBm hne ?_
        rw [htz]
        exact (Prod.ext_iff.1 h.proj_eq).2
      rw [this]
      exact ((Prod.ext_iff.1 h.proj_eq).1).symm

/-- When the crossing lies on the left of the critical point, the level of the crossing carries
nothing on the left of the crossing and the other leg of the first branch on its right. -/
theorem isStrandWord_cross_of_lt
    (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) (hA : A ≠ τ)
    (hL : (T.comp κ₁ A).1 < (T.comp κ₁ τ).1) {d : Bool}
    (hd : d = true ↔ (deriv (T.comp κ₁) A).2.2 < 0) :
    T.IsStrandWord x₀ (T.comp κ₁ A).1 (T.comp κ₁ A).2.2 [] ∧
      T.IsStrandWord (T.comp κ₁ A).1 x₁ (T.comp κ₁ A).2.2 [!d] := by
  have hx := h.fst_mem₁ A (Ioo_subset_Icc_self h.mem_cross₁)
  obtain ⟨A', hA', hz', hl, -, hdir, hne, hlev⟩ := h.exists_cross_level hA
  have hlt := hl hL
  constructor
  · refine isStrandWord_nil_of_forall_notMem fun j hj => ?_
    rcases hlev x₀ _ le_rfl hx.2.le j hj with e | e
    · exact absurd e (ne_of_lt hj.2.2.2)
    · rw [e] at hj
      exact lt_asymm hj.2.2.2 hlt
  · refine isStrandWord_singleton_of_forall_eq (j := (T.comp κ₁ A', deriv (T.comp κ₁) A'))
      ⟨h.mem_jets₁ hA', hz', hlt, (h.fst_mem₁ A' (Ioo_subset_Icc_self hA')).2⟩ (fun j hj => ?_)
      hne ?_
    · rcases hlev _ x₁ hx.1.le le_rfl j hj with e | e
      · exact absurd e (ne_of_gt hj.2.2.1)
      · exact e
    · rw [hdir, ← hd]
      cases d <;> simp

/-- When the crossing lies on the right of the critical point, the level of the crossing
carries the other leg of the first branch on the left of the crossing and nothing on its
right. -/
theorem isStrandWord_cross_of_gt
    (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B) (hA : A ≠ τ)
    (hR : (T.comp κ₁ τ).1 < (T.comp κ₁ A).1) {d : Bool}
    (hd : d = true ↔ (deriv (T.comp κ₁) A).2.2 < 0) :
    T.IsStrandWord x₀ (T.comp κ₁ A).1 (T.comp κ₁ A).2.2 [!d] ∧
      T.IsStrandWord (T.comp κ₁ A).1 x₁ (T.comp κ₁ A).2.2 [] := by
  have hx := h.fst_mem₁ A (Ioo_subset_Icc_self h.mem_cross₁)
  obtain ⟨A', hA', hz', -, hr, hdir, hne, hlev⟩ := h.exists_cross_level hA
  have hlt := hr hR
  constructor
  · refine isStrandWord_singleton_of_forall_eq (j := (T.comp κ₁ A', deriv (T.comp κ₁) A'))
      ⟨h.mem_jets₁ hA', hz', (h.fst_mem₁ A' (Ioo_subset_Icc_self hA')).1, hlt⟩ (fun j hj => ?_)
      hne ?_
    · rcases hlev x₀ _ le_rfl hx.2.le j hj with e | e
      · exact absurd e (ne_of_lt hj.2.2.2)
      · exact e
    · rw [hdir, ← hd]
      cases d <;> simp
  · refine isStrandWord_nil_of_forall_notMem fun j hj => ?_
    rcases hlev _ x₁ hx.1.le le_rfl j hj with e | e
    · exact absurd e (ne_of_gt hj.2.2.1)
    · rw [e] at hj
      exact lt_asymm hj.2.2.1 hlt

/-! ### The word of the window -/

/-- **The direction of a leg.**  Let `s` say that the first branch runs from left to right.  A
point of the first branch other than the critical point goes down exactly when, for a maximum,
it lies on the right of the critical point if `s` holds and on its left otherwise; for a
minimum the sides are exchanged. -/
theorem deriv_height_neg_iff_fst (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    {r : ℝ} (hr : r ∈ Icc p₁ q₁) (hne : r ≠ τ) {s : Bool}
    (hs : s = true ↔ 0 < (deriv (T.comp κ₁) τ).1) :
    (deriv (T.comp κ₁) r).2.2 < 0 ↔
      ((if top then (T.comp κ₁ τ).1 < (T.comp κ₁ r).1 else (T.comp κ₁ r).1 < (T.comp κ₁ τ).1) ↔
        s = true) := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  have hxne := h.fst_ne hr hτ hne
  rw [h.deriv_height_neg_iff₁ hr hne]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have e := hs.trans (h.deriv_fst_pos_iff hr hτ hτ hlt)
    cases top
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨fun _ => e.symm, fun _ => hlt⟩
    · simp only [if_true]
      refine ⟨fun h' => absurd h' (not_lt.2 hlt.le), fun h' => ?_⟩
      exfalso
      rcases lt_or_gt_of_ne hxne with h1 | h1
      · exact lt_asymm h1 (h'.2 (e.2 h1))
      · exact lt_asymm h1 (e.1 (h'.1 h1))
  · have e := hs.trans (h.deriv_fst_pos_iff hτ hr hτ hgt)
    cases top
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨fun h' => absurd h' (not_lt.2 hgt.le), fun h' => ?_⟩
      exfalso
      rcases lt_or_gt_of_ne hxne with h1 | h1
      · exact lt_asymm h1 (e.1 (h'.1 h1))
      · exact lt_asymm h1 (h'.2 (e.2 h1))
    · simp only [if_true]
      exact ⟨fun _ => e.symm, fun _ => hgt⟩

/-- **The slope of the crossed leg.**  At the crossing the first branch has a positive slope
exactly when the crossing lies on the left of a maximum or on the right of a minimum. -/
theorem slope_pos_iff (h : T.IsCrossTurnWindow x₀ x₁ a' b' top κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hA : A ≠ τ) :
    0 < (deriv (T.comp κ₁) A).1 / (deriv (T.comp κ₁) A).2.2 ↔
      if top then (T.comp κ₁ A).1 < (T.comp κ₁ τ).1
        else (T.comp κ₁ τ).1 < (T.comp κ₁ A).1 := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  have hAm := Ioo_subset_Icc_self h.mem_cross₁
  have hx := h.deriv_fst_ne_zero hAm
  have hxne := h.fst_ne hAm hτ hA
  have hneg : ∀ {x z : ℝ}, x ≠ 0 → z < 0 → (0 < x / z ↔ ¬0 < x) := by
    intro x z hx hz
    refine ⟨fun h1 h2 => absurd h1 (not_lt.2 (div_neg_of_pos_of_neg h2 hz).le), fun h1 => ?_⟩
    exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 h1) hx) hz
  have hflip : ¬(T.comp κ₁ A).1 < (T.comp κ₁ τ).1 ↔ (T.comp κ₁ τ).1 < (T.comp κ₁ A).1 :=
    ⟨fun h1 => lt_of_le_of_ne (not_lt.1 h1) hxne.symm, fun h1 => not_lt.2 h1.le⟩
  have hflip' : ¬(T.comp κ₁ τ).1 < (T.comp κ₁ A).1 ↔ (T.comp κ₁ A).1 < (T.comp κ₁ τ).1 :=
    ⟨fun h1 => lt_of_le_of_ne (not_lt.1 h1) hxne, fun h1 => not_lt.2 h1.le⟩
  rcases lt_or_gt_of_ne hA with hlt | hgt
  · have e := h.deriv_fst_pos_iff hAm hτ hAm hlt
    have hz := h.deriv_before A ⟨hAm.1, hlt⟩
    cases top
    · simp only [Bool.false_eq_true, if_false] at hz ⊢
      exact (hneg hx hz).trans ((not_congr e).trans hflip)
    · simp only [if_true] at hz ⊢
      exact (div_pos_iff_of_pos_right hz).trans e
  · have e := h.deriv_fst_pos_iff hτ hAm hAm hgt
    have hz := h.deriv_after A ⟨hgt, hAm.2⟩
    cases top
    · simp only [Bool.false_eq_true, if_false] at hz ⊢
      exact (div_pos_iff_of_pos_right hz).trans e
    · simp only [if_true] at hz ⊢
      exact (hneg hx hz).trans ((not_congr e).trans hflip')

/-- **A strand crossing a leg of a cap.**  In a window with a maximum of the height crossed by
a strand away from the maximum, let `p` say that the branch of the maximum is in front at the
crossing, `s` that this branch runs from left to right, and `t` that the strand is directed
downwards.  If the crossing lies on the left leg, the window reads the crossing of kind
`(p, !s, t)` beside the right leg and then the cap beside the strand on its left; if it lies on
the right leg, the window reads the crossing of kind `(!p, t, s)` beside the left leg and then
the cap beside the strand on its right. -/
theorem isWordIn_cap (h : T.IsCrossTurnWindow x₀ x₁ a' b' true κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hA : A ≠ τ) {p s t : Bool} (hp : p = true ↔ (T.comp κ₁ A).2.1 < (T.comp κ₂ B).2.1)
    (hs : s = true ↔ 0 < (deriv (T.comp κ₁) τ).1)
    (ht : t = true ↔ (deriv (T.comp κ₂) B).2.2 < 0) :
    T.IsWordIn x₀ x₁ a' b' [] [⟨[], .box (p, !s, t), [s]⟩, ⟨[t], .cap s, []⟩] ∨
      T.IsWordIn x₀ x₁ a' b' [] [⟨[!s], .box (!p, t, s), []⟩, ⟨[], .cap s, [t]⟩] := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  have hAm := Ioo_subset_Icc_self h.mem_cross₁
  have hlt : (T.comp κ₁ A).2.2 < (T.comp κ₁ τ).2.2 := by simpa using h.height_turn hAm hA
  have hx := h.fst_mem₁ τ hτ
  have hxA := h.fst_mem₁ A hAm
  have hzc := Ioo_subset_Icc_self h.cross_mem
  have hzm := Ioo_subset_Icc_self h.turn_mem
  have hdir := h.deriv_height_neg_iff_fst hAm hA hs
  have hslope := h.slope_pos_iff hA
  simp only [if_true] at hdir hslope
  rcases lt_or_gt_of_ne (h.fst_ne hAm hτ hA) with hL | hR
  · left
    have hd : (!s) = true ↔ (deriv (T.comp κ₁) A).2.2 < 0 := by
      rw [hdir]
      cases s <;> simp [not_lt.2 hL.le]
    have hw := h.isStrandWord_cross_of_lt hA hL hd
    rw [Bool.not_not] at hw
    exact isWordIn_pair h.cross_mem.1 hlt h.turn_mem.2
      ⟨h.isClearLevel hzc, (T.comp κ₁ A).1, hxA.1, hxA.2,
        h.isCross_of_pos hA (hslope.2 hL) hp hd ht, hw.1, hw.2⟩
      ⟨h.isClearLevel hzm, (T.comp κ₁ τ).1, hx.1, hx.2, h.isTurn hA hs,
        (h.isStrandWord_turn_of_lt hL ht).1, (h.isStrandWord_turn_of_lt hL ht).2⟩
      fun y hy h1 h2 => h.exists_isLevelWord hy h2 h1
  · right
    have hd : s = true ↔ (deriv (T.comp κ₁) A).2.2 < 0 := by
      rw [hdir]
      simp [hR]
    have hp' : (!p) = true ↔ (T.comp κ₂ B).2.1 < (T.comp κ₁ A).2.1 := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hp, not_lt]
      exact ⟨fun h1 => lt_of_le_of_ne h1 h.depth_ne.symm, fun h1 => h1.le⟩
    have hneg : (deriv (T.comp κ₁) A).1 / (deriv (T.comp κ₁) A).2.2 < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h1 => lt_asymm hR (hslope.1 h1))
        (div_ne_zero (h.deriv_fst_ne_zero hAm) (h.deriv_height_ne_zero₁ hAm hA))
    have hw := h.isStrandWord_cross_of_gt hA hR hd
    exact isWordIn_pair h.cross_mem.1 hlt h.turn_mem.2
      ⟨h.isClearLevel hzc, (T.comp κ₁ A).1, hxA.1, hxA.2,
        h.isCross_of_neg hA hneg hp' hd ht, hw.1, hw.2⟩
      ⟨h.isClearLevel hzm, (T.comp κ₁ τ).1, hx.1, hx.2, h.isTurn hA hs,
        (h.isStrandWord_turn_of_gt hR ht).1, (h.isStrandWord_turn_of_gt hR ht).2⟩
      fun y hy h1 h2 => h.exists_isLevelWord hy h2 h1

/-- **A strand crossing a leg of a cup.**  In a window with a minimum of the height crossed by
a strand away from the minimum, let `p` say that the strand is in front at the crossing, `s`
that the branch of the minimum runs from left to right, and `t` that the strand is directed
downwards.  If the crossing lies on the left leg, the window reads the cup beside the strand on
its left and then the crossing of kind `(p, t, s)` beside the right leg; if it lies on the
right leg, the window reads the cup beside the strand on its right and then the crossing of
kind `(!p, !s, t)` beside the left leg. -/
theorem isWordIn_cup (h : T.IsCrossTurnWindow x₀ x₁ a' b' false κ₁ p₁ q₁ τ A κ₂ p₂ q₂ B)
    (hA : A ≠ τ) {p s t : Bool} (hp : p = true ↔ (T.comp κ₂ B).2.1 < (T.comp κ₁ A).2.1)
    (hs : s = true ↔ 0 < (deriv (T.comp κ₁) τ).1)
    (ht : t = true ↔ (deriv (T.comp κ₂) B).2.2 < 0) :
    T.IsWordIn x₀ x₁ a' b' [] [⟨[t], .cup s, []⟩, ⟨[], .box (p, t, s), [!s]⟩] ∨
      T.IsWordIn x₀ x₁ a' b' [] [⟨[], .cup s, [t]⟩, ⟨[s], .box (!p, !s, t), []⟩] := by
  have hτ := Ioo_subset_Icc_self h.mem_turn
  have hAm := Ioo_subset_Icc_self h.mem_cross₁
  have hlt : (T.comp κ₁ τ).2.2 < (T.comp κ₁ A).2.2 := by simpa using h.height_turn hAm hA
  have hx := h.fst_mem₁ τ hτ
  have hxA := h.fst_mem₁ A hAm
  have hzc := Ioo_subset_Icc_self h.cross_mem
  have hzm := Ioo_subset_Icc_self h.turn_mem
  have hdir := h.deriv_height_neg_iff_fst hAm hA hs
  have hslope := h.slope_pos_iff hA
  simp only [Bool.false_eq_true, if_false] at hdir hslope
  rcases lt_or_gt_of_ne (h.fst_ne hAm hτ hA) with hL | hR
  · left
    have hd : s = true ↔ (deriv (T.comp κ₁) A).2.2 < 0 := by
      rw [hdir]
      simp [hL]
    have hneg : (deriv (T.comp κ₁) A).1 / (deriv (T.comp κ₁) A).2.2 < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h1 => lt_asymm hL (hslope.1 h1))
        (div_ne_zero (h.deriv_fst_ne_zero hAm) (h.deriv_height_ne_zero₁ hAm hA))
    have hw := h.isStrandWord_cross_of_lt hA hL hd
    exact isWordIn_pair h.turn_mem.1 hlt h.cross_mem.2
      ⟨h.isClearLevel hzm, (T.comp κ₁ τ).1, hx.1, hx.2, h.isTurn hA hs,
        (h.isStrandWord_turn_of_lt hL ht).1, (h.isStrandWord_turn_of_lt hL ht).2⟩
      ⟨h.isClearLevel hzc, (T.comp κ₁ A).1, hxA.1, hxA.2,
        h.isCross_of_neg hA hneg hp hd ht, hw.1, hw.2⟩
      fun y hy h1 h2 => h.exists_isLevelWord hy h1 h2
  · right
    have hd : (!s) = true ↔ (deriv (T.comp κ₁) A).2.2 < 0 := by
      rw [hdir]
      cases s <;> simp [not_lt.2 hR.le]
    have hp' : (!p) = true ↔ (T.comp κ₁ A).2.1 < (T.comp κ₂ B).2.1 := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hp, not_lt]
      exact ⟨fun h1 => lt_of_le_of_ne h1 h.depth_ne, fun h1 => h1.le⟩
    have hw := h.isStrandWord_cross_of_gt hA hR hd
    rw [Bool.not_not] at hw
    exact isWordIn_pair h.turn_mem.1 hlt h.cross_mem.2
      ⟨h.isClearLevel hzm, (T.comp κ₁ τ).1, hx.1, hx.2, h.isTurn hA hs,
        (h.isStrandWord_turn_of_gt hR ht).1, (h.isStrandWord_turn_of_gt hR ht).2⟩
      ⟨h.isClearLevel hzc, (T.comp κ₁ A).1, hxA.1, hxA.2,
        h.isCross_of_pos hA (hslope.2 hR) hp' hd ht, hw.1, hw.2⟩
      fun y hy h1 h2 => h.exists_isLevelWord hy h1 h2

end IsCrossTurnWindow

end TangleB

import Canon.Lemmas.Skein.Wall.CupDefs
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.Tangle.Reparam

/-!
# One-variable analysis for the cup move

Facts on functions of one real variable used to turn a tangency of a strand with a wall into a
cup move (`Canon/Lemmas/Skein/Wall/Cup.lean`).

* `Skein.KRel.exists_slidePush`: an increasing diffeomorphism of the line which is the
  translation by `-3` on `[-1, 1]` and the identity outside `(-8, 8)`.
* `Skein.KRel.exists_diffeo_extension`: a smooth function whose derivative does not vanish on a
  closed interval agrees there with a diffeomorphism of the line.
* `Skein.KRel.exists_fourPoint`: an increasing diffeomorphism of the line with the values
  `-2, -1, 1, 2` at four given points.
* `Skein.KRel.deriv_ne_zero_of_convex_of_signs`: a convex combination of two functions with the
  same signs and the same two simple zeros has only simple zeros.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- There is an increasing diffeomorphism of the line which is the translation by `-3` on
`[-1, 1]` and the identity outside `(-8, 8)`. -/
theorem exists_slidePush :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧ (∀ x, |x| ≤ 1 → φ x = x - 3) ∧
      ∀ x, 8 ≤ |x| → φ x = x := by
  -- the identity up to `-8`, the translation by `-3` from `-1` on
  obtain ⟨φ₁, hφ₁, hφ₁', hφ₁l, hφ₁r⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := -8) (b := -1) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -3) (by norm_num) one_pos one_pos
    (by norm_num)
  -- the identity up to `-2`, the translation by `3` from `5` on
  obtain ⟨φ₂, hφ₂, hφ₂', hφ₂l, hφ₂r⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := -2) (b := 5) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := 3) (by norm_num) one_pos one_pos
    (by norm_num)
  refine ⟨φ₂ ∘ φ₁, hφ₂.comp hφ₁, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : DifferentiableAt ℝ φ₂ (φ₁ x) := (hφ₂.differentiable (by simp)).differentiableAt
    have h2 : DifferentiableAt ℝ φ₁ x := (hφ₁.differentiable (by simp)).differentiableAt
    rw [deriv_comp x h1 h2]
    exact mul_pos (hφ₂' _) (hφ₁' x)
  · have hx' := abs_le.1 hx
    have h1 : φ₁ x = x - 3 := by rw [hφ₁r x hx'.1]; ring
    rw [Function.comp_apply, h1, hφ₂l _ (by linarith)]
    ring
  · rcases le_abs.1 hx with h | h
    · have h1 : φ₁ x = x - 3 := by rw [hφ₁r x (by linarith)]; ring
      rw [Function.comp_apply, h1, hφ₂r _ (by linarith)]
      ring
    · have h1 : φ₁ x = x := by rw [hφ₁l x (by linarith)]; ring
      rw [Function.comp_apply, h1, hφ₂l _ (by linarith)]
      ring

/-- The derivative of a smooth function has one sign on a closed interval on which it does not
vanish. -/
theorem forall_pos_or_forall_neg_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hab : a ≤ b) (hd : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    (∀ t ∈ Icc a b, 0 < deriv f t) ∨ ∀ t ∈ Icc a b, deriv f t < 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  rcases lt_or_gt_of_ne (hd a (left_mem_Icc.2 hab)) with h | h
  · right
    intro t ht
    by_contra hcon
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (deriv f a) (deriv f t) from ⟨h.le, not_lt.1 hcon⟩)
    exact hd c ⟨hc.1, hc.2.trans ht.2⟩ hc0
  · left
    intro t ht
    by_contra hcon
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (deriv f t) (deriv f a) from ⟨not_lt.1 hcon, h.le⟩)
    exact hd c ⟨hc.1, hc.2.trans ht.2⟩ hc0

/-- A smooth function whose derivative does not vanish on a closed interval is injective
there. -/
theorem injOn_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, deriv f t ≠ 0) : InjOn f (Icc a b) := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f x ≠ f y := by
    intro x hx y hy hxy hfxy
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hxy hf.continuous.continuousOn hfxy
    exact hd c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩ hc0
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key x hx y hy h)
  · exact h
  · exact absurd hxy.symm (key y hy x hx h)

/-- **Extension to a diffeomorphism of the line.**  A smooth function whose derivative does not
vanish on a closed interval agrees on this interval with a diffeomorphism `F` of the line, with
smooth inverse `G`, whose derivative has the sign `ε` everywhere. -/
theorem exists_diffeo_extension {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    ∃ (F G : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ t, 0 < ε * deriv F t) ∧ (∀ t, G (F t) = t) ∧ (∀ y, F (G y) = y) ∧
      (∀ t ∈ Icc a b, F t = f t) ∧ ∀ t ∈ Icc a b, 0 < ε * deriv f t := by
  rcases forall_pos_or_forall_neg_deriv hf hab hd with hpos | hneg
  · obtain ⟨g, hg, hgf⟩ := TangleB.IsIncrDiffeo.exists_extension hab isOpen_univ (subset_univ _)
      hf.contDiffOn hpos
    exact ⟨g, invFun g, 1, hg.contDiff, hg.invFun.contDiff, Or.inl rfl,
      fun t => by simpa using hg.deriv_pos t, hg.invFun_apply, hg.apply_invFun, fun t ht => hgf ht,
      fun t ht => by simpa using hpos t ht⟩
  · have hdn : ∀ t, deriv (fun s => -f s) t = -deriv f t := fun t => deriv.fun_neg
    obtain ⟨g, hg, hgf⟩ := TangleB.IsIncrDiffeo.exists_extension (f := fun s => -f s) hab
      isOpen_univ (subset_univ _) hf.neg.contDiffOn fun t ht => by
        rw [hdn]
        linarith [hneg t ht]
    refine ⟨fun t => -g t, fun y => invFun g (-y), -1, hg.contDiff.neg,
      hg.invFun.contDiff.comp contDiff_neg, Or.inr rfl, fun t => ?_, fun t => ?_, fun y => ?_,
      fun t ht => ?_, fun t ht => by linarith [hneg t ht]⟩
    · have : deriv (fun s => -g s) t = -deriv g t := deriv.fun_neg
      rw [this]
      linarith [hg.deriv_pos t]
    · simp only [neg_neg]
      exact hg.invFun_apply t
    · simp only [hg.apply_invFun, neg_neg]
    · simp only [hgf ht, neg_neg]

/-- There is an increasing diffeomorphism of the line with the values `-2`, `-1`, `1`, `2` at
four given points. -/
theorem exists_fourPoint {s₁ s₂ s₃ s₄ : ℝ} (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h34 : s₃ < s₄) :
    ∃ ℓ : ℝ → ℝ, ContDiff ℝ ∞ ℓ ∧ (∀ s, 0 < deriv ℓ s) ∧ ℓ s₁ = -2 ∧ ℓ s₂ = -1 ∧ ℓ s₃ = 1 ∧
      ℓ s₄ = 2 := by
  have hp : StrictMono ![s₁, s₂, s₃, s₄] := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simpa
  have hq : StrictMono ![(-2 : ℝ), -1, 1, 2] := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp
  obtain ⟨θ, hθ, hθ', -, -, hθv⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
    (a := min s₁ (-2) - 1) (b := max s₄ 2 + 1) hp hq
    (fun i => by
      fin_cases i <;> simp <;> linarith [min_le_left s₁ (-2)])
    (fun i => by
      fin_cases i <;> simp <;> linarith [le_max_left s₄ 2])
    (fun i => by
      fin_cases i <;> simp <;> linarith [min_le_right s₁ (-2)])
    (fun i => by
      fin_cases i <;> simp <;> linarith [le_max_right s₄ 2])
  exact ⟨θ, hθ, hθ', by simpa using hθv 0, by simpa using hθv 1, by simpa using hθv 2,
    by simpa using hθv 3⟩

/-- The derivative of the conjugate `x ↦ c φ (x / c)` of a smooth function by a homothety. -/
theorem hasDerivAt_mul_comp_div {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    HasDerivAt (fun x => c * φ (x / c)) (deriv φ (x / c)) x := by
  have h1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have h2 : HasDerivAt φ (deriv φ (x / c)) (x / c) :=
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun x => c * φ (x / c)) (c * (deriv φ (x / c) * (1 / c))) x :=
    (h2.comp x h1).const_mul c
  rwa [show c * (deriv φ (x / c) * (1 / c)) = deriv φ (x / c) by field_simp] at h3

/-- Where `k² = 1/2`, the function `(1 - 2 hill k) xa` of a parameter has the derivative
`8 k k' xa`. -/
theorem hasDerivAt_one_sub_two_hill {k : ℝ → ℝ} {k' s : ℝ} (hk : HasDerivAt k k' s)
    (hs : k s * k s = 1 / 2) (xa : ℝ) :
    HasDerivAt (fun t => (1 - 2 * hill (k t)) * xa) (8 * k s * k' * xa) s := by
  have h1 : HasDerivAt (fun t => hill (k t)) (-4 * k s * k') s :=
    (hasDerivAt_hill_of_sq_eq_half hs).comp s hk
  have h2 : HasDerivAt (fun t => (1 - 2 * hill (k t)) * xa) (-(2 * (-4 * k s * k')) * xa) s :=
    ((h1.const_mul 2).const_sub 1).mul_const xa
  rwa [show -(2 * (-4 * k s * k')) * xa = 8 * k s * k' * xa by ring] at h2

/-- **A convex combination of two functions with matched simple zeros has only simple zeros.**
Let `f₁` and `f₂` be positive exactly on `(p, q)` and vanish exactly at `p` and `q` among the
points of a set `D`, with positive derivatives at `p` and negative derivatives at `q`.  Then a
convex combination of `f₁` and `f₂` has nonzero derivative at each of its zeros in `D`. -/
theorem deriv_ne_zero_of_convex_of_signs {f₁ f₂ : ℝ → ℝ} {D : Set ℝ} {p q t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ s ∈ D, (0 < f₁ s ↔ s ∈ Ioo p q) ∧ (f₁ s = 0 → s = p ∨ s = q))
    (h₂ : ∀ s ∈ D, (0 < f₂ s ↔ s ∈ Ioo p q) ∧ (f₂ s = 0 → s = p ∨ s = q))
    (hd₁ : DifferentiableAt ℝ f₁ p ∧ DifferentiableAt ℝ f₁ q)
    (hd₂ : DifferentiableAt ℝ f₂ p ∧ DifferentiableAt ℝ f₂ q)
    (hp₁ : 0 < deriv f₁ p) (hp₂ : 0 < deriv f₂ p) (hq₁ : deriv f₁ q < 0) (hq₂ : deriv f₂ q < 0)
    {s : ℝ} (hs : s ∈ D) (h0 : (1 - t) * f₁ s + t * f₂ s = 0) :
    deriv (fun s => (1 - t) * f₁ s + t * f₂ s) s ≠ 0 := by
  have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
  have hsum : (1 - t) + t = 1 := by ring
  by_cases hpq : s ∈ Ioo p q
  · -- both functions are positive
    have e1 := (h₁ s hs).1.2 hpq
    have e2 := (h₂ s hs).1.2 hpq
    have : 0 < (1 - t) * f₁ s + t * f₂ s := by
      rcases ht0.eq_or_lt with h | h
      · have ht1 : t = 1 := by linarith
        rw [ht1]
        simpa using e2
      · exact add_pos_of_pos_of_nonneg (mul_pos h e1) (mul_nonneg ht.1 e2.le)
    exact absurd h0 this.ne'
  · by_cases hsp : s = p
    · subst hsp
      have hder : deriv (fun s => (1 - t) * f₁ s + t * f₂ s) s =
          (1 - t) * deriv f₁ s + t * deriv f₂ s :=
        ((hd₁.1.hasDerivAt.const_mul (1 - t)).add (hd₂.1.hasDerivAt.const_mul t)).deriv
      rw [hder]
      have : 0 < (1 - t) * deriv f₁ s + t * deriv f₂ s := by
        rcases ht0.eq_or_lt with h | h
        · have ht1 : t = 1 := by linarith
          rw [ht1]
          simpa using hp₂
        · exact add_pos_of_pos_of_nonneg (mul_pos h hp₁) (mul_nonneg ht.1 hp₂.le)
      exact this.ne'
    · by_cases hsq : s = q
      · subst hsq
        have hder : deriv (fun s => (1 - t) * f₁ s + t * f₂ s) s =
            (1 - t) * deriv f₁ s + t * deriv f₂ s :=
          ((hd₁.2.hasDerivAt.const_mul (1 - t)).add (hd₂.2.hasDerivAt.const_mul t)).deriv
        rw [hder]
        have : (1 - t) * deriv f₁ s + t * deriv f₂ s < 0 := by
          rcases ht0.eq_or_lt with h | h
          · have ht1 : t = 1 := by linarith
            rw [ht1]
            simpa using hq₂
          · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hq₁)
              (mul_nonpos_of_nonneg_of_nonpos ht.1 hq₂.le)
        exact this.ne
      · -- both functions are negative
        have e1 : f₁ s < 0 := by
          rcases lt_trichotomy (f₁ s) 0 with h | h | h
          · exact h
          · exact absurd ((h₁ s hs).2 h) (by tauto)
          · exact absurd ((h₁ s hs).1.1 h) hpq
        have e2 : f₂ s < 0 := by
          rcases lt_trichotomy (f₂ s) 0 with h | h | h
          · exact h
          · exact absurd ((h₂ s hs).2 h) (by tauto)
          · exact absurd ((h₂ s hs).1.1 h) hpq
        have : (1 - t) * f₁ s + t * f₂ s < 0 := by
          rcases ht0.eq_or_lt with h | h
          · have ht1 : t = 1 := by linarith
            rw [ht1]
            simpa using e2
          · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h e1)
              (mul_nonpos_of_nonneg_of_nonpos ht.1 e2.le)
        exact absurd h0 this.ne

/-- **A convex combination of two functions with matched simple zeros has only simple zeros**,
on either side: the version of `Skein.KRel.deriv_ne_zero_of_convex_of_signs` for two functions
which have the sign `ς` exactly on `(p, q)`. -/
theorem deriv_ne_zero_of_convex_of_signs' {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {f₁ f₂ : ℝ → ℝ}
    {D : Set ℝ} {p q t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ s ∈ D, (0 < ς * f₁ s ↔ s ∈ Ioo p q) ∧ (f₁ s = 0 → s = p ∨ s = q))
    (h₂ : ∀ s ∈ D, (0 < ς * f₂ s ↔ s ∈ Ioo p q) ∧ (f₂ s = 0 → s = p ∨ s = q))
    (hd₁ : DifferentiableAt ℝ f₁ p ∧ DifferentiableAt ℝ f₁ q)
    (hd₂ : DifferentiableAt ℝ f₂ p ∧ DifferentiableAt ℝ f₂ q)
    (hp₁ : 0 < ς * deriv f₁ p) (hp₂ : 0 < ς * deriv f₂ p) (hq₁ : ς * deriv f₁ q < 0)
    (hq₂ : ς * deriv f₂ q < 0) {s : ℝ} (hs : s ∈ D) (h0 : (1 - t) * f₁ s + t * f₂ s = 0) :
    deriv (fun s => (1 - t) * f₁ s + t * f₂ s) s ≠ 0 := by
  have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  have hzero : ∀ (f : ℝ → ℝ) (x : ℝ), ς * f x = 0 → f x = 0 := fun f x h =>
    (mul_eq_zero.1 h).resolve_left hς0
  have key := deriv_ne_zero_of_convex_of_signs (f₁ := fun s => ς * f₁ s)
    (f₂ := fun s => ς * f₂ s) (D := D) (p := p) (q := q) ht
    (fun s hs => ⟨(h₁ s hs).1, fun h => (h₁ s hs).2 (hzero f₁ s h)⟩)
    (fun s hs => ⟨(h₂ s hs).1, fun h => (h₂ s hs).2 (hzero f₂ s h)⟩)
    ⟨hd₁.1.const_mul ς, hd₁.2.const_mul ς⟩ ⟨hd₂.1.const_mul ς, hd₂.2.const_mul ς⟩
    (by rw [deriv_const_mul_field]; exact hp₁) (by rw [deriv_const_mul_field]; exact hp₂)
    (by rw [deriv_const_mul_field]; exact hq₁) (by rw [deriv_const_mul_field]; exact hq₂) hs
    (by rw [show (1 - t) * (ς * f₁ s) + t * (ς * f₂ s) = ς * ((1 - t) * f₁ s + t * f₂ s) by ring,
      h0, mul_zero])
  have heq : (fun s => (1 - t) * (ς * f₁ s) + t * (ς * f₂ s)) =
      fun s => ς * ((1 - t) * f₁ s + t * f₂ s) := funext fun s => by ring
  rw [heq, deriv_const_mul_field] at key
  exact fun h => key (by rw [h, mul_zero])

/-- A smooth function whose derivative does not vanish on a closed interval is strictly monotone
or strictly antitone there. -/
theorem strictMonoOn_or_strictAntiOn_of_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (hd : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  rcases forall_pos_or_forall_neg_deriv hf hab hd with h | h
  · exact Or.inl (strictMonoOn_of_deriv_pos (convex_Icc a b) hf.continuous.continuousOn
      fun x hx => h x (interior_subset hx))
  · exact Or.inr (strictAntiOn_of_deriv_neg (convex_Icc a b) hf.continuous.continuousOn
      fun x hx => h x (interior_subset hx))

/-- Let `f` be smooth with nonvanishing derivative on `[a', b']`, and `[a, b]` a subinterval.  A
point of `[a', b']` whose value lies between `f a` and `f b` lies in `[a, b]`. -/
theorem mem_Icc_of_apply_mem_uIcc {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a' b' a b : ℝ}
    (hd : ∀ t ∈ Icc a' b', deriv f t ≠ 0) (ha : a ∈ Icc a' b') (hb : b ∈ Icc a' b')
    (hab : a ≤ b) {s : ℝ} (hs : s ∈ Icc a' b') (h : f s ∈ uIcc (f a) (f b)) : s ∈ Icc a b := by
  have hab' : a' ≤ b' := ha.1.trans ha.2
  rw [uIcc, mem_Icc] at h
  rcases strictMonoOn_or_strictAntiOn_of_deriv_ne_zero hf hab' hd with hm | hm
  · have hfab : f a ≤ f b := hm.monotoneOn ha hb hab
    rw [min_eq_left hfab, max_eq_right hfab] at h
    exact ⟨(hm.le_iff_le ha hs).1 h.1, (hm.le_iff_le hs hb).1 h.2⟩
  · have hfab : f b ≤ f a := hm.antitoneOn ha hb hab
    rw [min_eq_right hfab, max_eq_left hfab] at h
    exact ⟨(hm.le_iff_ge hs ha).1 h.2, (hm.le_iff_ge hb hs).1 h.1⟩

/-- Let `f` be smooth with nonvanishing derivative on `[a, b]`.  The value at a point of
`(a, b)` lies strictly between `f a` and `f b`. -/
theorem apply_mem_Ioo_of_mem_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, deriv f t ≠ 0) {s : ℝ} (hs : s ∈ Ioo a b) :
    f s ∈ Ioo (min (f a) (f b)) (max (f a) (f b)) := by
  have hab : a ≤ b := (hs.1.trans hs.2).le
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
  rcases strictMonoOn_or_strictAntiOn_of_deriv_ne_zero hf hab hd with hm | hm
  · exact ⟨(min_le_left _ _).trans_lt (hm haI hsI hs.1),
      (hm hsI hbI hs.2).trans_le (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans_lt (hm hsI hbI hs.2),
      (hm haI hsI hs.1).trans_le (le_max_left _ _)⟩

end Skein.KRel

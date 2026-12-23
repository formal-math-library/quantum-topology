import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves

/-!
# Knots over closed plane curves in plat position

An immersed closed plane curve with the visits of its double points in increasing order is the
projection of a knot with any prescribed crossings. The curves
`τ ↦ (cos 2τ, cos τ P + sin τ Q + sin τ cos τ R)`, for polynomials `P`, `Q`, `R` in `sin² τ`,
are four-plats: their double points are the zeros of three one-variable equations.
-/

noncomputable section

open scoped ContDiff Real
open Function Set

namespace Canon

/-- A knot whose shadow has its double points in the order of a code, with the signs of the code
and the upper branch higher, has the code as its diagram. -/
theorem LinkDiagram.isProjectionOf_of_shadow {D : LinkDiagram} (hfree : D.numFreeCircles = 0)
    (K : Knot) {γ : ℝ → ℝ × ℝ} (hsh : ∀ i, K.1.shadow i = γ) (himm : ∀ t, deriv γ t ≠ 0)
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hmono : StrictMono θ) (hθ : ∀ k, θ k ∈ Ico (0 : ℝ) 1)
    (visit : Fin D.numCrossings × Bool ≃ Fin (m + 1))
    (hedge : ∀ x : Fin D.numCrossings × Bool, D.edge (x.1, D.outSlot x.1 x.2) =
      ((visit.symm (visit x + 1)).1,
        D.inSlot (visit.symm (visit x + 1)).1 (visit.symm (visit x + 1)).2))
    (hmeet : ∀ c, γ (θ (visit (c, true))) = γ (θ (visit (c, false))))
    (honly : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, γ s = γ t →
      s = t ∨ ∃ c b, s = θ (visit (c, b)) ∧ t = θ (visit (c, !b)))
    (hsign : ∀ c, 0 < (if D.isPositive c then (1 : ℝ) else -1) * Link.planeCross
      (deriv γ (θ (visit (c, true)))) (deriv γ (θ (visit (c, false)))))
    (hover : ∀ c, K.curve (θ (visit (c, false))) 2 < K.curve (θ (visit (c, true))) 2) :
    D.IsProjectionOf K.1 := by
  let i₀ : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have hi : ∀ i, i = i₀ := fun i => Fin.ext (Nat.lt_one_iff.1 (i.2.trans_eq K.2))
  have hmem : ∀ u : ℝ, Int.fract u ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hγp : Periodic γ 1 := fun t => by
    rw [← hsh i₀]
    simp [Link.shadow, K.1.periodic i₀ t]
  have hfr : ∀ u, γ (Int.fract u) = γ u := fun u => by
    have := hγp.int_mul (-⌊u⌋) u
    rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this
  have hvis : ∀ u ∈ Ico (0 : ℝ) 1,
      K.1.IsDoublePoint (i₀, u) ↔ ∃ k, θ k = u := by
    intro u hu
    constructor
    · rintro ⟨q, hq, hne, h⟩
      rw [hsh, hsh] at h
      rcases honly u hu q.2 hq h.symm with e | ⟨c, b, e, -⟩
      · exact absurd ⟨hi _, 0, by simp [e]⟩ hne
      · exact ⟨_, e.symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨⟨c, b⟩, rfl⟩ := visit.surjective k
      refine ⟨(i₀, θ (visit (c, !b))), hθ _, ?_, ?_⟩
      · rintro ⟨-, n, hn⟩
        have := congrArg Int.fract hn
        rw [Int.fract_add_intCast, Int.fract_eq_self.2 (hθ _), Int.fract_eq_self.2 (hθ _)] at this
        simpa using visit.injective (hmono.injective this)
      · rw [hsh]
        cases b
        exacts [hmeet c, (hmeet c).symm]
  refine ⟨⟨fun i t => by rw [hsh]; exact himm t, ?_, ?_⟩, fun x => (i₀, θ (visit x)), ?_, ?_, ?_,
    ?_, ?_⟩
  · intro p q r hp hq hr h₁ h₂
    rw [hsh, hsh] at h₁ h₂
    rcases honly _ hp _ hq h₁ with e | ⟨c, b, e₁, e₂⟩
    · exact Or.inl (Prod.ext ((hi _).trans (hi _).symm) e)
    rcases honly _ hp _ hr h₂ with e | ⟨d, b', e₁', e₂'⟩
    · exact Or.inr (Or.inl (Prod.ext ((hi _).trans (hi _).symm) e))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (visit.injective (hmono.injective (e₁.symm.trans e₁')))
    exact Or.inr (Or.inr (Prod.ext ((hi _).trans (hi _).symm) (e₂.trans e₂'.symm)))
  · intro p q hp hq hne h
    rw [hsh, hsh] at h ⊢
    rcases honly _ hp _ hq h with e | ⟨c, b, e₁, e₂⟩
    · exact absurd (Prod.ext ((hi _).trans (hi _).symm) e) hne
    rw [e₁, e₂]
    intro h0
    have := hsign c
    simp only [Link.planeCross] at this h0
    refine absurd this (not_lt.2 (le_of_eq (mul_eq_zero_of_right _ ?_)))
    cases b <;> simp only [Bool.not_true, Bool.not_false] at h0 <;> linarith
  · intro x y h
    exact visit.injective (hmono.injective (Prod.ext_iff.1 h).2)
  · intro p
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨hθ _, (hvis _ (hθ _)).2 ⟨_, rfl⟩⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨p₁, u⟩ := p
      rw [hi p₁] at hd ⊢
      obtain ⟨k, rfl⟩ := (hvis u hp).1 hd
      exact ⟨visit.symm k, by simp⟩
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · rw [hsh]; exact hmeet c
    · exact hover c
    · rw [hsh]
      have := hsign c
      cases hc : D.isPositive c <;> rw [hc] at this <;> simp at this ⊢ <;> linarith
  · intro c b
    set k := visit (c, b) with hk
    refine ⟨_, _, hedge (c, b), rfl,
      θ (k + 1) - θ k + (if k = Fin.last m then 1 else 0), ?_, ?_, ?_, ?_⟩
    · rcases eq_or_ne k (Fin.last m) with e | e
      · rw [if_pos e]
        linarith [(hθ (k + 1)).1, (hθ k).2]
      · rw [if_neg e, add_zero, sub_pos]
        exact hmono (Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 e))
    · rcases eq_or_ne k (Fin.last m) with e | e
      · rw [if_pos e, e, Fin.last_add_one]
        linarith [hmono.monotone (Fin.zero_le (Fin.last m))]
      · rw [if_neg e]
        linarith [(hθ (k + 1)).2, (hθ k).1]
    · rcases eq_or_ne k (Fin.last m) with e | e
      · exact ⟨1, by simp [← hk, e]; ring⟩
      · exact ⟨0, by simp [← hk, e]⟩
    · intro u hu hd
      simp only [← hk] at hu hd
      have hd' : ∃ j, θ j = Int.fract u := by
        refine (hvis _ (hmem u)).1 ?_
        obtain ⟨q, hq, hne, h⟩ := hd
        have hu' : Int.fract u = u + (-⌊u⌋ : ℤ) := by
          rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
        refine ⟨q, hq, fun ⟨h1, n, hn⟩ => hne ⟨h1, n + ⌊u⌋, ?_⟩, h.trans ?_⟩
        · push_cast; rw [Int.cast_neg] at hu'; linarith
        · rw [hsh, hfr]
      obtain ⟨j, hj⟩ := hd'
      rcases eq_or_ne k (Fin.last m) with e | e
      · rw [if_pos e, e, Fin.last_add_one] at hu
        rcases lt_or_ge u 1 with h1 | h1
        · rw [Int.fract_eq_self.2 ⟨by linarith [hu.1, (hθ (Fin.last m)).1], h1⟩] at hj
          linarith [hu.1, hmono.monotone (Fin.le_last j)]
        · have hf : Int.fract u = u - 1 := Int.fract_eq_iff.2
            ⟨by linarith, by linarith [hu.2, (hθ 0).2], 1, by simp⟩
          linarith [hu.2, hmono.monotone (Fin.zero_le j)]
      · rw [if_neg e, add_zero, add_sub_cancel] at hu
        rw [Int.fract_eq_self.2 ⟨by linarith [hu.1, (hθ k).1],
          by linarith [hu.2, (hθ (k + 1)).2]⟩] at hj
        rw [← hj] at hu
        have h1 := Fin.lt_def.1 (hmono.lt_iff_lt.1 hu.1)
        have h2 := Fin.lt_def.1 (hmono.lt_iff_lt.1 hu.2)
        rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 e)] at h2
        omega
  · rw [hfree]
    obtain ⟨c, b⟩ := visit.symm 0
    have : IsEmpty {i : Fin K.1.numComponents //
        ∀ _x : Fin D.numCrossings × Bool, i₀ ≠ i} :=
      ⟨fun i => i.2 (c, b) (hi i.1).symm⟩
    exact Nat.card_of_isEmpty.symm


/-- A plane curve whose double points are visited in the order of a code, with the signs of the
code, is the shadow of a knot of which the code is the diagram. -/
theorem LinkDiagram.exists_knot_isProjectionOf {D : LinkDiagram} (hfree : D.numFreeCircles = 0)
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hper : Periodic γ 1) (himm : ∀ t, deriv γ t ≠ 0)
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hmono : StrictMono θ) (hθ : ∀ k, θ k ∈ Ico (0 : ℝ) 1)
    (visit : Fin D.numCrossings × Bool ≃ Fin (m + 1))
    (hedge : ∀ x : Fin D.numCrossings × Bool, D.edge (x.1, D.outSlot x.1 x.2) =
      ((visit.symm (visit x + 1)).1,
        D.inSlot (visit.symm (visit x + 1)).1 (visit.symm (visit x + 1)).2))
    (hmeet : ∀ c, γ (θ (visit (c, true))) = γ (θ (visit (c, false))))
    (honly : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, γ s = γ t →
      s = t ∨ ∃ c b, s = θ (visit (c, b)) ∧ t = θ (visit (c, !b)))
    (hsign : ∀ c, 0 < (if D.isPositive c then (1 : ℝ) else -1) * Link.planeCross
      (deriv γ (θ (visit (c, true)))) (deriv γ (θ (visit (c, false))))) :
    ∃ K : Knot, D.IsProjectionOf K.1 := by
  have hbump : ∀ c, ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Periodic β 1 ∧
      β (θ (visit (c, true))) = 1 ∧ ∀ k, k ≠ visit (c, true) → β (θ k) = 0 := by
    intro c
    obtain ⟨β, h1, h2, h3, h4⟩ := exists_periodic_bump
      ((finite_range θ).subset (sdiff_subset (t := {θ (visit (c, true))})))
      (s := θ (visit (c, true))) (by
        rintro _ ⟨⟨k, rfl⟩, hk⟩ ⟨n, hn⟩
        refine hk ?_
        rw [mem_singleton_iff, ← Int.fract_eq_self.2 (hθ k),
          ← Int.fract_eq_self.2 (hθ (visit (c, true))), hn, Int.fract_add_intCast])
    exact ⟨β, h1, h2, h3, fun k hk => h4 _ ⟨⟨k, rfl⟩, fun e => hk (hmono.injective e)⟩⟩
  choose β hβc hβp hβ1 hβ0 using hbump
  have hz : ∀ c b, ∑ d, β d (θ (visit (c, b))) = if b then 1 else 0 := by
    intro c b
    rw [Finset.sum_eq_single c (fun d _ hd => hβ0 d _ fun e => ?_) (by simp)]
    · cases b
      · exact hβ0 c _ fun e => by simpa using visit.injective e
      · exact hβ1 c
    · exact hd (congrArg Prod.fst (visit.injective e)).symm
  let κ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[(γ t).1, (γ t).2, ∑ d, β d t]
  have hκ : ContDiff ℝ ∞ κ := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [κ]
    exacts [hγ.fst, hγ.snd, ContDiff.sum fun d _ => hβc d]
  have hκp : Periodic κ 1 := fun t => by simp [κ, hper t, fun d => hβp d t]
  have hshadow : ∀ t, (κ t 0, κ t 1) = γ t := fun t => by simp [κ]
  have hfr : ∀ u, κ (Int.fract u) = κ u := fun u => by
    have := hκp.int_mul (-⌊u⌋) u
    rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this
  have hreg : ∀ t, deriv κ t ≠ 0 := fun t h => by
    have hd : DifferentiableAt ℝ κ t := hκ.differentiable (by simp) t
    have hc : ∀ j : Fin 3, HasDerivAt (fun u => κ u j) (deriv κ t j) t := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    refine himm t ?_
    rw [← funext hshadow, ((hc 0).prodMk (hc 1)).deriv, h]
    simp
  have hmem : ∀ u : ℝ, Int.fract u ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hinj : ∀ s t, κ s = κ t → (s : UnitAddCircle) = t := by
    intro s t h
    rw [← hfr s, ← hfr t] at h
    rcases honly _ (hmem s) _ (hmem t) (by rw [← hshadow, ← hshadow, h]) with
      e | ⟨c, b, hs, ht⟩
    · obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e
      refine (QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
      simp
      linarith
    · have h2 : κ (θ (visit (c, b))) 2 = κ (θ (visit (c, !b))) 2 := by rw [← hs, ← ht, h]
      cases b <;> simp [κ, hz] at h2
  exact ⟨Knot.ofCurve κ hκ hκp hreg hinj,
    isProjectionOf_of_shadow hfree _ (fun _ => funext hshadow) himm θ hmono hθ visit hedge hmeet
      honly hsign fun c => by
        show κ _ 2 < κ _ 2
        simp [κ, hz]⟩

/-- The coefficients of a plat curve: those of `P`, `Q` and `R` as polynomials in `sin² τ`. -/
structure PlatCurve where
  /-- The constant term of `P`. -/
  p₀ : ℝ
  /-- The linear term of `P`. -/
  p₁ : ℝ
  /-- The quadratic term of `P`. -/
  p₂ : ℝ
  /-- The constant term of `Q`. -/
  q₀ : ℝ
  /-- The linear term of `Q`. -/
  q₁ : ℝ
  /-- The constant term of `R`. -/
  r₀ : ℝ
  /-- The linear term of `R`. -/
  r₁ : ℝ

namespace PlatCurve

variable (C : PlatCurve)

/-- The coefficient of the cosine. -/
def P (s : ℝ) : ℝ := C.p₀ + C.p₁ * s ^ 2 + C.p₂ * s ^ 4

/-- The coefficient of the sine. -/
def Q (s : ℝ) : ℝ := C.q₀ + C.q₁ * s ^ 2

/-- The coefficient of the product of sine and cosine. -/
def R (s : ℝ) : ℝ := C.r₀ + C.r₁ * s ^ 2

/-- The height in the plane at the angle of sine `s` and cosine `c`. -/
def ordinate (s c : ℝ) : ℝ := c * C.P s + s * C.Q s + s * c * C.R s

/-- The velocity at the angle of sine `s` and cosine `c`, for the angle as parameter. -/
def velocity (s c : ℝ) : ℝ × ℝ :=
  (-(4 * s * c), -s * C.P s + c ^ 2 * (2 * C.p₁ * s + 4 * C.p₂ * s ^ 3) +
    c * (C.q₀ + 3 * C.q₁ * s ^ 2) + (c ^ 2 - s ^ 2) * C.R s + 2 * C.r₁ * s ^ 2 * c ^ 2)

/-- The curve, once round in unit time. -/
def shadow (t : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * (2 * π * t)), C.ordinate (Real.sin (2 * π * t)) (Real.cos (2 * π * t)))

lemma contDiff_shadow : ContDiff ℝ ∞ C.shadow := by
  unfold shadow ordinate P Q R
  fun_prop

lemma shadow_periodic : Periodic C.shadow 1 := fun t => by
  simp only [shadow, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Real.cos_two_mul,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma deriv_shadow (t : ℝ) : deriv C.shadow t =
    (2 * π) • C.velocity (Real.sin (2 * π * t)) (Real.cos (2 * π * t)) := by
  have hd : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hs := hd.sin
  have hc := hd.cos
  have hx := (hd.const_mul 2).cos
  have hP : HasDerivAt (fun u => C.P (Real.sin (2 * π * u))) _ t :=
    (((hs.pow 2).const_mul C.p₁).const_add C.p₀).add ((hs.pow 4).const_mul C.p₂)
  have hQ : HasDerivAt (fun u => C.Q (Real.sin (2 * π * u))) _ t :=
    ((hs.pow 2).const_mul C.q₁).const_add C.q₀
  have hR : HasDerivAt (fun u => C.R (Real.sin (2 * π * u))) _ t :=
    ((hs.pow 2).const_mul C.r₁).const_add C.r₀
  refine (hx.prodMk (((hc.mul hP).add (hs.mul hQ)).add ((hs.mul hc).mul hR))).deriv.trans ?_
  refine Prod.ext ?_ ?_
  · simp only [velocity, Prod.smul_fst, smul_eq_mul, Real.sin_two_mul]
    ring
  · simp only [velocity, Prod.smul_snd, smul_eq_mul, P, Q, R, Pi.mul_apply, Nat.cast_ofNat]
    ring

/-- The curve is immersed when none of the three equations holds at its turning points. -/
lemma deriv_shadow_ne_zero (h₁ : ∀ c : ℝ, c ^ 2 = 1 → C.Q 0 + c * C.R 0 ≠ 0)
    (h₂ : ∀ s : ℝ, s ^ 2 = 1 → C.P s + s * C.R s ≠ 0) (t : ℝ) : deriv C.shadow t ≠ 0 := by
  rw [deriv_shadow]
  refine smul_ne_zero (by positivity) fun h => ?_
  have he := Real.sin_sq_add_cos_sq (2 * π * t)
  generalize Real.sin (2 * π * t) = s, Real.cos (2 * π * t) = c at h he
  simp only [velocity, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero] at h
  obtain ⟨(h' | hc), h⟩ := h
  · obtain rfl : s = 0 := h'.resolve_left (by norm_num)
    refine h₁ c (by linarith) ?_
    simp only [Q, R, P] at h ⊢
    rcases mul_eq_zero.1 (show c * (C.q₀ + c * C.r₀) = 0 by linear_combination h) with hc | h0
    · rw [hc] at he; norm_num at he
    · linear_combination h0
  · subst hc
    refine h₂ s (by linarith) ?_
    rcases mul_eq_zero.1 (show s * (C.P s + s * C.R s) = 0 by linear_combination -h) with hs | h0
    · rw [hs] at he; norm_num at he
    · exact h0

/-- Two parameters over one point of the plane have the same sine and cosine or satisfy one of
the three equations. -/
lemma shadow_eq_imp {u v : ℝ} (h : C.shadow u = C.shadow v) :
    let s := Real.sin (2 * π * u)
    let c := Real.cos (2 * π * u)
    let s' := Real.sin (2 * π * v)
    let c' := Real.cos (2 * π * v)
    (s' = s ∧ c' = c) ∨ (s' = -s ∧ c' = c ∧ C.Q s + c * C.R s = 0) ∨
      (s' = s ∧ c' = -c ∧ C.P s + s * C.R s = 0) ∨
      (s' = -s ∧ c' = -c ∧ c * C.P s + s * C.Q s = 0) := by
  intro s c s' c'
  simp only [shadow, Prod.mk.injEq, Real.cos_two_mul] at h
  obtain ⟨hx, hy⟩ := h
  change C.ordinate s c = C.ordinate s' c' at hy
  have hc : c' = c ∨ c' = -c := sq_eq_sq_iff_eq_or_eq_neg.1 (show c' ^ 2 = c ^ 2 by linarith)
  have hs : s' = s ∨ s' = -s := sq_eq_sq_iff_eq_or_eq_neg.1 (show s' ^ 2 = s ^ 2 by
    have := Real.sin_sq_add_cos_sq (2 * π * u)
    have := Real.sin_sq_add_cos_sq (2 * π * v)
    linarith)
  have hP : C.P (-s) = C.P s := by simp only [P]; ring
  have hQ : C.Q (-s) = C.Q s := by simp only [Q]; ring
  have hR : C.R (-s) = C.R s := by simp only [R]; ring
  rcases hs with hs | hs <;> rcases hc with hc | hc
  · exact Or.inl ⟨hs, hc⟩
  · rw [hs, hc, ordinate, ordinate] at hy
    rcases mul_eq_zero.1 (show c * (C.P s + s * C.R s) = 0 by linarith) with h0 | h0
    · exact Or.inl ⟨hs, by rw [hc, h0, neg_zero]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hs, hc, h0⟩))
  · rw [hs, hc, ordinate, ordinate, hP, hQ, hR] at hy
    rcases mul_eq_zero.1 (show s * (C.Q s + c * C.R s) = 0 by linarith) with h0 | h0
    · exact Or.inl ⟨by rw [hs, h0, neg_zero], hc⟩
    · exact Or.inr (Or.inl ⟨hs, hc, h0⟩)
  · rw [hs, hc, ordinate, ordinate, hP, hQ, hR] at hy
    exact Or.inr (Or.inr (Or.inr ⟨hs, hc, by linarith⟩))

end PlatCurve

/-- Two parameters in the first turn with equal sines and cosines of equal signs are equal. -/
lemma eq_of_sin_eq_of_cos_mul_pos {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (hs : Real.sin (2 * π * u) = Real.sin (2 * π * v))
    (hc : 0 < Real.cos (2 * π * u) * Real.cos (2 * π * v)) : u = v := by
  have hcc : Real.cos (2 * π * u) = Real.cos (2 * π * v) := by
    refine ((sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_right fun e => ?_)
    · have := Real.sin_sq_add_cos_sq (2 * π * u)
      have := Real.sin_sq_add_cos_sq (2 * π * v)
      rw [hs] at *
      linarith
    · rw [e] at hc
      linarith [mul_self_nonneg (Real.cos (2 * π * v))]
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin (s := u) (t := v) hcc hs
  rw [← Int.fract_eq_self.2 hu, ← Int.fract_eq_self.2 hv, hk, Int.fract_add_intCast]

end Canon

end

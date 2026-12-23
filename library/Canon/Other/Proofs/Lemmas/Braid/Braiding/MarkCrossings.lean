import Canon.Other.Proofs.Lemmas.Braid.Braiding.MarkBumps

/-!
# The marked crossings after a braiding and a shear

A shadow and heights agree with those of a link, sheared by a small vector, in the windows about
marks, and come near a marked crossing only in these windows. Then each mark gives one double
point, and raising the lower strands at some marks switches exactly their crossings.

## Main definitions

* `Canon.Braiding.IsShearedShadow`: the shadow and heights of the braided and sheared link.

## Main results

* `Canon.Braiding.IsShearedShadow.exists_crossing`
* `Canon.Braiding.IsShearedShadow.switched_iff`
-/

noncomputable section

open Set Function

namespace Canon.Braiding

variable {L : Link} {ι : Type*} {a b : ι → Fin L.numComponents × ℝ}

/-- The shadow `S` and the heights `m` are those of `L`, sheared by `v`, where the angular
momentum is above the bound of the windows; what lies near a marked crossing at moderate height is
in its windows, where it meets once, at the parameters `ys p` and `xs p`. -/
structure IsShearedShadow (W : MarkBumps L a b) (v : ℝ × ℝ) (R : ℝ)
    (S : Fin L.numComponents → ℝ → ℝ × ℝ) (m : Fin L.numComponents → ℝ → ℝ) (ys xs : ι → ℝ) :
    Prop where
  periodic_shadow : ∀ i, Periodic (S i) 1
  periodic_height : ∀ i, Periodic (m i) 1
  still : ∀ i t, W.bound < L.turn i t →
    S i t = L.shadow i t + L.curve i t 2 • v ∧ m i t = L.curve i t 2
  height_bound : ∀ i t, |L.curve i t 2| ≤ R
  shear_small : ‖v‖ * (32 * R) < W.gap
  reach : ∀ p (y : Fin L.numComponents × ℝ), |m y.1 y.2| ≤ 5 * R →
    ‖S y.1 y.2 - m y.1 y.2 • v - L.shadow (a p).1 (a p).2‖ < W.gap / 2 →
      y ∈ paramWindow (a p) W.radius ∨ y ∈ paramWindow (b p) W.radius
  mem_upper : ∀ p, ((a p).1, ys p) ∈ paramWindow (a p) W.radius
  mem_lower : ∀ p, ((b p).1, xs p) ∈ paramWindow (b p) W.radius
  meet : ∀ p, S (a p).1 (ys p) = S (b p).1 (xs p)
  bump_gt : ∀ p, 3 / 4 < W.bump p (b p).1 (xs p)
  unique : ∀ p, ∀ y ∈ paramWindow (a p) W.radius, ∀ z ∈ paramWindow (b p) W.radius,
    S y.1 y.2 = S z.1 z.2 → reduceParam y = reduceParam ((a p).1, ys p)
  lower_injective : ∀ p, ∀ y ∈ paramWindow (b p) W.radius, ∀ z ∈ paramWindow (b p) W.radius,
    S y.1 y.2 = S z.1 z.2 → reduceParam y = reduceParam z

namespace IsShearedShadow

variable {W : MarkBumps L a b} {v : ℝ × ℝ} {R : ℝ} {S : Fin L.numComponents → ℝ → ℝ × ℝ}
  {m : Fin L.numComponents → ℝ → ℝ} {ys xs : ι → ℝ} {K : Type*}
  {strand : K × Bool → Fin L.numComponents × ℝ}
  (hS : IsShearedShadow W v R S m ys xs) (hm : IsMarking L a b)
include hS hm

/-- The crossing of a mark has the upper branch above the lower. -/
theorem lower_lt_upper (p : ι) : m (b p).1 (xs p) < m (a p).1 (ys p) := by
  obtain ⟨h₀, h₁⟩ := W.mem_upper p _ (hS.mem_upper p)
  obtain ⟨h₀', h₂⟩ := W.mem_lower p _ (hS.mem_lower p)
  rw [(hS.still _ _ h₀).2, (hS.still _ _ h₀').2]
  linarith [(abs_lt.1 h₁).1, (abs_lt.1 h₂).2, hm.lower_lt p]

/-- Each mark gives one crossing, visited in its windows, the upper strand in that of the upper
visit. -/
theorem exists_crossing (hinj : Injective strand)
    (hmem : ∀ x, (strand x).2 ∈ Ico (0 : ℝ) 1)
    (hsame : ∀ d, S (strand (d, true)).1 (strand (d, true)).2 =
      S (strand (d, false)).1 (strand (d, false)).2)
    (hover : ∀ d, m (strand (d, false)).1 (strand (d, false)).2 <
      m (strand (d, true)).1 (strand (d, true)).2)
    (hdouble : ∀ x y : Fin L.numComponents × ℝ, S x.1 x.2 = S y.1 y.2 →
      reduceParam x ≠ reduceParam y → reduceParam x ∈ range strand)
    (hthree : ∀ x y z : Fin L.numComponents × ℝ, S x.1 x.2 = S y.1 y.2 → S x.1 x.2 = S z.1 z.2 →
      reduceParam x = reduceParam y ∨ reduceParam x = reduceParam z ∨
        reduceParam y = reduceParam z)
    (p : ι) : ∃ d, strand (d, true) = reduceParam ((a p).1, ys p) ∧
      strand (d, false) = reduceParam ((b p).1, xs p) := by
  set y : Fin L.numComponents × ℝ := ((a p).1, ys p)
  set x : Fin L.numComponents × ℝ := ((b p).1, xs p)
  have hval : ∀ z : Fin L.numComponents × ℝ,
      S (reduceParam z).1 (reduceParam z).2 = S z.1 z.2 ∧
        m (reduceParam z).1 (reduceParam z).2 = m z.1 z.2 := fun z =>
    ⟨apply_eq_of_reduceParam hS.periodic_shadow (reduceParam_of_mem (reduceParam_mem z)),
      apply_eq_of_reduceParam hS.periodic_height (reduceParam_of_mem (reduceParam_mem z))⟩
  have hne : reduceParam y ≠ reduceParam x := fun e =>
    (hS.lower_lt_upper hm p).ne' (apply_eq_of_reduceParam hS.periodic_height e)
  obtain ⟨⟨d, β⟩, hu⟩ := hdouble y x (hS.meet p) hne
  have hother : S (strand (d, !β)).1 (strand (d, !β)).2 = S y.1 y.2 := by
    have h := (hval y).1
    rw [← hu] at h
    cases β
    · exact (hsame d).trans h
    · exact (hsame d).symm.trans h
  have hpartner : strand (d, !β) = reduceParam x := by
    rcases hthree y x (strand (d, !β)) (hS.meet p) hother.symm with e | e | e
    · exact absurd e hne
    · rw [reduceParam_of_mem (hmem (d, !β)), ← hu] at e
      exact absurd (hinj e) fun h => by simpa using congrArg Prod.snd h
    · rw [e, reduceParam_of_mem (hmem (d, !β))]
  cases β
  · exfalso
    have := hover d
    rw [hu, show strand (d, true) = _ from hpartner, (hval y).2, (hval x).2] at this
    exact (hS.lower_lt_upper hm p).not_gt this
  · exact ⟨d, hu, hpartner⟩

/-- Raising the lower strands at the marks in `U` reverses the order at exactly their
crossings. -/
theorem switched_iff [DecidableEq K] (hinj : Injective strand)
    (hmem : ∀ x, (strand x).2 ∈ Ico (0 : ℝ) 1)
    (hsame : ∀ d, S (strand (d, true)).1 (strand (d, true)).2 =
      S (strand (d, false)).1 (strand (d, false)).2)
    (hover : ∀ d, m (strand (d, false)).1 (strand (d, false)).2 <
      m (strand (d, true)).1 (strand (d, true)).2)
    (c : ι → K) (hc₁ : ∀ p, strand (c p, true) = reduceParam ((a p).1, ys p))
    (hc₂ : ∀ p, strand (c p, false) = reduceParam ((b p).1, xs p)) (U : Finset ι) (d : K) :
    m (strand (d, true)).1 (strand (d, true)).2 +
        W.lift U (strand (d, true)).1 (strand (d, true)).2 <
      m (strand (d, false)).1 (strand (d, false)).2 +
        W.lift U (strand (d, false)).1 (strand (d, false)).2 ↔ d ∈ U.image c := by
  set X₁ := strand (d, true) with hX₁
  set X₂ := strand (d, false) with hX₂
  constructor
  · intro hlt
    obtain ⟨p, hpU, hp⟩ : ∃ p ∈ U, W.bump p X₂.1 X₂.2 ≠ 0 := by
      by_contra h
      push Not at h
      linarith [MarkBumps.lift_eq_zero h, MarkBumps.lift_nonneg hm (W := W) U X₁.1 X₁.2, hover d]
    rw [MarkBumps.lift_eq hpU hp] at hlt
    have hgap : |m X₁.1 X₁.2 - m X₂.1 X₂.2| ≤ 2 * W.height p := by
      rw [abs_of_pos (sub_pos.2 (hover d))]
      nlinarith [(W.bump_mem p X₂.1 X₂.2).2, MarkBumps.height_pos hm W p,
        MarkBumps.lift_nonneg hm (W := W) U X₁.1 X₁.2]
    obtain ⟨hxB, hxP, -⟩ := W.support_bump p _ _ hp
    obtain ⟨hs₂, hm₂⟩ := hS.still _ _ (W.mem_lower p _ hxB).1
    set g₂ := L.curve X₂.1 X₂.2 2
    set P := L.shadow (a p).1 (a p).2
    have hR : |g₂| ≤ R := hS.height_bound _ _
    have hD2 : W.height p ≤ 2 * R := by
      simp only [MarkBumps.height]
      linarith [(abs_le.1 (hS.height_bound (a p).1 (a p).2)).2,
          (abs_le.1 (hS.height_bound (b p).1 (b p).2)).1]
    have hmy : |m X₁.1 X₁.2| ≤ 5 * R := by
      have := abs_le.1 hR
      have := abs_le.1 hgap
      rw [hm₂] at this
      rw [abs_le]; constructor <;> linarith
    have hnear : ‖S X₁.1 X₁.2 - m X₁.1 X₁.2 • v - P‖ < W.gap / 2 := by
      rw [hsame d, hs₂, show L.shadow X₂.1 X₂.2 + g₂ • v - m X₁.1 X₁.2 • v - P =
        (L.shadow X₂.1 X₂.2 - P) + (g₂ - m X₁.1 X₁.2) • v by rw [sub_smul]; abel]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs]
      have : |g₂ - m X₁.1 X₁.2| * ‖v‖ ≤ 7 * R * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [abs_nonneg (m X₁.1 X₁.2)]))
          (norm_nonneg _)
      nlinarith [norm_nonneg v, hS.shear_small, abs_nonneg g₂]
    rcases hS.reach p X₁ hmy hnear with hA | hB
    · have h := hS.unique p X₁ hA X₂ hxB (hsame d)
      rw [reduceParam_of_mem (hmem _), ← hc₁ p] at h
      exact Finset.mem_image.2 ⟨p, hpU, (congrArg Prod.fst (hinj h)).symm⟩
    · have h := hS.lower_injective p X₁ hB X₂ hxB (hsame d)
      rw [reduceParam_of_mem (hmem _), reduceParam_of_mem (hmem _)] at h
      exact absurd (hinj h) fun h => by simpa using congrArg Prod.snd h
  · intro hd
    obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.1 hd
    have hA : X₁ ∈ paramWindow (a p) W.radius := by
      rw [hX₁, hc₁]; exact reduceParam_mem_paramWindow (hS.mem_upper p)
    have hB : X₂ ∈ paramWindow (b p) W.radius := by
      rw [hX₂, hc₂]; exact reduceParam_mem_paramWindow (hS.mem_lower p)
    have hβ : W.bump p X₂.1 X₂.2 = W.bump p (b p).1 (xs p) := by
      rw [hX₂, hc₂]
      exact apply_eq_of_reduceParam (W.periodic_bump p) (reduceParam_of_mem (reduceParam_mem _))
    rw [MarkBumps.lift_of_mem_upper U hA,
      MarkBumps.lift_eq hpU (by rw [hβ]; linarith [hS.bump_gt p]), hβ,
      (hS.still _ _ (W.mem_upper p _ hA).1).2, (hS.still _ _ (W.mem_lower p _ hB).1).2]
    have h₁ := abs_lt.1 (W.mem_upper p _ hA).2
    have h₂ := abs_lt.1 (W.mem_lower p _ hB).2
    have : 3 / 4 * W.height p < W.bump p (b p).1 (xs p) * W.height p :=
      mul_lt_mul_of_pos_right (hS.bump_gt p) (MarkBumps.height_pos hm W p)
    simp only [MarkBumps.height] at h₁ h₂ this ⊢
    linarith

end IsShearedShadow

end Canon.Braiding

end

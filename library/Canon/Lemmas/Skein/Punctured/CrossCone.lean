/-
The image of a cross under an injective continuous map of a square into the plane.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cone lemma for a cross in the plane

An injective continuous map of the square `[-4, 4]²` into the plane which sends exactly the two
axes into two lines through one point sends the open quadrants into the open cones of these
lines and the open half axes into the open rays, opposite half axes into opposite rays
(`Skein.Punctured.exists_cone_of_cross`).  The proof uses connectedness only: a continuous
function without zeros on a preconnected set has a constant sign, and two half axes are not
sent into one ray.
-/

open Set

namespace Skein.Punctured

/-- A continuous real function without zeros on a preconnected set has a constant sign. -/
theorem pos_or_neg_of_isPreconnected {α : Type*} [TopologicalSpace α] {C : Set α}
    (hC : IsPreconnected C) {f : α → ℝ} (hf : ContinuousOn f C) (h0 : ∀ q ∈ C, f q ≠ 0) :
    (∀ q ∈ C, 0 < f q) ∨ ∀ q ∈ C, f q < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨q₁, hq₁, h₁⟩, q₂, hq₂, h₂⟩ := hcon
  obtain ⟨q, hq, hq0⟩ := hC.intermediate_value hq₁ hq₂ hf ⟨h₁, h₂⟩
  exact h0 q hq hq0

/-- Two preconnected sets which meet only in the point `o` are not both sent into one open ray:
if `(w, z)` is injective and vanishes at `o`, `z` vanishes on both sets and `w` is positive
somewhere on each, then `w` takes a common positive value on both, which is absurd. -/
theorem false_of_two_rays {α : Type*} [TopologicalSpace α] {S A B : Set α} {o a b : α}
    {w z : α → ℝ} (hw : ContinuousOn w S)
    (hinj : ∀ q ∈ S, ∀ q' ∈ S, w q = w q' → z q = z q' → q = q')
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hoA : o ∈ A) (hoB : o ∈ B) (hAB : ∀ q ∈ A, q ∈ B → q = o)
    (hw0 : w o = 0) (hz0 : z o = 0) (hzA : ∀ q ∈ A, q ≠ o → z q = 0)
    (hzB : ∀ q ∈ B, q ≠ o → z q = 0) (ha : a ∈ A) (hb : b ∈ B) (hwa : 0 < w a)
    (hwb : 0 < w b) : False := by
  have hm0 : 0 < min (w a) (w b) := lt_min hwa hwb
  obtain ⟨p, hp, hpm⟩ := hA.intermediate_value hoA ha (hw.mono hAS)
    ⟨by rw [hw0]; exact hm0.le, min_le_left _ _⟩
  obtain ⟨p', hp', hpm'⟩ := hB.intermediate_value hoB hb (hw.mono hBS)
    ⟨by rw [hw0]; exact hm0.le, min_le_right _ _⟩
  have hz : ∀ C : Set α, (∀ q ∈ C, q ≠ o → z q = 0) → ∀ q ∈ C, z q = 0 := by
    intro C hC q hq
    by_cases h : q = o
    · rw [h]; exact hz0
    · exact hC q hq h
  have hpp : p = p' := hinj p (hAS hp) p' (hBS hp') (hpm.trans hpm'.symm)
    ((hz A hzA p hp).trans (hz B hzB p' hp').symm)
  have hpo : p = o := hAB p hp (hpp ▸ hp')
  rw [hpo, hw0] at hpm
  exact hm0.ne hpm

/-- Let `(u, v)` be injective on the square `[-4, 4]²`, zero at the origin, with `u v = 0`
exactly on the two axes.  On a preconnected part of the axes which misses the origin one of
`u` and `v` vanishes identically. -/
theorem eq_zero_or_eq_zero_of_cross {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4))
    (hv : ContinuousOn v (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4))
    (hinj : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, ∀ q' ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      u q = u q' → v q = v q' → q = q')
    (hu0 : u (0, 0) = 0) (hv0 : v (0, 0) = 0)
    (hcross : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      (u q = 0 ∨ v q = 0) ↔ (q.1 = 0 ∨ q.2 = 0))
    {A : Set (ℝ × ℝ)} (hA : IsPreconnected A) (hAS : A ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4)
    (hAx : ∀ q ∈ A, (q.1 = 0 ∨ q.2 = 0) ∧ q ≠ (0, 0)) :
    (∀ q ∈ A, u q = 0) ∨ ∀ q ∈ A, v q = 0 := by
  have hoS : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hne : ∀ q ∈ A, u q = 0 → v q = 0 → False := fun q hq h1 h2 =>
    (hAx q hq).2 (hinj q (hAS hq) _ hoS (h1.trans hu0.symm) (h2.trans hv0.symm))
  have hg : ContinuousOn (fun q => |u q| - |v q|) A := ((hu.mono hAS).abs).sub ((hv.mono hAS).abs)
  have hg0 : ∀ q ∈ A, |u q| - |v q| ≠ 0 := by
    intro q hq h
    have h' : |u q| = |v q| := sub_eq_zero.mp h
    rcases (hcross q (hAS hq)).2 (hAx q hq).1 with h0 | h0
    · rw [h0, abs_zero] at h'
      exact hne q hq h0 (abs_eq_zero.mp h'.symm)
    · rw [h0, abs_zero] at h'
      exact hne q hq (abs_eq_zero.mp h') h0
  rcases pos_or_neg_of_isPreconnected hA hg hg0 with h | h
  · right
    intro q hq
    rcases (hcross q (hAS hq)).2 (hAx q hq).1 with h0 | h0
    · have h3 := h q hq
      rw [h0, abs_zero] at h3
      linarith [abs_nonneg (v q)]
    · exact h0
  · left
    intro q hq
    rcases (hcross q (hAS hq)).2 (hAx q hq).1 with h0 | h0
    · exact h0
    · have h3 := h q hq
      rw [h0, abs_zero] at h3
      linarith [abs_nonneg (u q)]

/-- The normal form of the cone lemma in coordinates.  Let `(u, v)` be continuous and injective
on the square `[-4, 4]²`, zero at the origin, with `u v = 0` exactly on the two axes.  If `v`
vanishes on the positive first half axis, `u (4, 0) > 0` and `v (4, 4) > 0`, then `u` has the
sign of the first coordinate and `v` that of the second, on the whole square. -/
theorem sign_of_cross {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4))
    (hv : ContinuousOn v (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4))
    (hinj : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, ∀ q' ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      u q = u q' → v q = v q' → q = q')
    (hu0 : u (0, 0) = 0) (hv0 : v (0, 0) = 0)
    (hcross : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      (u q = 0 ∨ v q = 0) ↔ (q.1 = 0 ∨ q.2 = 0))
    (hv1p : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.2 = 0 → 0 < q.1 → v q = 0)
    (h2 : 0 < u (4, 0)) (h3 : 0 < v (4, 4)) :
    ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      (0 < q.1 → 0 < u q) ∧ (q.1 < 0 → u q < 0) ∧ (q.1 = 0 → u q = 0) ∧
      (0 < q.2 → 0 < v q) ∧ (q.2 < 0 → v q < 0) ∧ (q.2 = 0 → v q = 0) := by
  have hoS : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hne : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, u q = 0 → v q = 0 → q = (0, 0) :=
    fun q hq h1 h2 => hinj q hq _ hoS (h1.trans hu0.symm) (h2.trans hv0.symm)
  have huq : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 ≠ 0 → q.2 ≠ 0 → u q ≠ 0 :=
    fun q hq h1 h2 h => ((hcross q hq).1 (Or.inl h)).elim h1 h2
  have hvq : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 ≠ 0 → q.2 ≠ 0 → v q ≠ 0 :=
    fun q hq h1 h2 h => ((hcross q hq).1 (Or.inr h)).elim h1 h2
  have hinj' : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, ∀ q' ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      v q = v q' → u q = u q' → q = q' := fun q hq q' hq' h1 h2 => hinj q hq q' hq' h2 h1
  -- the four closed half axes
  have hS0 : ({0} : Set ℝ) ⊆ Icc (-4 : ℝ) 4 :=
    singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩
  have hSp : Icc (0 : ℝ) 4 ⊆ Icc (-4 : ℝ) 4 := Icc_subset_Icc (by norm_num) le_rfl
  have hSm : Icc (-4 : ℝ) 0 ⊆ Icc (-4 : ℝ) 4 := Icc_subset_Icc le_rfl (by norm_num)
  have c1p : IsPreconnected (Icc (0 : ℝ) 4 ×ˢ ({0} : Set ℝ)) :=
    isPreconnected_Icc.prod isPreconnected_singleton
  have c1m : IsPreconnected (Icc (-4 : ℝ) 0 ×ˢ ({0} : Set ℝ)) :=
    isPreconnected_Icc.prod isPreconnected_singleton
  have c2p : IsPreconnected (({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 4) :=
    isPreconnected_singleton.prod isPreconnected_Icc
  have c2m : IsPreconnected (({0} : Set ℝ) ×ˢ Icc (-4 : ℝ) 0) :=
    isPreconnected_singleton.prod isPreconnected_Icc
  have o1p : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 4 ×ˢ ({0} : Set ℝ) := ⟨⟨le_rfl, by norm_num⟩, rfl⟩
  have o1m : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-4 : ℝ) 0 ×ˢ ({0} : Set ℝ) := ⟨⟨by norm_num, le_rfl⟩, rfl⟩
  have o2p : ((0 : ℝ), (0 : ℝ)) ∈ ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 4 := ⟨rfl, ⟨le_rfl, by norm_num⟩⟩
  have o2m : ((0 : ℝ), (0 : ℝ)) ∈ ({0} : Set ℝ) ×ˢ Icc (-4 : ℝ) 0 := ⟨rfl, ⟨by norm_num, le_rfl⟩⟩
  have e1p : ((4 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 4 ×ˢ ({0} : Set ℝ) := ⟨⟨by norm_num, le_rfl⟩, rfl⟩
  have e1m : ((-4 : ℝ), (0 : ℝ)) ∈ Icc (-4 : ℝ) 0 ×ˢ ({0} : Set ℝ) := ⟨⟨le_rfl, by norm_num⟩, rfl⟩
  have e2p : ((0 : ℝ), (4 : ℝ)) ∈ ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 4 := ⟨rfl, ⟨by norm_num, le_rfl⟩⟩
  have e2m : ((0 : ℝ), (-4 : ℝ)) ∈ ({0} : Set ℝ) ×ˢ Icc (-4 : ℝ) 0 := ⟨rfl, ⟨le_rfl, by norm_num⟩⟩
  -- zeros on the closed half axes from zeros on the open ones
  have z1p : ∀ z : ℝ × ℝ → ℝ,
      (∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.2 = 0 → 0 < q.1 → z q = 0) →
      ∀ q ∈ Icc (0 : ℝ) 4 ×ˢ ({0} : Set ℝ), q ≠ (0, 0) → z q = 0 :=
    fun z hz q hq hq0 => hz q (prod_mono hSp hS0 hq) hq.2
      (lt_of_le_of_ne hq.1.1 fun h => hq0 (Prod.ext h.symm hq.2))
  have z1m : ∀ z : ℝ × ℝ → ℝ,
      (∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.2 = 0 → q.1 < 0 → z q = 0) →
      ∀ q ∈ Icc (-4 : ℝ) 0 ×ˢ ({0} : Set ℝ), q ≠ (0, 0) → z q = 0 :=
    fun z hz q hq hq0 => hz q (prod_mono hSm hS0 hq) hq.2
      (lt_of_le_of_ne hq.1.2 fun h => hq0 (Prod.ext h hq.2))
  have z2p : ∀ z : ℝ × ℝ → ℝ,
      (∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 = 0 → 0 < q.2 → z q = 0) →
      ∀ q ∈ ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 4, q ≠ (0, 0) → z q = 0 :=
    fun z hz q hq hq0 => hz q (prod_mono hS0 hSp hq) hq.1
      (lt_of_le_of_ne hq.2.1 fun h => hq0 (Prod.ext hq.1 h.symm))
  have z2m : ∀ z : ℝ × ℝ → ℝ,
      (∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 = 0 → q.2 < 0 → z q = 0) →
      ∀ q ∈ ({0} : Set ℝ) ×ˢ Icc (-4 : ℝ) 0, q ≠ (0, 0) → z q = 0 :=
    fun z hz q hq hq0 => hz q (prod_mono hS0 hSm hq) hq.1
      (lt_of_le_of_ne hq.2.2 fun h => hq0 (Prod.ext hq.1 h))
  -- `u` is positive on the right half of the square
  have hH1 : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, 0 < q.1 → 0 < u q := by
    have hsub : Ioc (0 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
      prod_mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩) subset_rfl
    have h0 : ∀ q ∈ Ioc (0 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, u q ≠ 0 := by
      intro q hq h
      by_cases hq2 : q.2 = 0
      · have h4 := hne q (hsub hq) h (hv1p q (hsub hq) hq2 hq.1.1)
        have h5 := hq.1.1
        rw [h4] at h5
        exact lt_irrefl _ h5
      · exact huq q (hsub hq) hq.1.1.ne' hq2 h
    rcases pos_or_neg_of_isPreconnected (isPreconnected_Ioc.prod isPreconnected_Icc)
      (hu.mono hsub) h0 with h | h
    · exact fun q hq hq1 => h q ⟨⟨hq1, hq.1.2⟩, hq.2⟩
    · exact absurd (h (4, 0) ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩) (not_lt.2 h2.le)
  -- `u` vanishes on the positive second half axis
  have hu2p : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 = 0 → 0 < q.2 → u q = 0 := by
    have hsub : ({0} : Set ℝ) ×ˢ Ioc (0 : ℝ) 4 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
      prod_mono hS0 (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    rcases eq_zero_or_eq_zero_of_cross hu hv hinj hu0 hv0 hcross
      (isPreconnected_singleton.prod isPreconnected_Ioc) hsub
      (fun q hq => ⟨Or.inl hq.1, fun h => by
        have h5 := hq.2.1
        rw [h] at h5
        exact lt_irrefl _ h5⟩) with h | h
    · exact fun q hq hq1 hq2 => h q ⟨hq1, ⟨hq2, hq.2.2⟩⟩
    · exfalso
      have hv2p : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 = 0 → 0 < q.2 → v q = 0 :=
        fun q hq hq1 hq2 => h q ⟨hq1, ⟨hq2, hq.2.2⟩⟩
      have hsub' : Icc (0 : ℝ) 4 ×ˢ Ioc (0 : ℝ) 4 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
        prod_mono hSp (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
      have h0 : ∀ q ∈ Icc (0 : ℝ) 4 ×ˢ Ioc (0 : ℝ) 4, u q ≠ 0 := by
        intro q hq hq0
        by_cases hq1 : q.1 = 0
        · have h4 := hne q (hsub' hq) hq0 (hv2p q (hsub' hq) hq1 hq.2.1)
          have h5 := hq.2.1
          rw [h4] at h5
          exact lt_irrefl _ h5
        · exact huq q (hsub' hq) hq1 hq.2.1.ne' hq0
      have h04 : 0 < u (0, 4) := by
        rcases pos_or_neg_of_isPreconnected (isPreconnected_Icc.prod isPreconnected_Ioc)
          (hu.mono hsub') h0 with h' | h'
        · exact h' (0, 4) ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩
        · exact absurd (h' (4, 4) ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩)
            (not_lt.2 (hH1 (4, 4) ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
              (by norm_num)).le)
      exact false_of_two_rays hu hinj c1p c2p (prod_mono hSp hS0) (prod_mono hS0 hSp) o1p o2p
        (fun q hA hB => Prod.ext hB.1 hA.2) hu0 hv0 (z1p v hv1p) (z2p v hv2p) e1p e2p h2 h04
  -- `v` is positive on the upper half of the square
  have hH2 : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, 0 < q.2 → 0 < v q := by
    have hsub : Icc (-4 : ℝ) 4 ×ˢ Ioc (0 : ℝ) 4 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
      prod_mono subset_rfl (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    have h0 : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Ioc (0 : ℝ) 4, v q ≠ 0 := by
      intro q hq h
      by_cases hq1 : q.1 = 0
      · have h4 := hne q (hsub hq) (hu2p q (hsub hq) hq1 hq.2.1) h
        have h5 := hq.2.1
        rw [h4] at h5
        exact lt_irrefl _ h5
      · exact hvq q (hsub hq) hq1 hq.2.1.ne' h
    rcases pos_or_neg_of_isPreconnected (isPreconnected_Icc.prod isPreconnected_Ioc)
      (hv.mono hsub) h0 with h | h
    · exact fun q hq hq2 => h q ⟨hq.1, ⟨hq2, hq.2.2⟩⟩
    · exact absurd (h (4, 4) ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩) (not_lt.2 h3.le)
  -- `v` vanishes on the negative first half axis
  have hv1m : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.2 = 0 → q.1 < 0 → v q = 0 := by
    have hsub : Ico (-4 : ℝ) 0 ×ˢ ({0} : Set ℝ) ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
      prod_mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hS0
    rcases eq_zero_or_eq_zero_of_cross hu hv hinj hu0 hv0 hcross
      (isPreconnected_Ico.prod isPreconnected_singleton) hsub
      (fun q hq => ⟨Or.inr hq.2, fun h => by
        have h5 := hq.1.2
        rw [h] at h5
        exact lt_irrefl _ h5⟩) with h | h
    · exfalso
      have hu1m : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.2 = 0 → q.1 < 0 → u q = 0 :=
        fun q hq hq2 hq1 => h q ⟨⟨hq.1.1, hq1⟩, hq2⟩
      have hsub' : Ico (-4 : ℝ) 0 ×ˢ Icc (0 : ℝ) 4 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
        prod_mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hSp
      have h0 : ∀ q ∈ Ico (-4 : ℝ) 0 ×ˢ Icc (0 : ℝ) 4, v q ≠ 0 := by
        intro q hq hq0
        by_cases hq2 : q.2 = 0
        · have h4 := hne q (hsub' hq) (hu1m q (hsub' hq) hq2 hq.1.2) hq0
          have h5 := hq.1.2
          rw [h4] at h5
          exact lt_irrefl _ h5
        · exact (hH2 q (hsub' hq) (lt_of_le_of_ne hq.2.1 (Ne.symm hq2))).ne' hq0
      have h04 : 0 < v (-4, 0) := by
        rcases pos_or_neg_of_isPreconnected (isPreconnected_Ico.prod isPreconnected_Icc)
          (hv.mono hsub') h0 with h' | h'
        · exact h' (-4, 0) ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
        · exact absurd (h' (-4, 4) ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩)
            (not_lt.2 (hH2 (-4, 4) ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩
              (by norm_num)).le)
      exact false_of_two_rays hv hinj' c1m c2p (prod_mono hSm hS0) (prod_mono hS0 hSp) o1m o2p
        (fun q hA hB => Prod.ext hB.1 hA.2) hv0 hu0 (z1m u hu1m) (z2p u hu2p) e1m e2p h04
        (hH2 (0, 4) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩ (by norm_num))
    · exact fun q hq hq2 hq1 => h q ⟨⟨hq.1.1, hq1⟩, hq2⟩
  -- `u` is negative on the left half of the square
  have hH1m : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 < 0 → u q < 0 := by
    have hsub : Ico (-4 : ℝ) 0 ×ˢ Icc (-4 : ℝ) 4 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
      prod_mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) subset_rfl
    have h0 : ∀ q ∈ Ico (-4 : ℝ) 0 ×ˢ Icc (-4 : ℝ) 4, u q ≠ 0 := by
      intro q hq h
      by_cases hq2 : q.2 = 0
      · have h4 := hne q (hsub hq) h (hv1m q (hsub hq) hq2 hq.1.2)
        have h5 := hq.1.2
        rw [h4] at h5
        exact lt_irrefl _ h5
      · exact huq q (hsub hq) hq.1.2.ne hq2 h
    rcases pos_or_neg_of_isPreconnected (isPreconnected_Ico.prod isPreconnected_Icc)
      (hu.mono hsub) h0 with h | h
    · exact (false_of_two_rays hu hinj c1m c1p (prod_mono hSm hS0) (prod_mono hSp hS0) o1m o1p
        (fun q hA hB => Prod.ext (le_antisymm hA.1.2 hB.1.1) hA.2) hu0 hv0 (z1m v hv1m)
        (z1p v hv1p) e1m e1p (h (-4, 0) ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
        h2).elim
    · exact fun q hq hq1 => h q ⟨⟨hq.1.1, hq1⟩, hq.2⟩
  -- `u` vanishes on the negative second half axis
  have hu2m : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 = 0 → q.2 < 0 → u q = 0 := by
    have hsub : ({0} : Set ℝ) ×ˢ Ico (-4 : ℝ) 0 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
      prod_mono hS0 (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    rcases eq_zero_or_eq_zero_of_cross hu hv hinj hu0 hv0 hcross
      (isPreconnected_singleton.prod isPreconnected_Ico) hsub
      (fun q hq => ⟨Or.inl hq.1, fun h => by
        have h5 := hq.2.2
        rw [h] at h5
        exact lt_irrefl _ h5⟩) with h | h
    · exact fun q hq hq1 hq2 => h q ⟨hq1, ⟨hq.2.1, hq2⟩⟩
    · exfalso
      have hv2m : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.1 = 0 → q.2 < 0 → v q = 0 :=
        fun q hq hq1 hq2 => h q ⟨hq1, ⟨hq.2.1, hq2⟩⟩
      have hS04 : ((0 : ℝ), (-4 : ℝ)) ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
        ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
      have hne04 : u (0, -4) ≠ 0 := by
        intro h4
        have h5 := hne _ hS04 h4 (hv2m _ hS04 rfl (by norm_num))
        have h6 : (-4 : ℝ) = 0 := congrArg Prod.snd h5
        norm_num at h6
      rcases lt_or_gt_of_ne hne04 with h4 | h4
      · exact false_of_two_rays (w := fun q => -u q) hu.neg
          (fun q hq q' hq' h5 h6 => hinj q hq q' hq' (neg_injective h5) h6) c2m c1m
          (prod_mono hS0 hSm) (prod_mono hSm hS0) o2m o1m (fun q hA hB => Prod.ext hA.1 hB.2)
          (by simp [hu0]) hv0 (z2m v hv2m) (z1m v hv1m) e2m e1m (neg_pos.2 h4)
          (neg_pos.2 (hH1m (-4, 0) ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
            (by norm_num)))
      · exact false_of_two_rays hu hinj c2m c1p (prod_mono hS0 hSm) (prod_mono hSp hS0) o2m o1p
          (fun q hA hB => Prod.ext hA.1 hB.2) hu0 hv0 (z2m v hv2m) (z1p v hv1p) e2m e1p h4 h2
  -- `v` is negative on the lower half of the square
  have hH2m : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.2 < 0 → v q < 0 := by
    have hsub : Icc (-4 : ℝ) 4 ×ˢ Ico (-4 : ℝ) 0 ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
      prod_mono subset_rfl (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    have h0 : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Ico (-4 : ℝ) 0, v q ≠ 0 := by
      intro q hq h
      by_cases hq1 : q.1 = 0
      · have h4 := hne q (hsub hq) (hu2m q (hsub hq) hq1 hq.2.2) h
        have h5 := hq.2.2
        rw [h4] at h5
        exact lt_irrefl _ h5
      · exact hvq q (hsub hq) hq1 hq.2.2.ne h
    rcases pos_or_neg_of_isPreconnected (isPreconnected_Icc.prod isPreconnected_Ico)
      (hv.mono hsub) h0 with h | h
    · exact (false_of_two_rays hv hinj' c2m c2p (prod_mono hS0 hSm) (prod_mono hS0 hSp) o2m o2p
        (fun q hA hB => Prod.ext hA.1 (le_antisymm hA.2.2 hB.2.1)) hv0 hu0 (z2m u hu2m)
        (z2p u hu2p) e2m e2p (h (0, -4) ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩)
        (hH2 (0, 4) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩ (by norm_num))).elim
    · exact fun q hq hq2 => h q ⟨hq.1, ⟨hq.2.1, hq2⟩⟩
  intro q hq
  refine ⟨hH1 q hq, hH1m q hq, fun hq1 => ?_, hH2 q hq, hH2m q hq, fun hq2 => ?_⟩
  · rcases lt_trichotomy q.2 0 with h | h | h
    · exact hu2m q hq hq1 h
    · rw [show q = (0, 0) from Prod.ext hq1 h]
      exact hu0
    · exact hu2p q hq hq1 h
  · rcases lt_trichotomy q.1 0 with h | h | h
    · exact hv1m q hq hq2 h
    · rw [show q = (0, 0) from Prod.ext h hq2]
      exact hv0
    · exact hv1p q hq hq2 h

/-- A nonzero real number becomes positive after multiplication by `1` or `-1`. -/
theorem exists_sign_mul_pos {x : ℝ} (hx : x ≠ 0) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨-1, Or.inr rfl, by linarith⟩
  · exact ⟨1, Or.inl rfl, by linarith⟩

/-- The cone lemma in coordinates.  Let `(u, v)` be continuous and injective on the square
`[-4, 4]²`, zero at the origin, with `u v = 0` exactly on the two axes.  If `v` vanishes on the
positive first half axis, then up to the signs of `u` and `v` the function `u` has the sign of
the first coordinate and `v` that of the second. -/
theorem exists_sign_of_cross {u v : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4))
    (hv : ContinuousOn v (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4))
    (hinj : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, ∀ q' ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      u q = u q' → v q = v q' → q = q')
    (hu0 : u (0, 0) = 0) (hv0 : v (0, 0) = 0)
    (hcross : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      (u q = 0 ∨ v q = 0) ↔ (q.1 = 0 ∨ q.2 = 0))
    (hv1p : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, q.2 = 0 → 0 < q.1 → v q = 0) :
    ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
        (0 < q.1 → 0 < ε₁ * u q) ∧ (q.1 < 0 → ε₁ * u q < 0) ∧ (q.1 = 0 → ε₁ * u q = 0) ∧
        (0 < q.2 → 0 < ε₂ * v q) ∧ (q.2 < 0 → ε₂ * v q < 0) ∧ (q.2 = 0 → ε₂ * v q = 0) := by
  have hoS : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have h40 : ((4 : ℝ), (0 : ℝ)) ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
    ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  have h44 : ((4 : ℝ), (4 : ℝ)) ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
    ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have hu40 : u (4, 0) ≠ 0 := by
    intro h
    have h5 := hinj _ h40 _ hoS (h.trans hu0.symm)
      ((hv1p _ h40 rfl (by norm_num)).trans hv0.symm)
    have h6 : (4 : ℝ) = 0 := congrArg Prod.fst h5
    norm_num at h6
  have hv44 : v (4, 4) ≠ 0 := by
    intro h
    rcases (hcross _ h44).1 (Or.inr h) with h6 | h6 <;> norm_num at h6
  obtain ⟨ε₁, hε₁, h1⟩ := exists_sign_mul_pos hu40
  obtain ⟨ε₂, hε₂, h2⟩ := exists_sign_mul_pos hv44
  have hε₁0 : ε₁ ≠ 0 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hε₂0 : ε₂ ≠ 0 := by rcases hε₂ with rfl | rfl <;> norm_num
  refine ⟨ε₁, ε₂, hε₁, hε₂, sign_of_cross (u := fun q => ε₁ * u q) (v := fun q => ε₂ * v q)
    (continuousOn_const.mul hu) (continuousOn_const.mul hv)
    (fun q hq q' hq' h5 h6 => hinj q hq q' hq' (mul_left_cancel₀ hε₁0 h5)
      (mul_left_cancel₀ hε₂0 h6)) (by simp [hu0]) (by simp [hv0]) (fun q hq => ?_)
    (fun q hq hq2 hq1 => by simp [hv1p q hq hq2 hq1]) h1 h2⟩
  simp only [mul_eq_zero, hε₁0, hε₂0, false_or]
  exact hcross q hq

/-- **The cone lemma.**  An injective continuous map `h` of the square `[-4, 4]²` into
the plane with `h 0 = X` which sends exactly the two axes into the two lines through `X` of
the independent directions `d₁`, `d₂` sends each open quadrant into one of the four open cones
and each open half axis into one open ray, opposite half axes into opposite rays: in a frame
`(f₁, f₂)` made of `± d₁` and `± d₂`, the coordinates of `h q - X` have the signs of the
coordinates of `q`. -/
theorem exists_cone_of_cross {X d₁ d₂ : ℝ × ℝ}
    (hd : d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0) {h : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn h (Set.Icc ((-4 : ℝ), (-4 : ℝ)) (4, 4)))
    (hinj : Set.InjOn h (Set.Icc ((-4 : ℝ), (-4 : ℝ)) (4, 4)))
    (h0 : h (0, 0) = X)
    (hcross : ∀ q ∈ Set.Icc ((-4 : ℝ), (-4 : ℝ)) (4, 4),
      ((∃ t : ℝ, h q = X + t • d₁) ∨ ∃ t : ℝ, h q = X + t • d₂) ↔ q.1 = 0 ∨ q.2 = 0) :
    ∃ f₁ f₂ : ℝ × ℝ,
      (((f₁ = d₁ ∨ f₁ = -d₁) ∧ (f₂ = d₂ ∨ f₂ = -d₂)) ∨
        ((f₁ = d₂ ∨ f₁ = -d₂) ∧ (f₂ = d₁ ∨ f₂ = -d₁))) ∧
      ∀ q ∈ Set.Icc ((-4 : ℝ), (-4 : ℝ)) (4, 4), ∃ a b : ℝ, h q = X + a • f₁ + b • f₂ ∧
        (0 < q.1 → 0 < a) ∧ (q.1 < 0 → a < 0) ∧ (q.1 = 0 → a = 0) ∧
        (0 < q.2 → 0 < b) ∧ (q.2 < 0 → b < 0) ∧ (q.2 = 0 → b = 0) := by
  have hS : Set.Icc ((-4 : ℝ), (-4 : ℝ)) (4, 4) = Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
    Set.Icc_prod_eq _ _
  rw [hS] at hcont hinj hcross ⊢
  -- the coordinates of `h q - X` in the basis `(d₁, d₂)`
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = d₁.1 * d₂.2 - d₁.2 * d₂.1 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := hD ▸ hd
  set u : ℝ × ℝ → ℝ := fun q =>
    (((h q).1 - X.1) * d₂.2 - ((h q).2 - X.2) * d₂.1) / D with hu_def
  set v : ℝ × ℝ → ℝ := fun q =>
    (d₁.1 * ((h q).2 - X.2) - d₁.2 * ((h q).1 - X.1)) / D with hv_def
  have huv : ∀ q, h q = X + u q • d₁ + v q • d₂ := by
    intro q
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hu_def, hv_def]
      field_simp
      rw [hD]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hu_def, hv_def]
      field_simp
      rw [hD]
      ring
  have hcoord : ∀ q (a b : ℝ), h q = X + a • d₁ + b • d₂ → u q = a ∧ v q = b := by
    intro q a b hq
    have h1 : (h q).1 = X.1 + a * d₁.1 + b * d₂.1 := by rw [hq]; simp
    have h2 : (h q).2 = X.2 + a * d₁.2 + b * d₂.2 := by rw [hq]; simp
    constructor
    · simp only [hu_def, h1, h2]
      field_simp
      rw [hD]
      ring
    · simp only [hv_def, h1, h2]
      field_simp
      rw [hD]
      ring
  have hu_iff : ∀ q, (∃ t : ℝ, h q = X + t • d₂) ↔ u q = 0 := by
    intro q
    constructor
    · rintro ⟨t, ht⟩
      exact (hcoord q 0 t (by rw [ht, zero_smul, add_zero])).1
    · intro hq
      exact ⟨v q, by rw [huv q, hq, zero_smul, add_zero]⟩
  have hv_iff : ∀ q, (∃ t : ℝ, h q = X + t • d₁) ↔ v q = 0 := by
    intro q
    constructor
    · rintro ⟨t, ht⟩
      exact (hcoord q t 0 (by rw [ht, zero_smul, add_zero])).2
    · intro hq
      exact ⟨u q, by rw [huv q, hq, zero_smul, add_zero]⟩
  have hu : ContinuousOn u (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4) :=
    (((hcont.fst.sub continuousOn_const).mul continuousOn_const).sub
      ((hcont.snd.sub continuousOn_const).mul continuousOn_const)).div_const _
  have hv : ContinuousOn v (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4) :=
    ((continuousOn_const.mul (hcont.snd.sub continuousOn_const)).sub
      (continuousOn_const.mul (hcont.fst.sub continuousOn_const))).div_const _
  have hinj' : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      ∀ q' ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4, u q = u q' → v q = v q' → q = q' := by
    intro q hq q' hq' h1 h2
    exact hinj hq hq' (by rw [huv q, huv q', h1, h2])
  have hu0 : u (0, 0) = 0 := by simp [hu_def, h0]
  have hv0 : v (0, 0) = 0 := by simp [hv_def, h0]
  have hcross' : ∀ q ∈ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4,
      (u q = 0 ∨ v q = 0) ↔ (q.1 = 0 ∨ q.2 = 0) := by
    intro q hq
    rw [← hcross q hq, hu_iff, hv_iff, or_comm]
  -- the image of the positive first half axis lies in one of the two lines
  have hsub : Ioc (0 : ℝ) 4 ×ˢ ({0} : Set ℝ) ⊆ Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4 :=
    prod_mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
      (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩)
  have hsq : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ε * ε = 1 := by
    rintro ε (rfl | rfl) <;> norm_num
  have hpm : ∀ (ε : ℝ) (d : ℝ × ℝ), ε = 1 ∨ ε = -1 → ε • d = d ∨ ε • d = -d := by
    rintro ε d (rfl | rfl)
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (by rw [neg_smul, one_smul])
  rcases eq_zero_or_eq_zero_of_cross hu hv hinj' hu0 hv0 hcross'
    (isPreconnected_Ioc.prod isPreconnected_singleton) hsub
    (fun q hq => ⟨Or.inr hq.2, fun hq0 => by
      have h5 := hq.1.1
      rw [hq0] at h5
      exact lt_irrefl _ h5⟩) with hA | hA
  · -- `u` vanishes there: the frame is `(± d₂, ± d₁)`
    obtain ⟨ε₁, ε₂, hε₁, hε₂, hsign⟩ := exists_sign_of_cross hv hu
      (fun q hq q' hq' h1 h2 => hinj' q hq q' hq' h2 h1) hv0 hu0
      (fun q hq => by rw [or_comm]; exact hcross' q hq)
      (fun q hq hq2 hq1 => hA q ⟨⟨hq1, hq.1.2⟩, hq2⟩)
    refine ⟨ε₁ • d₂, ε₂ • d₁, Or.inr ⟨hpm ε₁ d₂ hε₁, hpm ε₂ d₁ hε₂⟩, fun q hq =>
      ⟨ε₁ * v q, ε₂ * u q, ?_, hsign q hq⟩⟩
    rw [smul_smul, smul_smul, mul_right_comm, hsq ε₁ hε₁, one_mul, mul_right_comm, hsq ε₂ hε₂,
      one_mul, huv q, add_assoc, add_assoc, add_comm (u q • d₁)]
  · -- `v` vanishes there: the frame is `(± d₁, ± d₂)`
    obtain ⟨ε₁, ε₂, hε₁, hε₂, hsign⟩ := exists_sign_of_cross hu hv hinj' hu0 hv0 hcross'
      (fun q hq hq2 hq1 => hA q ⟨⟨hq1, hq.1.2⟩, hq2⟩)
    refine ⟨ε₁ • d₁, ε₂ • d₂, Or.inl ⟨hpm ε₁ d₁ hε₁, hpm ε₂ d₂ hε₂⟩, fun q hq =>
      ⟨ε₁ * u q, ε₂ * v q, ?_, hsign q hq⟩⟩
    rw [smul_smul, smul_smul, mul_right_comm, hsq ε₁ hε₁, one_mul, mul_right_comm, hsq ε₂ hε₂,
      one_mul, huv q]

end Skein.Punctured

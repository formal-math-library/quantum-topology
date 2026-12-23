/-
Changing the interval coordinate of a product near the middle.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Changing the interval coordinate near the middle

On a product with the interval `[-1, 1]` a coordinate is given near the middle only, on every fibre
an increasing function of the old one.  A homeomorphism that keeps the fibres, the ends and the
middle makes it the interval coordinate there.

## Main results

* `Sutured.exists_fibrewise_homeomorph`
-/

open Set Topology

noncomputable section

namespace Sutured

/-- **Changing the coordinate of the interval near the middle.** -/
theorem exists_fibrewise_homeomorph {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {r : X × ℝ → ℝ} (hr : Continuous r) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hmono : ∀ x, StrictMonoOn (fun t => r (x, t)) (Icc (-ε) ε)) (h0 : ∀ x, r (x, 0) = 0)
    (h1 : ∀ x, r (x, ε) < 1) (h2 : ∀ x, -1 < r (x, -ε)) :
    ∃ R : X × Icc (-1 : ℝ) 1 ≃ₜ X × Icc (-1 : ℝ) 1, (∀ p, (R p).1 = p.1) ∧
      (∀ p, |(p.2 : ℝ)| ≤ ε → ((R p).2 : ℝ) = r (p.1, p.2)) ∧
      (∀ p, |(p.2 : ℝ)| = 1 → R p = p) ∧ ∀ p, 0 ≤ (p.2 : ℝ) → 0 ≤ ((R p).2 : ℝ) := by
  let c : ℝ → ℝ := fun t => max (-ε) (min t ε)
  have hc : ∀ t, c t ∈ Icc (-ε) ε := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcm : Monotone c := fun s t h => max_le_max le_rfl (min_le_min_right _ h)
  have hcid : ∀ {t}, t ∈ Icc (-ε) ε → c t = t := fun {t} h => by
    simp only [c, min_eq_left h.2, max_eq_right h.1]
  let f : X × ℝ → ℝ := fun p => r (p.1, c p.2) +
    max (p.2 - ε) 0 / (1 - ε) * (1 - r (p.1, ε)) - max (-ε - p.2) 0 / (1 - ε) * (1 + r (p.1, -ε))
  have hf : Continuous f := by fun_prop
  have hd : 0 < 1 - ε := sub_pos.2 hε1
  have hrm : ∀ x, Monotone fun t => r (x, c t) := fun x s t h =>
    (hmono x).monotoneOn (hc s) (hc t) (hcm h)
  have hfm : ∀ x, StrictMono fun t => f (x, t) := fun x s t hst => by
    have a1 := hrm x hst.le
    have a2 : max (s - ε) 0 / (1 - ε) * (1 - r (x, ε)) ≤ max (t - ε) 0 / (1 - ε) * (1 - r (x, ε)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (max_le_max (by linarith) le_rfl) hd.le) (by linarith [h1 x])
    have a3 : max (-ε - t) 0 / (1 - ε) * (1 + r (x, -ε)) ≤
        max (-ε - s) 0 / (1 - ε) * (1 + r (x, -ε)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (max_le_max (by linarith) le_rfl) hd.le) (by linarith [h2 x])
    simp only [f]
    rcases lt_or_ge ε t with h | h
    · have : max (s - ε) 0 / (1 - ε) * (1 - r (x, ε)) < max (t - ε) 0 / (1 - ε) * (1 - r (x, ε)) :=
        mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by
          rw [max_eq_left (sub_nonneg.2 h.le)]
          exact max_lt (by linarith) (sub_pos.2 h)) hd) (by linarith [h1 x])
      linarith
    rcases lt_or_ge s (-ε) with h' | h'
    · have : max (-ε - t) 0 / (1 - ε) * (1 + r (x, -ε)) <
          max (-ε - s) 0 / (1 - ε) * (1 + r (x, -ε)) :=
        mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by
          rw [max_eq_left (show (0 : ℝ) ≤ -ε - s by linarith)]
          exact max_lt (by linarith) (by linarith)) hd) (by linarith [h2 x])
      linarith
    · have : r (x, c s) < r (x, c t) := by
        rw [hcid ⟨h', hst.le.trans h⟩, hcid ⟨h'.trans hst.le, h⟩]
        exact hmono x ⟨h', hst.le.trans h⟩ ⟨h'.trans hst.le, h⟩ hst
      linarith
  have hf1 : ∀ x, f (x, 1) = 1 := fun x => by
    have : c 1 = ε := by simp [c, hε1.le, (neg_nonpos.2 hε.le).trans hε.le]
    simp only [f, this, max_eq_left hd.le, max_eq_right (show -ε - 1 ≤ 0 by linarith)]
    field_simp
    ring
  have hf2 : ∀ x, f (x, -1) = -1 := fun x => by
    have : c (-1) = -ε := by
      simp only [c]
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    simp only [f, this, max_eq_right (show -1 - ε ≤ 0 by linarith),
      max_eq_left (show 0 ≤ -ε - -1 by linarith)]
    field_simp
    ring
  have hfI : ∀ x {t}, |t| ≤ ε → f (x, t) = r (x, t) := fun x {t} ht => by
    have ht' := abs_le.1 ht
    simp only [f, hcid ht', max_eq_right (show t - ε ≤ 0 by linarith [ht'.2]),
      max_eq_right (show -ε - t ≤ 0 by linarith [ht'.1])]
    simp
  have hmem : ∀ p : X × Icc (-1 : ℝ) 1, f (p.1, p.2) ∈ Icc (-1 : ℝ) 1 := fun p =>
    ⟨(hf2 p.1).ge.trans ((hfm p.1).monotone p.2.2.1),
      ((hfm p.1).monotone p.2.2.2).trans (hf1 p.1).le⟩
  let g : X × Icc (-1 : ℝ) 1 → X × Icc (-1 : ℝ) 1 := fun p => (p.1, ⟨f (p.1, p.2), hmem p⟩)
  have hg : Continuous g := continuous_fst.prodMk
    ((hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  have hginj : Function.Injective g := fun p q he => by
    have h3 := congrArg Prod.fst he
    have h4 : f (p.1, p.2) = f (q.1, q.2) := congrArg (fun z => (z.2 : ℝ)) he
    change p.1 = q.1 at h3
    rw [← h3] at h4
    exact Prod.ext h3 (Subtype.ext ((hfm p.1).injective h4))
  have hgsurj : Function.Surjective g := fun p => by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (hf.comp (continuous_const.prodMk continuous_id :
        Continuous fun t : ℝ => (p.1, t))).continuousOn
      (show (p.2 : ℝ) ∈ Icc (f (p.1, -1)) (f (p.1, 1)) by rw [hf1, hf2]; exact p.2.2)
    exact ⟨(p.1, ⟨t, ht⟩), Prod.ext rfl (Subtype.ext he)⟩
  refine ⟨hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩), fun p => rfl,
    fun p hp => hfI p.1 hp, fun p hp => Prod.ext rfl (Subtype.ext ?_), fun p hp => ?_⟩
  · show f (p.1, p.2) = p.2
    rcases (abs_eq zero_le_one).1 hp with h | h <;> rw [h]
    exacts [hf1 _, hf2 _]
  · show 0 ≤ f (p.1, p.2)
    calc (0 : ℝ) = f (p.1, 0) := by rw [hfI _ (by simp [hε.le]), h0]
      _ ≤ _ := (hfm p.1).monotone hp

end Sutured

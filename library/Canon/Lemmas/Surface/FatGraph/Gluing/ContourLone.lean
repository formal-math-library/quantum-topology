/-
Points of a contour which are identified with no other point.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourTurn
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Lone points of a contour

A point is lone when the tree of the contour has nothing but this point over it.  The local
maxima are lone, and a point is lone exactly when its right side is identified with its left one.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Contour.IsLone`: no other point is identified with this one.
* `Surface.Contour.isLone_of_isLocalMax`, `Surface.Contour.isLone_of_isNext`.
-/

noncomputable section

open Set Filter Topology

namespace Surface

namespace Contour

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ}

/-- Only the names of the point itself are identified with it. -/
def IsLone (c : Contour π ℓ) (a : D × ℝ) : Prop :=
  ∀ b : D × ℝ, b.2 ∈ Icc 0 (ℓ b.1) → c.Rel a b → b = a ∨ IsEnd π ℓ a b ∨ IsEnd π ℓ b a

variable {c : Contour π ℓ} {a b : D × ℝ}

/-- Two zeros of one circle are identified. -/
theorem rel_of_height_eq_zero [Finite D] (hℓ : ∀ d, 0 < ℓ d) (h : π.SameCycle a.1 b.1)
    (ha : a.2 ∈ Icc 0 (ℓ a.1)) (hb : b.2 ∈ Icc 0 (ℓ b.1)) (ha0 : c.height a.1 a.2 = 0)
    (hb0 : c.height b.1 b.2 = 0) : c.Rel a b := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  refine Or.inl ⟨n + orderOf π, ?_, ?_, hb0.trans ha0.symm, fun u _ _ => ?_⟩
  · rw [pow_add, pow_orderOf_eq_one, mul_one, hn]
  · have h1 : arcSum π ℓ a.1 1 ≤ arcSum π ℓ a.1 (n + orderOf π) :=
      arcSum_mono hℓ (by have := orderOf_pos π; omega)
    simp only [arcSum, Finset.sum_range_one, pow_zero, Equiv.Perm.one_apply] at h1
    change a.2 ≤ arcSum π ℓ a.1 (n + orderOf π) + b.2
    unfold arcSum
    linarith [ha.2, hb.1]
  · rw [ha0]
    exact c.height_nonneg _ _

/-- Identified points have one height. -/
theorem height_eq_of_rel (h : c.Rel a b) : c.height b.1 b.2 = c.height a.1 a.2 := by
  rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
  exacts [h, h.symm]

/-- Identified points are on one circle. -/
theorem sameCycle_of_rel (h : c.Rel a b) : π.SameCycle a.1 b.1 := by
  rcases h with ⟨n, h, -⟩ | ⟨n, h, -⟩
  · exact ⟨n, by simpa using h⟩
  · exact Equiv.Perm.SameCycle.symm ⟨n, by simpa using h⟩

variable [Finite D] (hℓ : ∀ d, 0 < ℓ d)

include hℓ in
/-- A zero is no maximum. -/
theorem not_isLocalMax_of_height_eq_zero {d : D} {t : ℝ} (h : c.height d t = 0) :
    ¬ IsLocalMax (c.height d) t := by
  intro hm
  obtain ⟨ε, hε, s, hs, hr⟩ := c.exists_slope_right hℓ d t
  have hlim : Tendsto (fun δ => t + δ) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  obtain ⟨δ, h1, hδ⟩ := ((hlim.eventually hm).and (Ioo_mem_nhdsGT hε)).exists
  have h2 := hr δ ⟨hδ.1.le, hδ.2.le⟩
  have h3 := c.height_nonneg d (t + δ)
  rcases hs with rfl | rfl <;> linarith [hδ.1]

include hℓ in
/-- Beside a local maximum the heights are lower. -/
theorem eventually_lt_of_isLocalMax {d : D} {t : ℝ} (h : IsLocalMax (c.height d) t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c.height d (t + δ) < c.height d t ∧ c.height d (t - δ) < c.height d t := by
  obtain ⟨ε, hε, s, hs, hr⟩ := c.exists_slope_right hℓ d t
  obtain ⟨ε', hε', s', hs', hl⟩ := c.exists_slope_left hℓ d t
  have lim : ∀ s : ℝ, Tendsto (fun δ => t + s * δ) (𝓝[>] (0 : ℝ)) (𝓝 t) := fun s =>
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  filter_upwards [(lim 1).eventually h, (lim (-1)).eventually h, Ioo_mem_nhdsGT hε,
    Ioo_mem_nhdsGT hε'] with δ h1 h2 hδ hδ'
  rw [one_mul] at h1
  rw [neg_one_mul, ← sub_eq_add_neg] at h2
  rw [hr δ ⟨hδ.1.le, hδ.2.le⟩] at h1 ⊢
  rw [hl δ ⟨hδ'.1.le, hδ'.2.le⟩] at h2 ⊢
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> constructor <;> linarith [hδ.1]

include hℓ in
/-- A local maximum is lone. -/
theorem isLone_of_isLocalMax (ha : a.2 ∈ Icc 0 (ℓ a.1)) (h : IsLocalMax (c.height a.1) a.2) :
    c.IsLone a := by
  intro b hb hab
  have near := eventually_lt_of_isLocalMax hℓ h
  have first : ∀ (d : D) (n : ℕ), 1 ≤ n → ℓ d ≤ arcSum π ℓ d n := fun d n hn => by
    simpa [arcSum] using arcSum_mono (π := π) (d := d) hℓ hn
  rcases hab with ⟨n, hn, hle, he, hmin⟩ | ⟨n, hn, hle, he, hmin⟩
  · have e : a.2 = arcSum π ℓ a.1 n + b.2 := by
      refine hle.eq_or_lt.resolve_right fun hlt => ?_
      obtain ⟨δ, ⟨h1, -⟩, hδ⟩ := (near.and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
      linarith [hmin (a.2 + δ) (by linarith [hδ.1]) (by linarith [hδ.2])]
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | h2
    · obtain rfl : n = 0 := by omega
      exact Or.inl (Prod.ext (hn ▸ rfl) (by simpa [arcSum] using e.symm))
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · simp [arcSum] at e
        linarith [ha.2, hb.1]
      · simp [arcSum] at e hn
        exact Prod.ext hn.symm (by simp only; linarith [ha.2, hb.1])
    · have h3 := arcSum_mono (π := π) (d := a.1) hℓ h2
      rw [arcSum_succ, arcSum] at h3
      simp only [Finset.sum_range_one, pow_zero, Equiv.Perm.one_apply] at h3
      exact absurd e (by linarith [hℓ ((π ^ 1) a.1), ha.2, hb.1])
  · have e : b.2 = arcSum π ℓ b.1 n + a.2 := by
      refine hle.eq_or_lt.resolve_right fun hlt => ?_
      obtain ⟨δ, ⟨-, h1⟩, hδ⟩ := (near.and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
      have h2 := hmin (arcSum π ℓ b.1 n + (a.2 - δ)) (by linarith [hδ.2]) (by linarith [hδ.1])
      rw [← c.height_pow, hn] at h2
      linarith
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | h2
    · obtain rfl : n = 0 := by omega
      exact Or.inl (Prod.ext (by simpa using hn) (by simpa [arcSum] using e))
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · simp [arcSum] at e
        linarith [hb.2, ha.1]
      · simp [arcSum] at e hn
        exact Prod.ext hn.symm (by simp only; linarith [hb.2, ha.1])
    · have h3 := arcSum_mono (π := π) (d := b.1) hℓ h2
      rw [arcSum_succ, arcSum] at h3
      simp only [Finset.sum_range_one, pow_zero, Equiv.Perm.one_apply] at h3
      exact absurd e (by linarith [hℓ ((π ^ 1) b.1), hb.2, ha.1])

include hℓ in
/-- The right side of a lone point is identified with its left side. -/
theorem IsLone.eq_or_isEnd_of_isNext (hl : c.IsLone a) (h : c.IsNext a b) :
    b = a ∨ IsEnd π ℓ b a :=
  (hl b (Ioc_subset_Icc_self h.mem.2) (h.rel hℓ)).imp_right fun e =>
    e.resolve_left fun e' => h.mem.1.2.ne e'.1

include hℓ in
/-- A point whose right side is identified with its left side is lone. -/
theorem isLone_of_isNext (h : c.IsNext a b) (hab : b = a ∨ IsEnd π ℓ b a) : c.IsLone a := by
  obtain ⟨ha, hb⟩ := h.mem
  intro x hx hrel
  have key : ∀ p q, Relation.EqvGen (fun p q => c.IsNext p q ∨ IsEnd π ℓ p q) p q →
      ((p = a ∨ p = b) ↔ (q = a ∨ q = b)) := by
    intro p q hpq
    induction hpq with
    | rel p q hpq =>
      rcases hpq with hn | ⟨he, rfl⟩
      · constructor <;> rintro (rfl | rfl)
        · exact Or.inr (hn.right_unique h)
        · rcases hab with rfl | hab
          · exact Or.inr (hn.right_unique h)
          · exact absurd hab.1 hn.mem.1.2.ne
        · rcases hab with rfl | hab
          · exact Or.inl (hn.left_unique hℓ h)
          · exact absurd (congrArg Prod.snd hab.2) hn.mem.2.1.ne'
        · exact Or.inl (hn.left_unique hℓ h)
      · constructor <;> rintro (e | e)
        · exact absurd he (e ▸ ha.2.ne)
        · rcases hab with rfl | hab
          · exact absurd he (e ▸ ha.2.ne)
          · exact Or.inl (by rw [e, ← hab.2])
        · rcases hab with rfl | hab
          · exact absurd (congrArg Prod.snd e) (by
              have := hb.1
              exact this.ne)
          · refine Or.inr (Prod.ext (π.injective ?_) ?_)
            · exact congrArg Prod.fst (e.trans hab.2)
            · rw [he, π.injective (congrArg Prod.fst (e.trans hab.2)), hab.1]
        · exact absurd (congrArg Prod.snd e) hb.1.ne
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  rcases (key a x (c.eqvGen_of_rel hℓ (Ico_subset_Icc_self ha) hx hrel)).1 (Or.inl rfl) with
    e | e
  · exact Or.inl e
  · exact hab.elim (fun e' => Or.inl (e.trans e')) fun he => Or.inr (Or.inr (e ▸ he))

end Contour

end Surface

end

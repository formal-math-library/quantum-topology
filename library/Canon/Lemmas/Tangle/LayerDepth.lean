/-
Prescribing the depth of a tangle on parameter windows, for the proof that Reidemeister moves of
tangle diagrams do not change the isotopy class (Khovanov, A functor-valued invariant of tangles,
Proposition 10, easy direction).
-/
import Canon.Lemmas.Tangle.Windowing
import Canon.Lemmas.Tangle.ComponentIsotopy

open Set Filter
open scoped ContDiff Topology

namespace TangleB

variable {a c k : ℕ}

/-- A convex combination of two numbers of absolute value less than `1` has absolute value less
than `1`. -/
theorem abs_convex_lt_one {y d x : ℝ} (hy : |y| < 1) (hd : |d| < 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    |(1 - x) * y + x * d| < 1 := by
  obtain ⟨y1, y2⟩ := abs_lt.1 hy
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  obtain ⟨x0, x1⟩ := hx
  rw [abs_lt]
  constructor
  · rcases le_total x (1 / 2) with h | h
    · nlinarith [mul_nonneg x0 (by linarith : (0 : ℝ) ≤ d + 1)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith : (0 : ℝ) ≤ y + 1)]
  · rcases le_total x (1 / 2) with h | h
    · nlinarith [mul_nonneg x0 (by linarith : (0 : ℝ) ≤ 1 - d)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith : (0 : ℝ) ≤ 1 - y)]

/-- **Prescribing the depth of a tangle on its windows.**  `S` has the windows `[t₀ j, t₁ j]` of
the components `κ j` over `V`; the windows enlarged by `η` on both sides still lie in the open
parameter interval and those of one component are disjoint (`hη0`, `hη1`, `hηd`); at a parameter
of an enlarged window outside the window itself, no other point of `S` lies over the same point
of the plane (`hnc`).  `χ j` is a smooth function with values in `[0, 1]`, equal to `1` on the
window and to `0` off the enlarged window; `D j` is a smooth depth function, of absolute value
less than `1` on the enlarged window, and the depths `D` order the points of the windows over
double points as the depths of `S` do (`hord`).  Then `S` is fixed-end isotopic to a tangle `S₁`
with the same projection, parameter by parameter, whose depth on the enlarged window `j` is
`(1 - χ j) * depth of S + χ j * D j`, and which agrees with `S` off the enlarged windows. -/
theorem exists_layerDepth {S : TangleB a c} {V : Set (ℝ × ℝ)} {κ : Fin k → Fin a ⊕ Fin c}
    {t₀ t₁ : Fin k → ℝ} (hW : IsWindowing S V κ t₀ t₁)
    (hv : ∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1, proj (deriv (S.comp κ₀) t) ≠ 0)
    {η : ℝ} (hη : 0 < η) (hη0 : ∀ j, η < t₀ j) (hη1 : ∀ j, t₁ j + η < 1)
    (hηd : ∀ j l, j ≠ l → κ j = κ l →
      Disjoint (Icc (t₀ j - η) (t₁ j + η)) (Icc (t₀ l - η) (t₁ l + η)))
    (hnc : ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η), t ∉ Icc (t₀ j) (t₁ j) →
      ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1, proj (S.comp κ' t') = proj (S.comp (κ j) t) →
        S.comp κ' t' = S.comp (κ j) t)
    {χ D : Fin k → ℝ → ℝ} (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hχ01 : ∀ j t, χ j t ∈ Icc (0 : ℝ) 1)
    (hχ1 : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), χ j t = 1)
    (hχ0 : ∀ j t, t ∉ Icc (t₀ j - η) (t₁ j + η) → χ j t = 0)
    (hD : ∀ j, ContDiff ℝ ∞ (D j)) (hDb : ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η), |D j t| < 1)
    (hord : ∀ j l, ∀ t ∈ Icc (t₀ j) (t₁ j), ∀ t' ∈ Icc (t₀ l) (t₁ l),
      proj (S.comp (κ j) t) = proj (S.comp (κ l) t') → S.comp (κ j) t ≠ S.comp (κ l) t' →
      ((S.comp (κ j) t).2.1 < (S.comp (κ l) t').2.1 ↔ D j t < D l t')) :
    ∃ S₁ : TangleB a c, S.FixedEndIsotopic S₁ ∧ S₁.width = S.width ∧ S₁.height = S.height ∧
      (∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1, proj (S₁.comp κ₀ t) = proj (S.comp κ₀ t)) ∧
      (∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η),
        (S₁.comp (κ j) t).2.1 = (1 - χ j t) * (S.comp (κ j) t).2.1 + χ j t * D j t) ∧
      ∀ κ₀, ∀ t ∈ Icc (0 : ℝ) 1, (∀ j, κ₀ = κ j → t ∉ Icc (t₀ j - η) (t₁ j + η)) →
        S₁.comp κ₀ t = S.comp κ₀ t := by
  classical
  -- the enlarged windows lie in the open parameter interval and contain the windows
  have hE01 : ∀ j, Icc (t₀ j - η) (t₁ j + η) ⊆ Ioo (0 : ℝ) 1 := fun j t ht =>
    ⟨by linarith [hη0 j, ht.1], by linarith [hη1 j, ht.2]⟩
  have hsub : ∀ j, Icc (t₀ j) (t₁ j) ⊆ Icc (t₀ j - η) (t₁ j + η) := fun j t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the change of depth and the set of parameters where it takes place
  obtain ⟨δ, hδdef⟩ : ∃ δ : Fin a ⊕ Fin c → ℝ → ℝ, ∀ κ₀ t, δ κ₀ t =
      ∑ j, if κ₀ = κ j then χ j t * (D j t - (S.comp κ₀ t).2.1) else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Fin a ⊕ Fin c → Set ℝ, ∀ κ₀, W κ₀ =
      ⋃ j, if κ₀ = κ j then Icc (t₀ j - η) (t₁ j + η) else ∅ := ⟨_, fun _ => rfl⟩
  have hmemW : ∀ κ₀ t, t ∈ W κ₀ ↔ ∃ j, κ₀ = κ j ∧ t ∈ Icc (t₀ j - η) (t₁ j + η) := by
    intro κ₀ t
    rw [hWdef, mem_iUnion]
    refine exists_congr fun j => ?_
    by_cases h : κ₀ = κ j
    · rw [if_pos h]
      exact ⟨fun ht => ⟨h, ht⟩, fun ht => ht.2⟩
    · rw [if_neg h]
      exact ⟨fun ht => absurd ht (notMem_empty t), fun ht => absurd ht.1 h⟩
  -- off the enlarged windows nothing changes
  have hδ0 : ∀ κ₀ t, t ∉ W κ₀ → δ κ₀ t = 0 := by
    intro κ₀ t ht
    rw [hδdef]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : κ₀ = κ j
    · rw [if_pos h, hχ0 j t fun htj => ht ((hmemW κ₀ t).2 ⟨j, h, htj⟩), zero_mul]
    · rw [if_neg h]
  -- on an enlarged window only its own summand is left
  have hδj : ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η),
      δ (κ j) t = χ j t * (D j t - (S.comp (κ j) t).2.1) := by
    intro j t ht
    rw [hδdef, Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro l _ hlj
      by_cases h : κ j = κ l
      · have hnot : t ∉ Icc (t₀ l - η) (t₁ l + η) := fun htl =>
          (hηd j l (Ne.symm hlj) h).le_bot ⟨ht, htl⟩
        rw [if_pos h, hχ0 l t hnot, zero_mul]
      · rw [if_neg h]
    · intro h
      exact absurd (Finset.mem_univ j) h
  -- the new depth on an enlarged window
  have hnew : ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η), (S.comp (κ j) t).2.1 + δ (κ j) t =
      (1 - χ j t) * (S.comp (κ j) t).2.1 + χ j t * D j t := by
    intro j t ht
    rw [hδj j t ht]
    ring
  -- on a window the new depth is the prescribed one
  have hwin : ∀ j, ∀ t ∈ Icc (t₀ j) (t₁ j), (S.comp (κ j) t).2.1 + δ (κ j) t = D j t := by
    intro j t ht
    rw [hnew j t (hsub j ht), hχ1 j t ht]
    ring
  -- the hypotheses of the change of depth
  have hWclosed : ∀ κ₀, IsClosed (W κ₀) := by
    intro κ₀
    rw [hWdef]
    refine isClosed_iUnion_of_finite fun j => ?_
    by_cases h : κ₀ = κ j
    · rw [if_pos h]
      exact isClosed_Icc
    · rw [if_neg h]
      exact isClosed_empty
  have hW01 : ∀ κ₀, W κ₀ ⊆ Ioo (0 : ℝ) 1 := by
    intro κ₀ t ht
    obtain ⟨j, -, htj⟩ := (hmemW κ₀ t).1 ht
    exact hE01 j htj
  have hδsmooth : ∀ κ₀, ContDiff ℝ ∞ (δ κ₀) := by
    intro κ₀
    have : δ κ₀ = fun t => ∑ j, if κ₀ = κ j then χ j t * (D j t - (S.comp κ₀ t).2.1) else 0 :=
      funext (hδdef κ₀)
    rw [this]
    refine ContDiff.sum fun j _ => ?_
    by_cases h : κ₀ = κ j
    · simp only [if_pos h]
      exact (hχ j).mul ((hD j).sub (S.comp_contDiff κ₀).snd.fst)
    · simp only [if_neg h]
      exact contDiff_const
  have hbox : ∀ κ₀, ∀ t ∈ W κ₀, |(S.comp κ₀ t).2.1 + δ κ₀ t| < 1 := by
    intro κ₀ t ht
    obtain ⟨j, rfl, htj⟩ := (hmemW κ₀ t).1 ht
    rw [hnew j t htj]
    have hb := S.comp_mem_openBox (κ j) (hE01 j htj)
    exact abs_convex_lt_one (abs_lt.2 ⟨hb.2.2.1, hb.2.2.2.1⟩) (hDb j t htj) (hχ01 j t)
  -- a parameter is in a margin, in a window, or off the enlarged windows
  have hcases : ∀ κ₀ t, (∃ j, κ₀ = κ j ∧ t ∈ Icc (t₀ j - η) (t₁ j + η) ∧ t ∉ Icc (t₀ j) (t₁ j)) ∨
      (∃ j, κ₀ = κ j ∧ t ∈ Icc (t₀ j) (t₁ j)) ∨ t ∉ W κ₀ := by
    intro κ₀ t
    by_cases h : t ∈ W κ₀
    · obtain ⟨j, hj, htj⟩ := (hmemW κ₀ t).1 h
      by_cases hw : t ∈ Icc (t₀ j) (t₁ j)
      · exact Or.inr (Or.inl ⟨j, hj, hw⟩)
      · exact Or.inl ⟨j, hj, htj, hw⟩
    · exact Or.inr (Or.inr h)
  -- a point over the same point of the plane as a point of a margin is that point
  have hmargin : ∀ j, ∀ t ∈ Icc (t₀ j - η) (t₁ j + η), t ∉ Icc (t₀ j) (t₁ j) →
      ∀ κ', ∀ t' ∈ Icc (0 : ℝ) 1, proj (S.comp κ' t') = proj (S.comp (κ j) t) →
        κ j = κ' ∧ t = t' := fun j t ht hnw κ' t' ht' hp =>
    S.comp_injective (hE01 j ht) ht' (hnc j t ht hnw κ' t' ht' hp).symm
  have hordS : ∀ κ₁ κ₂, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (S.comp κ₁ t) = proj (S.comp κ₂ t') →
      ((S.comp κ₁ t).2.1 < (S.comp κ₂ t').2.1 ↔
        (S.comp κ₁ t).2.1 + δ κ₁ t < (S.comp κ₂ t').2.1 + δ κ₂ t') := by
    intro κ₁ κ₂ t ht t' ht' hp
    rcases hcases κ₁ t with ⟨j, rfl, htj, hnw⟩ | h₁
    · obtain ⟨rfl, rfl⟩ := hmargin j t htj hnw κ₂ t' ht' hp.symm
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    rcases hcases κ₂ t' with ⟨l, rfl, htl, hnw⟩ | h₂
    · obtain ⟨rfl, rfl⟩ := hmargin l t' htl hnw κ₁ t ht hp
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    rcases h₁ with ⟨j, rfl, htj⟩ | h₁ <;> rcases h₂ with ⟨l, rfl, htl⟩ | h₂
    · rw [hwin j t htj, hwin l t' htl]
      by_cases hne : S.comp (κ j) t = S.comp (κ l) t'
      · obtain ⟨hκ, rfl⟩ := S.comp_injective (hE01 j (hsub j htj)) ht' hne
        have hjl : j = l := by
          by_contra hjl
          exact (hW.disjoint j l hjl hκ).le_bot ⟨htj, htl⟩
        subst hjl
        exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · exact hord j l t htj t' htl hp hne
    · exfalso
      have hV : proj (S.comp κ₂ t') ∈ V := hp ▸ hW.proj_mem j htj
      obtain ⟨l, hl, htl⟩ := (hW.mem_iff κ₂ t' ht').1 hV
      exact h₂ ((hmemW κ₂ t').2 ⟨l, hl, hsub l htl⟩)
    · exfalso
      have hV : proj (S.comp κ₁ t) ∈ V := hp ▸ hW.proj_mem l htl
      obtain ⟨j, hj, htj⟩ := (hW.mem_iff κ₁ t ht).1 hV
      exact h₁ ((hmemW κ₁ t).2 ⟨j, hj, hsub j htj⟩)
    · rw [hδ0 κ₁ t h₁, hδ0 κ₂ t' h₂, add_zero, add_zero]
  obtain ⟨S₁, hiso, hw, hh, hS₁⟩ :=
    exists_setDepth S hv δ W hWclosed hW01 hδsmooth hδ0 hbox hordS
  refine ⟨S₁, hiso, hw, hh, fun κ₀ t ht => ?_, fun j t ht => ?_, fun κ₀ t ht hout => ?_⟩
  · rw [hS₁ κ₀ t ht]
    rfl
  · rw [hS₁ (κ j) t (Ioo_subset_Icc_self (hE01 j ht))]
    exact hnew j t ht
  · have hnot : t ∉ W κ₀ := fun h => by
      obtain ⟨j, hj, htj⟩ := (hmemW κ₀ t).1 h
      exact hout j hj htj
    rw [hS₁ κ₀ t ht, hδ0 κ₀ t hnot, add_zero]

end TangleB

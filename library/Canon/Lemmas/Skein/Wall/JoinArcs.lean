/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ArcSlide
import Canon.Lemmas.Skein.Wall.Steps

/-!
# Joining two parametrisations of the bands with ends of a boundary tangle

Two parametrisations `(c, a)` and `(c', a')` of one boundary tangle whose rectangles are matched
by `τ`, `a j '' bandRect = a' (τ j) '' bandRect`, are joined along the rectangles by a family of
germs: the germ of `a j` is first pushed into a thin strip near the lower side of the rectangle
(`Skein.KRel.pushMap`), where the transition `Skein.rectTransition` to `a' (τ j)` has a derivative
dominated by its diagonal, and then straightened inside the rectangle of `a' (τ j)`
(`Skein.KRel.straighten`) to a germ along the core of `a' (τ j)`.

* `Skein.IsTangleParam.exists_isStraightenable`: the transition after the push can be
  straightened.
* `Skein.KRel.joinArc`: the family.
* `Skein.KRel.exists_isTangleGermFamily_isReparam_of_isGermFamily`: the family of the rectangles,
  together with a family of closed germs from `c` to a reparametrisation of `c'` whose cores stay
  in the closed bands, is a family of germs of tangles from the clamped germ of `(c, a)` to a
  reparametrisation of `(c', a')`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

open KRel in
/-- **The transition can be straightened.**  For two rectangles of boundary tangles with the same
points, the transition from the first to the second, after the push of the strip into a thin
strip near the lower side of the first, can be straightened. -/
theorem IsTangleParam.exists_isStraightenable [T2Space S] [IsManifold I ∞ S]
    (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a') {j : Fin m} {j' : Fin m'}
    (hQ : a j '' bandRect = a' j' '' bandRect) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      IsStraightenable (fun p => rectTransition (a' j') (a j) (pushMap δ 1 p)) ε := by
  obtain ⟨δ, hδ0, hδ1, hder⟩ := h.exists_pos_forall_fderivWithin_rectTransition h' hQ
  set θ := rectTransition (a' j') (a j) with hθ
  have hs₀ : -1 + δ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hs₀' : -1 + δ ∈ Icc (-1 : ℝ) (-1 + δ) := ⟨by linarith, le_rfl⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (fderivWithin ℝ θ bandRect (t, -1 + δ) (1, 0)).1 ≠ 0 := by
    intro t ht h0
    have h1 := (hder t ht (-1 + δ) hs₀').1
    rw [h0, zero_mul, abs_zero] at h1
    exact absurd h1 (not_lt.2 (abs_nonneg _))
  obtain ⟨ε, hε, hpos, h0, h1⟩ := h.exists_sign_rectTransition h' hQ hs₀ hne
  refine ⟨δ, ε, hδ0, hδ1, ?_⟩
  have hstrip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
      ((t, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t ht s => ⟨ht, mem_univ _⟩
  have hmaps : MapsTo (pushMap δ 1) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) bandRect :=
    fun p hp => pushMap_mem hδ0 hδ1 1 hp
  have hθc : ContDiffOn ℝ ∞ θ bandRect := h.contDiffOn_rectTransition h' hQ
  -- the derivative along the core
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ,
      fderivWithin ℝ (fun p => θ (pushMap δ 1 p)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) v =
        fderivWithin ℝ θ bandRect (t, -1 + δ) (v.1, δ / 2 * v.2) := by
    intro t ht v
    have hmem : ((t, -1 + δ) : ℝ × ℝ) ∈ bandRect := ⟨ht, hs₀⟩
    have h1 : HasFDerivWithinAt θ (fderivWithin ℝ θ bandRect (t, -1 + δ)) bandRect
        (pushMap δ 1 (t, 0)) := by
      rw [pushMap_one_core]
      exact ((hθc _ hmem).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := (hasFDerivAt_pushMap δ 1 t).hasFDerivWithinAt
      (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    have h3 := h1.comp (t, 0) h2 hmaps
    have h4 : fderivWithin ℝ (fun p => θ (pushMap δ 1 p)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
        (t, 0) = _ := h3.fderivWithin (uniqueDiffOn_strip (t, 0) (hstrip t ht 0))
    rw [h4]
    simp [slideStepFst_of_le (by norm_num : (1 : ℝ) / 3 ≤ 1)]
  have hD10 : ∀ t ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ (fun p => θ (pushMap δ 1 p)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0)
        (1, 0) = fderivWithin ℝ θ bandRect (t, -1 + δ) (1, 0) := by
    intro t ht
    rw [hD t ht]
    simp
  have hD01 : ∀ t ∈ Icc (0 : ℝ) 1,
      fderivWithin ℝ (fun p => θ (pushMap δ 1 p)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0)
        (0, 1) = (δ / 2) • fderivWithin ℝ θ bandRect (t, -1 + δ) (0, 1) := by
    intro t ht
    rw [hD t ht, ← map_smul]
    simp
  have hc : 0 < δ / 2 := by positivity
  refine ⟨hε, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hθc.comp ((contDiff_pushMap δ).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      hmaps
  · exact fun p hp => rectTransition_mem hQ.subset (hmaps hp)
  · intro s
    have e1 := h.rectTransition_end_fst h' hQ (t := 0) (by simp) (pushFibre_mem hδ0 hδ1 1 s)
    have e2 := h.rectTransition_end_fst h' hQ (t := 0) (by simp) hs₀
    exact e1.trans (e2.symm.trans h0)
  · intro s
    have e1 := h.rectTransition_end_fst h' hQ (t := 1) (by simp) (pushFibre_mem hδ0 hδ1 1 s)
    have e2 := h.rectTransition_end_fst h' hQ (t := 1) (by simp) hs₀
    exact e1.trans (e2.symm.trans h1)
  · intro t ht s
    have hq := hmaps (hstrip t (Ioo_subset_Icc_self ht) s)
    have hm := rectTransition_mem hQ.subset hq (f := a j) (f' := a' j')
    have hiff := h.rectTransition_fst_eq_iff h' hQ hq
    have hnot : ¬ ((θ (pushMap δ 1 (t, s))).1 = 0 ∨ (θ (pushMap δ 1 (t, s))).1 = 1) := by
      rw [hiff]
      rintro (h0 | h1)
      · exact ht.1.ne' h0
      · exact ht.2.ne h1
    rw [not_or] at hnot
    exact ⟨lt_of_le_of_ne hm.1.1 (Ne.symm hnot.1), lt_of_le_of_ne hm.1.2 hnot.2⟩
  · intro t ht
    exact h.abs_rectTransition_snd_lt h' hQ (hmaps (hstrip t ht 0))
      (abs_pushFibre_zero_lt hδ0 hδ1 1)
  · intro t ht
    rw [hD10 t ht, hD01 t ht]
    obtain ⟨hdet, -⟩ := hder t ht (-1 + δ) hs₀'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hL : ∀ x y : ℝ, |δ / 2 * x * y| = δ / 2 * |x * y| := fun x y => by
      rw [mul_assoc, abs_mul, abs_of_pos hc]
    have hR : ∀ x y : ℝ, |x * (δ / 2 * y)| = δ / 2 * |x * y| := fun x y => by
      rw [mul_left_comm, abs_mul, abs_of_pos hc]
    rw [hL, hR]
    exact mul_lt_mul_of_pos_left hdet hc
  · intro t ht
    rw [hD01 t ht]
    exact mul_pos hc (hder t ht _ hs₀').2
  · intro t ht
    rw [hD10 t ht]
    exact hpos t ht

namespace KRel

/-! ### The family of the rectangles -/

/-- The family of germs along the rectangles from the parametrisation `a` to the parametrisation
`a'`, the `j`-th rectangle of `a` having the points of the `τ j`-th rectangle of `a'`: until the
time `1 / 2` the germ of `a j` is pushed into the strip of width `δ j` near the lower side, and
after it the transition to `a' (τ j)` is straightened with the sign `ε j`. -/
def joinArc (a : Fin m → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ) (τ : Fin m → Fin m')
    (δ ε : Fin m → ℝ) (u : ℝ) (j : Fin m) (p : ℝ × ℝ) : S × ℝ :=
  if u ≤ 1 / 2 then a j (pushMap (δ j) u p)
  else a' (τ j) (straighten (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j)
    (slideStepSnd u) p)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The family until the time `1 / 2`. -/
theorem joinArc_of_le (a : Fin m → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
    (τ : Fin m → Fin m') (δ ε : Fin m → ℝ) {u : ℝ} (hu : u ≤ 1 / 2) :
    joinArc a a' τ δ ε u = fun j p => a j (pushMap (δ j) u p) := by
  funext j p
  exact if_pos hu

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The family after the time `1 / 2`. -/
theorem joinArc_of_lt (a : Fin m → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
    (τ : Fin m → Fin m') (δ ε : Fin m → ℝ) {u : ℝ} (hu : 1 / 2 < u) :
    joinArc a a' τ δ ε u = fun j p => a' (τ j) (straighten
      (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j) (slideStepSnd u) p) := by
  funext j p
  exact if_neg (not_le.2 hu)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- The family starts at the clamped rectangles. -/
theorem joinArc_zero (a : Fin m → ℝ × ℝ → S × ℝ) (a' : Fin m' → ℝ × ℝ → S × ℝ)
    (τ : Fin m → Fin m') (δ ε : Fin m → ℝ) : joinArc a a' τ δ ε 0 = clampArc a := by
  rw [joinArc_of_le a a' τ δ ε (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  funext j p
  rw [pushMap_zero_left]
  rfl

section Mid

variable {τ : Fin m → Fin m'} (hτ : ∀ j, a j '' bandRect = a' (τ j) '' bandRect)
  {δ : Fin m → ℝ} (hδ0 : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j ≤ 1) (ε : Fin m → ℝ)

include hτ hδ0 hδ1

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Between the times `1 / 3` and `2 / 3` the pushed rectangle and the straightening, not yet
begun, are the same germ on the strip. -/
theorem apply_pushMap_eq_apply_straighten {u : ℝ} (hu1 : 1 / 3 ≤ u) (hu2 : u ≤ 2 / 3)
    (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    a j (pushMap (δ j) u p) = a' (τ j) (straighten
      (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j) (slideStepSnd u) p) := by
  rw [slideStepSnd_of_le hu2, straighten_zero, pushMap_of_le _ _ hu1]
  exact (apply_rectTransition (hτ j).subset (pushMap_mem (hδ0 j) (hδ1 j) 1 hp)).symm

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- Before the time `2 / 3` the family is the pushed rectangle, on the strip. -/
theorem joinArc_apply_of_lt {u : ℝ} (hu : u < 2 / 3) (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    joinArc a a' τ δ ε u j p = a j (pushMap (δ j) u p) := by
  by_cases hu' : u ≤ 1 / 2
  · exact if_pos hu'
  · rw [apply_pushMap_eq_apply_straighten hτ hδ0 hδ1 ε (by linarith [not_le.1 hu']) hu.le j hp]
    exact if_neg hu'

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- After the time `1 / 3` the family is the straightening, on the strip. -/
theorem joinArc_apply_of_gt {u : ℝ} (hu : 1 / 3 < u) (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    joinArc a a' τ δ ε u j p = a' (τ j) (straighten
      (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j) (slideStepSnd u) p) := by
  by_cases hu' : u ≤ 1 / 2
  · rw [← apply_pushMap_eq_apply_straighten hτ hδ0 hδ1 ε hu.le (by linarith) j hp]
    exact if_pos hu'
  · exact if_neg hu'

/-- **The family of the rectangles is smooth**, jointly in the time and the variables of the
strip. -/
theorem contMDiffOn_joinArc (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    (hΘ : ∀ j, IsStraightenable
      (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j)) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => joinArc a a' τ δ ε q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  have hF₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => a j (pushMap (δ j) q.1 q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    (h.1.2.1 j).comp (contDiff_pushMap (δ j)).contMDiff.contMDiffOn
      fun q hq => pushMap_mem (hδ0 j) (hδ1 j) q.1 hq.2
  have hF₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => a' (τ j) (straighten
        (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j) (slideStepSnd q.1)
        q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    (h'.1.2.1 (τ j)).comp (contMDiffOn_iff_contDiffOn.2
      (contDiffOn_straighten (hΘ j).contDiffOn (ε j)))
      fun q hq => straighten_mem (hΘ j).mapsTo (hΘ j).sign (slideStepSnd_nonneg _)
        (slideStepSnd_le_one _) hq.2
  intro q hq
  rcases lt_or_ge q.1 (2 / 3) with hlt | hge
  · have hopen : {q : ℝ × ℝ × ℝ | q.1 < 2 / 3} ∈ 𝓝 q :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
    refine (hF₁ q hq).congr_of_eventuallyEq ?_ (joinArc_apply_of_lt hτ hδ0 hδ1 ε hlt j hq.2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with q' hq'1 hq'2
    exact joinArc_apply_of_lt hτ hδ0 hδ1 ε hq'1 j hq'2.2
  · have hgt : 1 / 3 < q.1 := by linarith
    have hopen : {q : ℝ × ℝ × ℝ | 1 / 3 < q.1} ∈ 𝓝 q :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hgt
    refine (hF₂ q hq).congr_of_eventuallyEq ?_ (joinArc_apply_of_gt hτ hδ0 hδ1 ε hgt j hq.2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with q' hq'1 hq'2
    exact joinArc_apply_of_gt hτ hδ0 hδ1 ε hq'1 j hq'2.2

end Mid

/-! ### The family of germs of tangles -/

/-- **Joining two parametrisations along the rectangles.**  Let `(c, a)` and `(c', a')` be
parametrisations of boundary tangles with the same closed bands, whose rectangles are matched
by `τ`.  A family `G` of closed germs whose cores stay in the closed bands, from `c` to germs
with the framing of `c'`, extends to a family of germs of tangles from the clamped germ of
`(c, a)` to a reparametrisation of `(c', a')`. -/
theorem exists_isTangleGermFamily_isReparam_of_isGermFamily [T2Space S] [IsManifold I ∞ S]
    (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a') (hbs : bandSet c = bandSet c')
    (τ : Fin m ≃ Fin m') (hτ : ∀ j, a j '' bandRect = a' (τ j) '' bandRect)
    {G : ℝ → Fin n → ℝ × ℝ → S × ℝ} (hG : Fibred.IsGermFamily (I.prod 𝓘(ℝ, ℝ)) G)
    (hG1 : Fibred.SameFraming (I.prod 𝓘(ℝ, ℝ)) (G 1) c')
    (hGmem : ∀ u i s, G u i (s, 0) ∈ bandSet c) :
    ∃ A : ℝ → Fin m → ℝ × ℝ → S × ℝ, IsTangleGermFamily I X G A ∧ A 0 = clampArc a ∧
      IsReparam I (G 1) (A 1) c' a' := by
  choose δ ε hδ0 hδ1 hΘ using fun j => h.exists_isStraightenable h' (hτ j)
  refine ⟨joinArc a a' τ δ ε, ⟨hG.1, fun j => contMDiffOn_joinArc hτ hδ0 hδ1 ε h h' hΘ j,
    fun u hu => ?_⟩, joinArc_zero a a' τ δ ε, ?_⟩
  · rcases le_or_gt u (1 / 2) with hu' | hu'
    · rw [joinArc_of_le a a' τ δ ε hu']
      exact h.isTangleGerm_pushMap (hG.2 u hu) (hGmem u) hδ0 hδ1 u
    · rw [joinArc_of_lt a a' τ δ ε hu']
      exact h'.isTangleGerm_straighten (hG.2 u hu) (fun i s => hbs ▸ hGmem u i s) τ.injective hΘ
        (slideStepSnd_nonneg u) (slideStepSnd_le_one u)
  · obtain ⟨σ, ρ, hρ⟩ := hG1
    refine ⟨σ, τ, ρ, fun j t => (1 - ε j) / 2 + ε j * t, hρ, fun j => ⟨?_, fun t => ?_, ?_,
      fun t ht => ⟨?_, ?_⟩⟩⟩
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · have hd : HasDerivAt (fun t => (1 - ε j) / 2 + ε j * t) (ε j * 1) t :=
        ((hasDerivAt_id t).const_mul (ε j)).const_add _
      rw [hd.deriv, mul_one]
      rcases (hΘ j).sign with h1 | h1 <;> rw [h1] <;> norm_num
    · rcases (hΘ j).sign with h1 | h1
      · simp [h1]
      · have hfun : (fun t : ℝ => (1 - ε j) / 2 + ε j * t) = fun t => 1 - t := by
          funext t
          rw [h1]
          ring
        show (fun t : ℝ => (1 - ε j) / 2 + ε j * t) '' Icc 0 1 = Icc 0 1
        rw [hfun, Set.image_const_sub_Icc]
        norm_num
    · rw [joinArc_of_lt a a' τ δ ε (by norm_num : (1 : ℝ) / 2 < 1), slideStepSnd_one]
      beta_reduce
      rw [straighten_one_core]
    · rw [joinArc_of_lt a a' τ δ ε (by norm_num : (1 : ℝ) / 2 < 1), slideStepSnd_one]
      have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by norm_num, by norm_num⟩
      have hsub : bandRect ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1, mem_univ _⟩
      have hdΘ : DifferentiableWithinAt ℝ
          (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q))
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
        ((hΘ j).contDiffOn (t, 0) (hsub hp)).differentiableWithinAt (by simp)
      have hdiff : DifferentiableWithinAt ℝ
          (straighten (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j) 1)
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
        (contDiffOn_straighten_apply (hΘ j).contDiffOn (ε j) 1 (t, 0)
          (hsub hp)).differentiableWithinAt (by simp)
      have hinj : Function.Injective (fderivWithin ℝ
          (straighten (fun q => rectTransition (a' (τ j)) (a j) (pushMap (δ j) 1 q)) (ε j) 1)
          bandRect (t, 0)) := by
        rw [fderivWithin_subset hsub (uniqueDiffOn_bandRect (t, 0) hp) hdiff]
        exact injective_fderivWithin_straighten hdΘ ht (hΘ j).sign zero_le_one le_rfl
          ((hΘ j).det t ht) ((hΘ j).snd_pos t ht) ((hΘ j).fst_pos t ht)
      have hr := h'.range_mfderivWithin_arc_comp (τ j) (uniqueDiffOn_bandRect (t, 0) hp)
        (hdiff.mono hsub) (fun p hp => straighten_mem (hΘ j).mapsTo (hΘ j).sign zero_le_one
          le_rfl (hsub hp)) hp hinj
      rw [straighten_one_core] at hr
      exact hr.symm

end KRel

end Skein

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.FanPath
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Cusp

/-!
# The detour through the depth of a cusp

A path around the fan of a cusp on the boundary is homotopic with fixed ends to the detour which
runs down the first boundary side to the distance `r` from the cusp, along the half-circle of
radius `r`, and up the last boundary side.  The detour is simple unless its two runs are on one
side and overlap.

## Main definitions and statements

* `Surface.IdealRealization.fanDetour`: the detour, on `[-3, 3]`.
* `Surface.IdealRealization.detourTime`: its parameter as the composite of three paths.
* `Surface.IdealRealization.fanDetour_spec`: it is continuous and simple and meets the boundary in
  its two runs only.
* `Surface.IdealRealization.fanDetour_homotopicRel`: the homotopy.
-/

open scoped Manifold Topology unitInterval
open Set Complex Skein Skein.MullerBasisProof

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E}

/-- The detour from the point at the parameter `A` of the side `k₀` of `f₀` along this side,
along the half-circle of radius `r` of `ψ`, and along the side `k₁` of `f₁` to the parameter
`B`. -/
def fanDetour (ψ : EuclideanHalfSpace 2 → IdealRealization side) (c r : ℝ) (f₀ : F) (k₀ : Fin 3)
    (A : ℝ) (f₁ : F) (k₁ : Fin 3) (B : ℝ) (t : ℝ) : IdealRealization side :=
  if t ≤ -1 then sidePt side f₀ k₀ (A + (t + 3) / 2 * (r - A))
  else if t ≤ 1 then cuspArc ψ c r t
  else sidePt side f₁ k₁ (1 - r + (t - 1) / 2 * (B - (1 - r)))

/-- The time at which the detour, as the composite of three paths, is at `s`. -/
def detourTime (s : ℝ) : ℝ := max (4 * s - 3) (8 * s - 5)

/-- The time of the detour runs through `[-3, 3]`, leaving the first run at `1 / 2` and reaching
the second at `3 / 4`. -/
theorem detourTime_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    detourTime s ∈ Icc (-3 : ℝ) 3 ∧ (detourTime s ≤ -1 ↔ s ≤ 1 / 2) ∧
      (1 ≤ detourTime s ↔ 3 / 4 ≤ s) := by
  refine ⟨⟨le_max_of_le_left (by linarith [hs.1]), max_le (by linarith [hs.2])
      (by linarith [hs.2])⟩,
    ⟨fun h => ?_, fun h => max_le (by linarith) (by linarith)⟩, fun h => ?_,
    fun h => le_max_of_le_right (by linarith)⟩
  · linarith [(le_max_left (4 * s - 3) (8 * s - 5)).trans h]
  · by_contra hc
    have : detourTime s < 1 := max_lt (by linarith) (by linarith)
    linarith

/-- The time of the detour increases. -/
theorem strictMono_detourTime : StrictMono detourTime := fun s t hst =>
  max_lt_max (by linarith) (by linarith)

/-- The time of the detour takes every value of `[-3, 3]`. -/
theorem image_detourTime : detourTime '' Icc (0 : ℝ) 1 = Icc (-3 : ℝ) 3 := by
  refine Subset.antisymm (image_subset_iff.2 fun s hs => (detourTime_spec hs).1) fun t ht => ?_
  have h := intermediate_value_Icc (zero_le_one' ℝ)
    (show Continuous detourTime by unfold detourTime; fun_prop).continuousOn
  norm_num [detourTime] at h
  exact h ht

/-- Homotopic paths with fixed ends have the same ends. -/
theorem ends_eq_of_homotopicRel {X : Type*} [TopologicalSpace X] {γ γ' : ℝ → X} {g₀ g : C(I, X)}
    (hg₀ : ∀ s : I, g₀ s = γ s) (hg : ∀ s : I, g s = γ' s) (hh : g₀.HomotopicRel g {0, 1}) :
    γ' 0 = γ 0 ∧ γ' 1 = γ 1 := by
  obtain ⟨H⟩ := hh
  have e₀ := H.eq_fst 1 (show (0 : I) ∈ ({0, 1} : Set I) from Or.inl rfl)
  have e₁ := H.eq_fst 1 (show (1 : I) ∈ ({0, 1} : Set I) from Or.inr rfl)
  rw [H.apply_one, hg, hg₀] at e₀ e₁
  exact ⟨e₀, e₁⟩

variable [Finite F] [Nonempty F] [hs : Fact (SideLeTwo side)] {c r A B : ℝ}
  {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side}

section Values

variable (h : IsBoundaryFan hs.out c₀ n a k) (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c)
  (hc' : c ≤ 1 / 16) (hr : 0 < r) (hr' : r ≤ c / 2)

include h hψ hc hc' hr hr'

/-- The three parts of the detour. -/
theorem fanDetour_eq :
    (∀ t ≤ (-1 : ℝ), fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B t =
      sidePt side (a 0) (k 0) (A + (t + 3) / 2 * (r - A))) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B t =
      cuspArc ψ c r t) ∧
    (∀ t, (1 : ℝ) ≤ t → fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B t =
      sidePt side (a (n - 1)) (k (n - 1) + 2) (1 - r + (t - 1) / 2 * (B - (1 - r)))) := by
  obtain ⟨e₀, e₁⟩ := cuspArc_ends hc hc' h hψ hr hr'
  refine ⟨fun t ht => if_pos ht, fun t ht => ?_, fun t ht => ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h1
    · rw [fanDetour, if_pos le_rfl, e₀]
      norm_num
    · rw [fanDetour, if_neg (not_le.2 h1), if_pos ht.2]
  · rcases ht.eq_or_lt with rfl | h1
    · rw [fanDetour, if_neg (by norm_num), if_pos le_rfl, e₁]
      norm_num
    · rw [fanDetour, if_neg (by linarith), if_neg (not_le.2 h1)]

variable (hA : A ∈ Ioo r 1) (hB : B ∈ Ioo 0 (1 - r))

include hA hB

omit h hψ hc hc' hr' in
private theorem param_mem {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    (t ≤ -1 → A + (t + 3) / 2 * (r - A) ∈ Icc r A ∧ A + (t + 3) / 2 * (r - A) ∈ Ioo (0 : ℝ) 1) ∧
    (1 ≤ t → 1 - r + (t - 1) / 2 * (B - (1 - r)) ∈ Icc B (1 - r) ∧
      1 - r + (t - 1) / 2 * (B - (1 - r)) ∈ Ioo (0 : ℝ) 1) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have h2 : A + (t + 3) / 2 * (r - A) ∈ Icc r A :=
      ⟨by nlinarith [hA.1, ht.1], by nlinarith [hA.1, ht.1]⟩
    exact ⟨h2, hr.trans_le h2.1, h2.2.trans_lt hA.2⟩
  · have h2 : 1 - r + (t - 1) / 2 * (B - (1 - r)) ∈ Icc B (1 - r) :=
      ⟨by nlinarith [hB.2, ht.2], by nlinarith [hB.2, ht.2]⟩
    exact ⟨h2, hB.1.trans_le h2.1, by linarith [h2.2]⟩

/-- **The detour** is continuous, meets the boundary exactly in its two runs, and is simple if
the two runs do not overlap on one side. -/
theorem fanDetour_spec :
    ContinuousOn (fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B) (Icc (-3) 3) ∧
    (∀ t ∈ Icc (-3 : ℝ) 3, (fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B t ∈
      (𝓡∂ 2).boundary (IdealRealization side) ↔ 1 ≤ |t|)) ∧
    (((a 0, k 0) = (a (n - 1), k (n - 1) + 2) → A < B) →
      InjOn (fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B) (Icc (-3) 3)) := by
  obtain ⟨e₀, e₁, e₂⟩ := fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr'
  set g := fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B
  have hbd : ∀ t ∈ Icc (-3 : ℝ) 3, (g t ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ 1 ≤ |t|) := by
    intro t ht
    rcases le_total t (-1) with h1 | h1
    · rw [e₀ t h1]
      exact iff_of_true (sidePt_mem_boundary h.first ((param_mem hr hA hB ht).1 h1).2)
        (le_abs.2 (Or.inr (by linarith)))
    rcases le_total 1 t with h2 | h2
    · rw [e₂ t h2]
      exact iff_of_true (sidePt_mem_boundary h.last ((param_mem hr hA hB ht).2 h2).2)
        (le_abs.2 (Or.inl h2))
    · rw [e₁ t ⟨h1, h2⟩, (cuspArc_spec hψ h.first hc hc' hr hr' (t := t) ⟨h1, h2⟩).2.1]
      exact ⟨fun e => e.ge, fun e => le_antisymm (abs_le.2 ⟨h1, h2⟩) e⟩
  refine ⟨?_, hbd, fun hAB => ?_⟩
  · have hc₀ : ContinuousOn g (Icc (-3) (-1)) := by
      refine ((continuousOn_sidePt (a 0) (k 0)).comp (by fun_prop) fun t ht => ?_).congr
        fun t ht => e₀ t ht.2
      exact ((param_mem hr hA hB ⟨ht.1, by linarith [ht.2]⟩).1 ht.2).2
    have hc₁ : ContinuousOn g (Icc (-1) 1) :=
      (continuousOn_cuspArc hψ h.first hc hr hr').congr e₁
    have hc₂ : ContinuousOn g (Icc 1 3) := by
      refine ((continuousOn_sidePt (a (n - 1)) (k (n - 1) + 2)).comp (by fun_prop)
        fun t ht => ?_).congr fun t ht => e₂ t ht.1
      exact ((param_mem hr hA hB ⟨by linarith [ht.1], ht.2⟩).2 ht.1).2
    have := (hc₀.union_of_isClosed hc₁ isClosed_Icc isClosed_Icc).union_of_isClosed hc₂
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  · intro s hs' t ht e
    by_cases hb : 1 ≤ |s|
    swap
    · have hbt : ¬ 1 ≤ |t| := fun hbt => hb ((hbd s hs').1 (e ▸ (hbd t ht).2 hbt))
      have h1 := (abs_lt.1 (not_le.1 hb))
      have h2 := (abs_lt.1 (not_le.1 hbt))
      rw [e₁ s ⟨h1.1.le, h1.2.le⟩, e₁ t ⟨h2.1.le, h2.2.le⟩] at e
      exact (cuspArc_spec hψ h.first hc hc' hr hr' ⟨h2.1.le, h2.2.le⟩).2.2 s ⟨h1.1.le, h1.2.le⟩ e
    have hbt : 1 ≤ |t| := (hbd t ht).1 (e ▸ (hbd s hs').2 hb)
    rcases le_abs.1 hb with h1 | h1 <;> rcases le_abs.1 hbt with h2 | h2
    · rw [e₂ s h1, e₂ t h2] at e
      obtain ⟨-, e'⟩ := eq_of_sidePt_eq h.last ((param_mem hr hA hB ht).2 h2).2
        ((param_mem hr hA hB hs').2 h1).2 e
      nlinarith [hB.2]
    · rw [e₂ s h1, e₀ t (by linarith)] at e
      obtain ⟨e', e''⟩ := eq_of_sidePt_eq h.first ((param_mem hr hA hB ht).1 (by linarith)).2
        ((param_mem hr hA hB hs').2 h1).2 e
      linarith [((param_mem hr hA hB ht).1 (by linarith)).1.2,
        ((param_mem hr hA hB hs').2 h1).1.1, hAB e'.symm]
    · rw [e₀ s (by linarith), e₂ t h2] at e
      obtain ⟨e', e''⟩ := eq_of_sidePt_eq h.last ((param_mem hr hA hB ht).2 h2).2
        ((param_mem hr hA hB hs').1 (by linarith)).2 e
      linarith [((param_mem hr hA hB hs').1 (by linarith)).1.2,
        ((param_mem hr hA hB ht).2 h2).1.1, hAB e']
    · rw [e₀ s (by linarith), e₀ t (by linarith)] at e
      obtain ⟨-, e'⟩ := eq_of_sidePt_eq h.first ((param_mem hr hA hB ht).1 (by linarith)).2
        ((param_mem hr hA hB hs').1 (by linarith)).2 e
      nlinarith [hA.1]

/-- **A path around the fan is homotopic to the detour** with the same ends; the detour is
reparametrised so that its three parts fit the parts of a composite path. -/
theorem fanDetour_homotopicRel {γ' : ℝ → IdealRealization side}
    (hγ' : IsFanPath side n a k γ') (h0 : γ' 0 = sidePt side (a 0) (k 0) A)
    (h1 : γ' 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B) {g₀ g₁ : C(I, IdealRealization side)}
    (hg₀ : ∀ s : I, g₀ s = γ' s) (hg₁ : ∀ s : I, g₁ s =
      fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B
        (detourTime s)) :
    g₀.HomotopicRel g₁ {0, 1} := by
  simp only [detourTime] at hg₁
  obtain ⟨e₀, e₁, e₂⟩ := fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr'
  set g := fanDetour ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B
  obtain ⟨hg, -, -⟩ := fanDetour_spec h hψ hc hc' hr hr' hA hB
  -- the three runs as paths
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, -3 + 2 * u ∈ Icc (-3 : ℝ) 3 ∧ -1 + 2 * u ∈ Icc (-3 : ℝ) 3 ∧
      1 + 2 * u ∈ Icc (-3 : ℝ) 3 := fun u hu => by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hu.1, hu.2]
  let p₀ : Path (g (-3)) (g (-1)) := ⟨⟨fun u : I => g (-3 + 2 * u),
    hg.comp_continuous (by fun_prop) fun u => (hm u u.2).1⟩, by simp, by norm_num⟩
  let p : Path (g (-1)) (g 1) := ⟨⟨fun u : I => g (-1 + 2 * u),
    hg.comp_continuous (by fun_prop) fun u => (hm u u.2).2.1⟩, by simp, by norm_num⟩
  let p₁ : Path (g 1) (g 3) := ⟨⟨fun u : I => g (1 + 2 * u),
    hg.comp_continuous (by fun_prop) fun u => (hm u u.2).2.2⟩, by simp, by norm_num⟩
  have hp₀ : ∀ u ∈ Icc (0 : ℝ) 1, p₀.extend u = g (-3 + 2 * u) := fun u hu => p₀.extend_apply hu
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, p.extend u = g (-1 + 2 * u) := fun u hu => p.extend_apply hu
  have hp₁ : ∀ u ∈ Icc (0 : ℝ) 1, p₁.extend u = g (1 + 2 * u) := fun u hu => p₁.extend_apply hu
  -- they go around the fan
  have hr4 : r < 1 / 4 := by linarith
  have hmid : IsFanPath side n a k p.extend := by
    refine h.isFanPath_halfCircle hr hr4 fun u hu => ?_
    have hu' : -1 + 2 * u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hp u hu, e₁ _ hu', cuspArc]
    obtain ⟨hre, hn, hne⟩ : 0 ≤ ((r : ℂ) * exp ((Real.pi / 2 * (-1 + 2 * u) : ℝ) * Complex.I)).re ∧
        ‖(r : ℂ) * exp ((Real.pi / 2 * (-1 + 2 * u) : ℝ) * Complex.I)‖ = r ∧
        (r : ℂ) * exp ((Real.pi / 2 * (-1 + 2 * u) : ℝ) * Complex.I) ≠ 0 := by
      refine ⟨?_, ?_, mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)⟩
      · rw [re_ofReal_mul, exp_ofReal_mul_I_re]
        refine mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
          nlinarith [Real.pi_pos, hu'.1, hu'.2]
      · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
    obtain ⟨hd, he⟩ := chart_squeezeInv hψ hc hre (hn.trans_le hr') hne
    refine ⟨hd, he.trans ?_⟩
    rw [bCuspCentre_fan h]
    congr 4
    push_cast
    ring
  set w₁ : ℝ → idealTriangle := fun u => ⟨sideAt (k (n - 1) + 2)
      (1 - r + (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) * (B - (1 - r))),
    sideAt_mem _ (by nlinarith [hB.1, hB.2, (projIcc (0 : ℝ) 1 zero_le_one u).2.1,
      (projIcc (0 : ℝ) 1 zero_le_one u).2.2]) (by nlinarith [hB.1, hB.2,
      (projIcc (0 : ℝ) 1 zero_le_one u).2.1, (projIcc (0 : ℝ) 1 zero_le_one u).2.2])⟩
  set w₀ : ℝ → idealTriangle := fun u => ⟨sideAt (k 0)
      (A + (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) * (r - A)),
    sideAt_mem _ (by nlinarith [hA.1, hA.2, (projIcc (0 : ℝ) 1 zero_le_one u).2.1,
      (projIcc (0 : ℝ) 1 zero_le_one u).2.2]) (by nlinarith [hA.1, hA.2,
      (projIcc (0 : ℝ) 1 zero_le_one u).2.1, (projIcc (0 : ℝ) 1 zero_le_one u).2.2])⟩
  have hside : ∀ (i : Fin 3), Continuous fun u => sideAt i u := fun i => continuous_pi fun j => by
    rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
    · simp only [sideAt_self]; fun_prop
    · simp only [sideAt_add_one]; fun_prop
    · simp only [sideAt_add_two]; fun_prop
  have hfan : IsFanPath side n a k (p₀.trans (p.trans p₁)).extend := by
    refine (hmid.trans_right hs.out h.last (w := w₁) ?_ (fun u _ => ?_) fun u hu => ?_).trans_left
      hs.out h.first (w := w₀) ?_ (fun u _ => sideAt_add_two _ _) fun u hu => ?_
    · exact (((hside _).comp (by fun_prop)).subtype_mk _).continuousOn
    · show sideAt (k (n - 1) + 2) _ (k (n - 1) + 1) = 0
      rw [← add_two_add_two]
      exact sideAt_add_two _ _
    · rw [hp₁ u hu, e₂ _ (by linarith [hu.1])]
      have hm' := ((param_mem hr hA hB (hm u hu).2.2).2 (by linarith [hu.1])).2
      rw [sidePt_eq_mk _ _ hm']
      refine congrArg (mk side _) (Subtype.ext ?_)
      simp only [w₁, projIcc_of_mem _ hu]
      congr 1
      ring
    · exact (((hside _).comp (by fun_prop)).subtype_mk _).continuousOn
    · rw [hp₀ u hu, e₀ _ (by linarith [hu.2])]
      have hm' := ((param_mem hr hA hB (hm u hu).1).1 (by linarith [hu.2])).2
      rw [sidePt_eq_mk _ _ hm']
      refine congrArg (mk side _) (Subtype.ext ?_)
      simp only [w₀, projIcc_of_mem _ hu]
      congr 1
      ring
  have hval : ∀ s : I, (p₀.trans (p.trans p₁)).extend s =
      g (max (4 * (s : ℝ) - 3) (8 * (s : ℝ) - 5)) := by
    intro s
    obtain ⟨a0, a1⟩ := s.2
    rcases le_total (s : ℝ) (1 / 2) with h1 | h1
    · rw [Path.extend_trans_of_le_half _ _ h1, hp₀ _ ⟨by linarith, by linarith⟩,
        max_eq_left (by linarith)]
      ring_nf
    rw [Path.extend_trans_of_half_le _ _ h1, max_eq_right (by linarith)]
    rcases le_total (2 * (s : ℝ) - 1) (1 / 2) with h2 | h2
    · rw [Path.extend_trans_of_le_half _ _ h2, hp _ ⟨by linarith, by linarith⟩]
      ring_nf
    · rw [Path.extend_trans_of_half_le _ _ h2, hp₁ _ ⟨by linarith, by linarith⟩]
      ring_nf
  refine hγ'.homotopicRel hs.out hfan h.first h.last ?_ ?_ hg₀ fun s => (hg₁ s).trans (hval s).symm
  · rw [h0, Path.extend_zero, e₀ (-3) (by norm_num)]
    norm_num
  · rw [h1, Path.extend_one, e₂ 3 (by norm_num)]
    norm_num

end Values

end Surface.IdealRealization

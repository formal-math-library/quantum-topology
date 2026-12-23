import Canon.Other.Proofs.Lemmas.Braid.Braiding.MarkBumps
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.SwitchPairs

/-!
# The crossings of switch pairs as marks

The crossings of switch pairs are marks for braiding, and small changes of the shadow along the
arcs keep each pair in less than half a turn and the pairs in different directions.

## Main results

* `Canon.Link.SwitchPairs.isMarking`
* `Canon.Link.SwitchPairs.exists_margins`
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- Plane vectors lie on one ray when they are parallel and not opposite. -/
theorem sameRay_prod_iff {P Q : ℝ × ℝ} :
    SameRay ℝ P Q ↔ Link.planeCross P Q = 0 ∧ 0 ≤ P.1 * Q.1 + P.2 * Q.2 := by
  constructor
  · rintro (rfl | rfl | ⟨r, s, hr, hs, h⟩)
    · simp [Link.planeCross]
    · simp [Link.planeCross]
    · simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
      refine ⟨?_, ?_⟩
      · simp only [Link.planeCross]
        have : r * (P.1 * Q.2 - P.2 * Q.1) = 0 := by linear_combination Q.2 * h.1 - Q.1 * h.2
        exact (mul_eq_zero.1 this).resolve_left hr.ne'
      · have : 0 ≤ r * (P.1 * Q.1 + P.2 * Q.2) := by
          rw [show r * (P.1 * Q.1 + P.2 * Q.2) = s * (Q.1 ^ 2 + Q.2 ^ 2) by
            linear_combination Q.1 * h.1 + Q.2 * h.2]
          positivity
        exact (mul_nonneg_iff_of_pos_left hr).1 this
  · rintro ⟨hc, hd⟩
    rcases eq_or_ne P 0 with rfl | hP
    · exact SameRay.zero_left _
    have hn : 0 < P.1 ^ 2 + P.2 ^ 2 := by
      rcases eq_or_ne P.1 0 with h | h
      · have : P.2 ≠ 0 := fun h' => hP (Prod.ext h h')
        rw [h]; positivity
      · positivity
    have hQ : Q = ((P.1 * Q.1 + P.2 * Q.2) / (P.1 ^ 2 + P.2 ^ 2)) • P := by
      simp only [Link.planeCross] at hc
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
      · linear_combination (-P.2) * hc
      · linear_combination P.1 * hc
    rw [hQ]
    exact SameRay.sameRay_nonneg_smul_right P (by positivity)

/-- Being on one ray is a closed relation of plane vectors. -/
theorem isClosed_sameRay_prod : IsClosed {x : (ℝ × ℝ) × ℝ × ℝ | SameRay ℝ x.1 x.2} := by
  simp only [sameRay_prod_iff, Link.planeCross]
  have h₁ : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ => x.1.1 * x.2.2 - x.1.2 * x.2.1 := by fun_prop
  have h₂ : Continuous fun x : (ℝ × ℝ) × ℝ × ℝ => x.1.1 * x.2.1 + x.1.2 * x.2.2 := by fun_prop
  exact (isClosed_eq h₁ continuous_const).inter (isClosed_le continuous_const h₂)

namespace Link.SwitchPairs

variable {L : Link} {d : ℕ} (P : L.SwitchPairs d)

/-- The component of the higher (`true`) or lower arc of a pair. -/
def arcComp (i : Fin d) (β : Bool) : Fin L.numComponents := if β then P.upper i else P.lower i

/-- The end at the first (`false`) or second crossing of the higher or lower arc of a pair. -/
def arcEnd (i : Fin d) (β r : Bool) : ℝ :=
  if β then (if r then P.upperStop i else P.upperStart i)
  else if r then P.lowerStop i else P.lowerStart i

/-- The visit of a crossing of a pair by one of its arcs. -/
def mark (β : Bool) (p : Fin d × Bool) : Fin L.numComponents × ℝ :=
  (P.arcComp p.1 β, P.arcEnd p.1 β p.2)

theorem arcEnd_lt (i : Fin d) (β : Bool) : P.arcEnd i β false < P.arcEnd i β true := by
  cases β <;> simp [arcEnd, P.upper_lt, P.lower_lt]

theorem turn_pos (i : Fin d) (β : Bool) :
    ∀ t ∈ Icc (P.arcEnd i β false) (P.arcEnd i β true), 0 < L.turn (P.arcComp i β) t := by
  cases β <;> simp only [arcEnd, arcComp, if_true, Bool.false_eq_true, if_false]
  exacts [P.turn_lower i, P.turn_upper i]

theorem exists_halfPlane (i : Fin d) (β : Bool) : ∃ v : ℝ × ℝ,
    ∀ Q ∈ L.shadow (P.arcComp i β) '' Icc (P.arcEnd i β false) (P.arcEnd i β true),
      0 < v.1 * Q.1 + v.2 * Q.2 := by
  obtain ⟨v, hv⟩ := P.halfPlane i
  refine ⟨v, fun Q hQ => hv Q ?_⟩
  cases β
  exacts [Or.inr hQ, Or.inl hQ]

theorem shadow_mark (p : Fin d × Bool) :
    L.shadow (P.mark true p).1 (P.mark true p).2 =
      L.shadow (P.mark false p).1 (P.mark false p).2 := by
  obtain ⟨i, _ | _⟩ := p
  exacts [P.shadow_start i, P.shadow_stop i]

theorem shadow_mark_mem (p : Fin d × Bool) :
    L.shadow (P.mark true p).1 (P.mark true p).2 ∈
      L.shadow (P.upper p.1) '' Icc (P.upperStart p.1) (P.upperStop p.1) := by
  obtain ⟨i, _ | _⟩ := p
  exacts [⟨_, left_mem_Icc.2 (P.upper_lt i).le, rfl⟩, ⟨_, right_mem_Icc.2 (P.upper_lt i).le, rfl⟩]

/-- The crossings of the pairs are marks. -/
theorem isMarking (hL : L.IsGeneric) : Braiding.IsMarking L (P.mark true) (P.mark false) where
  shadow_eq := P.shadow_mark
  turn_upper := fun ⟨i, r⟩ => P.turn_pos i true _ (by
    cases r
    exacts [left_mem_Icc.2 (P.arcEnd_lt i true).le, right_mem_Icc.2 (P.arcEnd_lt i true).le])
  turn_lower := fun ⟨i, r⟩ => P.turn_pos i false _ (by
    cases r
    exacts [left_mem_Icc.2 (P.arcEnd_lt i false).le, right_mem_Icc.2 (P.arcEnd_lt i false).le])
  lower_lt := fun ⟨i, r⟩ => by
    cases r
    exacts [P.higher_start i, P.higher_stop i]
  cross_ne := fun ⟨i, r⟩ h => by
    have := P.cross_mul_cross_neg i
    cases r <;> simp only [mark, arcComp, arcEnd, if_true, Bool.false_eq_true, if_false] at h <;>
      simp [h] at this
  injective := fun p q h => by
    obtain ⟨i, r⟩ := p
    obtain ⟨j, r'⟩ := q
    obtain rfl : i = j := by
      by_contra hne
      exact P.not_sameRay i j hne _ (Or.inl (P.shadow_mark_mem (i, r))) _
        (Or.inl (h ▸ P.shadow_mark_mem (j, r'))) SameRay.rfl
    have key : L.shadow (P.upper i) (P.upperStart i) ≠ L.shadow (P.upper i) (P.upperStop i) := by
      intro e
      rcases hL.sameParam_or (p := (P.upper i, P.upperStart i)) (q := (P.lower i, P.lowerStart i))
          (r := (P.upper i, P.upperStop i)) (P.shadow_start i) e with s | s | s
      · exact P.ne i s.1
      · obtain ⟨-, k, hk⟩ := s
        simp only at hk
        have h₁ := P.upper_lt i
        have h₂ := P.upper_lt_add_one i
        have := Int.cast_lt.1 (show ((0 : ℤ) : ℝ) < k by push_cast; linarith)
        have := Int.cast_lt.1 (show (k : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
        omega
      · exact P.ne i s.1.symm
    cases r <;> cases r' <;> first
      | rfl
      | exact absurd h key
      | exact absurd h.symm key

/-- Shadows close to that of `L` along slightly longer arcs keep each arc in a half plane and
the higher arcs of different pairs in different directions. -/
theorem exists_margins : ∃ δ > 0, ∃ τ > 0, ∃ ε > 0,
    (∀ i β, 2 * δ < P.arcEnd i β true - P.arcEnd i β false) ∧
    ∀ S : Fin L.numComponents → ℝ → ℝ × ℝ,
      (∀ c t, τ ≤ L.turn c t → ‖S c t - L.shadow c t‖ < ε) →
      (∀ i β, ∃ v : ℝ × ℝ,
        ∀ t ∈ Icc (P.arcEnd i β false - δ) (P.arcEnd i β true + δ),
          0 < v.1 * (S (P.arcComp i β) t).1 + v.2 * (S (P.arcComp i β) t).2) ∧
      ∀ i j, i ≠ j → ∀ s ∈ Icc (P.arcEnd i true false - δ) (P.arcEnd i true true + δ),
        ∀ t ∈ Icc (P.arcEnd j true false - δ) (P.arcEnd j true true + δ),
          ¬ SameRay ℝ (S (P.arcComp i true) s) (S (P.arcComp j true) t) := by
  classical
  let K : Fin d × Bool → Set (ℝ × ℝ) := fun a =>
    L.shadow (P.arcComp a.1 a.2) '' Icc (P.arcEnd a.1 a.2 false) (P.arcEnd a.1 a.2 true)
  have hcont : ∀ c, Continuous (L.shadow c) := fun c => (L.contDiff_shadow_infty c).continuous
  have hK : ∀ a, IsCompact (K a) := fun a => isCompact_Icc.image (hcont _)
  choose v hv using fun a : Fin d × Bool => P.exists_halfPlane a.1 a.2
  -- the room about the arcs
  have hroom : ∀ a : Fin d × Bool, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Metric.thickening ρ (K a) ⊆ {Q | 0 < (v a).1 * Q.1 + (v a).2 * Q.2} := fun a => by
    obtain ⟨ρ, hρ, hsub⟩ := (hK a).exists_thickening_subset_open
      (isOpen_lt (f := fun _ : ℝ × ℝ => (0 : ℝ)) (g := fun Q => (v a).1 * Q.1 + (v a).2 * Q.2)
        continuous_const (by fun_prop)) (hv a)
    filter_upwards [Ioc_mem_nhdsGT hρ] with x hx
    exact (Metric.thickening_mono hx.2 _).trans hsub
  have hapart : ∀ x : Fin d × Fin d, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x.1 ≠ x.2 →
      Metric.thickening ρ (K (x.1, true) ×ˢ K (x.2, true)) ⊆
        {y | ¬ SameRay ℝ y.1 y.2} := fun ⟨i, j⟩ => by
    by_cases hne : i = j
    · exact Eventually.of_forall fun _ h => absurd hne h
    obtain ⟨ρ, hρ, hsub⟩ := ((hK (i, true)).prod (hK (j, true))).exists_thickening_subset_open
      isClosed_sameRay_prod.isOpen_compl
      fun y hy => P.not_sameRay i j hne _ (Or.inl hy.1) _ (Or.inl hy.2)
    filter_upwards [Ioc_mem_nhdsGT hρ] with x hx _
    exact (Metric.thickening_mono hx.2 _).trans hsub
  obtain ⟨ρ, hρ, hρK, hρKK⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((eventually_all.2 hroom).and (eventually_all.2 hapart))).exists
  replace hρ : (0 : ℝ) < ρ := hρ
  obtain ⟨τ, hτ, hτK⟩ : ∃ τ > 0, ∀ a : Fin d × Bool,
      ∀ t ∈ Icc (P.arcEnd a.1 a.2 false) (P.arcEnd a.1 a.2 true),
        2 * τ ≤ L.turn (P.arcComp a.1 a.2) t := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun a => ?_)).exists
    obtain ⟨m, hm, hle⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (P.arcEnd_lt a.1 a.2).le) (L.continuous_turn (P.arcComp a.1 a.2)).continuousOn
    filter_upwards [Ioc_mem_nhdsGT (half_pos (P.turn_pos a.1 a.2 m hm))] with x hx t ht
    linarith [hx.2, show L.turn (P.arcComp a.1 a.2) m ≤ L.turn (P.arcComp a.1 a.2) t from hle ht]
  have hlong : ∀ a : Fin d × Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      2 * δ < P.arcEnd a.1 a.2 true - P.arcEnd a.1 a.2 false ∧
      ∀ t ∈ Icc (P.arcEnd a.1 a.2 false - δ) (P.arcEnd a.1 a.2 true + δ),
        τ ≤ L.turn (P.arcComp a.1 a.2) t ∧
        L.shadow (P.arcComp a.1 a.2) t ∈ Metric.thickening (ρ / 2) (K a) := fun a => by
    set lo := P.arcEnd a.1 a.2 false
    set hi := P.arcEnd a.1 a.2 true
    have hlohi : lo < hi := P.arcEnd_lt a.1 a.2
    obtain ⟨η, hη, hsub⟩ := (isCompact_Icc (a := lo) (b := hi)).exists_thickening_subset_open
      ((isOpen_lt continuous_const (L.continuous_turn (P.arcComp a.1 a.2))).inter
        (Metric.isOpen_thickening.preimage (hcont (P.arcComp a.1 a.2))))
      (fun t ht => ⟨show τ < L.turn _ t by linarith [hτK a t ht],
        (Metric.self_subset_thickening (half_pos hρ) (K a) ⟨t, ht, rfl⟩ :
          L.shadow (P.arcComp a.1 a.2) t ∈ Metric.thickening (ρ / 2) (K a))⟩)
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hlohi)), Ioo_mem_nhdsGT hη] with x hx hx'
    refine ⟨by linarith [hx.2], fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := hsub (show t ∈ Metric.thickening η (Icc lo hi) from
      Metric.mem_thickening_iff.2 ⟨max lo (min t hi),
        ⟨le_max_left _ _, max_le hlohi.le (min_le_right _ _)⟩, by
          rw [Real.dist_eq, abs_lt]
          rcases ht with ⟨h₁, h₂⟩
          constructor <;> rcases max_cases lo (min t hi) with ⟨e, _⟩ | ⟨e, _⟩ <;>
            rcases min_cases t hi with ⟨e', _⟩ | ⟨e', _⟩ <;> linarith [hx'.2]⟩)
    exact ⟨le_of_lt h₁, h₂⟩
  obtain ⟨δ, hδ, hδK⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (eventually_all.2 hlong)).exists
  refine ⟨δ, hδ, τ, hτ, ρ / 2, half_pos hρ, fun i β => (hδK (i, β)).1, fun S hS => ?_⟩
  have hnear : ∀ a : Fin d × Bool,
      ∀ t ∈ Icc (P.arcEnd a.1 a.2 false - δ) (P.arcEnd a.1 a.2 true + δ),
        S (P.arcComp a.1 a.2) t ∈ Metric.thickening ρ (K a) := fun a t ht => by
    obtain ⟨h₁, h₂⟩ := (hδK a).2 t ht
    obtain ⟨z, hz, hzd⟩ := Metric.mem_thickening_iff.1 h₂
    refine Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩
    have := hS _ t h₁
    rw [← dist_eq_norm] at this
    linarith [dist_triangle (S (P.arcComp a.1 a.2) t) (L.shadow (P.arcComp a.1 a.2) t) z]
  refine ⟨fun i β => ⟨v (i, β), fun t ht => hρK (i, β) (hnear (i, β) t ht)⟩,
    fun i j hij s hs t ht => hρKK (i, j) hij
      (show (S (P.arcComp i true) s, S (P.arcComp j true) t) ∈ _ from ?_)⟩
  obtain ⟨z, hz, hzd⟩ := Metric.mem_thickening_iff.1 (hnear (i, true) s hs)
  obtain ⟨y, hy, hyd⟩ := Metric.mem_thickening_iff.1 (hnear (j, true) t ht)
  exact Metric.mem_thickening_iff.2 ⟨(z, y), ⟨hz, hy⟩, by
    rw [Prod.dist_eq]; exact max_lt hzd hyd⟩

end Link.SwitchPairs

end Canon

end

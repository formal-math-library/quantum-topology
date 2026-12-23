/-
Rings and normal fields along prolonged strings.
-/
import Canon.Lemmas.Tangle.Tube.ExtendedString

/-!
# Rings around a prolonged string

Let a curve `K (0, ·)` run along a prolonged string (`TangleB.Tube.extString`) and move to curves
`K (s, ·)`.  For small `s` the plane through `K (s, u)` perpendicular to the axis at its time
meets the string once in the window around that time, and the rings about the axis around these
meeting points through the points `K (s, u)` stay close to the string and off all prolonged
strings.  A field perpendicular to the axis without zeros pushes the string off all of them.

## Main statements

* `TangleB.Tube.exists_rings`: the rings.
* `TangleB.Tube.exists_perp_field`: a perpendicular field without zeros with a given initial
  vector.
* `TangleB.Tube.extString_add_smul_ne`: small pushes along perpendicular vectors leave all
  prolonged strings.
-/

open Set Filter Topology unitInterval

noncomputable section

namespace TangleB

namespace Tube

variable {n : ℕ} {p : Fin n → ℝ} {h : ℝ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} {j : Fin n} {c η a b : ℝ}

/-- The axis does not vanish. -/
theorem extAxis_ne_zero (hη : 0 < η)
    (hmono : ∀ t, StrictMonoOn (fun τ => dot (extString γ j τ) (extAxis γ j c η t))
      (Icc (t - η) (t + η))) (t : ℝ) : extAxis γ j c η t ≠ 0 := by
  intro h0
  have h1 := hmono t (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    (show t - η < t + η by linarith)
  simp [h0, dot] at h1

/-- **Rings along a prolonged string.**  Let `K (0, ·)` run along the prolonged `j`-th string at
the times `φ` in `[a, b]`, where it meets no other part of the strings.  For small `s`, if
`K (s, ·)` misses the prolonged string, the rings through its points, around the points at which
the string crosses the planes perpendicular to the axis, miss all prolonged strings and stay
within `ρ` of the string. -/
theorem exists_rings (hγ : IsStrands p h γ) (hη : 0 < η)
    (hmono : ∀ t, StrictMonoOn (fun τ => dot (extString γ j τ) (extAxis γ j c η t))
      (Icc (t - η) (t + η)))
    (hinj : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b,
      γ i τ = γ j (unitClamp t) → i = j ∧ τ = unitClamp t)
    (φ : C(I, ℝ)) (hφ : ∀ u, φ u ∈ Icc a b) (K : C(I × I, ℝ × ℝ × ℝ))
    (hK0 : ∀ u, K (0, u) = extString γ j (φ u)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : I, (s : ℝ) ≤ s₀ → (∀ u τ, extString γ j τ ≠ K (s, u)) →
      ∃ M : C(I × I, ℝ × ℝ × ℝ), (∀ x i τ, extString γ i τ ≠ M x) ∧
        (∀ x, ‖M x - extString γ j (φ x.1)‖ < ρ) ∧
        (∀ u, M (u, 0) = K (s, u) ∧ M (u, 1) = K (s, u)) ∧
        ∀ u ξ, ξ ∈ Icc (φ u - η) (φ u + η) →
          dot (extString γ j ξ - K (s, u)) (extAxis γ j c η (φ u)) = 0 →
          ∀ θ : I, M (u, θ) = ringPoint (extString γ j ξ) (K (s, u)) (extAxis γ j c η (φ u)) θ := by
  have hΓ := continuous_extString hγ j
  have hA := continuous_extAxis hγ j c η
  -- the window meets the planes for small `s`
  have hG₁ : Continuous fun y : I × I =>
      dot (extString γ j (φ y.2 - η) - K y) (extAxis γ j c η (φ y.2)) :=
    continuous_dot ((hΓ.comp ((φ.continuous.comp continuous_snd).sub continuous_const)).sub
      K.continuous) (hA.comp (φ.continuous.comp continuous_snd))
  have hG₂ : Continuous fun y : I × I =>
      dot (K y - extString γ j (φ y.2 + η)) (extAxis γ j c η (φ y.2)) :=
    continuous_dot (K.continuous.sub
      (hΓ.comp ((φ.continuous.comp continuous_snd).add continuous_const)))
      (hA.comp (φ.continuous.comp continuous_snd))
  obtain ⟨U₁, hU₁, hU₁neg⟩ := exists_mem_nhds_forall_lt_zero hG₁ (s₀ := (0 : I)) (fun u => by
    rw [hK0, dot_sub_left, sub_neg]
    exact hmono _ (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩ (by linarith))
  obtain ⟨U₂, hU₂, hU₂neg⟩ := exists_mem_nhds_forall_lt_zero hG₂ (s₀ := (0 : I)) (fun u => by
    rw [hK0, dot_sub_left, sub_neg]
    exact hmono _ ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith)) (by linarith))
  obtain ⟨ε₁, hε₁, hεU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU₁ hU₂)
  have hsmall : ∀ {s : I} {ε : ℝ}, (s : ℝ) ≤ ε / 2 → 0 < ε → s ∈ Metric.ball (0 : I) ε := by
    intro s ε hs hε
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero, sub_zero,
      abs_of_nonneg s.2.1]
    linarith
  obtain ⟨ε₂, hε₂, hsep⟩ := exists_extString_separation hγ j hη hinj
  -- the parameter times for which the brackets hold
  obtain ⟨e, he, he1, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε₁ / 2 :=
    ⟨min 1 (ε₁ / 2), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hmem : ∀ s : I, e * (s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg he.le s.2.1, mul_le_one₀ he1 s.2.1 s.2.2⟩
  let sc : C(I, I) := ⟨fun s => ⟨e * s, hmem s⟩, by fun_prop⟩
  have hsc : ∀ s, sc s ∈ U₁ ∩ U₂ := fun s =>
    hεU (hsmall (le_trans (mul_le_of_le_one_right he.le s.2.2) heε) hε₁)
  have hF : Continuous (Function.uncurry fun (x : I × I) (ξ : ℝ) =>
      dot (extString γ j ξ - K (sc x.1, x.2)) (extAxis γ j c η (φ x.2))) :=
    continuous_dot ((hΓ.comp continuous_snd).sub (K.continuous.comp
      (((sc.continuous.comp continuous_fst).prodMk continuous_snd).comp continuous_fst)))
      (hA.comp ((φ.continuous.comp continuous_snd).comp continuous_fst))
  have hmonoF : ∀ x : I × I, StrictMonoOn
      (fun ξ => dot (extString γ j ξ - K (sc x.1, x.2)) (extAxis γ j c η (φ x.2)))
      (Icc (φ x.2 - η) (φ x.2 + η)) := fun x ξ hξ ξ' hξ' hlt => by
    have h3 := hmono (φ x.2) hξ hξ' hlt
    simp only [dot_sub_left] at h3 ⊢
    linarith
  obtain ⟨τ, hτc, hτ⟩ := exists_continuous_zero_of_strictMonoOn_window hF
    (a := fun x : I × I => φ x.2 - η) (b := fun x : I × I => φ x.2 + η) (by fun_prop)
    (by fun_prop) (A := a - η) (B := b + η) (fun x => by linarith [(hφ x.2).1])
    (fun x => by linarith [(hφ x.2).2]) (fun x => by linarith) hmonoF
    (fun x => (hU₁neg _ (hsc x.1).1 x.2).le) (fun x => by
      have := hU₂neg _ (hsc x.1).2 x.2
      rw [dot_sub_left] at this ⊢
      linarith)
  have hτ0 : ∀ u : I, τ (0, u) = φ u := fun u => by
    have h0 : sc 0 = 0 := Subtype.ext (by simp [sc])
    refine (hmonoF (0, u)).injOn (hτ _).1 ⟨by linarith, by linarith⟩ ((hτ _).2.trans ?_)
    simp [h0, hK0, dot]
  -- the rings
  have hR : Continuous fun y : I × (I × I) => ringPoint (extString γ j (τ (y.1, y.2.1)))
      (K (sc y.1, y.2.1)) (extAxis γ j c η (φ y.2.1)) y.2.2 :=
    continuous_ringPoint (hΓ.comp (hτc.comp (by fun_prop))) (K.continuous.comp (by fun_prop))
      (hA.comp (by fun_prop)) (by fun_prop)
  have hG : Continuous fun y : I × (I × I) => ‖ringPoint (extString γ j (τ (y.1, y.2.1)))
      (K (sc y.1, y.2.1)) (extAxis γ j c η (φ y.2.1)) y.2.2 - extString γ j (φ y.2.1)‖ -
        min ρ ε₂ :=
    (hR.sub (hΓ.comp (by fun_prop))).norm.sub continuous_const
  obtain ⟨U, hU, hUneg⟩ := exists_mem_nhds_forall_lt_zero hG (s₀ := (0 : I)) (fun y => by
    have h0 : sc 0 = 0 := Subtype.ext (by simp [sc])
    simp [hτ0, h0, hK0, lt_min hρ hε₂])
  obtain ⟨ε₃, hε₃, hεU₃⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨e * min 1 (ε₃ / 2), by positivity, fun s hs hK => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : I, sc r = s := by
    refine ⟨⟨(s : ℝ) / e, div_nonneg s.2.1 he.le, ?_⟩, Subtype.ext (mul_div_cancel₀ _ he.ne')⟩
    rw [div_le_one he]
    exact hs.trans (mul_le_of_le_one_right he.le (min_le_left _ _))
  have hrU : r ∈ U := hεU₃ (hsmall (by
    have h1 : e * (r : ℝ) = s := congrArg Subtype.val hr
    have h2 := min_le_right (1 : ℝ) (ε₃ / 2)
    nlinarith) hε₃)
  refine ⟨⟨fun x => ringPoint (extString γ j (τ (r, x.1))) (K (sc r, x.1))
    (extAxis γ j c η (φ x.1)) x.2, hR.comp (continuous_const.prodMk continuous_id)⟩,
    ?_, fun x => (sub_neg.1 (hUneg r hrU x)).trans_le (min_le_left _ _), fun u => ?_,
    fun u ξ hξ hξ0 θ => ?_⟩
  · rintro ⟨u, θ⟩ i ξ heq
    have hq : ‖extString γ i ξ - extString γ j (φ u)‖ < ε₂ := by
      rw [heq]
      exact (sub_neg.1 (hUneg r hrU (u, θ))).trans_le (min_le_right _ _)
    have hnot : ¬(i ≠ j ∨ η ≤ |ξ - φ u|) := fun h => absurd (hsep i _ (hφ u) ξ h) (not_le.2 hq)
    push Not at hnot
    obtain ⟨rfl, habs⟩ := hnot
    obtain ⟨l1, l2⟩ := abs_lt.1 habs
    have hperp : dot (K (sc r, u) - extString γ i (τ (r, u))) (extAxis γ i c η (φ u)) = 0 := by
      have h3 := (hτ (r, u)).2
      rw [dot_sub_left] at h3 ⊢
      linarith
    have hξ : ξ = τ (r, u) := (hmonoF (r, u)).injOn ⟨by linarith, by linarith⟩ (hτ (r, u)).1 (by
      show dot (extString γ i ξ - K (sc r, u)) (extAxis γ i c η (φ u)) = _
      rw [(hτ (r, u)).2, heq]
      exact dot_ringPoint_sub hperp θ)
    rw [hξ] at heq
    exact hK u (τ (r, u)) (hr ▸ (eq_of_ringPoint_eq (extAxis_ne_zero hη hmono _) hperp heq.symm).symm)
  · show ringPoint _ (K (sc r, u)) _ _ = K (s, u) ∧ ringPoint _ (K (sc r, u)) _ _ = K (s, u)
    rw [Icc.coe_zero, Icc.coe_one, ringPoint_zero, ringPoint_one, hr]
    exact ⟨rfl, rfl⟩
  · show ringPoint (extString γ j (τ (r, u))) (K (sc r, u)) _ _ = _
    rw [(hmonoF (r, u)).injOn (hτ (r, u)).1 hξ ((hτ (r, u)).2.trans (by rw [hr]; exact hξ0.symm)),
      hr]

/-- **A perpendicular field without zeros.**  Along a continuous vector without zeros, a nonzero
vector perpendicular to it at the time `a` extends to a continuous field perpendicular to it and
without zeros on `[a, b]`. -/
theorem exists_perp_field {A : ℝ → ℝ × ℝ × ℝ} (hA : Continuous A) (hA0 : ∀ t, A t ≠ 0)
    {N₀ : ℝ × ℝ × ℝ} (hN₀ : N₀ ≠ 0) {a : ℝ} (hN₀A : dot N₀ (A a) = 0) (b : ℝ) :
    ∃ N : ℝ → ℝ × ℝ × ℝ, Continuous N ∧ N a = N₀ ∧
      ∀ t ∈ Icc a b, dot (N t) (A t) = 0 ∧ N t ≠ 0 := by
  have hAA : ∀ t, dot (A t) (A t) ≠ 0 := fun t => (dot_self_pos (hA0 t)).ne'
  obtain ⟨δ, hδ, hacute⟩ : ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t - s| ≤ δ →
      0 < dot (A t) (A s) := by
    rcases lt_or_ge b a with hab | hab
    · exact ⟨1, one_pos, fun s hs => by linarith [hs.1, hs.2]⟩
    obtain ⟨m, hm, hmle⟩ := exists_pos_forall_le_of_isCompact (isCompact_Icc (a := a) (b := b))
      (f := fun t => dot (A t) (A t)) (continuous_dot hA hA).continuousOn
      fun t _ => dot_self_pos (hA0 t)
    obtain ⟨δ, hδ, hδd⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (continuous_dot (hA.comp continuous_snd) (hA.comp continuous_fst) :
          Continuous fun x : ℝ × ℝ => dot (A x.2) (A x.1)).continuousOn) m hm
    refine ⟨δ / 2, by linarith, fun s hs t ht hle => ?_⟩
    have := hδd (s, t) ⟨hs, ht⟩ (s, s) ⟨hs, hs⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ (by linarith))
    rw [Real.dist_eq, abs_lt] at this
    linarith [hmle s hs, this.1]
  -- extend the field step by step
  have key : ∀ k : ℕ, ∃ N : ℝ → ℝ × ℝ × ℝ, Continuous N ∧ N a = N₀ ∧
      ∀ t ∈ Icc a (min b (a + k * δ)), dot (N t) (A t) = 0 ∧ N t ≠ 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => N₀, continuous_const, rfl, fun t ht => ?_⟩
      obtain rfl : t = a :=
        le_antisymm (by simpa using ht.2.trans (min_le_right _ _)) ht.1
      exact ⟨hN₀A, hN₀⟩
    | succ k ih =>
      obtain ⟨N, hNc, hNa, hN⟩ := ih
      rcases le_or_gt b (a + k * δ) with hb | hb
      · refine ⟨N, hNc, hNa, fun t ht => hN t ⟨ht.1, le_min ?_ ?_⟩⟩
        · exact ht.2.trans (min_le_left _ _)
        · exact (ht.2.trans (min_le_left _ _)).trans hb
      set t₁ := a + k * δ with ht₁
      have ha₁ : a ≤ t₁ := le_add_of_nonneg_right (by positivity)
      have hN₁ := hN t₁ ⟨ha₁, le_min hb.le le_rfl⟩
      let P : ℝ → ℝ × ℝ × ℝ := fun t => N t₁ - (dot (N t₁) (A t) / dot (A t) (A t)) • A t
      have hPc : Continuous P :=
        continuous_const.sub (((continuous_dot continuous_const hA).div
          (continuous_dot hA hA) hAA).smul hA)
      refine ⟨fun t => if t ≤ t₁ then N t else P t, hNc.if_le hPc continuous_id continuous_const
        (fun t ht => by subst ht; simp [P, hN₁.1]), by simp [ha₁, hNa], fun t ht => ?_⟩
      by_cases htt : t ≤ t₁
      · simp only [if_pos htt]
        exact hN t ⟨ht.1, le_min (ht.2.trans (min_le_left _ _)) htt⟩
      simp only [if_neg htt]
      constructor
      · have h2 : dot (P t) (A t) = dot (N t₁) (A t) -
            (dot (N t₁) (A t) / dot (A t) (A t)) * dot (A t) (A t) := by
          simp only [P, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [h2, div_mul_cancel₀ _ (hAA t), sub_self]
      · intro hP
        have hle : |t - t₁| ≤ δ := by
          have := ht.2.trans (min_le_right _ _)
          push_cast at this
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hpos := hacute t₁ ⟨ha₁, hb.le⟩ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ hle
        have hN' : N t₁ = (dot (N t₁) (A t) / dot (A t) (A t)) • A t := sub_eq_zero.1 hP
        have h3 := hN₁.1
        rw [hN'] at h3
        have h4 : (dot (N t₁) (A t) / dot (A t) (A t)) * dot (A t) (A t₁) = 0 := by
          rw [← h3]
          simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [(mul_eq_zero.1 h4).resolve_right hpos.ne', zero_smul] at hN'
        exact hN₁.2 hN'
  obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) / δ)
  obtain ⟨N, h1, h2, h3⟩ := key k
  refine ⟨N, h1, h2, fun t ht => h3 t ⟨ht.1, le_min ht.2 ?_⟩⟩
  rw [div_le_iff₀ hδ] at hk
  linarith [ht.2]

/-- A small push along vectors perpendicular to the axis leaves all prolonged strings. -/
theorem extString_add_smul_ne (hη : 0 < η)
    (hmono : ∀ t, StrictMonoOn (fun τ => dot (extString γ j τ) (extAxis γ j c η t))
      (Icc (t - η) (t + η))) {ε t s : ℝ}
    (hsep : ∀ i τ, i ≠ j ∨ η ≤ |τ - t| → ε ≤ ‖extString γ i τ - extString γ j t‖)
    {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (hvA : dot v (extAxis γ j c η t) = 0) (hs : s ≠ 0)
    (hsv : ‖s • v‖ < ε) (i : Fin n) (τ : ℝ) : extString γ i τ ≠ extString γ j t + s • v := by
  intro heq
  have hnot : ¬(i ≠ j ∨ η ≤ |τ - t|) := fun h => by
    have := hsep i τ h
    rw [heq, add_sub_cancel_left] at this
    linarith
  push Not at hnot
  obtain ⟨rfl, habs⟩ := hnot
  obtain ⟨l1, l2⟩ := abs_lt.1 habs
  have hτ : τ = t := (hmono t).injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by
    show dot _ _ = dot _ _
    rw [heq]
    simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hvA ⊢
    linear_combination s * hvA)
  rw [hτ, left_eq_add, smul_eq_zero] at heq
  exact heq.elim hs hv

end Tube

end TangleB

end

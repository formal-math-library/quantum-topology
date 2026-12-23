import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.CurveBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The rate of a pair of arcs near the critical values

Along a compact family of Morse curves with one critical mesh, the rate of a pair of arcs has
singularities of order one half at the critical values and of order one only at the values of the
critical points that the two arcs share. The two values at the ends of one arc stay apart.

## Main results

* `Canon.Kontsevich.exists_pairRate_bound`: the bound on the rates.
* `Canon.Kontsevich.exists_value_gap`: the gap between the ends of an arc.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.Kontsevich

variable {n : ℕ}

namespace Mesh

variable (M : Mesh n)

/-- The first parameter of `q` is an end of the arc `b`. -/
def Meets (q b : M.Arc) : Prop := q = b ∨ q = M.next b

open scoped Classical in
/-- The marked parameters that are ends of both arcs of a pair. -/
def shared (p : M.Pair) : Finset M.Arc :=
  Finset.univ.filter fun q => M.Meets q p.1.1 ∧ M.Meets q p.1.2

/-- The height at the first parameter of an arc. -/
def value (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (q : M.Arc) : ℝ :=
  height (γ q.1 (M.start q))

/-- The height at the last parameter of an arc is the value of the next. -/
lemma height_stop {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hp : ∀ i, Periodic (γ i) 1)
    (b : M.Arc) : height (γ b.1 (M.stop b)) = M.value γ (M.next b) := by
  obtain ⟨i, k⟩ := b
  show _ = height (γ i (M.point i (Fin.castSucc ⟨((k : ℕ) + 1) % M.num i, _⟩)))
  rcases (Nat.succ_le_of_lt k.isLt).lt_or_eq with h | h
  · congr 2
    exact congrArg (M.point i) (Fin.ext (Nat.mod_eq_of_lt h).symm)
  · have h0 : (Fin.castSucc (⟨((k : ℕ) + 1) % M.num i, Nat.mod_lt _ k.pos⟩ : Fin (M.num i))) =
        0 := Fin.ext (by simp [show (k : ℕ) + 1 = M.num i from h])
    have h1 : k.succ = Fin.last _ := Fin.ext (by simpa using h)
    rw [h0, M.point_zero]
    show height (γ i (M.point i k.succ)) = _
    rw [h1, M.point_last, ← zero_add (1 : ℝ), hp i 0]

end Mesh

/-- The rate of a chord against the singular factors of its first arc: with `A`, `B` the distances
to the two ends. -/
lemma mul_inv_sum_le {A B D g P Q : ℝ} (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (hAB : g ≤ A + B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hD : D ≤ g⁻¹ + P * B⁻¹ + Q * A⁻¹) :
    (A⁻¹ + B⁻¹) * D ≤ (1 + P + Q) * g⁻¹ * (A⁻¹ + B⁻¹) + P * B⁻¹ ^ 2 + Q * A⁻¹ ^ 2 := by
  have hcross : A⁻¹ * B⁻¹ ≤ g⁻¹ * (A⁻¹ + B⁻¹) := by
    rw [inv_add_inv hA.ne' hB.ne', ← mul_inv, le_inv_mul_iff₀ hg, mul_comm g,
      inv_mul_le_iff₀ (mul_pos hA hB), mul_div_cancel₀ _ (mul_pos hA hB).ne']
    exact hAB
  have hpos : 0 ≤ A⁻¹ + B⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left hD hpos).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hcross hP, mul_le_mul_of_nonneg_left hcross hQ]

variable {X : Type*} [TopologicalSpace X] {G : X → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {K : Set X} {M : Mesh n}

/-- Along a compact family the two values at the ends of an arc stay apart. -/
theorem exists_value_gap (hG : IsC2Family G) (hK : IsCompact K)
    (hM : ∀ x ∈ K, IsCriticalMesh M (G x)) :
    ∃ g > 0, ∀ x ∈ K, ∀ b : M.Arc, g ≤ |M.value (G x) b - M.value (G x) (M.next b)| := by
  classical
  have hev : ∀ᶠ g in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ b : M.Arc, x ∈ K →
      g ≤ |M.value (G x) b - M.value (G x) (M.next b)| := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => eventually_all.2 fun b => ?_
    have hval : ∀ q : M.Arc, Continuous fun y => M.value (G y) q := fun q =>
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((hG.cont q.1).comp (continuous_id.prodMk continuous_const))
    have hne : M.value (G x) b ≠ M.value (G x) (M.next b) := by
      rw [← M.height_stop (hM x hx).periodic b]
      intro he
      have hl := M.start_lt_stop b
      exact hl.ne ((hM x hx).injOn b (left_mem_Icc.2 hl.le) (right_mem_Icc.2 hl.le) he)
    have hc : ∀ᶠ z : ℝ × X in 𝓝 ((0 : ℝ), x),
        z.1 < |M.value (G z.2) b - M.value (G z.2) (M.next b)| :=
      continuous_fst.continuousAt.eventually_lt
        (((hval b).sub (hval (M.next b))).abs.comp continuous_snd).continuousAt
        (by simpa [sub_eq_zero] using hne)
    filter_upwards [hc] with z hz _
    exact hz.le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨ε / 2, half_pos hε, fun x hx b =>
    hball (by simp [abs_of_pos hε, hε]) x hx b hx⟩

/-- On one arc of a compact family the rate of the branch and the reciprocal distances to the ends
are controlled by the distances of the level to the values at the ends. -/
theorem exists_arc_bound (hG : IsC2Family G) (hK : IsCompact K)
    (hM : ∀ x ∈ K, IsCriticalMesh M (G x)) :
    ∃ R ≥ (1 : ℝ), ∀ x ∈ K, ∀ (d : M.Arc) (u : ℝ), u ∈ Ioo (M.start d) (M.stop d) →
      ‖branchDeriv (G x) (d.1, u)‖ ≤ R * ((u - M.start d)⁻¹ + (M.stop d - u)⁻¹) ∧
        (u - M.start d)⁻¹ ≤
          R * |height (G x d.1 u) - M.value (G x) d| ^ (-(1 / 2 : ℝ)) ∧
        (M.stop d - u)⁻¹ ≤
          R * |height (G x d.1 u) - M.value (G x) (M.next d)| ^ (-(1 / 2 : ℝ)) ∧
        (u - M.start d)⁻¹ ^ 2 ≤ R * |height (G x d.1 u) - M.value (G x) d|⁻¹ ∧
        (M.stop d - u)⁻¹ ^ 2 ≤
          R * |height (G x d.1 u) - M.value (G x) (M.next d)|⁻¹ := by
  obtain ⟨B₀, hB₀, hB⟩ := hG.exists_velocity_bound hK
  set B₁ := B₀ + 1
  have hB₁ : 0 < B₁ := by positivity
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ i, ∀ p ∈ K ×ˢ Icc (0 : ℝ) 1,
      ∃ k, c * |p.2 - M.point i k| ≤ |deriv (height ∘ G p.1 i) p.2| :=
    eventually_all.2 fun i => hG.exists_slope_bound hK i (M.point i)
      (fun x hx => (hM x hx).critical i)
      (fun k => ⟨M.point_zero i ▸ (M.strictMono_point i).monotone (Fin.zero_le k),
        M.point_last i ▸ (M.strictMono_point i).monotone (Fin.le_last k)⟩)
      fun x hx => (hM x hx).toIsMorseCurves
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set c := ε / 2 with hcdef
  have hc : 0 < c := half_pos hε
  have hslope := hball (y := c) (by simp [hcdef, abs_of_pos hε, hε])
  have hroot : 0 ≤ B₁ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hB₁.le _
  have hbc : 0 ≤ B₁ / c := by positivity
  refine ⟨B₁ / c + B₁ ^ (1 / 2 : ℝ) + B₁ + 1, by linarith, fun x hx => ?_⟩
  suffices H : ∀ (d : M.Arc) (u : ℝ), u ∈ Ioo (M.start d) (M.stop d) → ∀ t,
      height (G x d.1 u) = t →
      ‖branchDeriv (G x) (d.1, u)‖ ≤ B₁ / c * ((u - M.start d)⁻¹ + (M.stop d - u)⁻¹) ∧
        (u - M.start d)⁻¹ ≤ B₁ ^ (1 / 2 : ℝ) * |t - M.value (G x) d| ^ (-(1 / 2 : ℝ)) ∧
        (M.stop d - u)⁻¹ ≤
          B₁ ^ (1 / 2 : ℝ) * |t - M.value (G x) (M.next d)| ^ (-(1 / 2 : ℝ)) ∧
        (u - M.start d)⁻¹ ^ 2 ≤ B₁ * |t - M.value (G x) d|⁻¹ ∧
        (M.stop d - u)⁻¹ ^ 2 ≤ B₁ * |t - M.value (G x) (M.next d)|⁻¹ by
    intro d u hu
    obtain ⟨e1, e2, e3, e4, e5⟩ := H d u hu _ rfl
    have hA : 0 < u - M.start d := sub_pos.2 hu.1
    have hA' : 0 < M.stop d - u := sub_pos.2 hu.2
    exact ⟨e1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
      e2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)),
      e3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)),
      e4.trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (abs_nonneg _))),
      e5.trans (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 (abs_nonneg _)))⟩
  have h := hM x hx
  intro d u hu t hut
  have hu1 : u ∈ Icc (0 : ℝ) 1 :=
    ⟨(M.zero_le_start d).trans hu.1.le, hu.2.le.trans (M.stop_le_one d)⟩
  obtain ⟨hzB, -, -⟩ := hB x hx d.1 u hu1
  obtain ⟨k, hk⟩ := hslope d.1 (x, u) ⟨hx, hu1⟩
  have hmin : min (u - M.start d) (M.stop d - u) ≤ |u - M.point d.1 k| := by
    rcases le_or_gt (k : ℕ) d.2 with hle | hle
    · have h1 : M.point d.1 k ≤ M.start d :=
        (M.strictMono_point d.1).monotone (by simpa [Fin.le_def] using hle)
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
    · have h1 : M.stop d ≤ M.point d.1 k :=
        (M.strictMono_point d.1).monotone (by simpa [Fin.le_def] using hle)
      exact (min_le_right _ _).trans (le_trans (by linarith) (neg_le_abs _))
  have hA : 0 < u - M.start d := sub_pos.2 hu.1
  have hA' : 0 < M.stop d - u := sub_pos.2 hu.2
  have hlow : c * min (u - M.start d) (M.stop d - u) ≤ |heightSpeed (G x) (d.1, u)| :=
    (mul_le_mul_of_nonneg_left hmin hc.le).trans hk
  have hsq : ∀ w, w ∈ Icc (0 : ℝ) 1 → deriv (height ∘ G x d.1) w = 0 →
      |height (G x d.1 u) - height (G x d.1 w)| ≤ B₁ * (u - w) ^ 2 := by
    intro w hw hw0
    have hd2 : ∀ y ∈ uIcc w u, |deriv (height ∘ G x d.1) y| ≤ B₁ * |u - w| := by
      intro y hy
      have hI : uIcc w u ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hw hu1
      have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) 1)
        (f := deriv (height ∘ G x d.1))
        (fun z _ => hG.differentiable_deriv_height x d.1 z)
        (fun z hz => ((Real.norm_eq_abs _).le.trans (hB x hx d.1 z hz).2.2).trans
          (show B₀ ≤ B₁ by simp [B₁])) (convex_Icc _ _) hw (hI hy)
      rw [hw0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hB₁.le)
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc w u)
      (f := height ∘ G x d.1)
      (fun z _ => (hG.contDiff_height x d.1).differentiable (by simp) z)
      (fun z hz => (Real.norm_eq_abs _).le.trans (hd2 z hz)) (convex_uIcc _ _) left_mem_uIcc
      right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← pow_two] at this
    exact this
  have hst : deriv (height ∘ G x d.1) (M.start d) = 0 :=
    (h.critical d.1 _ ⟨M.zero_le_start d, (M.start_lt_stop d).le.trans (M.stop_le_one d)⟩).2
      ⟨_, rfl⟩
  have hsp : deriv (height ∘ G x d.1) (M.stop d) = 0 :=
    (h.critical d.1 _ ⟨(M.zero_le_start d).trans (M.start_lt_stop d).le, M.stop_le_one d⟩).2
      ⟨_, rfl⟩
  have hv1 := hsq _ ⟨M.zero_le_start d, (M.start_lt_stop d).le.trans (M.stop_le_one d)⟩ hst
  have hv2 := hsq _ ⟨(M.zero_le_start d).trans (M.start_lt_stop d).le, M.stop_le_one d⟩ hsp
  have htI := h.height_mem_Ioo hu
  rw [hut] at hv1 hv2 htI
  have hne1 : t ≠ height (G x d.1 (M.start d)) := fun e => by
    rw [e] at htI
    simp only [Mesh.bottom, Mesh.top, mem_Ioo, min_lt_iff, lt_max_iff, lt_self_iff_false,
      false_or] at htI
    linarith [htI.1, htI.2]
  have hne2 : t ≠ height (G x d.1 (M.stop d)) := fun e => by
    rw [e] at htI
    simp only [Mesh.bottom, Mesh.top, mem_Ioo, min_lt_iff, lt_max_iff, lt_self_iff_false,
      or_false] at htI
    linarith [htI.1, htI.2]
  rw [M.height_stop h.periodic d] at hv2 hne2
  have hpow : ∀ {a δ : ℝ}, 0 < a → 0 < δ → δ ≤ B₁ * a ^ 2 →
      a⁻¹ ≤ B₁ ^ (1 / 2 : ℝ) * δ ^ (-(1 / 2 : ℝ)) ∧ a⁻¹ ^ 2 ≤ B₁ * δ⁻¹ := by
    intro a δ ha hδ hle
    have h2 : a⁻¹ ^ 2 ≤ B₁ * δ⁻¹ := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hδ, inv_mul_le_iff₀ (by positivity)]
      linarith
    refine ⟨?_, h2⟩
    rw [Real.rpow_neg hδ.le, ← Real.inv_rpow hδ.le,
      ← Real.mul_rpow hB₁.le (inv_nonneg.2 hδ.le), ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le h2
  obtain ⟨e1, f1⟩ := hpow hA (abs_pos.2 (sub_ne_zero.2 hne1)) hv1
  obtain ⟨e2, f2⟩ := hpow hA' (abs_pos.2 (sub_ne_zero.2 hne2))
    (by rw [show (M.stop d - u) ^ 2 = (u - M.stop d) ^ 2 by ring]; exact hv2)
  refine ⟨?_, e1, e2, f1, f2⟩
  rw [branchDeriv, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < c * min (u - M.start d) (M.stop d - u) := mul_pos hc (lt_min hA hA')
  calc ‖deriv (horizontal ∘ G x d.1) u‖ / |heightSpeed (G x) (d.1, u)|
      ≤ B₁ / (c * min (u - M.start d) (M.stop d - u)) :=
        div_le_div₀ hB₁.le (hzB.trans (by simp [B₁])) hpos hlow
    _ ≤ B₁ / c * ((u - M.start d)⁻¹ + (M.stop d - u)⁻¹) := by
        rw [← div_div, div_eq_mul_inv (B₁ / c)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases min_choice (u - M.start d) (M.stop d - u) with e | e <;> rw [e]
        · exact le_add_of_nonneg_right (inv_nonneg.2 hA'.le)
        · exact le_add_of_nonneg_left (inv_nonneg.2 hA.le)

/-- Two points at one level on two arcs of a compact family are horizontally apart by a multiple of
a distance which is short only next to a shared end. -/
theorem exists_pair_separation (hG : IsC2Family G) (hK : IsCompact K)
    (hM : ∀ x ∈ K, IsCriticalMesh M (G x)) :
    ∃ c > 0, ∃ g > 0, (∀ b : M.Arc, g ≤ M.stop b - M.start b) ∧ ∀ x ∈ K, ∀ b b' : M.Arc,
      M.Precedes b b' → ∀ s ∈ Ioo (M.start b) (M.stop b), ∀ s' ∈ Ioo (M.start b') (M.stop b'),
        height (G x b.1 s) = height (G x b'.1 s') →
        ∃ δ > 0, c * δ ≤ ‖horizontal (G x b.1 s) - horizontal (G x b'.1 s')‖ ∧
          δ⁻¹ ≤ g⁻¹ + (if M.next b = b' then 1 else 0) * (M.stop b - s + (s' - M.start b'))⁻¹ +
            (if M.next b' = b then 1 else 0) * (s - M.start b + (M.stop b' - s'))⁻¹ := by
  classical
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ),
      (∀ i, ∀ p ∈ K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)),
      height (G p.1 i (p.2.1 + p.2.2)) = height (G p.1 i p.2.1) →
        c * |p.2.2| ≤ ‖horizontal (G p.1 i (p.2.1 + p.2.2)) - horizontal (G p.1 i p.2.1)‖) ∧
      ∀ i j, i ≠ j → ∀ p ∈ K ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
        height (G p.1 i p.2.1) = height (G p.1 j p.2.2) →
          c ≤ ‖horizontal (G p.1 i p.2.1) - horizontal (G p.1 j p.2.2)‖ := by
    refine (eventually_all.2 fun i => hG.exists_separation_same hK
      (fun x hx => (hM x hx).toIsLinkCurves) i).and (eventually_all.2 fun i =>
        eventually_all.2 fun j => ?_)
    by_cases hij : i = j
    · exact Eventually.of_forall fun c h => absurd hij h
    · exact (hG.exists_separation_other hK (fun x hx => (hM x hx).toIsLinkCurves) hij).mono
        fun c hc _ => hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set c := ε / 2 with hcdef
  have hc : 0 < c := half_pos hε
  obtain ⟨hsame, hother⟩ := hball (y := c) (by simp [hcdef, abs_of_pos hε, hε])
  obtain ⟨g, hg, hg1, hgap⟩ : ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ b : M.Arc, g ≤ M.stop b - M.start b := by
    have h := eventually_all.2 fun b : M.Arc =>
      eventually_le_nhds (sub_pos.2 (M.start_lt_stop b))
    obtain ⟨g, ⟨h1, h2⟩, hg⟩ := (((h.and (eventually_le_nhds zero_lt_one)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
    exact ⟨g, hg, h2, h1⟩
  refine ⟨c, hc, g, hg, hgap, fun x hx b b' hp s hbI s' hbI' hh => ?_⟩
  have h := hM x hx
  set A := s - M.start b with hAdef
  set B := M.stop b - s with hBdef
  set A' := s' - M.start b' with hA'def
  set B' := M.stop b' - s' with hB'def
  have hA0 : 0 < A := sub_pos.2 hbI.1
  have hB0 : 0 < B := sub_pos.2 hbI.2
  have hA0' : 0 < A' := sub_pos.2 hbI'.1
  have hB0' : 0 < B' := sub_pos.2 hbI'.2
  set P : ℝ := if M.next b = b' then 1 else 0 with hP
  set Q : ℝ := if M.next b' = b then 1 else 0 with hQ
  have hP' : 0 ≤ P * (B + A')⁻¹ :=
    mul_nonneg (by rw [hP]; split <;> norm_num) (by positivity)
  have hQ' : 0 ≤ Q * (A + B')⁻¹ :=
    mul_nonneg (by rw [hQ]; split <;> norm_num) (by positivity)
  rcases hp with hij | ⟨hij, hkl⟩
  · refine ⟨g, hg, le_trans (mul_le_of_le_one_right hc.le hg1) ?_, by linarith⟩
    exact hother _ _ (show b.1 ≠ b'.1 from hij.ne) (x, s, s')
      ⟨hx, ⟨⟨(M.zero_le_start b).trans hbI.1.le, hbI.2.le.trans (M.stop_le_one b)⟩,
        ⟨(M.zero_le_start b').trans hbI'.1.le, hbI'.2.le.trans (M.stop_le_one b')⟩⟩⟩
      hh
  · obtain ⟨i, k⟩ := b
    obtain ⟨i', l⟩ := b'
    obtain rfl : i = i' := hij
    simp only at hkl
    have hss : s < s' := M.lt_of_precedes (Fin.lt_def.2 hkl) hbI hbI'
    have hs01 : 0 < s ∧ s' < 1 :=
      ⟨lt_of_le_of_lt (M.zero_le_start _) hbI.1, hbI'.2.trans_le (M.stop_le_one _)⟩
    rcases le_or_gt (s' - s) (1 / 2) with hd | hd
    · have hsep := hsame i (x, s, s' - s) ⟨hx, ⟨⟨hs01.1.le, by linarith⟩,
        ⟨by linarith, hd⟩⟩⟩ (by simpa using hh.symm)
      simp only [add_sub_cancel, abs_of_pos (sub_pos.2 hss), norm_sub_rev] at hsep
      refine ⟨s' - s, sub_pos.2 hss, hsep, ?_⟩
      rcases (Nat.succ_le_of_lt hkl).lt_or_eq with hlt | heq
      · have hge : g ≤ s' - s := by
          have h1 := hgap ⟨i, ⟨(k : ℕ) + 1, hlt.trans l.isLt⟩⟩
          have h2 : M.stop ⟨i, k⟩ ≤ M.start ⟨i, ⟨(k : ℕ) + 1, hlt.trans l.isLt⟩⟩ :=
            M.stop_le_start (Fin.lt_def.2 (Nat.lt_succ_self _))
          have h3 : M.stop ⟨i, ⟨(k : ℕ) + 1, hlt.trans l.isLt⟩⟩ ≤ M.start ⟨i, l⟩ :=
            M.stop_le_start (Fin.lt_def.2 hlt)
          linarith [hbI.2, hbI'.1]
        linarith [inv_anti₀ hg hge]
      · have hn : M.next ⟨i, k⟩ = ⟨i, l⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by
          have := l.isLt
          show ((k : ℕ) + 1) % M.num i = l
          rw [Nat.mod_eq_of_lt (by omega)]
          omega)))
        have he : B + A' = s' - s := by
          have : M.start ⟨i, l⟩ = M.stop ⟨i, k⟩ :=
            congrArg (M.point i) (Fin.ext (by simp [← heq]))
          rw [hBdef, hA'def, this]; ring
        rw [show P = 1 from if_pos hn, one_mul, he]
        linarith [inv_nonneg.2 hg.le]
    · have hsep := hsame i (x, s', 1 - (s' - s)) ⟨hx, ⟨⟨by linarith, hs01.2.le⟩,
        ⟨by linarith, by linarith⟩⟩⟩ (by
          show height (G x i (s' + (1 - (s' - s)))) = height (G x i s')
          rw [show s' + (1 - (s' - s)) = s + 1 by ring, h.periodic i s]
          exact hh)
      rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - (s' - s))] at hsep
      simp only [show s' + (1 - (s' - s)) = s + 1 by ring, h.periodic i s] at hsep
      refine ⟨1 - (s' - s), by linarith, hsep, ?_⟩
      by_cases hedge : (k : ℕ) = 0 ∧ (l : ℕ) + 1 = M.num i
      · have hn : M.next ⟨i, l⟩ = ⟨i, k⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext (by
          show ((l : ℕ) + 1) % M.num i = k
          rw [hedge.2, Nat.mod_self, hedge.1])))
        have he : A + B' = 1 - (s' - s) := by
          have h0 : M.start ⟨i, k⟩ = 0 := by
            rw [← M.point_zero i]; exact congrArg (M.point i) (Fin.ext (by simpa using hedge.1))
          have h1 : M.stop ⟨i, l⟩ = 1 := by
            rw [← M.point_last i]; exact congrArg (M.point i) (Fin.ext (by simpa using hedge.2))
          rw [hAdef, hB'def, h0, h1]; ring
        rw [show Q = 1 from if_pos hn, one_mul, he]
        linarith [inv_nonneg.2 hg.le]
      · have hge : g ≤ 1 - (s' - s) := by
          rcases not_and_or.1 hedge with hk0 | hl1
          · have h1 := hgap ⟨i, ⟨0, k.pos⟩⟩
            have h2 : M.stop ⟨i, ⟨0, k.pos⟩⟩ ≤ M.start ⟨i, k⟩ :=
              M.stop_le_start (Fin.lt_def.2 (Nat.pos_of_ne_zero hk0))
            linarith [hbI.1, M.zero_le_start ⟨i, ⟨0, k.pos⟩⟩]
          · have hlt : (l : ℕ) + 1 < M.num i := lt_of_le_of_ne (Nat.succ_le_of_lt l.isLt) hl1
            have h1 := hgap ⟨i, ⟨(l : ℕ) + 1, hlt⟩⟩
            have h2 : M.stop ⟨i, l⟩ ≤ M.start ⟨i, ⟨(l : ℕ) + 1, hlt⟩⟩ :=
              M.stop_le_start (Fin.lt_def.2 (Nat.lt_succ_self _))
            linarith [hbI'.2, M.stop_le_one ⟨i, ⟨(l : ℕ) + 1, hlt⟩⟩]
        linarith [inv_anti₀ hg hge]

/-- A quotient of the sum of the singular factors of two arcs by a distance that is short only next
to a shared end is bounded by the square-root factors `H` and the shared ones `J`. -/
lemma div_le_of_arc_bounds {R c g δ A B A' B' P Q H J u dz : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hg : 0 < g) (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B') (hδ : 0 < δ)
    (hAB : g ≤ A + B) (hAB' : g ≤ A' + B') (hP : 0 ≤ P ∧ P ≤ 1) (hQ : 0 ≤ Q ∧ Q ≤ 1)
    (hδi : δ⁻¹ ≤ g⁻¹ + P * (B + A')⁻¹ + Q * (A + B')⁻¹) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (h1 : A⁻¹ + B⁻¹ ≤ 2 * R * H) (h1' : B'⁻¹ + A'⁻¹ ≤ 2 * R * H)
    (h2 : P * B⁻¹ ^ 2 ≤ R * J ∧ P * A'⁻¹ ^ 2 ≤ R * J)
    (h3 : Q * A⁻¹ ^ 2 ≤ R * J ∧ Q * B'⁻¹ ^ 2 ≤ R * J)
    (hu : u ≤ R * (A⁻¹ + B⁻¹) + R * (A'⁻¹ + B'⁻¹)) (hdz : c * δ ≤ dz) :
    u / dz ≤ R / c * (2 * (3 * g⁻¹ * (2 * R) + 2 * R)) * (1 + H + J) := by
  have hle1 : ∀ {u v : ℝ}, 0 < u → 0 ≤ v → (u + v)⁻¹ ≤ u⁻¹ := fun {u v} hu hv =>
    inv_anti₀ hu (by linarith)
  have hT := mul_inv_sum_le hA hB hg hAB hP.1 hQ.1 (hδi.trans (add_le_add_three le_rfl
    (mul_le_mul_of_nonneg_left (hle1 hB hA'.le) hP.1)
    (mul_le_mul_of_nonneg_left (hle1 hA hB'.le) hQ.1)))
  have hT' := mul_inv_sum_le hB' hA' hg (by linarith) hP.1 hQ.1
    (hδi.trans (add_le_add_three le_rfl
      (mul_le_mul_of_nonneg_left (add_comm B A' ▸ hle1 hA' hB.le) hP.1)
      (mul_le_mul_of_nonneg_left (add_comm A B' ▸ hle1 hB' hA.le) hQ.1)))
  have hPQ : (1 + P + Q) * g⁻¹ ≤ 3 * g⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith [hP.2, hQ.2]) (inv_nonneg.2 hg.le)
  calc u / dz ≤ (R * (A⁻¹ + B⁻¹) + R * (A'⁻¹ + B'⁻¹)) / (c * δ) :=
        div_le_div₀ (by positivity) hu (by positivity) hdz
    _ = R / c * ((A⁻¹ + B⁻¹) * δ⁻¹ + (B'⁻¹ + A'⁻¹) * δ⁻¹) := by field_simp; ring
    _ ≤ R / c * ((3 * g⁻¹ * (2 * R * H) + R * J + R * J) +
          (3 * g⁻¹ * (2 * R * H) + R * J + R * J)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact hT.trans (add_le_add_three
            (mul_le_mul hPQ h1 (by positivity) (by positivity)) h2.1 h3.1)
        · exact hT'.trans (add_le_add_three
            (mul_le_mul hPQ h1' (by positivity) (by positivity)) h2.2 h3.2)
    _ ≤ _ := by
        have : 0 ≤ 3 * g⁻¹ * (2 * R) := by positivity
        rw [mul_assoc (R / c)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- Along a compact family of Morse curves with one critical mesh the rate of a pair of arcs is
bounded by square-root singularities at the critical values and simple ones at the shared ones. -/
theorem exists_pairRate_bound (hG : IsC2Family G) (hK : IsCompact K)
    (hM : ∀ x ∈ K, IsCriticalMesh M (G x)) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ (p : M.Pair) (t : ℝ), ‖M.pairRate (G x) p t‖ ≤
      C * (1 + ∑ q, |t - M.value (G x) q| ^ (-(1 / 2 : ℝ)) +
        ∑ q ∈ M.shared p, |t - M.value (G x) q|⁻¹) := by
  classical
  obtain ⟨R, hR, harc⟩ := exists_arc_bound hG hK hM
  obtain ⟨c, hc, g, hg, hgap, hsep⟩ := exists_pair_separation hG hK hM
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  refine ⟨R / c * (2 * (3 * g⁻¹ * (2 * R) + 2 * R)), by positivity, fun x hx p t => ?_⟩
  have h := hM x hx
  have hnn : 0 ≤ 1 + ∑ q, |t - M.value (G x) q| ^ (-(1 / 2 : ℝ)) +
      ∑ q ∈ M.shared p, |t - M.value (G x) q|⁻¹ :=
    add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun q _ =>
      Real.rpow_nonneg (abs_nonneg _) _)) (Finset.sum_nonneg fun q _ => inv_nonneg.2 (abs_nonneg _))
  by_cases ht : t ∈ M.pairLevels (G x) p
  swap
  · rw [Mesh.pairRate, indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (by positivity) hnn
  rw [Mesh.pairRate, indicator_of_mem ht]
  obtain ⟨⟨b, b'⟩, hp⟩ := p
  simp only [Mesh.pairLevels, mem_Ioo, max_lt_iff, lt_min_iff] at ht
  have hb : t ∈ Ioo (M.bottom (G x) b) (M.top (G x) b) := ⟨ht.1.1, ht.2.1⟩
  have hb' : t ∈ Ioo (M.bottom (G x) b') (M.top (G x) b') := ⟨ht.1.2, ht.2.2⟩
  have hbI := h.arcParam_mem_Ioo hb
  have hbI' := h.arcParam_mem_Ioo hb'
  set s := M.arcParam (G x) b t with hs
  set s' := M.arcParam (G x) b' t with hs'
  have hst : height (G x b.1 s) = t := (h.arcParam_mem (Ioo_subset_Icc_self hb)).2
  have hst' : height (G x b'.1 s') = t := (h.arcParam_mem (Ioo_subset_Icc_self hb')).2
  obtain ⟨hbd, hA1, hB1, hA2, hB2⟩ := harc x hx b s hbI
  obtain ⟨hbd', hA1', hB1', hA2', hB2'⟩ := harc x hx b' s' hbI'
  rw [hst] at hA1 hB1 hA2 hB2
  rw [hst'] at hA1' hB1' hA2' hB2'
  obtain ⟨δ, hδ, hδdz, hδinv⟩ := hsep x hx b b' hp s hbI s' hbI' (hst.trans hst'.symm)
  set A := s - M.start b with hAdef
  set B := M.stop b - s with hBdef
  set A' := s' - M.start b' with hA'def
  set B' := M.stop b' - s' with hB'def
  have hA0 : 0 < A := sub_pos.2 hbI.1
  have hB0 : 0 < B := sub_pos.2 hbI.2
  have hA0' : 0 < A' := sub_pos.2 hbI'.1
  have hB0' : 0 < B' := sub_pos.2 hbI'.2
  set P : ℝ := if M.next b = b' then 1 else 0 with hP
  set Q : ℝ := if M.next b' = b then 1 else 0 with hQ
  have hP0 : 0 ≤ P ∧ P ≤ 1 := by rw [hP]; split <;> norm_num
  have hQ0 : 0 ≤ Q ∧ Q ≤ 1 := by rw [hQ]; split <;> norm_num
  have hAB : g ≤ A + B := by rw [hAdef, hBdef]; linarith [hgap b]
  have hAB' : g ≤ A' + B' := by rw [hA'def, hB'def]; linarith [hgap b']
  -- the singular factors at the values
  set H := ∑ q, |t - M.value (G x) q| ^ (-(1 / 2 : ℝ)) with hH
  set J := ∑ q ∈ M.shared ⟨(b, b'), hp⟩, |t - M.value (G x) q|⁻¹ with hJ
  have hhalf : ∀ q, |t - M.value (G x) q| ^ (-(1 / 2 : ℝ)) ≤ H := fun q =>
    Finset.single_le_sum (f := fun q => |t - M.value (G x) q| ^ (-(1 / 2 : ℝ)))
      (fun q _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ q)
  have hJ0 : 0 ≤ J := Finset.sum_nonneg fun q _ => inv_nonneg.2 (abs_nonneg _)
  have hfull : ∀ q, M.Meets q b → M.Meets q b' → |t - M.value (G x) q|⁻¹ ≤ J := fun q h1 h2 =>
    Finset.single_le_sum (f := fun q => |t - M.value (G x) q|⁻¹)
      (fun q _ => inv_nonneg.2 (abs_nonneg _)) (by simp [Mesh.shared, h1, h2])
  have hroot : 0 ≤ R := hR0.le
  have hs1 : A⁻¹ + B⁻¹ ≤ 2 * R * H := by
    linarith [mul_le_mul_of_nonneg_left (hhalf b) hroot,
      mul_le_mul_of_nonneg_left (hhalf (M.next b)) hroot]
  have hs1' : B'⁻¹ + A'⁻¹ ≤ 2 * R * H := by
    linarith [mul_le_mul_of_nonneg_left (hhalf b') hroot,
      mul_le_mul_of_nonneg_left (hhalf (M.next b')) hroot]
  have hBJ : 0 ≤ R * J := mul_nonneg hR0.le hJ0
  have hs2 : P * B⁻¹ ^ 2 ≤ R * J ∧ P * A'⁻¹ ^ 2 ≤ R * J := by
    rw [hP]; split
    · rename_i hn
      rw [one_mul, one_mul]
      constructor
      · exact hB2.trans (mul_le_mul_of_nonneg_left (hfull _ (.inr rfl) (.inl hn)) hR0.le)
      · exact hA2'.trans (mul_le_mul_of_nonneg_left (hfull _ (.inr hn.symm) (.inl rfl)) hR0.le)
    · simp [hBJ]
  have hs3 : Q * A⁻¹ ^ 2 ≤ R * J ∧ Q * B'⁻¹ ^ 2 ≤ R * J := by
    rw [hQ]; split
    · rename_i hn
      rw [one_mul, one_mul]
      constructor
      · exact hA2.trans (mul_le_mul_of_nonneg_left (hfull _ (.inl rfl) (.inr hn.symm)) hR0.le)
      · exact hB2'.trans (mul_le_mul_of_nonneg_left (hfull _ (.inl hn) (.inr rfl)) hR0.le)
    · simp [hBJ]
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun q _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [chordRate, norm_div]
  exact div_le_of_arc_bounds hroot hc hg hA0 hB0 hA0' hB0' hδ hAB hAB' hP0 hQ0 hδinv hH0 hJ0
    hs1 hs1' hs2 hs3 ((norm_sub_le _ _).trans (add_le_add hbd hbd')) hδdz

end Canon.Kontsevich

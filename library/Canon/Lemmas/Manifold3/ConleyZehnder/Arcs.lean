/-
The Conley–Zehnder index on the nondegenerate arcs of plane symplectic maps.
-/
import Canon.Lemmas.Manifold3.ConleyZehnder.Turns
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Conley–Zehnder index of nondegenerate arcs

On the continuous arcs of maps of determinant one that start at the identity and end at a map
without the eigenvalue one, the index is even exactly when some vector makes a whole number of
turns.  It is constant along homotopies of such arcs, a loop of maps of determinant one adds
twice its degree, and the inverse arc has the opposite index.

## Main definitions

* `Manifold3.IsNondegenerateArc Φ T`: the arcs.
* `Manifold3.IsLoopOfDegree L T m`: loops of maps of determinant one, with their degree.

## Main results

* `Manifold3.IsNondegenerateArc.conleyZehnderIndex_eq_two_mul_iff`,
  `Manifold3.IsNondegenerateArc.conleyZehnderIndex_eq_two_mul_add_one_iff`
* `Manifold3.conleyZehnderIndex_eq_of_homotopy`, `Manifold3.conleyZehnderIndex_loop_comp`,
  `Manifold3.conleyZehnderIndex_inverse`
-/

open Set Complex Topology Filter Real

noncomputable section

namespace Manifold3

variable {Φ Ψ L : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} {v w : ℂ} {k m : ℤ}

/-- A **nondegenerate arc**: a continuous arc on `[0, T]` of plane linear maps of determinant
one, from the identity to a map without the eigenvalue one. -/
structure IsNondegenerateArc (Φ : ℝ → ℂ →L[ℝ] ℂ) (T : ℝ) : Prop where
  continuousOn : ContinuousOn Φ (Icc 0 T)
  det_eq_one : ∀ t ∈ Icc 0 T, (Φ t).det = 1
  apply_zero : Φ 0 = ContinuousLinearMap.id ℝ ℂ
  eq_zero : ∀ v, Φ T v = v → v = 0

/-- A loop at the identity of plane linear maps of determinant one, whose first column makes `m`
turns. -/
structure IsLoopOfDegree (L : ℝ → ℂ →L[ℝ] ℂ) (T : ℝ) (m : ℤ) : Prop where
  continuousOn : ContinuousOn L (Icc 0 T)
  det_eq_one : ∀ t ∈ Icc 0 T, (L t).det = 1
  apply_zero : L 0 = ContinuousLinearMap.id ℝ ℂ
  apply_end : L T = ContinuousLinearMap.id ℝ ℂ
  exists_argument : ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, ∃ r : ℝ, 0 < r ∧ L t 1 = (r : ℂ) * exp (φ t * I)) ∧
    φ T - φ 0 = 2 * π * m

/-- A map of determinant one is injective. -/
theorem injective_of_det_eq_one {A : ℂ →L[ℝ] ℂ} (h : A.det = 1) : Function.Injective A :=
  (LinearMap.equivOfDetNeZero (A : ℂ →ₗ[ℝ] ℂ) (by
    rw [show LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) = 1 from h]; exact one_ne_zero)).injective

theorem ne_zero_of_norm_eq_one (h : ‖v‖ = 1) : v ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)

namespace IsNondegenerateArc

theorem injective (h : IsNondegenerateArc Φ T) : ∀ t ∈ Icc 0 T, Function.Injective (Φ t) :=
  fun t ht => injective_of_det_eq_one (h.det_eq_one t ht)

theorem ne_zero (h : IsNondegenerateArc Φ T) (hv : v ≠ 0) : ∀ t ∈ Icc 0 T, Φ t v ≠ 0 :=
  fun t ht h0 => hv (h.injective t ht (h0.trans (map_zero _).symm))

/-- The turns of the unit vectors form an interval. -/
theorem ordConnected_turns (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T) :
    (turns Φ T '' Metric.sphere 0 1).OrdConnected := by
  refine IsPreconnected.ordConnected (IsPreconnected.image ?_ _ ?_)
  · exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
  · exact continuousOn_turns (Ψ := fun _ => Φ) (v := fun v => v) hT
      (h.continuousOn.comp continuousOn_snd fun p hp => hp.2) continuousOn_id fun v hv =>
        h.ne_zero (ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hv))

/-- Some unit vector makes a whole number of turns, or all turns lie strictly between two
consecutive integers. -/
theorem exists_turns_eq_or (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T) :
    (∃ k : ℤ, ∃ v : ℂ, ‖v‖ = 1 ∧ turns Φ T v = k) ∨
      ∃ k : ℤ, ∀ v : ℂ, ‖v‖ = 1 → turns Φ T v ∈ Ioo (k : ℝ) (k + 1) := by
  by_contra! hno
  obtain ⟨hne, hex⟩ := hno
  obtain ⟨v, hv, hk⟩ := hex ⌊turns Φ T 1⌋
  have hpre := h.ordConnected_turns hT
  have hmem : ∀ {w : ℂ}, ‖w‖ = 1 → turns Φ T w ∈ turns Φ T '' Metric.sphere 0 1 := fun hw =>
    ⟨_, mem_sphere_zero_iff_norm.2 hw, rfl⟩
  have hget : ∀ {k : ℤ}, (k : ℝ) ∉ turns Φ T '' Metric.sphere 0 1 := by
    rintro k ⟨w, hw, e⟩
    exact hne k w (mem_sphere_zero_iff_norm.1 hw) e
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hk
  rcases hk with hk | hk
  · exact hget (hpre.out (hmem hv) (hmem norm_one) ⟨hk, Int.floor_le _⟩)
  · exact hget (k := ⌊turns Φ T 1⌋ + 1) (hpre.out (hmem norm_one) (hmem hv)
      ⟨by push_cast; exact (Int.lt_floor_add_one _).le, by push_cast; exact hk⟩)

/-- The index is `2k` exactly when some unit vector makes `k` turns. -/
theorem conleyZehnderIndex_eq_two_mul_iff (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T) :
    conleyZehnderIndex Φ T = 2 * k ↔ ∃ v : ℂ, ‖v‖ = 1 ∧ turns Φ T v = k := by
  have hback : ∀ {k : ℤ} {v : ℂ}, ‖v‖ = 1 → turns Φ T v = k → conleyZehnderIndex Φ T = 2 * k :=
    fun hv hk => conleyZehnderIndex_eq_two_mul hT h.continuousOn h.injective h.apply_zero
      (h.det_eq_one T (right_mem_Icc.2 hT)) h.eq_zero hv hk
  refine ⟨fun e => ?_, fun ⟨v, hv, hk⟩ => hback hv hk⟩
  rcases h.exists_turns_eq_or hT with ⟨l, v, hv, hl⟩ | ⟨l, hl⟩
  · rw [hback hv hl] at e
    exact ⟨v, hv, by rw [hl]; exact_mod_cast (by omega : l = k)⟩
  · rw [conleyZehnderIndex_eq_two_mul_add_one hl] at e
    omega

/-- The index is `2k + 1` exactly when all unit vectors make more than `k` and less than `k + 1`
turns. -/
theorem conleyZehnderIndex_eq_two_mul_add_one_iff (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T) :
    conleyZehnderIndex Φ T = 2 * k + 1 ↔
      ∀ v : ℂ, ‖v‖ = 1 → turns Φ T v ∈ Ioo (k : ℝ) (k + 1) := by
  refine ⟨fun e => ?_, conleyZehnderIndex_eq_two_mul_add_one⟩
  rcases h.exists_turns_eq_or hT with ⟨l, hl⟩ | ⟨l, hl⟩
  · rw [(h.conleyZehnderIndex_eq_two_mul_iff hT).2 hl] at e
    omega
  · rw [conleyZehnderIndex_eq_two_mul_add_one hl] at e
    rwa [← (by omega : l = k)]

end IsNondegenerateArc

/-- The index is constant along homotopies of nondegenerate arcs. -/
theorem conleyZehnderIndex_eq_of_homotopy {Ψ : ℝ → ℝ → ℂ →L[ℝ] ℂ} (hT : 0 ≤ T)
    (hc : ContinuousOn (fun p : ℝ × ℝ => Ψ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsNondegenerateArc (Ψ s) T) :
    conleyZehnderIndex (Ψ 0) T = conleyZehnderIndex (Ψ 1) T := by
  refine isPreconnected_Icc.constant (f := fun s => conleyZehnderIndex (Ψ s) T) (fun s₀ hs₀ => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hj : ContinuousOn (fun p : ℝ × ℂ => turns (Ψ p.1) T p.2) (Icc 0 1 ×ˢ Metric.sphere 0 1) :=
    continuousOn_turns (Ψ := fun p : ℝ × ℂ => Ψ p.1) (v := Prod.snd) hT
      (hc.comp (f := fun q : (ℝ × ℂ) × ℝ => (q.1.1, q.2)) (by fun_prop)
        fun q hq => ⟨hq.1.1, hq.2⟩) continuousOn_snd fun p hp =>
        (h p.1 hp.1).ne_zero (ne_zero_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hp.2))
  suffices hev : ∀ᶠ s in 𝓝[Icc 0 1] s₀,
      conleyZehnderIndex (Ψ s) T = conleyZehnderIndex (Ψ s₀) T from
    continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have h₀ := h s₀ hs₀
  rcases h₀.exists_turns_eq_or hT with ⟨k, v, hv, hk⟩ | ⟨k, hk⟩
  · obtain ⟨w₁, w₂, hw₁, hw₂, hlow, hhigh⟩ := exists_turns_lt_lt hT h₀.continuousOn h₀.injective
      h₀.apply_zero (h₀.det_eq_one T (right_mem_Icc.2 hT)) h₀.eq_zero hv hk
    have hcw : ∀ {w : ℂ}, ‖w‖ = 1 → ContinuousWithinAt (fun s => turns (Ψ s) T w) (Icc 0 1) s₀ :=
      fun {w} hw => (hj.comp (f := fun s => (s, w)) (by fun_prop)
        fun s hs => ⟨hs, mem_sphere_zero_iff_norm.2 hw⟩) s₀ hs₀
    filter_upwards [(hcw hw₁).eventually_lt continuousWithinAt_const hlow,
      continuousWithinAt_const.eventually_lt (hcw hw₂) hhigh, self_mem_nhdsWithin] with s h₁ h₂ hs
    obtain ⟨w, hw, e⟩ := ((h s hs).ordConnected_turns hT).out
      ⟨w₁, mem_sphere_zero_iff_norm.2 hw₁, rfl⟩ ⟨w₂, mem_sphere_zero_iff_norm.2 hw₂, rfl⟩
      ⟨h₁.le, h₂.le⟩
    rw [((h s hs).conleyZehnderIndex_eq_two_mul_iff hT).2 ⟨w, mem_sphere_zero_iff_norm.1 hw, e⟩,
      (h₀.conleyZehnderIndex_eq_two_mul_iff hT).2 ⟨v, hv, hk⟩]
  · have hall : ∀ᶠ s in 𝓝 s₀, ∀ v ∈ Metric.sphere (0 : ℂ) 1,
        (s, v) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1 →
          turns (Ψ s) T v ∈ Ioo (k : ℝ) (k + 1) := by
      refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun v hv => ?_
      have := (hj (s₀, v) ⟨hs₀, hv⟩).eventually
        (p := fun x => x ∈ Ioo (k : ℝ) (k + 1)) (isOpen_Ioo.mem_nhds
          (hk v (mem_sphere_zero_iff_norm.1 hv)))
      exact eventually_nhdsWithin_iff.1 this
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with s hs hs'
    rw [conleyZehnderIndex_eq_two_mul_add_one hk,
      conleyZehnderIndex_eq_two_mul_add_one fun v hv =>
        hs v (mem_sphere_zero_iff_norm.2 hv) ⟨hs', mem_sphere_zero_iff_norm.2 hv⟩]

namespace IsLoopOfDegree

theorem injective (hL : IsLoopOfDegree L T m) : ∀ t ∈ Icc 0 T, Function.Injective (L t) :=
  fun t ht => injective_of_det_eq_one (hL.det_eq_one t ht)

/-- Every vector makes as many turns under a loop as its degree. -/
theorem turns_eq (hL : IsLoopOfDegree L T m) (hT : 0 ≤ T) (hv : v ≠ 0) : turns L T v = m := by
  have h1 : turns L T 1 = m := by
    obtain ⟨φ, hφ, e, hm⟩ := hL.exists_argument
    rw [Manifold3.turns_eq hT hφ e, hm]
    field_simp
  have hlt := abs_turns_sub_turns_lt hT hL.continuousOn hL.injective hv one_ne_zero
  obtain ⟨φ, hφ, e⟩ := Manifold3.exists_argument hT hL.continuousOn fun t ht h0 =>
    hv (hL.injective t ht (h0.trans (map_zero _).symm))
  obtain ⟨r, hr, er⟩ := e 0 (left_mem_Icc.2 hT)
  obtain ⟨s, hs, es⟩ := e T (right_mem_Icc.2 hT)
  have hexp : exp (φ T * I) = exp (φ 0 * I) := exp_eq_exp_of_mul_eq_mul hs hr <| by
    rw [← er, ← es, hL.apply_zero, hL.apply_end]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hn' : φ T = φ 0 + n * (2 * π) := by
    have : ((φ T : ℂ)) = ((φ 0 + n * (2 * π) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      rw [hn]
      push_cast
      ring
    exact_mod_cast this
  have hvn : turns L T v = n := by
    rw [Manifold3.turns_eq hT hφ e, hn']
    field_simp
    ring
  rw [h1, hvn, ← Int.cast_sub, ← Int.cast_abs] at hlt
  have : |n - m| < 1 := by
    have h : ((|n - m| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at hlt ⊢; linarith
    exact Int.cast_lt.1 h
  rw [hvn, sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]

end IsLoopOfDegree

/-- A product with a loop is a nondegenerate arc again. -/
theorem IsNondegenerateArc.loop_comp (h : IsNondegenerateArc Φ T) (hL : IsLoopOfDegree L T m) :
    IsNondegenerateArc (fun t => (L t).comp (Φ t)) T where
  continuousOn := hL.continuousOn.clm_comp h.continuousOn
  det_eq_one t ht := by
    have h1 := h.det_eq_one t ht
    have h2 := hL.det_eq_one t ht
    rw [ContinuousLinearMap.det] at h1 h2 ⊢
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h1, h2, one_mul]
  apply_zero := by simp [h.apply_zero, hL.apply_zero]
  eq_zero v hv := h.eq_zero v (by simpa [hL.apply_end] using hv)

/-- A loop adds twice its degree to the index. -/
theorem conleyZehnderIndex_loop_comp (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T)
    (hL : IsLoopOfDegree L T m) :
    conleyZehnderIndex (fun t => (L t).comp (Φ t)) T = conleyZehnderIndex Φ T + 2 * m := by
  have key : ∀ {v : ℂ}, ‖v‖ = 1 →
      turns (fun t => (L t).comp (Φ t)) T v = turns Φ T v + m := fun hv => by
    rw [turns_comp hT h.continuousOn hL.continuousOn (h.ne_zero (ne_zero_of_norm_eq_one hv))
      hL.injective hL.apply_zero,
      hL.turns_eq hT (h.ne_zero (ne_zero_of_norm_eq_one hv) T (right_mem_Icc.2 hT))]
  rcases h.exists_turns_eq_or hT with ⟨k, v, hv, hk⟩ | ⟨k, hk⟩
  · rw [(h.conleyZehnderIndex_eq_two_mul_iff hT).2 ⟨v, hv, hk⟩, ← mul_add,
      ((h.loop_comp hL).conleyZehnderIndex_eq_two_mul_iff hT).2
        ⟨v, hv, by rw [key hv, hk, Int.cast_add]⟩]
  · rw [conleyZehnderIndex_eq_two_mul_add_one hk, add_right_comm, ← mul_add]
    refine conleyZehnderIndex_eq_two_mul_add_one fun v hv => ?_
    rw [key hv]
    push_cast
    exact ⟨by linarith [(hk v hv).1], by linarith [(hk v hv).2]⟩

/-- A left inverse of a plane linear map is a right inverse. -/
theorem comp_eq_id_comm {A B : ℂ →L[ℝ] ℂ} (h : A.comp B = ContinuousLinearMap.id ℝ ℂ) :
    B.comp A = ContinuousLinearMap.id ℝ ℂ :=
  ContinuousLinearMap.coe_injective <| (LinearMap.comp_eq_id_comm ℝ ℂ).1 <|
    congrArg (fun A : ℂ →L[ℝ] ℂ => (A : ℂ →ₗ[ℝ] ℂ)) h

/-- The arc of the inverse maps is a nondegenerate arc again. -/
theorem IsNondegenerateArc.inverse (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T)
    (hΨ : ∀ t ∈ Icc 0 T, (Ψ t).comp (Φ t) = ContinuousLinearMap.id ℝ ℂ) :
    IsNondegenerateArc Ψ T where
  continuousOn := by
    let u : ∀ t ∈ Icc 0 T, (ℂ →L[ℝ] ℂ)ˣ := fun t ht =>
      ⟨Φ t, Ψ t, comp_eq_id_comm (hΨ t ht), hΨ t ht⟩
    refine ContinuousOn.congr (f := fun t => Ring.inverse (Φ t)) (fun t ht => ?_) fun t ht =>
      (Ring.inverse_unit (u t ht)).symm
    exact (NormedRing.inverse_continuousAt (u t ht)).comp_continuousWithinAt (f := Φ)
      (h.continuousOn t ht)
  det_eq_one t ht := by
    have h1 := h.det_eq_one t ht
    have h2 := congrArg (fun A : ℂ →L[ℝ] ℂ => LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)) (hΨ t ht)
    rw [ContinuousLinearMap.det] at h1 ⊢
    simpa [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h1] using h2
  apply_zero := by simpa [h.apply_zero] using hΨ 0 (left_mem_Icc.2 hT)
  eq_zero v hv := h.eq_zero v <| by
    have := DFunLike.congr_fun (comp_eq_id_comm (hΨ T (right_mem_Icc.2 hT))) v
    rwa [ContinuousLinearMap.comp_apply, hv] at this

/-- The arc of the inverse maps has the opposite index. -/
theorem conleyZehnderIndex_inverse (h : IsNondegenerateArc Φ T) (hT : 0 ≤ T)
    (hΨ : ∀ t ∈ Icc 0 T, (Ψ t).comp (Φ t) = ContinuousLinearMap.id ℝ ℂ) :
    conleyZehnderIndex Ψ T = -conleyZehnderIndex Φ T := by
  have h' := h.inverse hT hΨ
  have hT' : T ∈ Icc 0 T := right_mem_Icc.2 hT
  have key : ∀ {v : ℂ}, v ≠ 0 → turns Ψ T (Φ T v) = -turns Φ T v := fun {v} hv => by
    have h1 := turns_comp hT h.continuousOn h'.continuousOn (h.ne_zero hv) h'.injective
      h'.apply_zero
    rw [turns_eq hT (φ := fun _ => arg v) continuousOn_const fun t ht => ⟨‖v‖, norm_pos_iff.2 hv,
      by rw [hΨ t ht, ContinuousLinearMap.id_apply, Complex.norm_mul_exp_arg_mul_I]⟩] at h1
    rw [sub_self, zero_div] at h1
    linarith
  have hunit : ∀ {w : ℂ}, w ≠ 0 → ‖((‖w‖⁻¹ : ℝ) • w : ℂ)‖ = 1 ∧ ∀ {Ξ : ℝ → ℂ →L[ℝ] ℂ},
      IsNondegenerateArc Ξ T → turns Ξ T ((‖w‖⁻¹ : ℝ) • w) = turns Ξ T w := fun hw =>
    ⟨norm_smul_inv_norm hw, fun hΞ => turns_smul hT hΞ.continuousOn (hΞ.ne_zero hw)
      (inv_ne_zero (norm_ne_zero_iff.2 hw))⟩
  rcases h.exists_turns_eq_or hT with ⟨k, v, hv, hk⟩ | ⟨k, hk⟩
  · have hw := h.ne_zero (ne_zero_of_norm_eq_one hv) T hT'
    rw [(h.conleyZehnderIndex_eq_two_mul_iff hT).2 ⟨v, hv, hk⟩, ← mul_neg,
      (h'.conleyZehnderIndex_eq_two_mul_iff hT).2 ⟨_, (hunit hw).1, by
        rw [(hunit hw).2 h', key (ne_zero_of_norm_eq_one hv), hk, Int.cast_neg]⟩]
  · rw [conleyZehnderIndex_eq_two_mul_add_one hk,
      conleyZehnderIndex_eq_two_mul_add_one (k := -k - 1) fun v hv => ?_]
    · ring
    have hw := h'.ne_zero (ne_zero_of_norm_eq_one hv) T hT'
    have e : Φ T (Ψ T v) = v := DFunLike.congr_fun (comp_eq_id_comm (hΨ T hT')) v
    have h1 := hk _ (hunit hw).1
    rw [(hunit hw).2 h] at h1
    rw [← e, key hw]
    push_cast
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

end Manifold3

end

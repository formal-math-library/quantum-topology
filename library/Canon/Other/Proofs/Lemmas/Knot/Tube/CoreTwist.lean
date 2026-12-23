import Canon.Other.Proofs.Lemmas.Knot.Tube.CoreStraightening

/-!
# Straightening a map of the solid torus near its core up to a twist

An injective map of the circle has degree `1` or `-1`. So a map of `S¹ × ℂ` which is injective near
the core, follows it and is fibrewise differentiable along it with injective differentials agrees
near the core with a compactly supported homeomorphism following a twist
`(z, w) ↦ (z ^ a, z ^ b σ w)`, where `a` is the degree along the core, `b` the turning of the
differentials and `σ` the identity or the conjugation.

## Main results

* `Canon.SolidTorus.eq_one_or_neg_one_of_injective_exp_mul_zpow`;
* `Canon.SolidTorus.exists_homeomorph_eq_near_core_twist`.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.SolidTorus

/-- An injective map of the circle has degree `1` or `-1`. -/
theorem eq_one_or_neg_one_of_injective_exp_mul_zpow (θ : C(Circle, ℝ)) {a : ℤ}
    (h : Injective fun z => Circle.exp (θ z) * z ^ a) : a = 1 ∨ a = -1 := by
  set L : ℝ → ℝ := fun t => θ (Circle.exp t) + a * t with hL
  have hLc : Continuous L := by fun_prop
  have hexp : ∀ t, Circle.exp (L t) = Circle.exp (θ (Circle.exp t)) * Circle.exp t ^ a := fun t => by
    rw [hL, Circle.exp_add, Circle.exp_intCast_mul]
  have heq : ∀ t t', Circle.exp (L t) = Circle.exp (L t') → Circle.exp t = Circle.exp t' :=
    fun t t' e => h (by simpa only [hexp] using e)
  have hfar : ∀ t t', t < t' → t' < t + 2 * Real.pi → Circle.exp t ≠ Circle.exp t' :=
    fun t t' h1 h2 e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have hm1 : (m : ℝ) < 0 := by
        by_contra hneg
        nlinarith [Real.pi_pos, not_lt.1 hneg]
      have hm2 : (-1 : ℝ) < m := by
        by_contra hneg
        nlinarith [Real.pi_pos, not_lt.1 hneg]
      norm_cast at hm1 hm2
      omega
  have hper : L (2 * Real.pi) = L 0 + a * (2 * Real.pi) := by
    simp only [hL, Circle.exp_two_pi, Circle.exp_zero]; ring
  by_contra hne
  rcases eq_or_ne a 0 with rfl | ha
  · -- a real function on the circle takes one value at two opposite points
    set g : ℝ → ℝ := fun t => L (t + Real.pi) - L t with hg
    have hgπ : g Real.pi = -g 0 := by
      simp only [hg, zero_add, ← two_mul, hper]; simp
    have hgc : Continuous g := (hLc.comp (continuous_add_const _)).sub hLc
    obtain ⟨t, -, ht⟩ : ∃ t ∈ uIcc (0 : ℝ) Real.pi, g t = 0 := by
      refine intermediate_value_uIcc hgc.continuousOn ?_
      rw [hgπ, mem_uIcc]
      rcases le_total (g 0) 0 with h0 | h0
      · exact .inl ⟨h0, neg_nonneg.2 h0⟩
      · exact .inr ⟨neg_nonpos.2 h0, h0⟩
    exact hfar t (t + Real.pi) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (heq _ _ (by rw [sub_eq_zero.1 ht]))
  · -- a further turn passes the starting point again
    obtain ⟨s, hs, hsa⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (0 < (s : ℝ) ∧ (s : ℝ) < a ∨
        (a : ℝ) < s ∧ (s : ℝ) < 0) := by
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · exact ⟨-1, .inr rfl, .inr ⟨by exact_mod_cast (show a < -1 by omega), by norm_num⟩⟩
      · exact ⟨1, .inl rfl, .inl ⟨by norm_num, by exact_mod_cast (show 1 < a by omega)⟩⟩
    have hmem : L 0 + s * (2 * Real.pi) ∈ L '' Ioo 0 (2 * Real.pi) := by
      rcases hsa with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact intermediate_value_Ioo Real.two_pi_pos.le hLc.continuousOn
          ⟨by nlinarith [Real.pi_pos], by rw [hper]; nlinarith [Real.pi_pos]⟩
      · exact intermediate_value_Ioo' Real.two_pi_pos.le hLc.continuousOn
          ⟨by rw [hper]; nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    obtain ⟨t, ht, htL⟩ := hmem
    refine hfar 0 t ht.1 (by linarith [ht.2]) (heq _ _ ?_)
    rw [htL, Circle.exp_add (L 0), Circle.exp_int_mul_two_pi, mul_one]

open Manifold.CollaredDisc in
/-- An injective linear map of the plane gives an injective map of directions. -/
theorem injective_direction_apply {A : ℂ →L[ℝ] ℂ} (hA : Injective A) :
    Injective fun u : Circle => direction (A u) := fun u v h => by
  have hne : ∀ x : Circle, A x ≠ 0 := fun x e =>
    Circle.coe_ne_zero x (hA (e.trans A.map_zero.symm))
  have e := congrArg (fun x : Circle => (x : ℂ)) h
  simp only [coe_direction (hne _)] at e
  rw [← map_smul, ← map_smul] at e
  have e' := congrArg norm (hA e)
  simp only [norm_smul, Circle.norm_coe, mul_one, norm_inv, norm_norm, inv_inj] at e'
  exact Subtype.ext (smul_right_injective ℂ (inv_ne_zero (norm_ne_zero_iff.2 (hne v)))
    (by simpa only [e'] using hA e))

open Manifold.CollaredDisc in
/-- A map of `S¹ × ℂ` that is injective near the core, follows it with degree `a` and has fibre
derivatives along it turning `d` times about it and `b` times round it agrees near the core with a
compactly supported homeomorphism following a twist, which keeps the radii. -/
theorem exists_homeomorph_eq_near_core_twist (G : C(Circle × ℂ, Circle × ℂ))
    (hG0 : ∀ z, (G (z, 0)).2 = 0) {ε : ℝ} (hε : 0 < ε)
    (hGinj : InjOn G {p | ‖p.2‖ ≤ ε}) (θ : C(Circle, ℝ)) {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hθ : ∀ z, (G (z, 0)).1 = Circle.exp (θ z) * z ^ a) {A : Circle → ℂ →L[ℝ] ℂ}
    (hA : Continuous A) (hAinj : ∀ z, Injective (A z))
    (hest : ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ z w w', ‖w‖ ≤ δ → ‖w'‖ ≤ δ →
      ‖(G (z, w)).2 - (G (z, w')).2 - A z (w - w')‖ ≤ c * ‖w - w'‖)
    (η : C(Circle × Circle, ℝ)) {b d : ℤ} (hd : d = 1 ∨ d = -1)
    (hη : ∀ z (u : Circle), direction (A z u) = Circle.exp (η (z, u)) * (z ^ b * u ^ d)) :
    ∃ (j r : Circle × ℂ ≃ₜ Circle × ℂ) (B δ : ℝ), 0 < δ ∧
      (∀ p : Circle × ℂ, B < ‖p.2‖ → r p = p) ∧
      (∀ z w, j (z, w) = (z ^ a, ((z ^ b : Circle) : ℂ) *
        (if d = 1 then w else starRingEnd ℂ w))) ∧
      ∀ z w, ‖w‖ ≤ δ → r (j (z, w)) = G (z, w) := by
  let σ : ℂ ≃ₗᵢ[ℝ] ℂ := if d = 1 then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE
  have hσ : ∀ w, σ w = if d = 1 then w else starRingEnd ℂ w := fun w => by
    by_cases h : d = 1 <;> simp [σ, h]
  have hσσ : ∀ w, σ (σ w) = w := fun w => by by_cases h : d = 1 <;> simp [σ, h]
  have hσu : ∀ u : Circle, σ u = ((u ^ d : Circle) : ℂ) := fun u => by
    rcases hd with rfl | rfl
    · simp [σ]
    · rw [zpow_neg_one, Circle.coe_inv_eq_conj, hσ, if_neg (by norm_num)]
  have haa : ∀ z : Circle, (z ^ a) ^ a = z := fun z => by rcases ha with rfl | rfl <;> simp
  have hdd : ∀ z : Circle, (z ^ d) ^ d = z := fun z => by rcases hd with rfl | rfl <;> simp
  have hcoe : ∀ n : ℤ, Continuous fun z : Circle => ((z ^ n : Circle) : ℂ) := fun n =>
    continuous_subtype_val.comp (continuous_zpow n)
  have hcoe' : ∀ n : ℤ, Continuous fun z : Circle => (((z ^ a) ^ n)⁻¹ : Circle).val := fun n =>
    continuous_subtype_val.comp ((continuous_zpow n).comp (continuous_zpow a)).inv
  let j : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := fun p => (p.1 ^ a, ((p.1 ^ b : Circle) : ℂ) * σ p.2)
      invFun := fun p => (p.1 ^ a, σ ((((p.1 ^ a) ^ b)⁻¹ : Circle) * p.2))
      left_inv := fun p => by
        refine Prod.ext (haa _) ?_
        show σ (_ * (_ * σ p.2)) = p.2
        rw [haa, Circle.coe_inv, inv_mul_cancel_left₀ (Circle.coe_ne_zero _), hσσ]
      right_inv := fun p => by
        refine Prod.ext (haa _) ?_
        show _ * σ (σ _) = p.2
        rw [hσσ, Circle.coe_inv, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
      continuous_toFun := ((continuous_zpow a).comp continuous_fst).prodMk
        ((hcoe b).fst'.mul (σ.continuous.comp continuous_snd))
      continuous_invFun := ((continuous_zpow a).comp continuous_fst).prodMk
        (σ.continuous.comp ((hcoe' b).fst'.mul continuous_snd)) }
  have hjn : ∀ p, ‖(j.symm p).2‖ = ‖p.2‖ := fun p =>
    (σ.norm_map _).trans (by rw [norm_mul, Circle.norm_coe, one_mul])
  have hj0 : ∀ z, j.symm (z, 0) = (z ^ a, 0) := fun z =>
    Prod.ext rfl ((congrArg σ (mul_zero _)).trans (map_zero σ))
  let G₂ : C(Circle × ℂ, Circle × ℂ) := G.comp (j.symm : C(Circle × ℂ, Circle × ℂ))
  let A₂ : Circle → ℂ →L[ℝ] ℂ := fun y => (A (y ^ a)).comp
    (σ.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.mul ℝ ℂ ((((y ^ a) ^ b)⁻¹ : Circle) : ℂ)))
  have hA₂ : ∀ y v, A₂ y v = A (y ^ a) (σ ((((y ^ a) ^ b)⁻¹ : Circle) * v)) := fun _ _ => rfl
  obtain ⟨r, B, δ, hδ, hr, hrG⟩ := exists_homeomorph_eq_near_core G₂
    (fun z => by show (G (j.symm (z, 0))).2 = 0; rw [hj0]; exact hG0 _) hε
    (fun p hp q hq e => j.symm.injective (hGinj (show ‖(j.symm p).2‖ ≤ ε by rw [hjn]; exact hp)
      (show ‖(j.symm q).2‖ ≤ ε by rw [hjn]; exact hq) e))
    ⟨fun z => θ (z ^ a), by fun_prop⟩
    (fun z => by show (G (j.symm (z, 0))).1 = _; rw [hj0, hθ, haa]; rfl)
    (A := A₂) (by fun_prop)
    (fun y v v' e => mul_left_cancel₀ (Circle.coe_ne_zero _) (σ.injective (hAinj _ e)))
    (fun c hc => by
      obtain ⟨δ, hδ, h⟩ := hest c hc
      refine ⟨δ, hδ, fun z w w' hw hw' => ?_⟩
      have h1 := h (z ^ a) (σ ((((z ^ a) ^ b)⁻¹ : Circle) * w))
        (σ ((((z ^ a) ^ b)⁻¹ : Circle) * w'))
        (by rw [σ.norm_map, norm_mul, Circle.norm_coe, one_mul]; exact hw)
        (by rw [σ.norm_map, norm_mul, Circle.norm_coe, one_mul]; exact hw')
      rw [← map_sub σ, σ.norm_map, ← mul_sub, norm_mul, Circle.norm_coe, one_mul] at h1
      rw [hA₂]
      exact h1)
    ⟨fun p => η (p.1 ^ a, (((p.1 ^ a) ^ b)⁻¹ * p.2) ^ d), by fun_prop⟩
    (fun z u => by
      rw [hA₂, ← Circle.coe_mul, hσu, hη, hdd, mul_inv_cancel_left]
      rfl)
  refine ⟨j, r, B, δ, hδ, hr, fun z w => ?_, fun z w hw => ?_⟩
  · show (z ^ a, ((z ^ b : Circle) : ℂ) * σ w) = _
    rw [hσ]
  · have hn : ‖(j (z, w)).2‖ = ‖w‖ := by
      show ‖((z ^ b : Circle) : ℂ) * σ w‖ = ‖w‖
      rw [norm_mul, Circle.norm_coe, one_mul, σ.norm_map]
    have h := hrG (j (z, w)).1 (j (z, w)).2 (hn.trans_le hw)
    rw [Prod.eta] at h
    rw [h]
    exact congrArg G (j.symm_apply_apply _)

end Canon.SolidTorus

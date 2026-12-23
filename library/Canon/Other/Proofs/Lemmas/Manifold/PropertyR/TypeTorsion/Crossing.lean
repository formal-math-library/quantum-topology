import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion

/-!
# Rows from signed crossings

If a periodic path crosses surfaces, each given as the zero set of a function on an open set, at
finitely many parameters in a period, then the monodromy of the gauges that count crossings is
the sum of the signs of the crossings, surface by surface.

## Main results

* `Canon.LocalGauges.monodromy_crossingGauges`
-/

noncomputable section

open Topology Filter Set

namespace Canon.LocalGauges

variable {Y : Type*} [TopologicalSpace Y] {T : Type*} [DecidableEq T] {U : T → Set Y}
  {d : T → Y → ℝ}

/-- The monodromy of crossings along a periodic path is the sum over the crossings in a period of
their signs, each at the surface crossed. -/
theorem monodromy_crossingGauges (hU : ∀ t, IsOpen (U t)) (hd : ∀ t, ContinuousOn (d t) (U t))
    (hcl : IsClosed (⋃ t, U t ∩ d t ⁻¹' {0}))
    (hsep : ∀ t t', ∀ y ∈ U t, y ∈ U t' → d t' y = 0 → t = t')
    (γ : C(ℝ, Y)) (hγ : Function.Periodic γ (2 * Real.pi)) {θ₀ : ℝ} {C : Finset ℝ}
    (hC : ∀ c ∈ C, c ∈ Ioo θ₀ (θ₀ + 2 * Real.pi)) (F : ℝ → T) (ε : ℝ → ℤˣ)
    (hmem : ∀ c ∈ C, γ c ∈ U (F c))
    (hbefore : ∀ c ∈ C, ∀ᶠ θ in 𝓝[<] c, ((ε c : ℤ) : ℝ) * d (F c) (γ θ) < 0)
    (hafter : ∀ c ∈ C, ∀ᶠ θ in 𝓝[>] c, 0 < ((ε c : ℤ) : ℝ) * d (F c) (γ θ))
    (hoff : ∀ θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi), θ ∉ C → γ θ ∉ ⋃ t, U t ∩ d t ⁻¹' {0}) :
    (crossingGauges hU hd hcl hsep).monodromy γ =
      Multiplicative.ofAdd (∑ c ∈ C, Pi.single (F c) (ε c : ℤ)) := by
  classical
  set L := crossingGauges hU hd hcl hsep
  obtain ⟨H, hH⟩ := exists_potential_path (L := L) γ
  -- the crossings passed: a crossing counts from the side where its function is positive
  let passed : ℝ → ℝ → Prop := fun c θ => c < θ ∨ (c = θ ∧ ε c = -1)
  let N : ℝ → T → ℤ := fun θ => ∑ c ∈ C, if passed c θ then Pi.single (F c) (ε c : ℤ) else 0
  let G : ℝ → Multiplicative (T → ℤ) := fun θ => H θ * (Multiplicative.ofAdd (N θ))⁻¹
  have hstable : ∀ c θ, c ≠ θ → ∀ᶠ z in 𝓝 θ, (passed c z ↔ passed c θ) := fun c θ h => by
    rcases lt_or_gt_of_ne h with h | h
    · filter_upwards [eventually_gt_nhds h] with z hz
      simp [passed, h, hz]
    · filter_upwards [eventually_lt_nhds h] with z hz
      simp [passed, h.not_gt, hz.not_gt, h.ne', hz.ne']
  have hloc : ∀ θ ∈ Icc θ₀ (θ₀ + 2 * Real.pi), ∀ᶠ z in 𝓝 θ, G z = G θ := by
    intro θ hθ
    by_cases hθC : θ ∈ C
    · have hne : ∀ᶠ z in 𝓝 θ, ∀ c ∈ C.erase θ, (passed c z ↔ passed c θ) :=
        (C.erase θ).finite_toSet.eventually_all.2 fun c hc =>
          hstable c θ (Finset.ne_of_mem_erase hc)
      have h0 : d (F θ) (γ θ) = 0 := by
        have hc : ContinuousAt (fun z => ((ε θ : ℤ) : ℝ) * d (F θ) (γ z)) θ :=
          continuousAt_const.mul (((hd _).continuousAt ((hU _).mem_nhds (hmem θ hθC))).comp
            γ.continuous.continuousAt)
        have h1 := le_of_tendsto (hc.mono_left nhdsWithin_le_nhds)
          ((hbefore θ hθC).mono fun _ h => h.le)
        have h2 := ge_of_tendsto (hc.mono_left nhdsWithin_le_nhds)
          ((hafter θ hθC).mono fun _ h => h.le)
        rcases Int.units_eq_one_or (ε θ) with e | e <;> simp [e] at h1 h2 <;> linarith
      have hL := hH (some (F θ)) θ (hmem θ hθC)
      rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup] at hne hL ⊢
      have hkey : ∀ z, (∀ c ∈ C.erase θ, (passed c z ↔ passed c θ)) →
          H z * (L.gauge (some (F θ)) (γ z))⁻¹ = H θ * (L.gauge (some (F θ)) (γ θ))⁻¹ →
          (if 0 < d (F θ) (γ z) then (1 : ℤ) else 0) = (if passed θ z then (ε θ : ℤ) else 0) -
            (if passed θ θ then (ε θ : ℤ) else 0) → G z = G θ := fun z hn hl hj => by
        have hN : N z = N θ + Pi.single (F θ) (if 0 < d (F θ) (γ z) then (1 : ℤ) else 0) := by
          simp only [N, ← Finset.add_sum_erase C _ hθC]
          have he : ∀ c ∈ C.erase θ,
              (if passed c z then Pi.single (F c) (ε c : ℤ) else (0 : T → ℤ)) =
                if passed c θ then Pi.single (F c) (ε c : ℤ) else 0 := fun c hc => by
            simp only [hn c hc]
          rw [Finset.sum_congr rfl he, hj]
          split_ifs <;> simp [sub_eq_add_neg, Pi.single_neg, add_comm]
        simp only [L, crossingGauges, h0, lt_irrefl, if_false, Pi.single_zero, ofAdd_zero,
          inv_one, mul_one, mul_inv_eq_iff_eq_mul] at hl
        simp only [G, hl, hN, ofAdd_add]
        rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · filter_upwards [hne.1.1, hL.1.1, hbefore θ hθC, self_mem_nhdsWithin] with z hn hl hb hz
        have hz' : z < θ := hz
        refine hkey z hn hl ?_
        rcases Int.units_eq_one_or (ε θ) with e | e <;>
          simp [passed, e, hz'.ne', hz'.not_gt] at hb ⊢
        · exact hb.le
        · simp [hb]
      · filter_upwards [hne.1.2, hL.1.2, hafter θ hθC, self_mem_nhdsWithin] with z hn hl hb hz
        have hz' : θ < z := hz
        refine hkey z hn hl ?_
        rcases Int.units_eq_one_or (ε θ) with e | e <;> simp [passed, e, hz'] at hb ⊢
        · simp [hb]
        · exact hb.le
      · exact eventually_pure.2 rfl
    · have hne : ∀ᶠ z in 𝓝 θ, ∀ c ∈ C, (passed c z ↔ passed c θ) :=
        C.finite_toSet.eventually_all.2 fun c hc => hstable c θ fun e => hθC (e ▸ hc)
      filter_upwards [hne, hH none θ (hoff θ hθ hθC)] with z hn hl
      have hN : N z = N θ := Finset.sum_congr rfl fun c hc => by simp only [hn c hc]
      simp only [L, crossingGauges, comap, Pi.one_apply, inv_one, mul_one] at hl
      simp only [G, hN, hl]
  have hends : G (θ₀ + 2 * Real.pi) = G θ₀ := by
    have hI : θ₀ ≤ θ₀ + 2 * Real.pi := by linarith [Real.pi_pos]
    have : PreconnectedSpace (Icc θ₀ (θ₀ + 2 * Real.pi)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    exact ((IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      continuous_subtype_val.continuousAt.eventually (hloc z z.2) :
        IsLocallyConstant fun z : Icc θ₀ (θ₀ + 2 * Real.pi) => G z).apply_eq_of_preconnectedSpace
      ⟨_, right_mem_Icc.2 hI⟩ ⟨_, left_mem_Icc.2 hI⟩
  have hN0 : N θ₀ = 0 := Finset.sum_eq_zero fun c hc =>
    if_neg fun h => (hC c hc).1.not_ge (h.elim le_of_lt fun h => h.1.le)
  have hN1 : N (θ₀ + 2 * Real.pi) = ∑ c ∈ C, Pi.single (F c) (ε c : ℤ) :=
    Finset.sum_congr rfl fun c hc => if_pos (.inl (hC c hc).2)
  let S : C(ℝ, ℝ) := ⟨(· + 2 * Real.pi), by fun_prop⟩
  have htr := IsPotential.translate hH S (ContinuousMap.ext hγ) θ₀ 0
  simp only [S, ContinuousMap.coe_mk, zero_add] at htr
  rw [monodromy_eq hH, ← htr, ← hN1]
  have := hends
  simp only [G, hN0, ofAdd_zero, inv_one, mul_one, mul_inv_eq_iff_eq_mul] at this
  rw [this, mul_comm (H θ₀), mul_inv_cancel_right]

end Canon.LocalGauges

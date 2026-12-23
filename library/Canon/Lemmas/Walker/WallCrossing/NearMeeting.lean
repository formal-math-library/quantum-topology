/-
The solutions of the equation near an abelian meeting are meetings.
-/
import Canon.Lemmas.Walker.WallCrossing.LocalSign

/-!
# Solutions of the equation near an abelian meeting

The equation `wallEquation` for the meetings of a twisted handlebody and another one has three
unknowns too many: they move the letters of one handle.  At a solution near an abelian
representation, at which the commutator of that handle has moved, these unknowns vanish, so that the
solution is a meeting.

## Main result

* `ComparisonTheorems.Walker.eventually_eq_of_wallEquation`
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign Filter Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {a b : Fin g → Γ}

/-- The twists of a smooth family of representations depend continuously on the time and the
coordinates. -/
theorem continuous_handleTwist_nearRep (hab : IsStandardGenerators a b) (i : Fin g)
    (x₁ : FreeGroupBasis (Fin g) G₁)
    {f₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f₁ σ γ).1 p q)
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) :
    Continuous fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) =>
      handleTwist hab i z.1 (f₁ (nearRep x₁ σ₀ (firstSide g z.2))) γ := by
  obtain ⟨k, δ, P, hP, hPt⟩ := isSmoothFamily_handleTwist hab i γ
  refine continuous_induced_rng.2 (continuous_matrix fun j k => ?_)
  have h : Continuous fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) => fun j k => (handleTwist hab i z.1
      (f₁ (nearRep x₁ σ₀ (firstSide g z.2))) γ).1 j k := by
    simp only [← hPt]
    exact hP.continuous.comp (continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun j =>
      continuous_pi fun k => ((contDiff_map_lift_genFamily hf₁ x₁ (fun j => σ₀ (x₁ j)) (δ i) j
        k).continuous.comp (firstSide g).continuous_of_finiteDimensional).comp continuous_snd))
  exact (continuous_apply_apply j k).comp h

/-- The trace in the condition under which the letters of a handle do not move, in terms of the
entries of a letter and of the commutator. -/
theorem re_trace_mul_su2Mat_mul_inv_sub_one (A c : specialUnitaryGroup (Fin 2) ℂ) (v : ℂ) :
    (A.1 * su2Mat 0 v.re v.im * (c⁻¹.1 - 1)).trace.re =
      -2 * (star v * ((c⁻¹.1 0 0 - 1) * A.1 0 1 + c⁻¹.1 0 1 * star (A.1 0 0))).re := by
  have h1 : (A.1 * su2Mat 0 v.re v.im * (c⁻¹.1 - 1)).trace =
      (su2Mat 0 v.re v.im * (c⁻¹ * A).1).trace - (su2Mat 0 v.re v.im * A.1).trace := by
    rw [mul_sub, mul_one, trace_sub, trace_mul_comm (A.1 * _), trace_mul_comm A.1,
      Matrix.trace_mul_comm _ (c⁻¹ * A).1, Submonoid.coe_mul, Matrix.mul_assoc]
  obtain ⟨h11, h10, -⟩ := su2_normal_form A
  rw [h1, Complex.sub_re, re_trace_su2Mat_mul, re_trace_su2Mat_mul, Submonoid.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two, h11]
  simp
  ring

/-- **The solutions of the equation are meetings**: let `ε • ψ ε` be solutions at the times `t ε`,
and let the commutator of the handle have, to first order, the upper right entry `ε s` with `s > 0`.
Then no letter moves, so that these are common values of the twisted map and `f₂`. -/
theorem eventually_eq_of_wallEquation (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {f₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f₂ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f₁ σ γ).1 p q)
    (hf₂ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (f₂ τ γ).1 p q)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    {χ : Γ →* Circle} (h₁ : f₁ σ₀ = abelianRep χ) (h₂ : f₂ τ₀ = abelianRep χ)
    (hχ : (χ (standardTuple a b (i, q)) : ℂ).im ≠ 0) {t : ℝ → ℝ} {t₀ : ℝ}
    (ht : Tendsto t (𝓝[>] 0) (𝓝 t₀)) {ψ : ℝ → Slot g ⊕ Fin 3 → ℝ} {y : Slot g ⊕ Fin 3 → ℝ}
    (hψ : Tendsto ψ (𝓝[>] 0) (𝓝 y)) {s : ℝ} (hs : 0 < s)
    (hy : fderiv ℝ (fun x => (f₁ (nearRep x₁ σ₀ (firstSide g x))
      (handle (standardTuple a b) i)).1 0 1) 0 y = s)
    (hz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), wallEquation hab i q (star (χ (standardTuple a b (i, q)) : ℂ))
      (fun ξ => f₁ (nearRep x₁ σ₀ ξ)) (fun ξ => f₂ (nearRep x₂ τ₀ ξ)) (t ε) (ε • ψ ε) = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let ρ := f₂ (nearRep x₂ τ₀ (secondSide g (ε • ψ ε)))
      let A := ρ (standardTuple a b (i, q))
      let B := ρ (standardTuple a b (i, 1 - q))
      let v := star (χ (standardTuple a b (i, q)) : ℂ)
      movePart g (ε • ψ ε) = 0 ∧
        handleTwist hab i (t ε) (f₁ (nearRep x₁ σ₀ (firstSide g (ε • ψ ε)))) = ρ ∧
          0 < ((f₁ (nearRep x₁ σ₀ (firstSide g (ε • ψ ε)))
            (handle (standardTuple a b) i)).1 0 1).re ∧ 0 < (-1) ^ (q : ℕ) *
              (A.1 * su2Mat 0 v.re v.im * ((A * B * A⁻¹ * B⁻¹)⁻¹.1 - 1)).trace.re := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hX : Tendsto (fun ε => ε • ψ ε) (𝓝[>] 0) (𝓝 0) := by simpa using hε.smul hψ
  have n₁ : nearRep x₁ σ₀ 0 = σ₀ := x₁.ext_hom _ _ fun i => by simp [nearRep, genFamily_zero]
  have n₂ : nearRep x₂ τ₀ 0 = τ₀ := x₂.ext_hom _ _ fun i => by simp [nearRep, genFamily_zero]
  set v : ℂ := star (χ (standardTuple a b (i, q)) : ℂ) with hv
  set P : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ := fun ε =>
    handleTwist hab i (t ε) (f₁ (nearRep x₁ σ₀ (firstSide g (ε • ψ ε)))) with hPdef
  set R : ℝ → Γ →* specialUnitaryGroup (Fin 2) ℂ := fun ε =>
    f₂ (nearRep x₂ τ₀ (secondSide g (ε • ψ ε))) with hRdef
  have hP : ∀ γ, Tendsto (fun ε => P ε γ) (𝓝[>] 0) (𝓝 (abelianRep χ γ)) := fun γ => by
    have h := ((continuous_handleTwist_nearRep hab i x₁ hf₁ σ₀ γ).tendsto (t₀, 0)).comp
      (ht.prodMk_nhds hX)
    rwa [map_zero, n₁, h₁, handleTwist_of_not_isIrreducible hab i t₀
      (not_isIrreducible_abelianRep χ)] at h
  have hR : ∀ γ, Tendsto (fun ε => R ε γ) (𝓝[>] 0) (𝓝 (abelianRep χ γ)) := fun γ => by
    have h : Continuous fun x => f₂ (nearRep x₂ τ₀ (secondSide g x)) γ :=
      continuous_induced_rng.2 (continuous_matrix fun j k => (contDiff_map_lift_genFamily hf₂ x₂
        (fun j => τ₀ (x₂ j)) γ j k).continuous.comp (secondSide g).continuous_of_finiteDimensional)
    have h := (h.tendsto 0).comp hX
    rwa [map_zero, n₂, h₂] at h
  have hM : ∀ p, Tendsto (fun ε => letterMove i q v (movePart g (ε • ψ ε)) p) (𝓝[>] 0) (𝓝 1) :=
    fun p => by
      have h : Continuous fun x => letterMove i q v (movePart g x) p :=
        continuous_induced_rng.2 (continuous_matrix fun j k => (contDiff_letterMove i q v p j
          k).continuous.comp (movePart g).continuous_of_finiteDimensional)
      have h := (h.tendsto 0).comp hX
      rwa [map_zero, letterMove_zero] at h
  have hjk : ∀ j k, Continuous fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 j k := fun j k =>
    (continuous_apply_apply j k).comp continuous_subtype_val
  have hre : Continuous fun A : specialUnitaryGroup (Fin 2) ℂ => (A.1 0 0).re :=
    Complex.continuous_re.comp (hjk 0 0)
  -- the letters agree
  have h1 : ∀ p, ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε (standardTuple a b p) *
      letterMove i q v (movePart g (ε • ψ ε)) p = R ε (standardTuple a b p) := fun p => by
    have h2 := ((hP (standardTuple a b p)).mul (hM p)).mul
      ((continuous_inv_su2.tendsto _).comp (hR (standardTuple a b p)))
    rw [mul_one, mul_inv_cancel] at h2
    have h3 := (hre.tendsto 1).comp h2
    have h4 : 0 < ((1 : specialUnitaryGroup (Fin 2) ℂ).1 0 0).re := by simp
    filter_upwards [hz, h3.eventually (lt_mem_nhds h4)] with ε h5 h6
    exact mul_inv_eq_one.1 (eq_one_of_su2CoordLin_eq_zero (fun l => congrFun h5 (Sum.inl (p, l)))
      h6)
  -- the commutator of the handle
  have hχC : abelianRep χ (handle (standardTuple a b) i) = 1 := by
    have h : χ (handle (standardTuple a b) i) = 1 := by simp [handle]
    rw [abelianRep, MonoidHom.comp_apply, h, map_one]
  have hC : ∀ j k, Tendsto (fun ε : ℝ => ε⁻¹ • ((f₁ (nearRep x₁ σ₀ (firstSide g (ε • ψ ε)))
      (handle (standardTuple a b) i)).1 j k - (1 : Matrix (Fin 2) (Fin 2) ℂ) j k)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun x => (f₁ (nearRep x₁ σ₀ (firstSide g x))
        (handle (standardTuple a b) i)).1 j k) 0 y)) := fun j k => by
    have h2 : DifferentiableAt ℝ (fun x => (f₁ (nearRep x₁ σ₀ (firstSide g x))
        (handle (standardTuple a b) i)).1 j k) 0 :=
      (((contDiff_map_lift_genFamily hf₁ x₁ (fun j => σ₀ (x₁ j)) _ j k).comp
        (firstSide g).toContinuousLinearMap.contDiff).contDiffAt).differentiableAt (by simp)
    have h3 := (hasFDerivWithinAt_univ.2 h2.hasFDerivAt).lim (c := fun ε : ℝ => ε⁻¹)
      (d := fun ε => ε • ψ ε) (v := y) hX (Eventually.of_forall fun _ => Set.mem_univ _)
      (hψ.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul]))
    simpa only [zero_add, map_zero, n₁, h₁, hχC, OneMemClass.coe_one] using h3
  have hhandle : ∀ ε, handle (P ε ∘ standardTuple a b) i =
      f₁ (nearRep x₁ σ₀ (firstSide g (ε • ψ ε))) (handle (standardTuple a b) i) := fun ε => by
    rw [map_handle, hPdef, handleTwist_comp, handle_handleMove (commute_twistPower _ _)]
  have hW : Tendsto (fun ε : ℝ => ε⁻¹ * ((-1) ^ (q : ℕ) * ((P ε (standardTuple a b (i, q))).1 *
      su2Mat 0 v.re v.im * ((P ε (standardTuple a b (i, q)) * P ε (standardTuple a b (i, 1 - q)) *
        (P ε (standardTuple a b (i, q)))⁻¹ * (P ε (standardTuple a b (i, 1 - q)))⁻¹)⁻¹.1 -
          1)).trace.re)) (𝓝[>] 0) (𝓝 (2 * s)) := by
    have hA : ∀ j k, Tendsto (fun ε => (P ε (standardTuple a b (i, q))).1 j k) (𝓝[>] 0)
        (𝓝 ((abelianRep χ (standardTuple a b (i, q))).1 j k)) := fun j k =>
      ((hjk j k).tendsto _).comp (hP (standardTuple a b (i, q)))
    have hA0 := hA 0 0
    have hA1 := hA 0 1
    have hχ' : (abelianRep χ (standardTuple a b (i, q))).1 0 0 = χ (standardTuple a b (i, q)) ∧
        (abelianRep χ (standardTuple a b (i, q))).1 0 1 = 0 := by
      simp [abelianRep, Gauge.coe_torusSU2]
    rw [hχ'.1] at hA0
    rw [hχ'.2] at hA1
    have hC0 := hC 0 0
    have hC1 := hC 0 1
    rw [hy] at hC1
    have hcomm := fun ε => commutator_letters (P ε ∘ standardTuple a b) i q
    simp only [hhandle, Function.comp_apply] at hcomm
    simp only [re_trace_mul_su2Mat_mul_inv_sub_one, hcomm]
    have hvv : star v * star (χ (standardTuple a b (i, q)) : ℂ) = 1 := by
      rw [hv, star_star]
      exact (Complex.mul_conj _).trans (by rw [Circle.normSq_coe, Complex.ofReal_one])
    obtain rfl | rfl : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    · have h2 := ((Complex.continuous_re.tendsto _).comp (((hC1.mul
        ((continuous_star.tendsto _).comp hA0)).sub (((continuous_star.tendsto _).comp hC0).mul
          hA1)).const_mul (star v))).const_mul 2
      rw [mul_zero, sub_zero, mul_left_comm, hvv, mul_one, Complex.ofReal_re] at h2
      refine h2.congr fun ε => ?_
      simp only [Function.comp_apply]
      generalize f₁ (nearRep x₁ σ₀ (firstSide g (ε • ψ ε))) (handle (standardTuple a b) i) = κ
      generalize P ε (standardTuple a b (i, 0)) = A
      obtain ⟨h11, h10, -⟩ := su2_normal_form κ
      simp [SU2Rep.coe_inv, star_apply, h10]
      ring
    · have h2 := ((Complex.continuous_re.tendsto _).comp (((hC1.mul
        ((continuous_star.tendsto _).comp hA0)).add (hC0.mul hA1)).const_mul (star v))).const_mul 2
      rw [mul_zero, add_zero, mul_left_comm, hvv, mul_one, Complex.ofReal_re] at h2
      refine h2.congr fun ε => ?_
      simp only [Function.comp_apply]
      generalize f₁ (nearRep x₁ σ₀ (firstSide g (ε • ψ ε))) (handle (standardTuple a b) i) = κ
      generalize P ε (standardTuple a b (i, 1)) = A
      simp
      ring
  have hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((P ε (standardTuple a b (i, q))).1 0 0).im ≠ 0 := by
    have h2 := ((Complex.continuous_im.comp (hjk 0 0)).tendsto _).comp
      (hP (standardTuple a b (i, q)))
    refine h2.eventually_ne ?_
    simpa [abelianRep, Gauge.coe_torusSU2] using hχ
  have hC1 := (Complex.continuous_re.tendsto _).comp (hC 0 1)
  rw [hy, Complex.ofReal_re] at hC1
  filter_upwards [eventually_all.2 h1, hA, hC1.eventually (lt_mem_nhds hs),
    hW.eventually (lt_mem_nhds (mul_pos two_pos hs)), self_mem_nhdsWithin] with ε h2 h3 h4 h5 hε
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  have h6 := (mul_pos_iff_of_pos_left hε').1 h5
  have h7 : (P ε ∘ standardTuple a b) * letterMove i q v (movePart g (ε • ψ ε)) =
      R ε ∘ standardTuple a b := funext h2
  have h8 : movePart g (ε • ψ ε) = 0 := by
    refine eq_zero_of_relator_eq (x := P ε ∘ standardTuple a b) h3 (fun h => ?_)
      (by rw [h7, hab.relator_comp_eq_one, hab.relator_comp_eq_one])
    simp only [Function.comp_apply] at h
    rw [h] at h6
    simp at h6
  rw [h8, letterMove_zero, mul_one] at h7
  have h9 : P ε = R ε := hab.hom_ext_tuple h7
  refine ⟨h8, h9, ?_, ?_⟩
  · rw [Function.comp_apply, Complex.smul_re, smul_eq_mul, mul_pos_iff_of_pos_left hε'] at h4
    simpa using h4
  · rw [h9] at h6
    exact h6

end ComparisonTheorems.Walker

end

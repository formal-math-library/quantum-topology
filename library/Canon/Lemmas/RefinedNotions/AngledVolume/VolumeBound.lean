import Canon.Lemmas.RefinedNotions.AngledVolume.LaplaceBound

/-!
# The volume of fully balanced shapes is at most the rate of the partition values

## Main results

* `RefinedNotions.AngledVolume.shapeVolume_le`
-/

noncomputable section

open Complex Filter Finset MeasureTheory QuantumTeichmuller OrderedTriangulation Topology
open Hyperbolic (lobachevsky)
open scoped Real

namespace RefinedNotions.AngledVolume

variable {X : OrderedTriangulation}

/-- The slope as a linear form of the direction. -/
def slopeForm (α : X.Shape) : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun := shapeSlope α
  map_add' β γ := by
    rw [shapeSlope, shapeSlope, shapeSlope, ← mul_add, ← sum_add_distrib]
    refine congrArg (π / 4 * ·) (sum_congr rfl fun t _ => ?_)
    simp only [Pi.add_apply]
    ring
  map_smul' r β := by
    rw [shapeSlope, shapeSlope, RingHom.id_apply, smul_eq_mul, mul_left_comm, mul_sum univ _ r]
    refine congrArg (π / 4 * ·) (sum_congr rfl fun t _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The slope of a moved shape. -/
theorem shapeSlope_lineShape (α : X.Shape) (u v : (X.Tet → ℝ) × (X.Tet → ℝ))
    (hu : ((1 : ℝ) : ℂ) ∈ lineStrip α (direction X u)) :
    shapeSlope (lineShape α u 1 hu) (direction X v) =
      shapeSlope α (direction X v) + (4 * π)⁻¹ * signedPairing X u v := by
  have hπ := Real.pi_ne_zero
  rw [shapeSlope, shapeSlope, signedPairing_apply, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [lineShape, direction, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val]
  field_simp
  ring

/-- Nearby shapes have nearby volumes. -/
theorem exists_forall_shapeVolume_gt (α : X.Shape) {η : ℝ} (hη : 0 < η)
    (u : (X.Tet → ℝ) × (X.Tet → ℝ)) : ∃ r > 0, ∀ s : ℝ, |s| ≤ r →
      ∃ hu : ((1 : ℝ) : ℂ) ∈ lineStrip α (direction X (s • u)),
        shapeVolume α - η < shapeVolume (lineShape α (s • u) 1 hu) := by
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ t j, 0 < α.angle t j + s * direction X u t j := by
    refine eventually_all.2 fun t => eventually_all.2 fun j => ?_
    have hc : Continuous fun s : ℝ => α.angle t j + s * direction X u t j := by fun_prop
    exact (hc.tendsto 0).eventually_const_lt (by simpa using α.angle_pos t j)
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, shapeVolume α - η <
      ∑ t, ∑ j, lobachevsky (α.angle t j + s * direction X u t j) := by
    have hl := Hyperbolic.lobachevsky_continuous
    have hc : Continuous fun s : ℝ =>
        ∑ t, ∑ j, lobachevsky (α.angle t j + s * direction X u t j) := by fun_prop
    refine (hc.tendsto 0).eventually_const_lt ?_
    simpa [shapeVolume] using hη
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨r / 2, half_pos hr, fun s hs => ?_⟩
  obtain ⟨h3, h4⟩ := h (show dist s 0 < r by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
  refine ⟨fun t j => ?_, ?_⟩
  · simpa using h3 t j
  · simpa [shapeVolume, lineShape] using h4

/-- The direction between two fully balanced shapes. -/
theorem exists_direction_eq {α γ : X.Shape} (hα : α.IsFullyBalanced) (hγ : γ.IsFullyBalanced) :
    ∃ v ∈ balancedDirections X, direction X v = γ.angle - α.angle := by
  have h1 : direction X (fun t => γ.angle t 0 - α.angle t 0, fun t => γ.angle t 2 - α.angle t 2) =
      γ.angle - α.angle := by
    funext t j
    have h2 := α.sum_angle t
    have h3 := γ.sum_angle t
    rw [Fin.sum_univ_three] at h2 h3
    fin_cases j <;> simp [direction]
    linarith
  refine ⟨_, ?_, h1⟩
  have h2 : ∀ δ : X.Shape, δ.IsFullyBalanced → edgeSum X δ.angle = fun _ => 2 * π := fun δ hδ =>
    funext fun e => by rw [edgeSum_apply, ← (hδ e).2, Shape.weight]
  rw [balancedDirections, LinearMap.mem_ker, LinearMap.comp_apply, h1, map_sub, h2 γ hγ, h2 α hα,
    sub_self]

variable {J : ℝ → ℝ → ℂ} {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ} {p : MvPolynomial (X.Tet × Fin 3) ℝ}

/-- **The volume of a fully balanced shape is at most the rate of the partition values.** -/
theorem shapeVolume_le (hX : X.IsNondegenerate)
    (hJ : ∀ ħ > 0, Continuous (J ħ) ∧ ∀ x, J ħ (-x) = J ħ x)
    (hJ0 : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), J ħ 0 ≠ 0) {W : ℝ}
    (hW : Tendsto (fun ħ : ℝ => 2 * π * ħ * Real.log ‖J ħ 0‖) (𝓝[>] 0) (𝓝 (-W)))
    (hp : p.totalDegree ≤ 2) (h : HasLaplaceValues X J l p) {γ γ' : X.Shape}
    (hγ : γ.IsFullyBalanced) (hγ' : γ'.IsFullyBalanced) (hl : l γ.angle ≠ l γ'.angle) {α : X.Shape}
    (hα : α.IsFullyBalanced) : shapeVolume α ≤ W := by
  refine le_of_forall_pos_le_add fun η₀ hη₀ => ?_
  have hN : Nonempty X.Tet := by
    by_contra hN
    rw [not_nonempty_iff] at hN
    exact hl (congrArg l (Subsingleton.elim _ _))
  obtain ⟨c, A, S, hAS⟩ := exists_quadratic p hp
  obtain ⟨v₁, hv₁, hv₁'⟩ := exists_direction_eq hγ hγ'
  obtain ⟨u, hu, v, hv, huv⟩ := exists_signedPairing_ne_zero hγ
  let T := balancedDirections X
  let D : T →ₗ[ℝ] X.Tet → Fin 3 → ℝ := direction X ∘ₗ T.subtype
  let F : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] X.Tet × Fin 3 → ℝ :=
    LinearMap.pi fun s => LinearMap.proj s.2 ∘ₗ LinearMap.proj s.1
  let A' : T →ₗ[ℝ] ℝ := slopeForm α ∘ₗ D +
    (A ∘ₗ F ∘ₗ D + (S (F α.angle) ∘ₗ F ∘ₗ D + S.flip (F α.angle) ∘ₗ F ∘ₗ D))
  let M : T →ₗ[ℝ] T →ₗ[ℝ] ℝ := (4 * π)⁻¹ • (signedPairing X).domRestrict₁₂ T T +
    (S.compl₁₂ (F ∘ₗ D) (F ∘ₗ D) + S.flip.compl₁₂ (F ∘ₗ D) (F ∘ₗ D))
  have hM : M ⟨u, hu⟩ ⟨v, hv⟩ ≠ M ⟨v, hv⟩ ⟨u, hu⟩ := fun e => by
    have h1 : (4 * π)⁻¹ * signedPairing X u v + (S (F (direction X u)) (F (direction X v)) +
        S (F (direction X v)) (F (direction X u))) = (4 * π)⁻¹ * signedPairing X v u +
        (S (F (direction X v)) (F (direction X u)) +
        S (F (direction X u)) (F (direction X v))) := e
    have h2 : signedPairing X v u = -signedPairing X u v := by
      rw [signedPairing_apply, signedPairing_apply, ← sum_neg_distrib]
      exact sum_congr rfl fun t _ => by ring
    have h3 : (4 * π)⁻¹ * signedPairing X u v = 0 := by
      rw [h2] at h1
      linarith
    exact huv ((mul_eq_zero.1 h3).resolve_left (by positivity))
  let U : Set T := {u | ∃ hu : ((1 : ℝ) : ℂ) ∈ lineStrip α (direction X u),
    shapeVolume α - η₀ < shapeVolume (lineShape α u 1 hu)}
  have hl' : l γ'.angle - l γ.angle ≠ 0 := sub_ne_zero.2 hl.symm
  obtain ⟨u₁, ⟨hu₁, hV₁⟩, u₂, ⟨hu₂, hV₂⟩, hl12, w₁, w₂, hw₁, hw₂, hlt⟩ :=
    exists_slope_lt (l := l ∘ₗ D) (A := A') (v₀ := (l γ'.angle - l γ.angle)⁻¹ • ⟨v₁, hv₁⟩)
      (by
        rw [map_smul, LinearMap.comp_apply, smul_eq_mul, show D ⟨v₁, hv₁⟩ = _ from hv₁', map_sub,
          inv_mul_cancel₀ hl']) hM (U := U)
      fun u => exists_forall_shapeVolume_gt α hη₀ u
  have key : ∀ (u w : T) (hu : ((1 : ℝ) : ℂ) ∈ lineStrip α (direction X u)), l (D w) = 1 → ∀ η > 0,
      ∃ C : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s : ℝ,
        ‖laplace (J ħ) √ħ ((l α.angle + l (D u) : ℝ) + s * I)‖ ≤
          C * Real.exp ((-(shapeVolume (lineShape α u 1 hu) - η) / (2 * π) +
            (A' w + M u w) * s + η * |s|) / ħ) :=
      fun u w hu hlw η hη => by
    have e1 : (lineShape α u 1 hu).angle = α.angle + D u := by
      funext t j
      simp [lineShape, D]
    obtain ⟨C, hC⟩ := exists_norm_laplace_le hX (fun ħ hħ => (hJ ħ hħ).1) h
      (isFullyBalanced_lineShape hα u.2 hu) w.2 hlw
      (p₀ := c + A (F (α.angle + D u)) + S (F (α.angle + D u)) (F (α.angle + D u)))
      (p₁ := A (F (D w)) + (S (F (α.angle + D u)) (F (D w)) + S (F (D w)) (F (α.angle + D u))))
      (p₂ := S (F (D w)) (F (D w))) (fun z => by
        have h1 := hAS (F (α.angle + D u)) (F (D w)) z
        rw [e1]
        refine h1.trans ?_
        push_cast
        ring) hη
    have e2 : shapeSlope (lineShape α u 1 hu) (direction X w) + (A (F (D w)) +
        (S (F (α.angle + D u)) (F (D w)) + S (F (D w)) (F (α.angle + D u)))) = A' w + M u w := by
      have e3 : A' w = shapeSlope α (direction X w) + (A (F (D w)) +
        (S (F α.angle) (F (D w)) + S (F (D w)) (F α.angle))) := rfl
      have e4 : M u w = (4 * π)⁻¹ * signedPairing X u w +
        (S (F (D u)) (F (D w)) + S (F (D w)) (F (D u))) := rfl
      rw [shapeSlope_lineShape, e3, e4, map_add F, map_add S, LinearMap.add_apply,
        map_add (S (F (D w)))]
      ring
    rw [e2, e1, map_add] at hC
    exact ⟨C, hC⟩
  refine sub_le_iff_le_add.1 (rate_le (l := l α.angle + l (D u₁)) ?_ hW fun η hη => ?_)
  · filter_upwards [hJ0, eventually_exists_parameter one_pos, self_mem_nhdsWithin]
      with ħ h0 ⟨b, hb, _, hħ⟩ hħ0
    have h1 := (h b ħ hb hħ _ (isFullyBalanced_lineShape hα u₁.2 hu₁)).1
    rw [show (lineShape α u₁ 1 hu₁).angle = α.angle + D u₁ by
      funext t j
      simp [lineShape, D], map_add] at h1
    exact ⟨(hJ ħ hħ0).1, (hJ ħ hħ0).2, h0, h1⟩
  · set L₁ := A' w₁ + M u₁ w₁
    set L₂ := A' w₂ + M u₂ w₂
    set δ := min η ((L₂ - L₁) / 4) with hδ
    have hδ0 : 0 < δ := lt_min hη (by linarith)
    have hδ1 : δ ≤ η := min_le_left _ _
    have hδ2 : δ ≤ (L₂ - L₁) / 4 := min_le_right _ _
    obtain ⟨C₁, hC₁⟩ := key u₁ w₁ hu₁ hw₁ δ hδ0
    obtain ⟨C₂, hC₂⟩ := key u₂ w₂ hu₂ hw₂ δ hδ0
    rw [← show l (D u₁) = l (D u₂) from hl12] at hC₂
    refine ⟨(L₁ + L₂) / 2, (L₂ - L₁) / 4, max |C₁| |C₂|, by linarith, ?_⟩
    filter_upwards [hC₁, hC₂, self_mem_nhdsWithin] with ħ h₁ h₂ hħ s
    have hexp : ∀ V, shapeVolume α - η₀ < V →
        -(V - δ) / (2 * π) ≤ -(shapeVolume α - η₀ - η) / (2 * π) := fun V hV =>
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    rcases le_total 0 s with hs | hs
    · refine (h₁ s).trans (mul_le_mul ((le_abs_self _).trans (le_max_left _ _))
        (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (le_of_lt hħ))) (Real.exp_pos _).le
        (by positivity))
      rw [abs_of_nonneg hs]
      nlinarith [hexp _ hV₁, mul_le_mul_of_nonneg_right hδ2 hs]
    · refine (h₂ s).trans (mul_le_mul ((le_abs_self _).trans (le_max_right _ _))
        (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (le_of_lt hħ))) (Real.exp_pos _).le
        (by positivity))
      rw [abs_of_nonpos hs]
      nlinarith [hexp _ hV₂, mul_le_mul_of_nonpos_right hδ2 hs]

end RefinedNotions.AngledVolume

end

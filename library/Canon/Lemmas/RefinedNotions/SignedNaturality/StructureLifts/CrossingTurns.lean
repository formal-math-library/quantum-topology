/-
Paths of tamed structures at a crossing, turned to structures that the standard form tames.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Turns at a crossing

Two transverse subspaces of `ℂ^d`, the real vectors and their image under a rotation, are isotropic
for a form that tames a complex structure.  The form is the standard one after a linear map that is
the identity on the second subspace and keeps the first one.  The maps for which the form tames a
given structure are convex, so a path of tamed structures has a path of such maps.

## Main results

* `RefinedNotions.SignedNaturality.exists_standardForm_eq`: the map of a form.
* `RefinedNotions.SignedNaturality.exists_crossingTurn`: the path of maps.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {θ : Fin d → ℝ}

/-- The value of the standard form. -/
theorem standardForm_apply (v w : Fin d → ℂ) :
    standardForm d v w = ∑ k, ((v k).re * (w k).im - (v k).im * (w k).re) := by
  simp only [standardForm, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply',
    innerSL_apply_apply, Complex.inner]
  exact Finset.sum_congr rfl fun k _ => by simp; ring

/-- **The map of a form** for which the real vectors and their rotations are isotropic. -/
theorem exists_standardForm_eq (hθ : IsGeneric θ)
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hβ : ∀ v, β v v = 0) (h₀ : IsIsotropicReal β)
    (h₁ : IsIsotropicReal (β.bilinearComp (TR.endRotation θ 1) (TR.endRotation θ 1))) :
    ∃ U : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ v, U v - v ∈ realVectors d) ∧
      (∀ v ∈ realVectors d, U (TR.endRotation θ 1 v) = TR.endRotation θ 1 v) ∧
      ∀ v w, standardForm d (U v) (U w) = β v w := by
  have hs : ∀ k, Real.sin (θ k) ≠ 0 := fun k h => by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    exact hθ k n hn.symm
  set ρ := TR.endRotation θ 1 with hρ
  -- the two coordinates of a rotated vector
  have hR : ∀ (v : Fin d → ℂ) k, (ρ v k).re =
      Real.cos (θ k) * (v k).re - Real.sin (θ k) * (v k).im ∧ (ρ v k).im =
      Real.cos (θ k) * (v k).im + Real.sin (θ k) * (v k).re := fun v k => by
    rw [hρ, TR.endRotation_apply]
    simp [Complex.exp_re, Complex.exp_im]
  -- the coordinates along the rotated real vectors, and the map of real vectors
  let C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.pi fun k =>
    Complex.ofRealCLM.comp ((Real.sin (θ k))⁻¹ • Complex.imCLM.comp (ContinuousLinearMap.proj k))
  let T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.pi fun k =>
    Complex.ofRealCLM.comp ((Real.sin (θ k))⁻¹ • β.flip (ρ (Pi.single k 1)))
  have hC : ∀ v k, C v k = (((Real.sin (θ k))⁻¹ * (v k).im : ℝ) : ℂ) := fun v k => rfl
  have hT : ∀ v k, T v k = (((Real.sin (θ k))⁻¹ * β v (ρ (Pi.single k 1)) : ℝ) : ℂ) :=
    fun v k => rfl
  have hCr : ∀ v, C v ∈ realVectors d := fun v k => by rw [hC, Complex.ofReal_im]
  have hTr : ∀ v, T v ∈ realVectors d := fun v k => by rw [hT, Complex.ofReal_im]
  have hP : ∀ v, v - ρ (C v) ∈ realVectors d := fun v k => by
    rw [Pi.sub_apply, Complex.sub_im, (hR _ k).2, hC, Complex.ofReal_re, Complex.ofReal_im,
      mul_inv_cancel_left₀ (hs k), mul_zero, zero_add, sub_self]
  have hCρ : ∀ v ∈ realVectors d, C (ρ v) = v := fun v hv => funext fun k => by
    rw [hC, (hR v k).2, hv k, mul_zero, zero_add, inv_mul_cancel_left₀ (hs k)]
    exact Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hv k).symm)
  -- the form on a vector and a rotated real one, by coordinates
  have hsum : ∀ v, ∀ w ∈ realVectors d, β v (ρ w) = ∑ k, (w k).re * β v (ρ (Pi.single k 1)) :=
    fun v w hw => by
      have e : w = ∑ k, (w k).re • (Pi.single k 1 : Fin d → ℂ) := funext fun j => by
        rw [Finset.sum_apply, Finset.sum_eq_single j (fun k _ h => by simp [h.symm])
          fun h => (h (Finset.mem_univ j)).elim]
        exact Complex.ext (by simp) (by simp [hw j])
      conv_lhs => rw [e]
      simp only [map_sum, map_smul, smul_eq_mul]
  have hskew : ∀ v w, β v w = -β w v := fun v w => by
    have := hβ (v + w)
    simp only [map_add, add_apply, hβ, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  refine ⟨ρ.comp C + T.comp (ContinuousLinearMap.id ℝ _ - ρ.comp C), fun v k => ?_, fun v hv => ?_,
    fun v w => ?_⟩
  · show (ρ (C v) k + T (v - ρ (C v)) k - v k).im = 0
    have h := hP v k
    rw [Pi.sub_apply, Complex.sub_im] at h
    rw [Complex.sub_im, Complex.add_im, hTr _ k]
    linarith
  · show ρ (C (ρ v)) + T (ρ v - ρ (C (ρ v))) = ρ v
    rw [hCρ v hv, sub_self, map_zero, add_zero]
  · show standardForm d (ρ (C v) + T (v - ρ (C v))) (ρ (C w) + T (w - ρ (C w))) = β v w
    have h : β v w = β (v - ρ (C v)) (ρ (C w)) - β (w - ρ (C w)) (ρ (C v)) := by
      have e₀ := h₀ _ _ (hP v) (hP w)
      have e₁ : β (ρ (C v)) (ρ (C w)) = 0 := h₁ _ _ (hCr v) (hCr w)
      have e₂ := hskew (ρ (C v)) w
      have e₃ := hskew (ρ (C w)) (ρ (C v))
      simp only [map_sub, sub_apply] at e₀ ⊢
      linarith
    rw [h, hsum _ _ (hCr w), hsum _ _ (hCr v), standardForm_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, Complex.add_re, Complex.add_im, (hR _ k).1, (hR _ k).2, hCr _ k,
      hTr _ k, mul_zero, sub_zero, zero_add, add_zero]
    rw [hT _ k, hT _ k, Complex.ofReal_re, Complex.ofReal_re]
    field_simp [hs k]
    ring

/-- **A path of maps at a crossing.** One form for which the real vectors and their rotations are
isotropic tames the structures `κ τ s` for each `τ`.  They are turned to structures that the
standard form tames, by maps that keep the real vectors and fix their rotations. -/
theorem exists_crossingTurn (hθ : IsGeneric θ) {κ : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hκc : ContinuousOn (fun q : ℝ × ℝ => κ q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hκ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, κ τ s * κ τ s = -1)
    (hκ₀ : ∀ s ∈ Icc (0 : ℝ) 1, κ 0 s = Gauge.mulI d)
    (hform : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      (∀ v, β v v = 0) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ v ≠ 0, 0 < β v (κ τ s v)) ∧
        IsIsotropicReal β ∧
        IsIsotropicReal (β.bilinearComp (TR.endRotation θ 1) (TR.endRotation θ 1))) :
    ∃ U : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContinuousOn U (Icc 0 1) ∧ U 0 = 1 ∧
      ((∀ s ∈ Icc (0 : ℝ) 1, κ 1 s = Gauge.mulI d) → U 1 = 1) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, IsUnit (U τ) ∧ (∀ v, U τ v - v ∈ realVectors d) ∧
        (∀ v ∈ realVectors d, U τ (TR.endRotation θ 1 v) = TR.endRotation θ 1 v) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy (standardForm d) (U τ * κ τ s * Ring.inverse (U τ)) := by
  have hreal : ∀ v ∈ realVectors d, ∀ w ∈ realVectors d, standardForm d v w = 0 :=
    fun v hv w hw => (standardForm_apply v w).trans
      (Finset.sum_eq_zero fun k _ => by rw [hv k, hw k, mul_zero, zero_mul, sub_zero])
  have hpos : ∀ v : Fin d → ℂ, v ≠ 0 → 0 < standardForm d v (Gauge.mulI d v) :=
    (isTamingForm_standardForm d).pos
  -- the maps for which the standard form tames the structures at one time
  let P (τ : Icc (0 : ℝ) 1) (U : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
    (∀ v, U v - v ∈ realVectors d) ∧
    (∀ v ∈ realVectors d, U (TR.endRotation θ 1 v) = TR.endRotation θ 1 v) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ v ≠ 0, 0 < standardForm d (U v) (U (κ τ s v))) ∧
    ((τ = 0 ∨ τ = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, κ 1 s = Gauge.mulI d) → U = 1)
  have hconv : ∀ τ, Convex ℝ {U | P τ U} := by
    rintro τ U ⟨h₁, h₂, h₃, h₄⟩ U' ⟨h₁', h₂', h₃', h₄'⟩ a b ha hb hab
    have him : ∀ v k, ((U v k).im - (v k).im = 0) ∧ ((U' v k).im - (v k).im = 0) := fun v k =>
      ⟨h₁ v k, h₁' v k⟩
    refine ⟨fun v k => ?_, fun v hv => ?_, fun s hs v hv => ?_, fun h => ?_⟩
    · show (a • U v k + b • U' v k - v k).im = 0
      rw [Complex.sub_im, Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul,
        smul_eq_mul]
      linear_combination a * (him v k).1 + b * (him v k).2 + (v k).im * hab
    · rw [add_apply, smul_apply, smul_apply, h₂ v hv, h₂' v hv]
      exact Convex.combo_self hab _
    · have hd : ∀ v, U v - U' v ∈ realVectors d := fun v k => by
        rw [Pi.sub_apply, Complex.sub_im]
        linear_combination (him v k).1 - (him v k).2
      have e := hreal _ (hd v) _ (hd (κ τ s v))
      refine (mem_Ioi.1 (convex_Ioi (0 : ℝ) (h₃ s hs v hv) (h₃' s hs v hv) ha hb hab)).trans_eq ?_
      simp only [sub_apply, add_apply, smul_apply, map_sub, map_add, map_smul, smul_eq_mul] at e ⊢
      linear_combination a * b * e - (a * standardForm d (U v) (U (κ τ s v)) +
        b * standardForm d (U' v) (U' (κ τ s v))) * hab
    · show a • U + b • U' = 1
      rw [h₄ h, h₄' h]
      exact Convex.combo_self hab 1
  have hex : ∀ τ, ∃ U, P τ U := fun τ => by
    by_cases h : τ = 0 ∨ τ = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, κ 1 s = Gauge.mulI d
    · refine ⟨1, fun v k => ?_, fun v _ => rfl, fun s hs v hv => ?_, fun _ => rfl⟩
      · show (v k - v k).im = 0
        rw [sub_self, Complex.zero_im]
      · have e : κ τ s = Gauge.mulI d := by
          rcases h with rfl | ⟨rfl, h⟩
          exacts [hκ₀ s hs, h s hs]
        rw [e]
        exact hpos v hv
    · obtain ⟨β, hβ, hβ', h₀, h₁⟩ := hform τ τ.2
      obtain ⟨U, hU, hU', e⟩ := exists_standardForm_eq hθ hβ h₀ h₁
      exact ⟨U, hU, hU', fun s hs v hv => (e _ _).symm ▸ hβ' s hs v hv, fun h' => (h h').elim⟩
  have hnear : ∀ τ U, P τ U → ∀ᶠ τ' in 𝓝 τ, P τ' U := by
    rintro τ U ⟨h₁, h₂, h₃, h₄⟩
    have hc : Continuous fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × (Fin d → ℂ) =>
        standardForm d (U z.2.2) (U (κ z.1 z.2.1 z.2.2)) := by
      have := hκc.comp_continuous (f := fun z : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × (Fin d → ℂ) =>
        ((z.1 : ℝ), (z.2.1 : ℝ))) (by fun_prop) fun z => ⟨z.1.2, z.2.1.2⟩
      exact ((standardForm d).continuous.comp (U.continuous.comp (by fun_prop))).clm_apply
        (U.continuous.comp (this.clm_apply (by fun_prop)))
    have hK := (isCompact_univ.prod (isCompact_sphere (0 : Fin d → ℂ) 1)
      ).eventually_forall_of_forall_eventually (x₀ := τ)
        (P := fun τ' (q : Icc (0 : ℝ) 1 × (Fin d → ℂ)) =>
          0 < standardForm d (U q.2) (U (κ τ' q.1 q.2))) fun q hq =>
        hc.continuousAt.eventually_const_lt (h₃ q.1 q.1.2 q.2
          (ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩))
    have hQ : ∀ᶠ τ' in 𝓝 τ, (τ' = 0 ∨ τ' = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, κ 1 s = Gauge.mulI d) →
        U = 1 := by
      have hf : {τ' : Icc (0 : ℝ) 1 | τ' = 0 ∨ τ' = 1 ∧
          ∀ s ∈ Icc (0 : ℝ) 1, κ 1 s = Gauge.mulI d}.Finite :=
        ((finite_singleton 1).insert 0).subset fun _ h => Or.imp_right And.left h
      by_cases hU : U = 1
      · exact .of_forall fun _ _ => hU
      · exact (hf.isClosed.isOpen_compl.eventually_mem fun h => hU (h₄ h)).mono
          fun _ h h' => (h h').elim
    filter_upwards [hK, hQ] with τ' h h'
    refine ⟨h₁, h₂, fun s hs v hv => ?_, h'⟩
    have hn := norm_pos_iff.2 hv
    have := h (⟨s, hs⟩, ‖v‖⁻¹ • v)
      ⟨mem_univ _, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
    simp only [map_smul, smul_apply, smul_eq_mul] at this
    exact pos_of_mul_pos_right (pos_of_mul_pos_right this (inv_pos.2 hn).le) (inv_pos.2 hn).le
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv fun τ =>
    (hex τ).imp fun U hU => hnear τ U hU
  refine ⟨fun τ => g (projIcc 0 1 zero_le_one τ),
    (g.continuous.comp continuous_projIcc).continuousOn, ?_, fun h => ?_, fun τ hτ => ?_⟩
  · exact (hg _).2.2.2 (Or.inl (projIcc_left zero_le_one))
  · exact (hg _).2.2.2 (Or.inr ⟨projIcc_right zero_le_one, h⟩)
  obtain ⟨h₁, h₂, h₃, -⟩ := hg ⟨τ, hτ⟩
  simp only [projIcc_of_mem zero_le_one hτ]
  set U := g ⟨τ, hτ⟩
  have hU : IsUnit U := Scaling.isUnit_of_injective ((injective_iff_map_eq_zero U).2 fun v hv =>
    by_contra fun h => (h₃ 0 (left_mem_Icc.2 zero_le_one) v h).ne'
      (by rw [hv, map_zero, zero_apply]))
  have hr : ∀ v, U (Ring.inverse U v) = v := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hU)
  have hl : ∀ v, Ring.inverse U (U v) = v := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hU)
  refine ⟨hU, h₁, h₂, fun s hs => ⟨isTamingForm_standardForm d, ?_, fun v hv => ?_⟩⟩
  · have hκ' : ∀ v, κ τ s (κ τ s v) = -v := DFunLike.congr_fun (hκ τ hτ s hs)
    refine ContinuousLinearMap.ext fun v => ?_
    show U (κ τ s (Ring.inverse U (U (κ τ s (Ring.inverse U v))))) = -v
    rw [hl, hκ', map_neg, hr]
  · have := h₃ s hs (Ring.inverse U v) fun h => hv (by rw [← hr v, h, map_zero])
    rwa [hr v] at this

end RefinedNotions.SignedNaturality

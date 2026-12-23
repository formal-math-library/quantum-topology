/-
The integral of a closed two-form over a regular fibre of a map to the circle.
-/
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.RefinedNotions.ChernValue.OrientedFibre

/-!
# The angular form is dual to the fibre

For a map of a closed oriented three-manifold to the circle the product of the angular form with a
closed two-form has the integral of the two-form over any regular fibre.  The angular form differs
by an exact form from the pull-back of a form which vanishes off a short arc, so that the integral
is one over a collar of the fibre, which is a product.

## Main results

* `RefinedNotions.integral_wedgeOne_angularForm_eq`
-/

noncomputable section

open Set Filter Function Topology Manifold Module FurtherProofs.PropertyP
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace RefinedNotions

variable {Y S : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 3) Y} {oS : Manifold.Orientation (𝓡 2) S} {θ : Y → ℂ} {j : S → Y}
  {J : S × ℝ → Y} {ρ r : ℝ} {β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ}
  {α : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ}

/-- The product of a one-form of the circle and a two-form of the collar. -/
def collarForm (J : S × ℝ → Y) (α : (z : Circle) → TangentSpace (𝓡 1) z [⋀^Fin 1]→L[ℝ] ℝ)
    (β : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ) :
    (p : Circle × S) → TangentSpace ((𝓡 1).prod (𝓡 2)) p [⋀^Fin 3]→L[ℝ] ℝ :=
  wedgeOne ((𝓡 1).prod (𝓡 2)) (ContinuousLinearMap.mul ℝ ℝ)
    (pullback ((𝓡 1).prod (𝓡 2)) (𝓡 1) Prod.fst α)
    (pullback ((𝓡 1).prod (𝓡 2)) (𝓡 3) (collarMap J) β)

/-- A product vanishes where its first factor is pulled back from a zero. -/
theorem wedgeOne_pullback_eq_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → Circle} {x : M} {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : α (f x) = 0) :
    wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (pullback I (𝓡 1) f α) η x = 0 := by
  rw [wedgeOne_congr (α' := 0) _ (ContinuousAlternatingMap.ext fun v => by
    rw [pullback_apply, h]; rfl) rfl, wedgeOne_zero_left]
  rfl

/-- The integral over a collar is the integral over the product. -/
theorem integral_collarForm (hj : IsOrientedFibre o oS θ 1 j) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (h1 : ∀ y, ‖θ y‖ = 1) (hJ : IsCollar θ J ρ) (hρ : ρ ≤ Real.pi) (hJ0 : ∀ s, J (s, 0) = j s)
    (hα : IsSmoothForm (𝓡 1) α) (hr : 0 < r) (hrρ : r < ρ)
    (hα0 : ∀ z : Circle, (z : ℂ).re ≤ Real.cos r → α z = 0) (hβ : IsSmoothForm (𝓡 3) β) :
    IsSmoothForm ((𝓡 1).prod (𝓡 2)) (collarForm J α β) ∧
    Manifold.integral ((𝓡 1).prod (𝓡 2)) (Surface.circleOrientation.prod oS) (collarForm J α β) =
      Manifold.integral (𝓡 3) o (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (pullback (𝓡 3) (𝓡 1) (toCircle θ h1) α) β) := by
  set a := wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
    (pullback (𝓡 3) (𝓡 1) (toCircle θ h1) α) β
  have ha : IsSmoothForm (𝓡 3) a := (hα.pullback (contMDiff_toCircle hθ)).wedgeOne _ hβ
  set K : Set (Circle × S) := {p | Real.cos r ≤ (p.1 : ℂ).re}
  have hK : IsCompact K := (isClosed_le continuous_const (by fun_prop)).isCompact
  have hKU : K ⊆ arcSet S ρ := fun p hp =>
    (Real.cos_lt_cos_of_nonneg_of_le_pi hr.le hρ hrρ).trans_le hp
  have hb : ∀ p ∈ arcSet S ρ, collarForm J α β p =
      pullback ((𝓡 1).prod (𝓡 2)) (𝓡 3) (collarMap J) a p := fun p hp => by
    rw [pullback_wedgeOne]
    exact wedgeOne_congr _ (pullback_collarMap hJ hρ hp hθ α).symm rfl
  have hb0 : ∀ p ∉ K, collarForm J α β p = 0 := fun p hp =>
    wedgeOne_pullback_eq_zero (hα0 _ (not_le.1 hp).le)
  have hf : ContMDiffOn ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ (collarMap J) (arcSet S ρ) := fun p hp =>
    (isLocalDiffeomorphAt_collarMap hJ hρ hp).contMDiffAt.contMDiffWithinAt
  refine ⟨isSmoothForm_of_pullback_on_open isOpen_arcSet hK.isClosed hKU hf ha hb hb0,
    integral_eq_integral_of_injOn _ _ isOpen_arcSet hK hKU
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hf ?_
      (fun p hp => preservesAt_collarMap hj hθ h1 hJ hρ hJ0 hp) ha hb hb0 fun y hy => ?_⟩
  · intro p hp q hq h
    have h2 := hJ.injOn ⟨mem_univ _, (mem_arcSet_iff hJ.pos.le hρ).1 hp⟩
      ⟨mem_univ _, (mem_arcSet_iff hJ.pos.le hρ).1 hq⟩ h
    exact Prod.ext (Circle.injective_arg (congrArg Prod.snd h2)) (congrArg Prod.fst h2)
  · refine wedgeOne_pullback_eq_zero (hα0 _ (not_lt.1 fun h => hy ?_))
    obtain ⟨s, hs⟩ := hJ.exists_eq y ((abs_arg_lt_iff (toCircle θ h1 y) hJ.pos.le hρ).2
      ((Real.cos_lt_cos_of_nonneg_of_le_pi hr.le hρ hrρ).trans h))
    exact ⟨(toCircle θ h1 y, s), h.le, hs⟩

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ S] [T2Space Y] [CompactSpace Y] [T2Space S]
  [CompactSpace S] in
/-- The product on a vector along the circle followed by vectors along the surface. -/
theorem collarForm_apply (hJ : IsCollar θ J ρ) (hρ : ρ ≤ Real.pi) {z : Circle} {s : S}
    (hp : (z, s) ∈ arcSet S ρ)
    {V : Fin 3 → TangentSpace ((𝓡 1).prod (𝓡 2)) (z, s)} {v : TangentSpace (𝓡 1) z}
    {w : Fin 2 → TangentSpace (𝓡 2) s}
    (h0 : V 0 = ((v, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))
    (hw : ∀ i : Fin 2, V i.succ =
      ((0, w i) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))) :
    collarForm J α β (z, s) V = α z (fun _ => v) *
      pullback (𝓡 2) (𝓡 3) (fun s => J (s, Complex.arg z)) β s w := by
  have h1 : ∀ k (u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)), V k = u →
      pullback ((𝓡 1).prod (𝓡 2)) (𝓡 1) Prod.fst α (z, s) ![V k] = α z fun _ => u.1 :=
    fun k u hu => by
      rw [pullback_apply, mfderiv_fst, hu]
      exact congrArg (α z) (funext fun i => by fin_cases i; rfl)
  have h2 : pullback ((𝓡 1).prod (𝓡 2)) (𝓡 3) (collarMap J) β (z, s) (Fin.removeNth 0 V) =
      pullback (𝓡 2) (𝓡 3) (fun s => J (s, Complex.arg z)) β s w := by
    have h3 := (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡 1) z s).prodMk (hasMFDerivAt_id s)
    have h4 := pullback_pullback_apply h3.mdifferentiableAt
      ((isLocalDiffeomorphAt_collarMap hJ hρ hp).mdifferentiableAt (by simp)) β
    refine Eq.trans ?_ (DFunLike.congr_fun h4 w)
    rw [pullback_apply _ _ s, h3.mfderiv]
    exact congrArg _ (funext hw)
  rw [collarForm, wedgeOne_apply, Fin.sum_univ_succ, h1 _ _ h0, h2,
    Finset.sum_eq_zero fun i _ => ?_]
  · simp
  · rw [h1 _ _ (hw i), show (α z fun _ => (0 : EuclideanSpace ℝ (Fin 1))) = 0 from (α z).map_zero]
    simp

omit [T2Space Y] [CompactSpace Y] in
/-- The integral over the product of the circle and a surface is a product. -/
theorem integral_collarForm_eq_mul (hJ : IsCollar θ J ρ) (hρ : ρ ≤ Real.pi) (hr : 0 < r)
    (hrρ : r < ρ) (hα0 : ∀ z : Circle, (z : ℂ).re ≤ Real.cos r → α z = 0)
    (hβ : IsSmoothForm (𝓡 3) β) (hd : Manifold.extDeriv (𝓡 3) β = 0)
    (hs : IsSmoothForm ((𝓡 1).prod (𝓡 2)) (collarForm J α β)) :
    Manifold.integral ((𝓡 1).prod (𝓡 2)) (Surface.circleOrientation.prod oS) (collarForm J α β) =
      Manifold.integral (𝓡 2) oS (pullback (𝓡 2) (𝓡 3) (fun s => J (s, 0)) β) *
        Manifold.integral (𝓡 1) Surface.circleOrientation α := by
  have h1 : 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := finrank_euclideanSpace_fin.symm
  have h2 : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by simp
  rw [← LocalCohomology.integral_smul_form _ _ α h1]
  refine integral_prod_eq_integral_integral _ _ h1 h2 h3 hs.continuousInCharts
    (β := fun z v => (α z fun i => v (Fin.cast h1 i)) •
      pullback (𝓡 2) (𝓡 3) (fun s => J (s, Complex.arg z)) β) (fun z s v w => ?_) fun z v => ?_
  · by_cases hp : (z, s) ∈ arcSet S ρ
    · refine (collarForm_apply hJ hρ hp (v := v (Fin.cast h1 0))
        (w := fun i => w (Fin.cast h2 i)) ?_ fun i => ?_).trans ?_
      · have e : Fin.cast h3 0 = _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
            (EuclideanSpace ℝ (Fin 2)) (Sum.inl (Fin.cast h1 0)) :=
          Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv])
        rw [concatFrame, e, Equiv.symm_apply_apply]
        rfl
      · have e : Fin.cast h3 i.succ = _root_.Orientation.finSumFinrankEquiv ℝ
            (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) (Sum.inr (Fin.cast h2 i)) :=
          Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv, add_comm])
        rw [concatFrame, e, Equiv.symm_apply_apply]
        rfl
      · exact congrArg (α z · * _) (funext fun i => congrArg v (Fin.ext (by simp)))
    · have hz : α z = 0 := hα0 z ((not_lt.1 hp).trans
        (Real.cos_lt_cos_of_nonneg_of_le_pi hr.le hρ hrρ).le)
      rw [collarForm, wedgeOne_pullback_eq_zero hz, hz]
      simp
  · rw [LocalCohomology.integral_smul_form _ _ _ h2,
      integral_slice_eq oS hJ.contMDiff hβ hd (Complex.arg z), mul_comm]
    rfl

/-- The angular form may be changed by an exact form pulled back from the circle. -/
theorem integral_wedgeOne_pullback_eq (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1)
    {g : Circle → ℝ} (hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ g) (hβ : IsSmoothForm (𝓡 3) β)
    (hd : Manifold.extDeriv (𝓡 3) β = 0) :
    Manifold.integral (𝓡 3) o (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (pullback (𝓡 3) (𝓡 1) (toCircle θ h1) (circleForm + differential (𝓡 1) g)) β) =
    Manifold.integral (𝓡 3) o (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 3) θ) β) := by
  have hΘ := contMDiff_toCircle (h1 := h1) hθ
  have hgΘ := hg.comp hΘ
  have h2 : pullback (𝓡 3) (𝓡 1) (toCircle θ h1) (differential (𝓡 1) g) =
      differential (𝓡 3) (g ∘ toCircle θ h1) :=
    (extDeriv_pullback (isSmoothForm_functionForm hg) hΘ).symm
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hs := IsSmoothForm.fun_smul hgΘ hβ
  have h4 : wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (pullback (𝓡 3) (𝓡 1) (toCircle θ h1)
      (circleForm + differential (𝓡 1) g)) β =
      fun y => wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) θ) β y +
        Manifold.extDeriv (𝓡 3) (fun y => (g ∘ toCircle θ h1) y • β y) y := by
    funext y
    rw [extDeriv_fun_smul hgΘ hβ, hd, pullback_add, pullback_toCircle hθ, h2]
    ext v
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, wedgeOne_apply]
    simp [Finset.sum_add_distrib]
  rw [h4, integral_add_of_continuousInCharts (𝓡 3) o (((CircleLattice.smooth_closed_angularForm hθ
    h1).1.wedgeOne _ hβ).continuousInCharts) hs.extDeriv.continuousInCharts h3,
    integral_extDeriv_eq_zero o h3 hs, add_zero]

/-- **The angular form is dual to the fibre.** The product of a closed two-form with the angular
form of a map to the circle has the integral of the two-form over a regular fibre. -/
theorem integral_wedgeOne_angularForm_eq {ζ : ℂ} (hj : IsOrientedFibre o oS θ ζ j)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1) (hβ : IsSmoothForm (𝓡 3) β)
    (hd : Manifold.extDeriv (𝓡 3) β = 0) :
    Manifold.integral (𝓡 3) o (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (angularForm (𝓡 3) θ) β) = Manifold.integral (𝓡 2) oS (pullback (𝓡 2) (𝓡 3) j β) := by
  -- turn the value to one
  set θ' : Y → ℂ := fun y => starRingEnd ℂ ζ * θ y with hθ'def
  have hζ : ‖starRingEnd ℂ ζ‖ = 1 := by rw [RCLike.norm_conj, hj.norm_eq_one]
  have hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ' :=
    (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ ζ)).contDiff.comp_contMDiff hθ
  have h1' : ∀ y, ‖θ' y‖ = 1 := fun y => by rw [norm_mul, hζ, h1, one_mul]
  have ha : angularForm (𝓡 3) θ' = angularForm (𝓡 3) θ := funext fun y => by
    rw [hθ'def, angularForm_mul (𝓡 3) mdifferentiableAt_const (hθ.mdifferentiable (by simp) y) hζ
      (h1 y), CircleLattice.angularForm_const]
    exact zero_add _
  have hj' : IsOrientedFibre o oS θ' 1 j := by
    refine ⟨norm_one, hj.contMDiff, hj.injective, hj.injective_mfderiv, hj.range_eq.trans ?_,
      ha ▸ hj.angularForm_ne_zero, ha ▸ hj.orientation_iff⟩
    have h2 : starRingEnd ℂ ζ * ζ = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hj.norm_eq_one]
      simp
    ext y
    rw [mem_preimage, mem_preimage, mem_singleton_iff, mem_singleton_iff, ← h2]
    exact (mul_right_inj' (left_ne_zero_of_mul_eq_one h2)).symm
  obtain ⟨J, ρ, hJ, hρ, hJ0⟩ := exists_isCollar_of_fibre hθ' h1' (fun y hy h => by
    obtain ⟨x, rfl⟩ := hj'.range_eq.ge hy
    refine hj'.angularForm_ne_zero x (ContinuousAlternatingMap.ext fun v => ?_)
    refine (congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ =>
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ' (j x)) * D (v 0)).im) h).trans ?_
    show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ' (j x)) * (0 : ℂ)).im = 0
    rw [mul_zero, Complex.zero_im, mul_zero]) hj.contMDiff hj.injective hj.injective_mfderiv
      hj'.range_eq
  obtain ⟨α, g, hα, hg, rfl, hα0, hαi⟩ := exists_arcForm (half_pos hJ.pos)
    ((half_le_self hJ.pos.le).trans hρ.le)
  obtain ⟨hs, hi⟩ := integral_collarForm hj' hθ' h1' hJ hρ.le hJ0 hα (half_pos hJ.pos)
    (half_lt_self hJ.pos) hα0 hβ
  rw [← ha, ← integral_wedgeOne_pullback_eq hθ' h1' hg hβ hd, ← hi,
    integral_collarForm_eq_mul hJ hρ.le (half_pos hJ.pos) (half_lt_self hJ.pos) hα0 hβ hd hs, hαi,
    mul_one, funext hJ0]

end RefinedNotions

end

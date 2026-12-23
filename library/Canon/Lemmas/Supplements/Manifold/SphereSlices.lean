/-
The integral over the unit sphere of a form that is constant along rays.
-/
import Canon.Lemmas.Supplements.Manifold.PiecewiseIntegral
import Canon.Lemmas.Manifold.AngularForm.SphereIntegral
import Canon.Lemmas.Manifold.Orientation.SphereRetraction

/-!
# The sphere through two parallel hyperplanes

The two hyperplanes `a + J` and `-a + J` are projected radially onto the two open half spheres.  For
a form that is constant along rays, the integral over the sphere is the difference of the integrals
over the two hyperplanes.  The form need not be continuous.

## Main results

* `Supplements.integral_sphere_eq_sub`: this formula.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Manifold
open Schoenflies (sphereRetraction coe_sphereRetraction sphereRetraction_coe
  sphereRetraction_smul)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {N : ℕ} {a : EuclideanSpace ℝ (Fin (N + 1))}
  {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1))}

/-- **The points of the sphere in a hyperplane** through the origin are a null set in every
chart. -/
theorem volume_chart_hyperplane (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :
    volume {y | y ∈ (extChartAt (𝓡 N) x).target ∧ ∃ v, J v = (extChartAt (𝓡 N) x).symm y} = 0 := by
  let f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun v =>
    extChartAt (𝓡 N) x (sphereRetraction N (J v))
  let s : Set (EuclideanSpace ℝ (Fin N)) :=
    {v | J v ≠ 0 ∧ sphereRetraction N (J v) ∈ (extChartAt (𝓡 N) x).source}
  have hf : ∀ v ∈ s, HasFDerivAt f (fderiv ℝ f v) v := fun v hv => by
    have h1 : ContMDiffAt (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ (extChartAt (𝓡 N) x)
        (sphereRetraction N (J v)) := contMDiffAt_extChartAt' (by simpa using hv.2)
    have h2 := h1.comp v ((contMDiffAt_sphereRetraction hv.1).comp v J.contMDiff.contMDiffAt)
    exact (h2.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (s := s)
    (fun v hv => (hf v hv).hasFDerivWithinAt) fun v hv => ?_)
  · rintro y ⟨hy, v, hv⟩
    refine ⟨v, ⟨hv ▸ ne_zero_of_mem_unit_sphere _, ?_⟩, ?_⟩
    · rw [hv, sphereRetraction_coe]
      exact (extChartAt (𝓡 N) x).map_target hy
    · show extChartAt (𝓡 N) x (sphereRetraction N (J v)) = y
      rw [hv, sphereRetraction_coe, (extChartAt (𝓡 N) x).right_inv hy]
  · -- the map is constant along rays
    have h0 : fderiv ℝ f v v = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f v v) 1 := by
        have h2 : HasDerivAt (fun t : ℝ => t • v) v 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
        have h3 : HasFDerivAt f (fderiv ℝ f v) ((1 : ℝ) • v) := by
          rw [one_smul]
          exact hf v hv
        exact h3.comp_hasDerivAt 1 h2
      refine h1.unique ((hasDerivAt_const (1 : ℝ) (f v)).congr_of_eventuallyEq ?_)
      filter_upwards [lt_mem_nhds one_pos] with t ht
      show extChartAt (𝓡 N) x (sphereRetraction N (J (t • v))) = _
      rw [map_smul, sphereRetraction_smul ht]
    by_contra hdet
    have hv0 : v = 0 := (LinearMap.equivOfDetNeZero (fderiv ℝ f v).toLinearMap hdet).injective
      (h0.trans (map_zero _).symm)
    exact hv.1 (by rw [hv0, map_zero])

/-- **The integral over the sphere of a form that is constant along rays** is the difference of its
integrals over two parallel hyperplanes. -/
theorem integral_sphere_eq_sub
    (hdet : (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis.det
      (Fin.cons a fun i => J (EuclideanSpace.single i 1)) = 1)
    {α : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin (N + 1)) [⋀^Fin N]→L[ℝ] ℝ}
    (hα : ∀ s : Bool, ∀ᵐ y, ∀ r : ℝ, 0 < r → ∀ c : Fin N → ℝ,
      α (r • ((bif s then a else -a) + J y)) (fun i => r • (J (EuclideanSpace.single i 1) -
        c i • ((bif s then a else -a) + J y))) =
      α ((bif s then a else -a) + J y) fun i => J (EuclideanSpace.single i 1))
    (hint : ∀ s : Bool, Integrable fun y =>
      α ((bif s then a else -a) + J y) fun i => J (EuclideanSpace.single i 1)) :
    Manifold.integral (𝓡 N) (sphereOrientation N)
        (pullback (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 → _) α) =
      (∫ y, α (a + J y) fun i => J (EuclideanSpace.single i 1)) -
        ∫ y, α (-a + J y) fun i => J (EuclideanSpace.single i 1) := by
  classical
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (N + 1))
  have hm : N = finrank ℝ (EuclideanSpace ℝ (Fin N)) := finrank_euclideanSpace_fin.symm
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.reindex (finCongr hm)
  have hb : b.addHaar = volume := (Basis.addHaar_reindex _ _).trans
    (EuclideanSpace.basisFun (Fin N) ℝ).addHaar_eq_volume
  let σ : Bool → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (N + 1)) := fun s y =>
    (bif s then a else -a) + J y
  -- the coordinate along `a` and the one in the hyperplane
  let e := (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis
  let ℓ : EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun v => e.det.curryLeft v fun i => J (EuclideanSpace.single i 1)
      map_add' := fun v w => by simp
      map_smul' := fun c v => by simp }
  obtain ⟨τ, hℓa, hℓJ, hτJ, hτ⟩ : ∃ τ : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin N),
      ℓ a = 1 ∧ (∀ y, ℓ (J y) = 0) ∧ (∀ y, τ (J y) = y) ∧ ∀ v, ℓ v • a + J (τ v) = v := by
    obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.2 (hdet ▸ isUnit_one)
    let B := Basis.mk hli hsp.ge
    have hB : ⇑B = _ := Basis.coe_mk hli hsp.ge
    have hJB : ∀ y, J y = ∑ i, y i • B i.succ := fun y => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr y]
      simp [hB]
    have hℓ : ℓ = B.coord 0 := B.ext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [B.coord_apply, B.repr_self, Finsupp.single_eq_same, hB]
        exact hdet
      · rw [B.coord_apply, B.repr_self, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm, hB]
        exact e.det.map_eq_zero_of_eq _ (i := 0) (j := i.succ) rfl (Fin.succ_ne_zero i).symm
    have hcoord : ∀ y i, B.coord i (J y) = Fin.cons (α := fun _ => ℝ) 0 y i := fun y i => by
      rw [hJB, map_sum]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [Finsupp.single_apply]
    refine ⟨fun v => WithLp.toLp 2 fun i => B.coord i.succ v, hdet, fun y => ?_, fun y => ?_,
      fun v => ?_⟩
    · rw [hℓ, hcoord, Fin.cons_zero]
    · ext i
      exact hcoord y i.succ
    · conv_rhs => rw [← B.sum_repr v, Fin.sum_univ_succ]
      rw [hJB, hℓ, hB]
      rfl
  have hℓσ : ∀ s y, ℓ (σ s y) = bif s then 1 else -1 := fun s y => by
    cases s <;> simp [σ, hℓa, hℓJ]
  have hσ : ∀ s y, σ s y ≠ 0 := fun s y h => by
    have := hℓσ s y
    rw [h, map_zero] at this
    cases s <;> simp at this
  have hℓr : ∀ s y, ℓ (sphereRetraction N (σ s y)) = ‖σ s y‖⁻¹ * bif s then 1 else -1 :=
    fun s y => by rw [coe_sphereRetraction (hσ s y), map_smul, hℓσ, smul_eq_mul]
  have hpos : ∀ s y, 0 < ‖σ s y‖⁻¹ := fun s y => inv_pos.2 (norm_pos_iff.2 (hσ s y))
  have hdiff : ∀ s y, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) (σ s) y := fun s y =>
    (J.differentiableAt.const_add _).mdifferentiableAt
  -- the integrand of a piece
  have hval : ∀ s, ∀ᵐ y, frameSign ((sphereOrientation N).toFun (sphereRetraction N (σ s y)))
      (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N)
        (fun y => sphereRetraction N (σ s y)) y (b i)) •
      pullback (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 → _) α
        (sphereRetraction N (σ s y)) (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N)
          (fun y => sphereRetraction N (σ s y)) y (b (Fin.cast hm i))) =
      (bif s then 1 else -1) * α (σ s y) fun i => J (EuclideanSpace.single i 1) := by
    intro s
    filter_upwards [hα s] with y hy
    set g := fun y => sphereRetraction N (σ s y)
    have hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N) g y :=
      ((contMDiffAt_sphereRetraction (hσ s y)).mdifferentiableAt (by simp)).comp y (hdiff s y)
    choose c hc using Orientation.exists_mfderiv_sphereRetraction (hdiff s y) (hσ s y)
    have hframe : ∀ v, mfderiv (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 → _) (g y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N) g y v) =
          ‖σ s y‖⁻¹ • (J v - c v • σ s y) := fun v => by
      have h1 := mfderiv_comp y ((contMDiff_coe_sphere (n := N) (m := ∞) (g y)).mdifferentiableAt
        (by simp)) hg
      refine (congrArg (fun L => L v) h1).symm.trans ((hc v).trans ?_)
      have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
          (σ s) y v = J v := by
        rw [mfderiv_eq_fderiv, fderiv_const_add, J.fderiv]
        rfl
      rw [h2]
    have hbi : ∀ i, b (Fin.cast hm i) = EuclideanSpace.single i 1 := fun i => by simp [b]
    have hform : sphereForm N (g y) (fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N) g y (b i)) =
          ‖σ s y‖⁻¹ ^ (N + 1) * bif s then 1 else -1 := by
      have h1 : (Fin.cons (g y : EuclideanSpace ℝ (Fin (N + 1))) fun j : Fin N =>
          mfderiv (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 → _) (g y)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N) g y (b (Fin.cast hm j))) :
          Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1))) = fun i => ‖σ s y‖⁻¹ •
            (Fin.cons (σ s y) fun j : Fin N => J (EuclideanSpace.single j 1) -
              c (EuclideanSpace.single j 1) • σ s y :
              Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1))) i := by
        funext i
        refine Fin.cases (coe_sphereRetraction (hσ s y)) (fun j => ?_) i
        exact (hframe _).trans (by rw [hbi]; rfl)
      refine (congrArg e.det h1).trans ?_
      rw [AlternatingMap.map_smul_univ, Manifold.det_cons_sub_smul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact congrArg _ (hℓσ s y)
    have hr := pow_pos (hpos s y) (N + 1)
    refine congrArg₂ (· * ·) (mul_right_cancel₀ (b := ‖σ s y‖⁻¹ ^ (N + 1) * bif s then 1 else -1)
      (by cases s <;> simpa using hr.ne') ?_) ?_
    · have hsign := AngularForm.frameSign_rayOfNeZero_mul (V := TangentSpace (𝓡 N) (g y)) b
        (sphereForm N (g y)) (sphereForm_ne_zero N _)
        fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N) g y (b i)
      refine (congrArg (_ * ·) hform.symm).trans (hsign.trans ((congrArg abs hform).trans ?_))
      cases s <;> simp
    · refine Eq.trans ?_ (hy _ (hpos s y) fun i => c (EuclideanSpace.single i 1))
      have h1 : (fun i => mfderiv (𝓡 N) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 → _) (g y)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 N) g y (b (Fin.cast hm i)))) = fun i =>
            ‖σ s y‖⁻¹ • (J (EuclideanSpace.single i 1) - c (EuclideanSpace.single i 1) • σ s y) :=
        funext fun i => (hframe _).trans (by rw [hbi])
      refine (congrArg (α (g y)) h1).trans ?_
      rw [show (g y : EuclideanSpace ℝ (Fin (N + 1))) = _ from coe_sphereRetraction (hσ s y)]
  have key := integral_eq_sum_of_disjoint (𝓡 N) (sphereOrientation N) (α := pullback (𝓡 N)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
    (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 → _) α) hm b
    (g := fun s y => sphereRetraction N (σ s y)) (U := fun _ => univ) (fun _ => MeasurableSet.univ)
    ?_ ?_ ?_ ?_ ?_
  · rw [key, hb, Fintype.sum_bool, setIntegral_univ, setIntegral_univ,
      integral_congr_ae (hval true), integral_congr_ae (hval false)]
    simp only [cond_true, cond_false, one_mul, neg_one_mul, integral_neg]
    rfl
  · exact fun s y _ => ((contMDiffAt_sphereRetraction (hσ s y)).mdifferentiableAt (by simp)).comp y
      (hdiff s y)
  · intro s y _ y' _ h
    have h1 := hℓr s y
    rw [show sphereRetraction N (σ s y) = sphereRetraction N (σ s y') from h, hℓr] at h1
    have h2 : ‖σ s y'‖⁻¹ = ‖σ s y‖⁻¹ := mul_right_cancel₀ (by cases s <;> simp) h1
    have h3 := congrArg Subtype.val h
    simp only [coe_sphereRetraction (hσ _ _), h2] at h3
    have h4 := smul_right_injective _ (hpos s y).ne' h3
    rw [← hτJ y, ← hτJ y', add_left_cancel h4]
  · intro s s' h
    refine disjoint_left.2 ?_
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, h'⟩
    have h1 := hℓr s y
    rw [← show sphereRetraction N (σ s' y') = sphereRetraction N (σ s y) from h', hℓr] at h1
    have := hpos s y
    have := hpos s' y'
    cases s <;> cases s' <;> simp at h h1 <;> linarith
  · intro x
    rw [hb]
    refine measure_mono_null ?_ (volume_chart_hyperplane (J := J) x)
    rintro y ⟨hy, hy'⟩
    refine ⟨hy, ?_⟩
    set v := (extChartAt (𝓡 N) x).symm y
    have hv := hτ v
    by_contra h
    have hℓv : ℓ v ≠ 0 := fun h0 => h ⟨τ v, by rwa [h0, zero_smul, zero_add] at hv⟩
    refine hy' (decide (0 < ℓ v)) ⟨|ℓ v|⁻¹ • τ v, mem_univ _, ?_⟩
    have h1 : σ (decide (0 < ℓ v)) (|ℓ v|⁻¹ • τ v) = |ℓ v|⁻¹ • (v : EuclideanSpace ℝ _) := by
      have h2 : (bif decide (0 < ℓ v) then a else -a) = (|ℓ v|⁻¹ * ℓ v) • a := by
        rcases lt_or_gt_of_ne hℓv with h' | h'
        · rw [decide_eq_false h'.not_gt, cond_false, abs_of_neg h', inv_neg, neg_mul,
            inv_mul_cancel₀ hℓv, neg_one_smul]
        · rw [decide_eq_true h', cond_true, abs_of_pos h', inv_mul_cancel₀ hℓv, one_smul]
      refine Eq.trans ?_ (congrArg (|ℓ v|⁻¹ • ·) hv)
      rw [smul_add, smul_smul, ← h2, ← map_smul]
    show sphereRetraction N (σ _ _) = v
    rw [h1, sphereRetraction_smul (inv_pos.2 (abs_pos.2 hℓv)), sphereRetraction_coe]
  · intro s
    rw [hb, integrableOn_univ]
    exact (integrable_congr (hval s)).2 ((hint s).const_mul _)

end Supplements

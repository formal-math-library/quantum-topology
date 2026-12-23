/-
Normals of oriented surfaces of 3-space and of the 3-sphere in a rotated chart.
-/
import Canon.Knot.TripleProduct
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.StandardForms.Blanchfield.PushOffChart

/-!
# Transverse fields in a chart

A vector that is orthogonal to all velocities of an oriented surface at a point is a multiple of
the normal there.  Hence a unit normal field of a Seifert surface of the sphere that is on the
positive side at the knot has, in a rotated stereographic chart, a positive inner product with
the positive normal of the surface of `ℝ³`.

## Main results

* `StandardForms.Blanchfield.eq_inner_smul_normal`: the orthogonal line.
* `StandardForms.Blanchfield.exists_inward_velocity`: a strictly inward velocity at the knot.
* `StandardForms.Blanchfield.inner_normal_chart_pos`: the sign of a positive field in the chart.
* `StandardForms.Blanchfield.exists_positive_field`: a positive field on the sphere.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Filter Knot

noncomputable section

namespace StandardForms.Blanchfield

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A vector orthogonal to the velocities of the surface at a point is a multiple of the
normal. -/
theorem eq_inner_smul_normal (h : IsSeifertMatrix.IsOrientedSurface k S ν)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) {a : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ S) → γ 0 = p → HasDerivWithinAt γ w (Set.Ici 0) 0 → ⟪a, w⟫ = 0) :
    a = ⟪a, ν p⟫ • ν p := by
  obtain ⟨-, hint, hedge, -, hunit, ho⟩ := h
  have hn : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ S) → γ 0 = p → HasDerivWithinAt γ w (Set.Ici 0) 0 → ⟪ν p, w⟫ = 0 :=
    fun γ w hγ h0 hw => h0 ▸ (ho γ w hγ hw).1
  have key : ∃ (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ) (c d : ℝ),
      (∀ x, ⟪a, x⟫ = ℓ x * c) ∧ ∀ x, ⟪ν p, x⟫ = ℓ x * d := by
    by_cases hC : p ∈ k.carrier
    · obtain ⟨φ, hφ, hps, himg, -⟩ := hedge p hC
      have hH := chart_mem_of_mem himg hps hp
      have h1 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
          {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s hs =>
        ⟨by simpa using hH.1, by simpa using add_nonneg hH.2 hs⟩
      have h2 : ∀ s : ℝ, 0 ≤ s → φ p + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈
          {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := fun s _ =>
        ⟨by simpa using hH.1, by simpa using hH.2⟩
      exact ⟨fun x => fderiv ℝ φ p x 0, _, _, inner_eq_mul_of_surface_chart hφ himg hps h1 h2 ha,
        inner_eq_mul_of_surface_chart hφ himg hps h1 h2 hn⟩
    · obtain ⟨φ, hφ, hps, himg⟩ := hint p ⟨hp, hC⟩
      have hH : φ p 0 = 0 := chart_mem_of_mem himg hps hp
      have h1 : ∀ i : Fin 3, i ≠ 0 → ∀ s : ℝ, 0 ≤ s →
          φ p + s • EuclideanSpace.single i (1 : ℝ) ∈
            {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := fun i hi s _ => by
        simp [hH, hi.symm]
      exact ⟨fun x => fderiv ℝ φ p x 0, _, _,
        inner_eq_mul_of_surface_chart hφ himg hps (h1 1 (by decide)) (h1 2 (by decide)) ha,
        inner_eq_mul_of_surface_chart hφ himg hps (h1 1 (by decide)) (h1 2 (by decide)) hn⟩
  obtain ⟨ℓ, c, d, hc, hd⟩ := key
  have h1 : ℓ (ν p) * d = 1 := by
    rw [← hd, real_inner_self_eq_norm_sq, hunit p hp, one_pow]
  refine ext_inner_right ℝ fun x => ?_
  rw [real_inner_smul_left, hc, hc, hd]
  linear_combination (-(ℓ x * c)) * h1

/-- Three vectors of `ℝ³` orthogonal to one non-zero vector have triple product zero. -/
theorem tripleProduct_eq_zero_of_orthogonal {n a b c : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (ha : ⟪n, a⟫ = 0) (hb : ⟪n, b⟫ = 0) (hc : ⟪n, c⟫ = 0) : tripleProduct a b c = 0 := by
  rw [tripleProduct, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨n.ofLp, fun h => hn (by ext i; exact congrFun h i), funext fun i => ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at ha hb hc
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

/-- The triple product with a middle vector only sees its component along a normal to the other
two. -/
theorem tripleProduct_middle_eq_inner_mul {n a x c : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (ha : ⟪n, a⟫ = 0) (hc : ⟪n, c⟫ = 0) :
    tripleProduct a x c = ⟪n, x⟫ * tripleProduct a n c := by
  have h := tripleProduct_eq_zero_of_orthogonal (norm_ne_zero_iff.1 (hn.trans_ne one_ne_zero))
    ha (b := x - ⟪n, x⟫ • n) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring) hc
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply, Matrix.cons_val_fin_one, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h

/-- The velocity of the knot is orthogonal to the normal of its surface. -/
theorem inner_normal_deriv_knot (h : IsSeifertMatrix.IsOrientedSurface k S ν) (t : ℝ) :
    ⟪ν (k 0 t), deriv (k 0) t⟫ = 0 := by
  obtain ⟨-, -, hedge, -, -, ho⟩ := h
  have hd : HasDerivAt (fun s => k 0 (t + s)) (deriv (k 0) t) 0 := by
    refine HasDerivAt.comp_const_add t 0 ?_
    rw [add_zero]
    exact ((k.contDiff 0).differentiable (by simp) t).hasDerivAt
  have h1 := (ho (fun s => k 0 (t + s)) _ (fun s _ =>
    IsSurfaceWithEdgeAt.mem (hedge _ (mem_iUnion.2 ⟨0, mem_range_self (t + s)⟩))
      (mem_iUnion.2 ⟨0, mem_range_self (t + s)⟩)) hd.hasDerivWithinAt).1
  rwa [add_zero] at h1

/-- Some velocity of the surface at a point of the knot points strictly inward. -/
theorem exists_inward_velocity (h : IsSeifertMatrix.IsOrientedSurface k S ν) (t : ℝ) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ S) ∧ γ 0 = k 0 t ∧ HasDerivWithinAt γ w (Set.Ici 0) 0 ∧
        0 < tripleProduct w (ν (k 0 t)) (deriv (k 0) t) := by
  have hp : k 0 t ∈ S :=
    IsSurfaceWithEdgeAt.mem (h.2.2.1 _ (mem_iUnion.2 ⟨0, mem_range_self t⟩))
      (mem_iUnion.2 ⟨0, mem_range_self t⟩)
  by_contra hno
  push Not at hno
  set n := ν (k 0 t) with hn
  set c := deriv (k 0) t with hc
  have hcyc : ∀ w, tripleProduct w n c = tripleProduct n c w := fun w => by
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  have ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ S) → γ 0 = k 0 t → HasDerivWithinAt γ w (Set.Ici 0) 0 →
        ⟪cross n c, w⟫ = 0 := fun γ w hγ h0 hw => by
    refine le_antisymm ?_ ?_
    · rw [← tripleProduct_eq_inner_cross, ← hcyc]
      exact hno γ w hγ h0 hw
    · rw [← tripleProduct_eq_inner_cross, ← hcyc]
      have h1 := (h.2.2.2.2.2 γ w hγ hw).2 0 t h0
      rw [h0] at h1
      refine h1.trans_eq ?_
      simp [tripleProduct, Matrix.det_fin_three, hn, hc]
  have h2 := eq_inner_smul_normal h hp ha
  rw [← tripleProduct_eq_inner_cross, ← hn] at h2
  have h3 : tripleProduct n c n = 0 := by
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  rw [h3, zero_smul] at h2
  have h4 := inner_cross_cross n c
  rw [h2, inner_zero_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    h.2.2.2.2.1 _ hp, inner_normal_deriv_knot h t] at h4
  have h5 : 0 < ‖c‖ := norm_pos_iff.2 (k.deriv_ne_zero 0 t)
  nlinarith

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)]
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))

/-- The velocity of the knot of the sphere is the image of that of the knot of the chart. -/
theorem deriv_knot_eq_fderiv_chart
    (hk : ∀ s, Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) = K 0 s) (t : ℝ) :
    deriv (fun u => (K 0 u : EuclideanSpace ℝ (Fin 4))) t =
      fderiv ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4))) (k 0 t) (deriv (k 0) t) := by
  have hι : DifferentiableAt ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4))) (k 0 t) :=
    (R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_coe_stereoInv).differentiable (by simp) _
  have h1 := hι.hasFDerivAt.comp_hasDerivAt t
    ((k.contDiff 0).differentiable (by simp) t).hasDerivAt
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).deriv
  show (K 0 u : EuclideanSpace ℝ (Fin 4)) = R (stereoInv (k 0 u) : EuclideanSpace ℝ (Fin 4))
  rw [← hk, Manifold.coe_sphereDiffeomorph]

/-- **The sign in the chart.**  A unit normal field of the surface of the sphere that is on the
positive side at the knot is carried by the inverse of the rotated chart to vectors with positive
inner product with the positive normal. -/
theorem inner_normal_chart_pos
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    (hk : ∀ s, Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) = K 0 s)
    (hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F)
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) (μ : C(F, EuclideanSpace ℝ (Fin 4)))
    (hμ : ∀ x : F, ‖μ x‖ = 1 ∧
      ⟪μ x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (ho : ∀ (x : F) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)),
      γ 0 = ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) →
      (∀ s, 0 ≤ s → ∃ y : F,
        γ s = ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) →
      HasDerivWithinAt γ w (Set.Ici 0) 0 →
        ⟪μ x, w⟫ = 0 ∧
          ∀ s, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = K 0 s →
            0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (μ x).ofLp,
              (deriv (fun u => (K 0 u : EuclideanSpace ℝ (Fin 4))) s).ofLp]).det)
    (y : S) (N : S → EuclideanSpace ℝ (Fin 3))
    (hN : ∀ x : S, N x = fderiv ℝ (fun z => stereoProj (‖z‖⁻¹ • R.symm z))
      (R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4)))
      (μ ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩)) :
    0 < ⟪ν y, N y⟫ := by
  have hdι : ∀ x, HasFDerivAt (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) x) x := fun x =>
    ((R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_coe_stereoInv).differentiable (by simp) x).hasFDerivAt
  let q : S → F := fun x => ⟨Manifold.sphereDiffeomorph (n := 3) R (stereoInv x), (hS x).1 x.2⟩
  have hspec : ∀ x : S, ‖(R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 4)))‖ = 1 ∧ R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1) := fun x =>
    ⟨by simp [norm_eq_of_mem_sphere], hR _ (q x).2⟩
  have hP : ∀ x : S, stereoProj (‖R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 4))‖⁻¹ • R.symm (R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 4)))) = x := fun x => by
    rw [(hspec x).1, inv_one, one_smul, LinearIsometryEquiv.symm_apply_apply,
      stereoProj_stereoInv]
  have hμN : ∀ x : S, fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) x (N x) =
      μ (q x) := fun x => by
    have h1 := (radial_chart_spec R (hspec x).1 (hspec x).2).2.2.2.2.1 (μ (q x)) (by
      rw [real_inner_comm]; exact (hμ (q x)).2)
    simp only [hP x] at h1
    rw [hN]
    exact h1
  have hcurve : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) (x : S),
      (∀ s, 0 ≤ s → γ s ∈ S) → γ 0 = x → HasDerivWithinAt γ w (Set.Ici 0) 0 →
      ⟪μ (q x), fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) x w⟫ = 0 ∧
        ∀ s, (k 0 s) = (x : EuclideanSpace ℝ (Fin 3)) →
          0 ≤ (Matrix.of ![(R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) :
              EuclideanSpace ℝ (Fin 4))).ofLp,
            (fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) x w).ofLp,
            (μ (q x)).ofLp,
            (deriv (fun u => (K 0 u : EuclideanSpace ℝ (Fin 4))) s).ofLp]).det := by
    intro γ w x hγ h0 hw
    have h1 : HasDerivWithinAt (fun s => R (stereoInv (γ s) : EuclideanSpace ℝ (Fin 4)))
        (fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) x w) (Set.Ici 0) 0 :=
      (show HasFDerivAt (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) _ (γ 0) by
        rw [h0]; exact hdι x).comp_hasDerivWithinAt (0 : ℝ) hw
    have h2 := ho (q x) _ _ (by simp [q, h0]) (fun s hs =>
      ⟨⟨_, (hS (γ s)).1 (hγ s hs)⟩, (Manifold.coe_sphereDiffeomorph (n := 3) R _).symm⟩) h1
    refine ⟨h2.1, fun s hs => ?_⟩
    have h3 := h2.2 s (by rw [← hk, hs])
    simp only [h0] at h3
    exact h3
  -- the inner product does not vanish
  have hne : ∀ x : S, ⟪ν x, N x⟫ ≠ 0 := by
    intro x h0
    set D := fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) x with hD
    have ha := eq_inner_smul_normal h x.2 (a := D.adjoint (μ (q x))) fun γ w hγ hγ0 hw => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (hcurve γ w x hγ hγ0 hw).1
    have h1 : ⟪D.adjoint (μ (q x)), N x⟫ = 1 := by
      rw [ContinuousLinearMap.adjoint_inner_left, hμN, real_inner_self_eq_norm_sq, (hμ _).1,
        one_pow]
    rw [ha, real_inner_smul_left, h0, mul_zero] at h1
    exact zero_ne_one h1
  -- it is not negative at a point of the knot
  have hkS : k 0 0 ∈ S := IsSurfaceWithEdgeAt.mem (h.2.2.1 _ (mem_iUnion.2 ⟨0, mem_range_self 0⟩))
    (mem_iUnion.2 ⟨0, mem_range_self 0⟩)
  have hpos : 0 ≤ ⟪ν (k 0 0), N ⟨_, hkS⟩⟫ := by
    obtain ⟨γ, w, hγ, hγ0, hw, hw'⟩ := exists_inward_velocity h 0
    obtain ⟨J, hJ, hJdet⟩ := det_rotated_frame R hdet (k 0 0)
    have h1 := (hcurve γ w ⟨_, hkS⟩ hγ hγ0 hw).2 0 rfl
    rw [deriv_knot_eq_fderiv_chart R hk, ← hμN ⟨_, hkS⟩, hJdet,
      tripleProduct_middle_eq_inner_mul (h.2.2.2.2.1 _ hkS)
        ((h.2.2.2.2.2 γ w hγ hw).1 |> fun h2 => by rwa [hγ0] at h2)
        (inner_normal_deriv_knot h 0)] at h1
    nlinarith [mul_pos hJ hw']
  -- and the surface is connected
  have hcont : Continuous fun x : S => ⟪ν x, N x⟫ := by
    refine Continuous.inner (h.2.2.2.1.continuous.comp continuous_subtype_val) ?_
    rw [funext hN]
    have hι : Continuous fun x : S =>
        R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4)) :=
      R.continuous.comp (continuous_subtype_val.comp (continuous_stereoInv.comp
        continuous_subtype_val))
    refine Continuous.clm_apply (continuous_iff_continuousAt.2 fun x => ?_)
      (μ.continuous.comp (((Manifold.sphereDiffeomorph (n := 3) R).continuous.comp
        (continuous_stereoInv.comp continuous_subtype_val)).subtype_mk _))
    exact (((radial_chart_spec R (hspec x).1 (hspec x).2).2.1.fderiv_right (m := 0)
      (by norm_num)).continuousAt).comp
        (f := fun x : S =>
          R (stereoInv (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4))) hι.continuousAt
  obtain ⟨⟨g, hType⟩, -⟩ := h
  have := hType.connectedSpace
  by_contra hy
  obtain ⟨x, hx⟩ := intermediate_value_univ y ⟨_, hkS⟩ hcont ⟨not_lt.1 hy, hpos⟩
  exact hne x hx

/-- **A positive field on the sphere.**  The transpose of the derivative of the inverse chart
carries the positive normal to a positive unit normal field of the surface of the sphere. -/
theorem exists_positive_field
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1))
    (hk : ∀ s, Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) = K 0 s)
    (hS : ∀ x, x ∈ S ↔ Manifold.sphereDiffeomorph (n := 3) R (stereoInv x) ∈ F)
    (h : IsSeifertMatrix.IsOrientedSurface k S ν) :
    ∃ μ : C(F, EuclideanSpace ℝ (Fin 4)),
      (∀ x : F, ‖μ x‖ = 1 ∧
        ⟪μ x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0) ∧
      ∀ (x : F) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)),
        γ 0 = ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) →
        (∀ s, 0 ≤ s → ∃ y : F,
          γ s = ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) →
        HasDerivWithinAt γ w (Set.Ici 0) 0 →
          ⟪μ x, w⟫ = 0 ∧
            ∀ s, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = K 0 s →
              0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (μ x).ofLp,
                (deriv (fun u => (K 0 u : EuclideanSpace ℝ (Fin 4))) s).ofLp]).det := by
  set P : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
    fun z => stereoProj (‖z‖⁻¹ • R.symm z) with hPdef
  let v : F → EuclideanSpace ℝ (Fin 4) := fun x => (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hv1 : ∀ x : F, ‖v x‖ = 1 := fun x => norm_eq_of_mem_sphere _
  have hvR : ∀ x : F, v x ≠ R (EuclideanSpace.single 3 1) := fun x => hR _ x.2
  have hmem : ∀ x : F, P (v x) ∈ S := fun x => (hS _).2 (by
    have h1 : Manifold.sphereDiffeomorph (n := 3) R (stereoInv (P (v x))) =
        (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      Subtype.ext ((Manifold.coe_sphereDiffeomorph (n := 3) R _).trans
        (radial_chart_spec R (hv1 x) (hvR x)).1)
    rw [h1]
    exact x.2)
  let z : F → EuclideanSpace ℝ (Fin 4) := fun x => (fderiv ℝ P (v x)).adjoint (ν (P (v x)))
  have hzinner : ∀ x u, ⟪z x, u⟫ = ⟪ν (P (v x)), fderiv ℝ P (v x) u⟫ := fun x u =>
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hz0 : ∀ x, z x ≠ 0 := fun x hx => by
    have h1 := hzinner x (fderiv ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4)))
      (P (v x)) (ν (P (v x))))
    rw [hx, inner_zero_left, (radial_chart_spec R (hv1 x) (hvR x)).2.2.2.2.2,
      real_inner_self_eq_norm_sq, h.2.2.2.2.1 _ (hmem x)] at h1
    norm_num at h1
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun x => by
    have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
    have hd := (radial_chart_spec R (hv1 x) (hvR x)).2.1
    refine ContinuousAt.clm_apply ?_ ?_
    · exact (ContinuousLinearMap.adjoint.continuous.continuousAt).comp
        (f := fun x => fderiv ℝ P (v x))
        (((hd.fderiv_right (m := 0) (by norm_num)).continuousAt).comp hv.continuousAt)
    · exact h.2.2.2.1.continuous.continuousAt.comp (f := fun x => P (v x))
        (hd.continuousAt.comp hv.continuousAt)
  let μ : C(F, EuclideanSpace ℝ (Fin 4)) := ⟨fun x => ‖z x‖⁻¹ • z x,
    (hzc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hz0 x)).smul hzc⟩
  refine ⟨μ, fun x => ⟨?_, ?_⟩, fun x γ w hγ0 hγ hw => ?_⟩
  · show ‖‖z x‖⁻¹ • z x‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz0 x))]
  · show ⟪‖z x‖⁻¹ • z x, v x⟫ = 0
    rw [real_inner_smul_left, hzinner, (radial_chart_spec R (hv1 x) (hvR x)).2.2.2.1,
      inner_zero_right, mul_zero]
  obtain ⟨hPy, hPd, -, -, htan, -⟩ := radial_chart_spec R (hv1 x) (hvR x)
  -- the curve in the chart
  have hd : HasFDerivAt P (fderiv ℝ P (v x)) (γ 0) := by
    rw [hγ0]
    exact (hPd.differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasDerivWithinAt (P ∘ γ) (fderiv ℝ P (v x) w) (Set.Ici 0) 0 :=
    hd.comp_hasDerivWithinAt (0 : ℝ) hw
  have h3S : ∀ s, 0 ≤ s → (P ∘ γ) s ∈ S := fun s hs => by
    obtain ⟨y, hy⟩ := hγ s hs
    show P (γ s) ∈ S
    rw [hy]
    exact hmem y
  have h30 : (P ∘ γ) 0 = P (v x) := congrArg P hγ0
  obtain ⟨ho1, ho2⟩ := h.2.2.2.2.2 (P ∘ γ) _ h3S h3
  rw [h30] at ho1
  refine ⟨?_, fun s hs => ?_⟩
  · show ⟪‖z x‖⁻¹ • z x, w⟫ = 0
    rw [real_inner_smul_left, hzinner, ho1, mul_zero]
  -- back on the sphere
  have hw' : w = fderiv ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4))) (P (v x))
      (fderiv ℝ P (v x) w) := by
    have hι : DifferentiableAt ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        ((P ∘ γ) 0) := (R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_coe_stereoInv).differentiable (by simp) _
    have h4 := hι.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h3
    rw [h30] at h4
    refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hw (h4.congr (fun u hu => ?_) ?_)
    · obtain ⟨y, hy⟩ := hγ u hu
      show γ u = R (stereoInv (P (γ u)) : EuclideanSpace ℝ (Fin 4))
      rw [hy]
      exact ((radial_chart_spec R (hv1 y) (hvR y)).1).symm
    · show γ 0 = R (stereoInv (P (γ 0)) : EuclideanSpace ℝ (Fin 4))
      rw [hγ0]
      exact hPy.symm
  have hμt : fderiv ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4))) (P (v x))
      (fderiv ℝ P (v x) (μ x)) = μ x := by
    refine htan _ ?_
    show ⟪v x, ‖z x‖⁻¹ • z x⟫ = 0
    rw [inner_smul_right, real_inner_comm, hzinner,
      (radial_chart_spec R (hv1 x) (hvR x)).2.2.2.1, inner_zero_right, mul_zero]
  have hks : k 0 s = P (v x) := by
    have h1 : Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) =
        Manifold.sphereDiffeomorph (n := 3) R (stereoInv (P (v x))) := by
      rw [hk, ← hs]
      exact Subtype.ext
        (((Manifold.coe_sphereDiffeomorph (n := 3) R _).trans hPy).symm)
    exact stereoInv_injective ((Manifold.sphereDiffeomorph (n := 3) R).injective h1)
  obtain ⟨J, hJ, hJdet⟩ := det_rotated_frame R hdet (P (v x))
  have ho3 := ho2 0 s (h30.trans hks.symm)
  rw [h30] at ho3
  rw [hγ0, hw', ← hμt, deriv_knot_eq_fderiv_chart R hk, hks]
  show 0 ≤ (Matrix.of ![(v x).ofLp, _, _, _]).det
  nth_rewrite 1 [← hPy]
  rw [hJdet, tripleProduct_middle_eq_inner_mul (h.2.2.2.2.1 _ (hmem x)) ho1
    (by have h5 := inner_normal_deriv_knot h s; rwa [hks] at h5)]
  refine mul_nonneg hJ.le (mul_nonneg ?_ (ho3.trans_eq ?_))
  · show 0 ≤ ⟪ν (P (v x)), fderiv ℝ P (v x) (‖z x‖⁻¹ • z x)⟫
    rw [map_smul, inner_smul_right, ← hzinner]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) real_inner_self_nonneg
  · simp [tripleProduct, Matrix.det_fin_three]

end StandardForms.Blanchfield

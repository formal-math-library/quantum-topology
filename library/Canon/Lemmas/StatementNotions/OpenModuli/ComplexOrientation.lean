/-
The orientation of a surface given by a complex structure on its tangent planes.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.OpenClosedTFT.Smoothing.Orientation

/-!
# The orientation of a complex structure

A continuous complex structure `J` on the tangent planes of a surface orients it: the bases `J v`,
`v` are positive. With this convention the half plane, where `v` is read as the complex number
`v 1 + i v 0`, has its standard orientation, inward coordinate first. Holomorphic maps preserve the
orientations of the complex structures.

## Main definitions

* `StatementNotions.OpenModuli.IsComplexOrientation`: the orientation of a complex structure.

## Main results

* `StatementNotions.OpenModuli.exists_isComplexOrientation`: the orientation exists.
* `StatementNotions.OpenModuli.IsComplexOrientation.preservesAt`: holomorphic maps preserve it.
-/

open Set Filter Function Topology Manifold Module
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

section Plane

variable {J J' L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The determinant of two vectors of the plane. -/
def area (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The determinant of two vectors is the one of Mathlib. -/
theorem area_eq_det (v w : EuclideanSpace ℝ (Fin 2)) :
    area v w = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![v, w] := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [area, Basis.toMatrix_apply]
  ring

/-- A linear map multiplies determinants of vectors by its determinant. -/
theorem area_map (v w : EuclideanSpace ℝ (Fin 2)) : area (L v) (L w) = L.det * area v w := by
  rw [area_eq_det, area_eq_det]
  refine Eq.trans (congrArg _ ?_) (Basis.det_comp _ L.toLinearMap ![v, w])
  ext i
  fin_cases i <;> rfl

/-- The quadratic form of a complex structure of the plane is definite. -/
theorem complex_form_pos {a b c d x y : ℝ} (h1 : a * a + c * b = -1) (h2 : b * a + d * b = 0)
    (h3 : b * c + d * d = -1) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < b * ((x * a + y * b) * y - (x * c + y * d) * x) := by
  have hb : b ≠ 0 := by
    rintro rfl
    nlinarith [mul_self_nonneg d]
  obtain rfl : d = -a := by
    have h : b * (a + d) = 0 := by linarith
    linarith [(mul_eq_zero.1 h).resolve_left hb]
  have h4 : b * ((x * a + y * b) * y - (x * c + y * -a) * x) = (a * x + b * y) ^ 2 + x ^ 2 := by
    linear_combination (-x ^ 2) * h1
  rw [h4]
  rcases eq_or_ne x 0 with rfl | hx
  · have hy : y ≠ 0 := hxy.resolve_left (not_not.2 rfl)
    rw [mul_zero, zero_add]
    positivity
  · positivity

/-- The coefficient of a complex structure of the plane that is positive if the bases `J v`, `v` are
positive. -/
def complexSign (J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  J (EuclideanSpace.single 1 1) 0

/-- The bases `J v`, `v` all have the same orientation. -/
theorem complexSign_mul_area_pos (hJ : ∀ v, J (J v) = -v) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) : 0 < complexSign J * area (J v) v := by
  have h : ∀ v i, J v i =
      v 0 * J (EuclideanSpace.single 0 1) i + v 1 * J (EuclideanSpace.single 1 1) i := fun v i => by
    have h1 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    rfl
  rw [complexSign, area, h v, h v]
  refine complex_form_pos ?_ ?_ ?_ ?_
  · rw [← h, hJ]
    simp
  · rw [← h, hJ]
    simp
  · rw [← h, hJ]
    simp
  · by_contra! h0
    exact hv (by ext i; fin_cases i; exacts [h0.1, h0.2])

/-- The determinant of an isomorphism that respects two complex structures up to orientation. -/
theorem complexSign_mul_pos (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v) (hL : Injective L)
    (h : ∀ v, ∃ s t : ℝ, 0 < t ∧ L (J v) = s • L v + t • J' (L v)) :
    0 < complexSign J * complexSign J' * L.det := by
  have hv : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by simp
  set v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  obtain ⟨s, t, ht, hst⟩ := h v
  have h1 := complexSign_mul_area_pos hJ hv
  have h2 := complexSign_mul_area_pos hJ' ((map_ne_zero_iff L hL).2 hv)
  have h3 := area_map (L := L) (J v) v
  have h4 : area (L (J v)) (L v) = t * area (J' (L v)) (L v) := by
    rw [hst]
    simp only [area, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h5 : complexSign J * complexSign J' * L.det * area (J v) v ^ 2 =
      complexSign J * area (J v) v * (complexSign J' * area (J' (L v)) (L v)) * t := by
    linear_combination (complexSign J * complexSign J' * area (J v) v) * (h4 - h3)
  exact pos_of_mul_pos_left ((mul_pos (mul_pos h1 h2) ht).trans_eq h5.symm) (sq_nonneg _)

/-- An isomorphism carries the orientations of two signs to each other if its determinant has their
product as sign. -/
theorem carriesOrientation_of_mul_pos {w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))} {a b : ℝ} (h : 0 < a * b * L.det) :
    CarriesOrientation (if 0 < a then w else -w) (if 0 < b then w else -w) L := by
  have hw : -w ≠ w := fun h => Module.Ray.ne_neg_self w h.symm
  have hd : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = L.det :=
    rfl
  rw [carriesOrientation_iff_sign_det w, hd]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h1 : 0 < L.det := pos_of_mul_pos_right h (mul_pos_of_neg_of_neg ha hb).le
      simp [ha.not_gt, hb.not_gt, hw, h1]
    · simp at h
    · have h1 : L.det < 0 := by
        by_contra! h2
        exact (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_neg_of_pos ha hb).le h2).not_gt h
      simp [ha.not_gt, hb, hw, h1]
  · simp at h
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have h1 : L.det < 0 := by
        by_contra! h2
        exact (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg ha hb).le h2).not_gt h
      simp [ha, hb.not_gt, hw, h1]
    · simp at h
    · have h1 : 0 < L.det := pos_of_mul_pos_right h (mul_pos ha hb).le
      simp [ha, hb, h1]

end Plane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- The bases `J v`, `v` of the tangent planes are positive for the orientation. -/
def IsComplexOrientation (o : Manifold.Orientation (𝓡∂ 2) S)
    (J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) : Prop :=
  ∀ x, o.toFun x = if 0 < complexSign (J x) then (Manifold.Orientation.euclidean 2).toFun 0
    else -(Manifold.Orientation.euclidean 2).toFun 0

/-- **A surface with a complex structure on its tangent planes is oriented.** -/
theorem exists_isComplexOrientation (hJ : ∀ x v, J x (J x v) = -v)
    (hc : Continuous fun x => Bundle.TotalSpace.mk'
      (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x (J x)) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) S, IsComplexOrientation o J := by
  refine Manifold.Orientation.exists_of_sign _ (fun x => complexSign (J x)) fun x₀ => ?_
  let J' : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := J
  have hJ' : ∀ x v, J' x (J' x v) = -v := hJ
  let K : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun x =>
    ContinuousLinearMap.inCoordinates (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2))
      (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) x₀ x x₀ x (J x)
  have h1 : ContinuousAt K x₀ := ((continuousAt_hom_bundle _ _).1 (hc.continuousAt (x := x₀))).2
  have hK : ∀ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source, ∀ v,
      K x v = tangentCoordChange (𝓡∂ 2) x x₀ x (J' x (tangentCoordChange (𝓡∂ 2) x₀ x x v)) := by
    intro x hx v
    simp only [K, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      TangentBundle.symmL_trivializationAt_eq_core hx]
    rfl
  have hA : ∀ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source, ∀ v,
      tangentCoordChange (𝓡∂ 2) x₀ x x (tangentCoordChange (𝓡∂ 2) x x₀ x v) = v := fun x hx v =>
    (tangentCoordChangeEquiv (I := 𝓡∂ 2) hx).symm_apply_apply v
  have hA' : ∀ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source, ∀ v,
      tangentCoordChange (𝓡∂ 2) x x₀ x (tangentCoordChange (𝓡∂ 2) x₀ x x v) = v := fun x hx v =>
    (tangentCoordChangeEquiv (I := 𝓡∂ 2) hx).apply_symm_apply v
  have hKK : ∀ x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source, ∀ v, K x (K x v) = -v := by
    intro x hx v
    rw [hK x hx (K x v), hK x hx v, hA x hx, hJ', map_neg, hA' x hx]
  have hx₀ := mem_chart_source (EuclideanHalfSpace 2) x₀
  have hK₀ : K x₀ = J' x₀ := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hK x₀ hx₀, tangentCoordChange_self (mem_extChartAt_source (I := 𝓡∂ 2) x₀),
      tangentCoordChange_self (mem_extChartAt_source (I := 𝓡∂ 2) x₀)]
  have hne : complexSign (K x₀) ≠ 0 := fun h => by
    have h2 := complexSign_mul_area_pos (hKK x₀ hx₀) (v := EuclideanSpace.single 1 1) (by simp)
    rw [h, zero_mul] at h2
    exact h2.false
  have hcs : ContinuousAt (fun x => complexSign (K x) * complexSign (K x₀)) x₀ :=
    ((PiLp.continuous_apply 2 _ 0).continuousAt.comp
      (h1.clm_apply continuousAt_const)).mul continuousAt_const
  filter_upwards [hcs.eventually_const_lt (mul_self_pos.2 hne),
    (chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds hx₀] with x hx hxs
  have h2 := complexSign_mul_pos (L := tangentCoordChange (𝓡∂ 2) x x₀ x) (hJ' x) (hKK x hxs)
    (tangentCoordChangeEquiv (I := 𝓡∂ 2) hxs).injective fun v => ⟨0, 1, one_pos, by
      rw [hK x hxs, hA x hxs, zero_smul, one_smul, zero_add]⟩
  rw [hK₀] at hx
  exact pos_of_mul_pos_left ((mul_pos h2 hx).trans_eq (by ring)) (sq_nonneg (complexSign (K x)))

/-- The standard orientation of the half plane is the one of its complex structure. -/
theorem isComplexOrientation_planeOrientation
    {K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hK : 0 < complexSign K) :
    IsComplexOrientation OpenClosedTFT.planeOrientation fun _ => K := fun _ => (if_pos hK).symm

variable {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) 1 T] {J' : ∀ x : T, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- Maps that respect the complex structures up to orientation, and so holomorphic maps, preserve
the orientations of the complex structures. -/
theorem IsComplexOrientation.preservesAt {o : Manifold.Orientation (𝓡∂ 2) S}
    {o' : Manifold.Orientation (𝓡∂ 2) T} (ho : IsComplexOrientation o J)
    (ho' : IsComplexOrientation o' J') (hJ : ∀ x v, J x (J x v) = -v)
    (hJ' : ∀ x v, J' x (J' x v) = -v) {f : S → T} {x : S}
    (hf : Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    (h : ∀ v, ∃ s t : ℝ, 0 < t ∧ mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (J x v) =
      s • mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v + t • J' (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v)) :
    o.PreservesAt o' f x :=
  (congrArg₂ (fun a b => CarriesOrientation (E := EuclideanSpace ℝ (Fin 2))
    (E' := EuclideanSpace ℝ (Fin 2)) a b (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) (ho x) (ho' (f x))).mpr
      (carriesOrientation_of_mul_pos (complexSign_mul_pos (hJ x) (hJ' (f x)) hf h))

end StatementNotions.OpenModuli

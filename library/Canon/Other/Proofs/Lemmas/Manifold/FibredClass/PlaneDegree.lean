import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap

/-!
# The sense of a local homeomorphism of the plane

A local homeomorphism of the plane preserves orientation at a point or does so after a reflection,
and not both. So preserving orientation is constant on connected sets.

## Main results

* `Canon.isOrientationPreservingAt_or_reflection`
* `Canon.isOrientationPreservingAt_iff_of_isPreconnected`
-/

noncomputable section

open Metric Filter Topology Set
open scoped Real

namespace Canon

theorem mem_unitSphere_of_mem_sphere (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (⟨u.1 1, u.1 0⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  have h := EuclideanSpace.norm_sq_eq (u : EuclideanSpace ℝ (Fin 2))
  rw [norm_eq_of_mem_sphere] at h
  simp [Fin.sum_univ_two] at h
  simp [Submonoid.unitSphere, Complex.norm_eq_sqrt_sq_add_sq, add_comm, ← h]

/-- The unit circle of the complex numbers as the unit sphere of the plane, the imaginary part
first. -/
def circleToPlaneSphere : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨!₂[(z : ℂ).im, (z : ℂ).re], mem_sphere_zero_iff_norm.2 <| by
    have := Circle.normSq_coe z
    simp only [Complex.normSq_apply] at this
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    linarith⟩
  invFun u := ⟨⟨u.1 1, u.1 0⟩, mem_unitSphere_of_mem_sphere u⟩
  left_inv z := Subtype.ext (Complex.ext (by simp) (by simp))
  right_inv u := Subtype.ext (PiLp.ext fun i ↦ by fin_cases i <;> simp)
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp
    (continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop)) _
  continuous_invFun := Continuous.subtype_mk (by
    have h : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (u.1 1, u.1 0) := by
      fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h) mem_unitSphere_of_mem_sphere

theorem coe_circleToPlaneSphere (z : Circle) :
    (circleToPlaneSphere z : EuclideanSpace ℝ (Fin 2)) = !₂[(z : ℂ).im, (z : ℂ).re] :=
  rfl

theorem coe_circleToPlaneSphere_symm (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (circleToPlaneSphere.symm u : ℂ) = ⟨u.1 1, u.1 0⟩ :=
  rfl

/-- The map of the circle that a map of spheres to the punctured plane gives by directions. -/
def circleClass
    (F : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0})) :
    C(Circle, Circle) :=
  (circleToPlaneSphere.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)).comp
    ((unitSphereRetraction (EuclideanSpace ℝ (Fin 2))).comp
      (F.comp (circleToPlaneSphere : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))))

/-- A map of the circle back as a map of the sphere to the punctured plane. -/
def planeClass (f : C(Circle, Circle)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
  (sphereToPunctured 2).comp
    ((circleToPlaneSphere : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp
    (f.comp (circleToPlaneSphere.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle))))

theorem planeClass_circleClass
    (F : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0})) :
    (planeClass (circleClass F)).Homotopic F := by
  have h : planeClass (circleClass F) = sphereClassComp (sphereToPunctured 2) F :=
    ContinuousMap.ext fun u ↦ by simp [planeClass, circleClass, sphereClassComp]
  exact h ▸ sphereClassComp_left_homotopic F

/-- A class with a left inverse is that of the identity or that of a reflection. -/
theorem homotopic_or_reflection_of_comp
    {K F : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0})}
    (h : (sphereClassComp K F).Homotopic (sphereToPunctured 2)) :
    F.Homotopic (sphereToPunctured 2) ∨ F.Homotopic (linearSphereClass (coordReflection 2)) := by
  obtain ⟨θ, a, hK⟩ := exists_eq_exp_mul_zpow (circleClass K)
  obtain ⟨η, b, hF⟩ := exists_eq_exp_mul_zpow (circleClass F)
  have hpow : ∀ (θ : C(Circle, ℝ)) (a : ℤ) (f : C(Circle, Circle)),
      (∀ z, f z = Circle.exp (θ z) * z ^ a) →
      f.Homotopic ⟨fun z ↦ z ^ a, by fun_prop⟩ := fun θ a f hf ↦
    ⟨⟨⟨fun p ↦ Circle.exp ((1 - (p.1 : ℝ)) * θ p.2) * p.2 ^ a, by fun_prop⟩,
      fun z ↦ by simp [hf], fun z ↦ by simp⟩⟩
  have hid : (circleClass (sphereClassComp K F)).Homotopic (ContinuousMap.id Circle) := by
    have : circleClass (sphereToPunctured 2) = ContinuousMap.id Circle :=
      ContinuousMap.ext fun z ↦ circleToPlaneSphere.injective <| Subtype.ext <| by
        simp [circleClass, sphereToPunctured, norm_eq_of_mem_sphere]
    exact this ▸ (ContinuousMap.Homotopic.refl _).comp
      ((ContinuousMap.Homotopic.refl _).comp (h.comp (.refl _)))
  have hcomp : circleClass (sphereClassComp K F) = (circleClass K).comp (circleClass F) :=
    ContinuousMap.ext fun z ↦ by simp [circleClass, sphereClassComp]
  have hab : b * a = 1 :=
    Circle.eq_of_homotopic_zpow (f := (⟨fun z ↦ z ^ a, by fun_prop⟩ : C(Circle, Circle)).comp
        ⟨fun z ↦ z ^ b, by fun_prop⟩) (g := ContinuousMap.id Circle)
      (fun z ↦ (zpow_mul z b a).symm) (fun z ↦ (zpow_one z).symm)
      (((hpow θ a _ hK).symm.comp (hpow η b _ hF).symm).trans (hcomp ▸ hid))
  have key := (planeClass_circleClass F).symm.trans ((ContinuousMap.Homotopic.refl _).comp
    ((ContinuousMap.Homotopic.refl _).comp ((hpow η b _ hF).comp (.refl _))))
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl
  · left
    convert key using 1
    refine ContinuousMap.ext fun u ↦ Subtype.ext ?_
    simp [sphereToPunctured]
  · right
    convert key using 1
    refine ContinuousMap.ext fun u ↦ Subtype.ext (PiLp.ext fun i ↦ ?_)
    have hu := EuclideanSpace.norm_sq_eq (u : EuclideanSpace ℝ (Fin 2))
    simp [norm_eq_of_mem_sphere, Fin.sum_univ_two] at hu
    have hu' : u.1 1 * u.1 1 + u.1 0 * u.1 0 = 1 := by linear_combination -hu
    fin_cases i <;>
      simp [linearSphereClass, coordReflection_apply, sphereToPunctured, coe_circleToPlaneSphere,
        coe_circleToPlaneSphere_symm, hu']

variable {g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
  {p : EuclideanSpace ℝ (Fin 2)}

/-- A local homeomorphism of the plane preserves orientation at a point or does so once followed
by a reflection. -/
theorem isOrientationPreservingAt_or_reflection (hp : p ∈ g.source) :
    IsOrientationPreservingAt g p ∨
      IsOrientationPreservingAt (coordReflection 2 ∘ g) p := by
  obtain ⟨F, hF⟩ := exists_hasLocalClass g.continuousOn g.injOn (g.open_source.mem_nhds hp)
  obtain ⟨K, hK⟩ := exists_left_inverse_class g hp hF
  rcases homotopic_or_reflection_of_comp hK with h | h
  · exact Or.inl (hF.of_homotopic h)
  refine Or.inr ?_
  have hR : ∀ q, ∀ᶠ y in 𝓝[≠] q, coordReflection 2 y ≠ coordReflection 2 q := fun q ↦
    eventually_mem_nhdsWithin.mono fun y hy e ↦ hy ((coordReflection 2).injective e)
  have hc : ∀ q, ∀ᶠ y in 𝓝 q, ContinuousAt (coordReflection 2) y := fun q ↦
    Eventually.of_forall fun _ ↦ (coordReflection 2).continuous.continuousAt
  refine (HasLocalClass.comp (hasLocalClass_linear _ _) (hF.of_homotopic h) (g.continuousAt hp)
    (hc _) (hR _)).of_homotopic ?_
  refine (HasLocalClass.comp (hasLocalClass_linear _ _)
    (hasLocalClass_linear _ (0 : EuclideanSpace ℝ (Fin 2)))
    (coordReflection 2).continuous.continuousAt (hc _) (hR _)).homotopic
      (HasLocalClass.congr (isOrientationPreservingAt_id _) (Eventually.of_forall fun v ↦ ?_))
  exact PiLp.ext fun i ↦ by fin_cases i <;> simp [coordReflection_apply]

/-- A local homeomorphism of the plane does not preserve orientation both alone and followed by
a reflection. -/
theorem not_isOrientationPreservingAt_reflection (hp : p ∈ g.source)
    (h : IsOrientationPreservingAt g p) :
    ¬IsOrientationPreservingAt (coordReflection 2 ∘ g) p := fun h' ↦ by
  have hc := HasLocalClass.comp (hasLocalClass_linear (coordReflection 2) (g p)) h
    (g.continuousAt hp)
    (Eventually.of_forall fun _ ↦ (coordReflection 2).continuous.continuousAt)
    (eventually_mem_nhdsWithin.mono fun y hy e ↦ hy ((coordReflection 2).injective e))
  rw [sphereClassComp_sphereToPunctured] at hc
  exact det_coordReflection.not_gt ((linearSphereClass_homotopic_iff _).1 (hc.homotopic h'))

/-- Composites of local homeomorphisms that preserve orientation preserve it. -/
theorem isOrientationPreservingAt_trans
    {f : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ (f.trans g).source) (hf : IsOrientationPreservingAt f p)
    (hg : IsOrientationPreservingAt g (f p)) : IsOrientationPreservingAt (g ∘ f) p := by
  refine hg.comp hf (f.continuousAt hp.1) (OpenPartialHomeomorph.eventually_continuousAt g hp.2) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_source.mem_nhds hp.2), self_mem_nhdsWithin]
    with y hy hne h using hne (g.injOn hy hp.2 h)

/-- Preserving orientation is constant on connected sets. -/
theorem isOrientationPreservingAt_iff_of_isPreconnected {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsPreconnected s)
    (hsg : s ⊆ g.source) {q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ s) (hq : q ∈ s) :
    IsOrientationPreservingAt g p ↔ IsOrientationPreservingAt g q := by
  refine hs.induction₂ (fun a b ↦ IsOrientationPreservingAt g a ↔ IsOrientationPreservingAt g b)
    (fun a ha ↦ ?_) (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) hp hq
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (g.open_source.mem_nhds (hsg ha))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hR)] with b hb
  exact hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball a R).isPreconnected
    (g.continuousOn.mono hsub) (g.injOn.mono hsub) (mem_ball_self hR) hb

end Canon

end

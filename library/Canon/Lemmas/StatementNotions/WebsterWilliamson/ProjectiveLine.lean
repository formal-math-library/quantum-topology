import Canon.Lemmas.StatementNotions.WebsterWilliamson.CircleBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SphereBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SphereClasses

/-!
# Bundles of projective lines

The projective line is the quotient of the unit sphere of the complex plane by the circle. The
closed disc maps onto it and only collapses its boundary, so it has the cohomology of a sphere of
dimension two, which the Euler class of the sphere generates. So for a bundle of projective lines
`π : Y ⟶ X` with a circle bundle on `Y` that is the tautological one on each line, the derived
direct image of the constant sheaf is the sum of the constant sheaf and of its shift by `-2`.

## Main results

* `StatementNotions.WebsterWilliamson.isUnitCone_projectiveLine`.
* `StatementNotions.WebsterWilliamson.isIso_biprodDesc_projectiveLine`.
-/

universe w

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated TopCat.Sheaf.Microlocal Metric

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear

/-- The unit sphere of the complex plane. -/
abbrev PlaneSphere : Type := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

theorem mem_planeSphere_iff (a b : ℂ) :
    !₂[a, b] ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↔ ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  rfl

/-- The map of the closed disc to the sphere whose first coordinate is real and nonnegative. -/
def discToSphere (z : closedBall (0 : ℂ) 1) : PlaneSphere :=
  ⟨!₂[((√(1 - ‖(z : ℂ)‖ ^ 2) : ℝ) : ℂ), (z : ℂ)], by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rw [mem_planeSphere_iff, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by nlinarith [norm_nonneg (z : ℂ)])]
    ring⟩

theorem continuous_discToSphere : Continuous discToSphere := by
  unfold discToSphere
  fun_prop

/-- Every point of the sphere can be turned to one with nonnegative first coordinate. -/
theorem exists_discToSphere_eq (v : PlaneSphere) :
    ∃ (t : Circle) (z : closedBall (0 : ℂ) 1),
      (discToSphere z : EuclideanSpace ℂ (Fin 2)) = (t : ℂ) • (v : EuclideanSpace ℂ (Fin 2)) := by
  have hv : ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 = 1 := by
    refine (mem_planeSphere_iff _ _).1 ?_
    convert v.2 using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨t, ht, ht'⟩ := RCLike.exists_norm_eq_mul_self (v.1 0)
  have hz : ‖t * v.1 1‖ = ‖v.1 1‖ := by rw [norm_mul, ht, one_mul]
  refine ⟨⟨t, mem_sphere_zero_iff_norm.2 ht⟩, ⟨t * v.1 1, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
  · rw [hz, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
    nlinarith [sq_nonneg ‖v.1 0‖]
  · ext i
    fin_cases i
    · change ((√(1 - ‖t * v.1 1‖ ^ 2) : ℝ) : ℂ) = t * v.1 0
      rw [hz, show 1 - ‖v.1 1‖ ^ 2 = ‖v.1 0‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
      exact ht'
    · rfl

/-- Two points of the disc with the same line are equal or on the boundary. -/
theorem eq_or_norm_eq_one {z z' : closedBall (0 : ℂ) 1} {t : Circle}
    (h : (discToSphere z' : EuclideanSpace ℂ (Fin 2)) =
      (t : ℂ) • (discToSphere z : EuclideanSpace ℂ (Fin 2))) :
    z = z' ∨ ‖(z : ℂ)‖ = 1 ∧ ‖(z' : ℂ)‖ = 1 := by
  have h₀ : ((√(1 - ‖(z' : ℂ)‖ ^ 2) : ℝ) : ℂ) = t * (√(1 - ‖(z : ℂ)‖ ^ 2) : ℝ) :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
  have h₁ : (z' : ℂ) = t * z := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
  have hz : ‖(z' : ℂ)‖ = ‖(z : ℂ)‖ := by rw [h₁, norm_mul, Circle.norm_coe, one_mul]
  rw [hz] at h₀ ⊢
  by_cases hr : √(1 - ‖(z : ℂ)‖ ^ 2) = 0
  · right
    have := mem_closedBall_zero_iff.1 z.2
    rw [Real.sqrt_eq_zero (by nlinarith [norm_nonneg (z : ℂ)])] at hr
    have : ‖(z : ℂ)‖ = 1 := by nlinarith [norm_nonneg (z : ℂ)]
    exact ⟨this, this⟩
  · left
    have ht : (t : ℂ) = 1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hr)
      (h₀.symm.trans (one_mul _).symm)
    exact Subtype.ext (by rw [h₁, ht, one_mul])

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The reduced cohomology of the projective line: the disc maps onto the line and only collapses
its boundary. -/
theorem isUnitCone_projectiveLine {F : Type} [TopologicalSpace F] [T2Space F] {h : PlaneSphere → F}
    (hc : Continuous h) (hs : Function.Surjective h)
    (hh : ∀ v v' : PlaneSphere, h v = h v' ↔
      ∃ t : Circle, (v' : EuclideanSpace ℂ (Fin 2)) = (t : ℂ) • (v : EuclideanSpace ℂ (Fin 2)))
    (E : DPlus k (TopCat.of PUnit.{1})) :
    IsUnitCone (toPoint (TopCat.of F)) E (E⟦(-2 : ℤ)⟧) := by
  let e : TopCat.of (closedBall (0 : ℂ) 1) ⟶ TopCat.of F :=
    TopCat.ofHom ⟨fun z ↦ h (discToSphere z), hc.comp continuous_discToSphere⟩
  have he (z z' : closedBall (0 : ℂ) 1) (hz : e z = e z') :
      z = z' ∨ ‖(z : ℂ)‖ = 1 ∧ ‖(z' : ℂ)‖ = 1 := by
    obtain ⟨t, ht⟩ := (hh _ _).1 hz
    exact eq_or_norm_eq_one ht
  let o : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have ho (z : closedBall (0 : ℂ) 1) : e z = e o ↔ ‖(z : ℂ)‖ = 1 := by
    refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
    · obtain rfl | h := he z o h
      · simp [o]
      · exact h.1
    · refine ((hh _ _).2 ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩).symm
      ext i
      fin_cases i <;> simp [discToSphere, o, hz]
  let hK : e ⁻¹' {e o} ≃ₜ sphere (0 : ℂ) 1 :=
    { toFun := fun z ↦ ⟨z.1.1, mem_sphere_zero_iff_norm.2 ((ho z.1).1 z.2)⟩
      invFun := fun z ↦ ⟨⟨z.1, sphere_subset_closedBall z.2⟩,
        (ho _).2 (mem_sphere_zero_iff_norm.1 z.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : CompactSpace (e ⁻¹' {e o}) := hK.symm.compactSpace
  have := isIso_unit_closedBall (R := k) ℂ
  have h := isUnitCone_toPoint_of_collapse (e := e) e.hom.continuous.isClosedMap (E := E)
    inferInstance (e o) (isCompact_iff_compactSpace.2 ‹_›) (fun y hy ↦ ?_)
    (IsUnitCone.of_homeomorph hK (isUnitCone_sphere 2 ℂ Complex.finrank_real_complex E))
  · exact IsUnitCone.of_iso h (Iso.refl _)
      ((shiftFunctorAdd' _ _ _ _ (by norm_num)).symm.app E)
  · obtain ⟨v, rfl⟩ := hs y
    obtain ⟨t, z, hz⟩ := exists_discToSphere_eq v
    refine ⟨z, ((hh _ _).2 ⟨t, hz⟩).symm, fun z' hz' ↦ ?_⟩
    obtain rfl | ⟨h₁, -⟩ := he z' z (hz'.trans ((hh _ _).2 ⟨t, hz⟩))
    · rfl
    · exact (hy (hz'.symm.trans ((ho z').2 h₁))).elim

attribute [local instance] directImagePlusCommShift

/-- **Bundles of projective lines.** The direct image along `π` of the constant sheaf, if the circle
bundle over the fibres of `π` is that of the sphere over the projective line. -/
theorem isIso_biprodDesc_projectiveLine {P Y X : TopCat.{0}} [T2Space P] [T2Space Y]
    [MulAction Circle P] [ContinuousSMul Circle P] {p : P ⟶ Y} (hp : IsFreeQuotient Circle p)
    {π : Y ⟶ X} (hπ : IsClosedMap π) {c : CohomologyClass k Y 2} (hc : HasEulerClass p c)
    (hφ : ∀ x : X, ∃ φ : PlaneSphere → P, Continuous φ ∧ Function.Injective φ ∧
      Set.range φ = (p ≫ π) ⁻¹' {x} ∧ ∀ (t : Circle) (v v' : PlaneSphere),
        (v' : EuclideanSpace ℂ (Fin 2)) = (t : ℂ) • (v : EuclideanSpace ℂ (Fin 2)) →
          φ v' = t • φ v) :
    IsIso (biprod.desc ((directImageAdjunction k π).unit.app (constantPlus k X))
      (lower (classEquiv π 2 c))) := by
  choose φ hφc hφi hφr hφt using hφ
  have hmem (x : X) (v : PlaneSphere) : p (φ x v) ∈ π ⁻¹' {x} :=
    (hφr x).subset ⟨v, rfl⟩
  have hsurj (x : X) (y : π ⁻¹' {x}) : ∃ v, p (φ x v) = y := by
    obtain ⟨e, he⟩ := hp.surjective y
    obtain ⟨v, rfl⟩ := (hφr x).superset (show e ∈ (p ≫ π) ⁻¹' {x} by
      change π (p e) = x
      rw [he]
      exact y.2)
    exact ⟨v, he⟩
  have hline (x : X) (v v' : PlaneSphere) : p (φ x v) = p (φ x v') ↔
      ∃ t : Circle, (v' : EuclideanSpace ℂ (Fin 2)) =
        (t : ℂ) • (v : EuclideanSpace ℂ (Fin 2)) := by
    refine (hp.apply_eq_iff _ _).trans (exists_congr fun t ↦ ⟨fun h ↦ ?_, hφt x t v v'⟩)
    have hv : (t : ℂ) • (v : EuclideanSpace ℂ (Fin 2)) ∈
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul]
      exact mem_sphere_zero_iff_norm.1 v.2
    exact congrArg Subtype.val (hφi x (h.trans (hφt x t v ⟨_, hv⟩ rfl).symm))
  have hF (x : X) : IsUnitCone (toPoint (TopCat.of (π ⁻¹' {x}))) (pointPlus k)
      ((pointPlus k)⟦(-2 : ℤ)⟧) :=
    isUnitCone_projectiveLine (h := fun v ↦ (⟨p (φ x v), hmem x v⟩ : π ⁻¹' {x}))
      ((p.hom.continuous.comp (hφc x)).subtype_mk _)
      (fun y ↦ (hsurj x y).imp fun v hv ↦ Subtype.ext hv)
      (fun v v' ↦ Subtype.ext_iff.trans (hline x v v')) _
  refine isIso_biprodDesc_classEquiv hπ (fun x ↦ ?_) (fun x ↦ ?_) hF c fun x σ ↦ ?_
  · exact ⟨_, hmem x ⟨!₂[1, 0], (mem_planeSphere_iff 1 0).2 (by simp)⟩⟩
  · have : π ⁻¹' {x} = Set.range fun v ↦ p (φ x v) :=
      Set.Subset.antisymm (fun y hy ↦ hsurj x ⟨y, hy⟩) (Set.range_subset_iff.2 (hmem x))
    rw [this]
    exact isCompact_range (p.hom.continuous.comp (hφc x))
  · let φ' : PlaneSphere ≃ₜ (p ≫ π) ⁻¹' {x} := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun v ↦ ⟨φ x v, (hφr x).subset ⟨v, rfl⟩⟩)
        ⟨fun v v' h ↦ hφi x (congrArg Subtype.val h), fun e ↦
          ((hφr x).superset e.2).imp fun v hv ↦ Subtype.ext hv⟩) ((hφc x).subtype_mk _)
    have : CompactSpace ((p ≫ π) ⁻¹' {x}) := φ'.compactSpace
    have hS := IsUnitCone.of_homeomorph φ'.symm (isUnitCone_sphere 4 (EuclideanSpace ℂ (Fin 2))
      (by rw [finrank_real_of_complex]; simp) (pointPlus k))
    let p' : TopCat.of ((p ≫ π) ⁻¹' {x}) ⟶ TopCat.of (π ⁻¹' {x}) :=
      TopCat.ofHom ⟨fun e ↦ ⟨p e.1, e.2⟩, by fun_prop⟩
    have w : p' ≫ fibreIncl π x = fibreIncl (p ≫ π) x ≫ p := rfl
    have hc' := hc.baseChange w (isIso_baseChange_app_of_isClosedMap w hp.isClosedMap
      p'.hom.continuous.isClosedMap (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) _)
    · obtain ⟨b, hb⟩ := hc'.exists_comp (m := 0) (add_zero 2)
        (cohomologyClass_eq_zero_of_isUnitCone (d := 3) hS two_ne_zero (by decide) (pullClass p' σ))
      obtain ⟨r, rfl⟩ := exists_scalar_of_isUnitCone (hF x) two_ne_zero b
      refine ⟨r, hb.trans ?_⟩
      rw [ShiftedHom.mk₀_comp, Linear.smul_comp, Category.id_comp]
    · exact ((isClosed_singleton (x := y)).preimage p'.hom.continuous).isCompact
    · exact Subtype.val_injective.injOn
    · exact fun e he ↦ ⟨⟨e, (congrArg π he).trans y.2⟩, Subtype.ext he, rfl⟩

end StatementNotions.WebsterWilliamson

import Canon.Lemmas.MainEquivalence.Contraction.IntegralSpectrum

/-!
# Cones of eigenvalues

Let `θ` be an element of a ring `A` such that every element of `A` is killed by a product of
operators `[θ, -] - e`, for `e` integral. Let `d` be an integer. The cone of the right
multiplication by `θ - d` has integral spectrum. It is compact, and if all arrows from its
translates to a complex vanish, `θ - d` is injective on the cohomology of this complex.

## Main definitions

* `DerivedCategory.bracketEnd`: the bracket with an element.
* `DerivedCategory.eigenCone`: the cone of the right multiplication by `θ - d`.

## Main results

* `DerivedCategory.integralSpectrum_eigenCone`
* `DerivedCategory.factorsFiniteSums_eigenCone`
* `DerivedCategory.eq_zero_of_eigenCone`
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated Triangulated

universe u

namespace DerivedCategory

variable {A : Type u} [Ring A] (θ : A)

/-- The bracket with an element. -/
def bracketEnd : AddMonoid.End A := AddMonoidHom.mulLeft θ - AddMonoidHom.mulRight θ

theorem bracketEnd_apply (a : A) : bracketEnd θ a = θ * a - a * θ := rfl

theorem rootProduct_bracketEnd_cons (e : ℤ) (s : List ℤ) (a : A) :
    rootProduct (bracketEnd θ) (e :: s) a = θ * rootProduct (bracketEnd θ) s a -
      rootProduct (bracketEnd θ) s a * θ - e * rootProduct (bracketEnd θ) s a := by
  rw [← zsmul_eq_mul, rootProduct_cons]
  rfl

/-- Products of the elements `θ - e` move past an element as products of brackets. -/
theorem exists_rootProduct_mul (d : ℤ) (a : A) (s : List ℤ) :
    ∃ b, rootProduct θ (s.map (· + d)) * a = rootProduct (bracketEnd θ) s a + b * (θ - d) := by
  induction s with
  | nil => exact ⟨0, by simp [rootProduct_nil]⟩
  | cons e s ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨rootProduct (bracketEnd θ) s a + (θ - (e + d : ℤ)) * b, ?_⟩
    rw [List.map_cons, rootProduct_cons, mul_assoc, hb, rootProduct_bracketEnd_cons, Int.cast_add]
    have h := (Int.cast_commute d (rootProduct (bracketEnd θ) s a)).eq
    linear_combination (norm := noncomm_ring) -h

/-- The same on elements killed by right multiplication. -/
theorem rootProduct_mul_of_mul_eq_zero {d : ℤ} {a : A} (ha : a * (θ - d) = 0) (s : List ℤ) :
    rootProduct (bracketEnd θ) s a * (θ - d) = 0 ∧
      rootProduct θ (s.map (· + d)) * a = rootProduct (bracketEnd θ) s a := by
  induction s with
  | nil => exact ⟨ha, one_mul a⟩
  | cons e s ih =>
    obtain ⟨h₁, h₂⟩ := ih
    set c := rootProduct (bracketEnd θ) s a with hc
    have hθ : c * θ = d * c := by
      rw [(Int.cast_commute d c).eq, ← sub_eq_zero, ← mul_sub, h₁]
    have he : rootProduct (bracketEnd θ) (e :: s) a = (θ - (e + d : ℤ)) * c := by
      rw [rootProduct_bracketEnd_cons, ← hc, hθ, Int.cast_add]
      noncomm_ring
    refine ⟨by rw [he, mul_assoc, h₁, mul_zero], ?_⟩
    rw [he, List.map_cons, rootProduct_cons, mul_assoc, h₂]

variable [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- The cone of the right multiplication by `θ - d`. -/
def eigenCone (d : ℤ) : DerivedCategory (ModuleCat.{u} A) :=
  (distinguished_cocone_triangle (scalarArrow (θ - d))).choose

theorem exists_eigenTriangle (d : ℤ) :
    ∃ (π : freeObject A ⟶ eigenCone θ d) (δ : eigenCone θ d ⟶ (freeObject A)⟦(1 : ℤ)⟧),
      Triangle.mk (scalarArrow (θ - d)) π δ ∈ distTriang _ :=
  (distinguished_cocone_triangle (scalarArrow (θ - d))).choose_spec

/-- There are no arrows from the free module to its other translates. -/
theorem free_hom_shift_eq_zero {j : ℤ} (hj : j ≠ 0) (f : freeObject A ⟶ (freeObject A)⟦j⟧) :
    f = 0 := by
  rw [← cancel_epi ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).hom.app _), comp_zero]
  exact free_shift_hom_single_eq_zero hj.symm _

variable {θ} in
theorem integralSpectrum_eigenCone (hθ : ∀ a, ∃ s, rootProduct (bracketEnd θ) s a = 0) (d : ℤ) :
    integralSpectrum θ (eigenCone θ d) := fun j f => by
  obtain ⟨π, δ, hT⟩ := exists_eigenTriangle θ d
  obtain rfl | h₀ := eq_or_ne j 0
  · let z := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).hom.app (eigenCone θ d)
    obtain ⟨h, hh⟩ : ∃ h : freeObject A ⟶ freeObject A, f ≫ z = h ≫ π :=
      Triangle.coyoneda_exact₃ _ hT (f ≫ z) (free_hom_shift_eq_zero one_ne_zero _)
    obtain ⟨a, rfl⟩ := surjective_scalarArrow h
    obtain ⟨s, hs⟩ := hθ a
    obtain ⟨b, hb⟩ := exists_rootProduct_mul θ d a s
    have hπ : scalarArrow (θ - d) ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT
    refine ⟨s.map (· + d), (cancel_mono z).1 ?_⟩
    rw [assoc, hh, ← assoc, ← scalarArrow_mul, hb, hs, zero_add, scalarArrow_mul, assoc, hπ,
      comp_zero, zero_comp]
  obtain rfl | h₁ := eq_or_ne j (-1)
  · have hT' := inv_rot_of_distTriang _ hT
    obtain ⟨a, ha⟩ := surjective_scalarArrow
      (show freeObject A ⟶ freeObject A from f ≫ (Triangle.mk _ π δ).invRotate.mor₁)
    have ha' : a * (θ - d) = 0 := injective_scalarArrow (by
      rw [scalarArrow_mul, ha, scalarArrow_zero]
      exact (assoc _ _ _).trans
        ((congrArg (f ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT')).trans comp_zero))
    obtain ⟨s, hs⟩ := hθ a
    obtain ⟨g, hg⟩ : ∃ g : freeObject A ⟶ (freeObject A)⟦(-1 : ℤ)⟧,
        scalarArrow (rootProduct θ (s.map (· + d))) ≫ f =
          g ≫ (Triangle.mk (scalarArrow (θ - d)) π δ).invRotate.invRotate.mor₁ :=
      Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT') _ (by
        refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) ha.symm).trans ?_)
        rw [← scalarArrow_mul, (rootProduct_mul_of_mul_eq_zero θ ha' s).2, hs, scalarArrow_zero]
        rfl)
    exact ⟨s.map (· + d), hg.trans ((congrArg (· ≫ _)
      (free_hom_shift_eq_zero (by decide) g)).trans zero_comp)⟩
  · obtain ⟨g, hg⟩ : ∃ g : freeObject A ⟶ (freeObject A)⟦j⟧,
        f = g ≫ ((Triangle.shiftFunctor _ j).obj (Triangle.mk (scalarArrow (θ - d)) π δ)).mor₂ :=
      Triangle.coyoneda_exact₃ _ (Triangle.shift_distinguished _ hT j) f
        ((cancel_mono ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} A)) j 1 (j + 1)
          rfl).inv.app (freeObject A))).1
            ((free_hom_shift_eq_zero (by omega) _).trans zero_comp.symm))
    exact ⟨[], (congrArg (_ ≫ ·) (hg.trans ((congrArg (· ≫ _)
      (free_hom_shift_eq_zero h₀ g)).trans zero_comp))).trans comp_zero⟩

theorem factorsFiniteSums_eigenCone (d : ℤ) :
    CompactThick.factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} A)) (eigenCone θ d) := by
  obtain ⟨π, δ, hT⟩ := exists_eigenTriangle θ d
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT factorsFiniteSums_free
    factorsFiniteSums_free

variable {θ} in
/-- If there are no arrows from the cone to a complex, `θ - d` is injective on its cohomology. -/
theorem eq_zero_of_eigenCone {d : ℤ} {Z : DerivedCategory (ModuleCat.{u} A)}
    (hZ : ∀ g : eigenCone θ d ⟶ Z, g = 0) {f : freeObject A ⟶ Z}
    (hf : scalarArrow (θ - d) ≫ f = 0) : f = 0 := by
  obtain ⟨π, δ, hT⟩ := exists_eigenTriangle θ d
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f hf
  exact hg.trans ((congrArg (_ ≫ ·) (hZ g)).trans comp_zero)

end DerivedCategory

end

import Canon.Lemmas.StatementNotions.WebsterWilliamson.ContractibleCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GysinSequence

/-!
# Cohomology classes of spheres

A space whose reduced cohomology is that of a point in degree `d` has no classes in degrees other
than `0` and `d`, and its classes of degree `0` are scalars.
-/

universe w u

open CategoryTheory Limits Opposite Pretriangulated TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear

variable {k : Type u} [CommRing k] {F : TopCat.{u}} {d n : ℤ}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- The constant sheaf on the point has no endomorphisms in degrees other than zero. -/
theorem pointPlus_eq_zero_of_ne (hn : n ≠ 0) (a : ShiftedHom (pointPlus k) (pointPlus k) n) :
    a = 0 := by
  obtain hn | hn := lt_or_gt_of_ne hn
  · let t := DerivedCategory.Plus.TStructure.t (C := TopCat.Sheaf (ModuleCat.{u} k)
      (TopCat.of PUnit.{u + 1}))
    have h₀ : (pointPlus k).IsLE 0 := inferInstance
    have h₁ : (pointPlus k).IsGE 0 := inferInstance
    have h₂ : ((pointPlus k)⟦n⟧).IsGE (-n) := t.isGE_shift _ 0 n (-n)
    exact t.zero_of_isLE_of_isGE a 0 (-n) (by lia) h₀ h₂
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by lia⟩
    exact pointPlus_eq_zero_of_pos a

attribute [local instance] directImagePlusCommShift

variable (h : IsUnitCone (toPoint F) (pointPlus k) ((pointPlus k)⟦-d⟧))
include h

/-- The classes in degrees other than `d` come from the point. -/
theorem exists_map_eq_of_isUnitCone (hn : n ≠ d) (a : CohomologyClass k F n) :
    ∃ b : ShiftedHom (pointPlus k) (pointPlus k) n, b.map (inverseImagePlus k (toPoint F)) = a := by
  obtain ⟨u, v, hT⟩ := h
  have := (directImageAdjunction k (toPoint F)).commShift_of_leftAdjoint ℤ
  let a' := shiftedHomEquiv (directImageAdjunction k (toPoint F)) _ _ n a
  have h₁ : a' ≫ u⟦n⟧' = 0 := by
    rw [← cancel_mono ((shiftFunctorAdd' (DPlus k _) (-d) n (n - d) (by lia)).inv.app
      (pointPlus k)), zero_comp]
    exact pointPlus_eq_zero_of_ne (by lia) _
  have h₂ := (preadditiveCoyoneda.obj (op (pointPlus k))).homologySequence_exact₂ _ hT n
  rw [ShortComplex.ab_exact_iff] at h₂
  obtain ⟨b, hb⟩ := h₂ a' h₁
  exact ⟨b, (shiftedHomEquiv (directImageAdjunction k (toPoint F)) _ _ n).injective
    ((shiftedHomEquiv_map (directImageAdjunction k (toPoint F)) b).trans hb)⟩

/-- The classes in degrees other than `0` and `d` vanish. -/
theorem cohomologyClass_eq_zero_of_isUnitCone (hn : n ≠ 0) (hd : n ≠ d)
    (a : CohomologyClass k F n) : a = 0 := by
  obtain ⟨b, rfl⟩ := exists_map_eq_of_isUnitCone h hd a
  rw [pointPlus_eq_zero_of_ne hn b]
  exact (congrArg (· ≫ _) ((inverseImagePlus k (toPoint F)).map_zero _ _)).trans zero_comp

/-- The classes in degree `0` are scalars. -/
theorem exists_scalar_of_isUnitCone (hd : d ≠ 0) (a : CohomologyClass k F 0) :
    ∃ r : k, a = ShiftedHom.mk₀ 0 rfl (r • 𝟙 (constantPlus k F)) := by
  obtain ⟨b, rfl⟩ := exists_map_eq_of_isUnitCone h hd.symm a
  obtain ⟨b, rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective b
  obtain ⟨r, rfl⟩ := pointPlus_scalar.2 b
  exact ⟨r, (ShiftedHom.map_mk₀ _ _ _ _).trans (congrArg _
    (((inverseImagePlus k (toPoint F)).map_smul r _).trans
      (congrArg (r • ·) ((inverseImagePlus k (toPoint F)).map_id _))))⟩

end StatementNotions.WebsterWilliamson

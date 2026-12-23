import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.FreeMod.Spherical
import Canon.Lemmas.TensorCat.WittGroup.CenterLagrangian
import Canon.Lemmas.TensorCat.WittGroup.LagrangianCenter
import Canon.TensorCat.LagrangianAlgebra
import Canon.TensorCat.SphericalFusion

/-!
# Drinfeld centres of spherical fusion categories

Let `A` be a condensable algebra of a braided fusion category with a twist `θ`.  Reading
`θ_A` after multiplication in two ways with the copairing of `A` gives `dim A • θ_A = dim A • 𝟙`,
so the twist is trivial on `A` as soon as its dimension is not zero, as it is when `θ` is
positive.  The category of modules over a Lagrangian algebra is then spherical.

* `TensorCat.IsCondensable.twist_app_eq_id`: `θ_A = 𝟙` when `dim A ≠ 0`.
* `TensorCat.IsPositiveTwist.twist_app_eq_id`: `θ_A = 𝟙` for a positive `θ`.
* `TensorCat.IsPositiveTwist.exists_isSphericalFusion_drinfeldCenter`: a non-degenerate category
  with a positive twist and a Lagrangian algebra is the centre of a spherical fusion category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace TensorCat

namespace IsCondensable

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C] {A : C} [MonObj A] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [IsFusion k C] in
/-- A twist is multiplicative on a commutative algebra. -/
theorem mul_comp_twist_app [IsCommMonObj A] (hθ : IsTwist θ) :
    μ[A] ≫ θ.hom.app A = (θ.hom.app A ⊗ₘ θ.hom.app A) ≫ μ[A] := by
  have h := θ.hom.naturality μ[A]
  simp only [Functor.id_obj, Functor.id_map] at h
  rw [h, hθ A A]
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_naturality_assoc]
  dsimp only [Functor.id_obj]
  rw [IsCommMonObj.mul_comm, ← BraidedCategory.braiding_naturality_assoc]
  rw [IsCommMonObj.mul_comm]

/-- The twist is trivial on a condensable algebra whose dimension is not zero. -/
theorem twist_app_eq_id (hA : IsCondensable k A) (hθ : IsTwist θ)
    (hd : ribbonScalarDim k θ A ≠ 0) : θ.hom.app A = 𝟙 A := by
  have := hA.1
  obtain ⟨e, he⟩ := hA.exists_counit
  obtain ⟨κ, d, -, -, hcen, hzig⟩ := hA.exists_copairing he
  let t : A ⟶ A := θ.hom.app A
  obtain ⟨c, hc⟩ := hA.exists_smul_one_eq (κ ≫ t ▷ A ≫ μ[A])
  have hc' : ribbonScalarDim k θ A = c := by
    have h1 : ribbonDim θ A = c • 𝟙 (𝟙_ C) := by
      rw [ribbonDim_eq_of_zigzag θ κ (μ[A] ≫ e) hzig, IsCommMonObj.mul_comm_assoc,
        ← he, ← Linear.smul_comp, hc]
      simp only [t, Category.assoc]
    rw [ribbonScalarDim, h1]
    exact endScalar_smul_id k
      (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))) c
  let ψ : A ⟶ A :=
    (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ t ▷ A ≫ μ[A]
  have h1 : ψ = c • 𝟙 A := by
    change (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ t ▷ A ≫ μ[A] = _
    rw [reassoc_of% hcen, whisker_exchange_assoc]
    calc _ = (λ_ A).inv ≫ (κ ≫ t ▷ A) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := by monoidal
      _ = (λ_ A).inv ≫ (κ ≫ t ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
        rw [← MonObj.mul_assoc]
        simp
      _ = c • 𝟙 A := by
        rw [← hc, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonObj.one_mul,
          Linear.comp_smul, Iso.inv_hom_id]
  have h2 : ψ = c • t := by
    change (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ t ▷ A ≫ μ[A] = _
    rw [← comp_whiskerRight_assoc, mul_comp_twist_app hθ]
    calc _ = (ρ_ A).inv ≫ (A ◁ κ ≫ t ▷ (A ⊗ A)) ≫ A ◁ t ▷ A ≫ (α_ A A A).inv ≫
          μ[A] ▷ A ≫ μ[A] := by
          simp only [t, MonoidalCategory.tensorHom_def]
          monoidal
      _ = (ρ_ A).inv ≫ t ▷ 𝟙_ C ≫ A ◁ (κ ≫ t ▷ A ≫ μ[A]) ≫ μ[A] := by
          rw [whisker_exchange, ← MonObj.mul_assoc_flip]
          simp
      _ = c • t := by
          rw [← hc, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonObj.mul_one,
            Linear.comp_smul, Linear.comp_smul, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h2] at h1
  exact smul_right_injective (A ⟶ A) (hc' ▸ hd) h1

end IsCondensable

namespace IsPositiveTwist

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A positive ribbon structure is trivial on every condensable algebra. -/
theorem twist_app_eq_id (h : IsPositiveTwist (RingHom.id ℂ) θ) {A : C} [MonObj A]
    (hA : IsCondensable ℂ A) : θ.hom.app A = 𝟙 A := by
  have := h.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hA0 : 𝟙 A ≠ 0 := fun h0 => hA.one_ne_zero (k := ℂ)
    (by rw [← Category.comp_id η[A], h0, comp_zero])
  obtain ⟨-, r, hr, hd⟩ := h.exists_pos_map_ribbonScalarDim hA0
  refine hA.twist_app_eq_id h.1.2.1 fun h0 => ?_
  rw [h0, map_zero] at hd
  exact hr.ne' (Complex.ofReal_eq_zero.1 hd.symm)

end IsPositiveTwist

/-- Over `ℂ`, a non-degenerate braided fusion category with objects in the universe above that
of its morphisms, with a positive ribbon structure and a Lagrangian algebra, is braided
equivalent to the centre of a spherical fusion category in that universe. -/
theorem exists_isSphericalFusion_drinfeldCenter_of_small {C : Type 1} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hM : HasTrivialMugerCenter C) {L : C} [MonObj L] (hL : IsLagrangianAlgebra ℂ L) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear ℂ A)
      (_ : RightRigidCategory A) (_ : PivotalCategoryB A)
      (_ : Preadditive (DrinfeldCenter A)) (_ : Linear ℂ (DrinfeldCenter A)),
      IsSphericalFusion ℂ A ∧ DrinfeldCenter.IsInherited ℂ A ∧
        IsBraidedEquivalent ℂ C (DrinfeldCenter A) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : IsCommMonObj L := hL.1.1
  have hL' := hθ.twist_app_eq_id hL.1
  obtain ⟨hP, hE⟩ := ProjMod.isBraidedEquivalent_drinfeldCenter ℂ hM hL.1 hL.2
  have hS := ProjMod.isSpherical_of_isFusion ℂ hθ.1.2 hL'
  let _ := ProjMod.pivotal hθ.1.2.1 hL'
  exact ⟨ProjMod L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    @IsSphericalFusion.mk _ _ _ _ _ _ _ _ _ hP hS, DrinfeldCenter.isInherited ℂ _, hE⟩

/-- Over `ℂ`, a non-degenerate braided fusion category with a positive ribbon structure and a
Lagrangian algebra is braided equivalent to the centre of a spherical fusion category. -/
theorem IsPositiveTwist.exists_isSphericalFusion_drinfeldCenter {C : Type u} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hM : HasTrivialMugerCenter C) {L : C} [MonObj L] (hL : IsLagrangianAlgebra ℂ L) :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear ℂ A)
      (_ : RightRigidCategory A) (_ : PivotalCategoryB A)
      (_ : Preadditive (DrinfeldCenter A)) (_ : Linear ℂ (DrinfeldCenter A)),
      IsSphericalFusion ℂ A ∧ DrinfeldCenter.IsInherited ℂ A ∧
        IsBraidedEquivalent ℂ C (DrinfeldCenter A) := by
  obtain ⟨B, _, _, _, _, _, _, hB, hCB⟩ :=
    exists_isBraidedEquivalent_drinfeldCenter_of_FPdim_sq_eq ℂ hM hL.1 hL.2
  obtain ⟨D, iD, iP, iL, iM, hF, G, hGm, hGt, hGe⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, 0, 1} ℂ C
  let _ : BraidedCategory D := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have := hGt.additive
  have := hGt.linear
  have hDC : IsBraidedEquivalent ℂ D C := ⟨G, inferInstance, hGt, hGe⟩
  let _ : RightRigidCategory D := (IsMultitensor.rigidCategory ℂ D).toRightRigidCategory
  let θD : 𝟭 D ≅ 𝟭 D := NatIso.ofComponents
    (fun X => G.preimageIso (θ.app (G.obj X)))
    (fun {X Y} f => G.map_injective (by
      simpa using θ.hom.naturality (G.map f)))
  have hθD : PreservesTwist G θD θ := fun X => by simp [θD]
  have hpos := (isPositiveTwist_map_iff G hθD).2 hθ
  obtain ⟨L₀, _, hL₀, hd₀⟩ := exists_condensable_FPdim_sq_eq_of_center ℂ (hDC.trans hCB)
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, hA, hI, hE⟩ :=
    exists_isSphericalFusion_drinfeldCenter_of_small hpos
      (hDC.hasTrivialMugerCenter_iff.2 hM) (L := L₀) ⟨hL₀, hd₀⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hA, hI,
    hDC.symm.trans hE⟩

end TensorCat

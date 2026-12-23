/-
Fusion categories of global dimension one have one simple object.
-/
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimUnit
import Canon.Lemmas.TensorCat.UnitHom
import Canon.Lemmas.TensorCat.Vec

/-!
# Fusion categories of global dimension one

* `TensorCat.globalDim_eq_one_iff_forall_iso_unit`: over an algebraically closed field of
  characteristic zero the global dimension of a fusion category is `1` exactly when every simple
  object is isomorphic to the unit object.
* `TensorCat.exists_sum_comp_eq_id_of_forall_iso_unit`: then every object is a finite sum of
  copies of the unit object.
* `TensorCat.isBraidedEquivalent_fgModuleCat_iff_globalDim_eq_one`: a braided fusion category is
  braided equivalent to vector spaces exactly when its global dimension is `1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- Over an algebraically closed field of characteristic zero, a fusion category has global
dimension `1` if and only if all its simple objects are isomorphic to the unit object. -/
theorem globalDim_eq_one_iff_forall_iso_unit (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    [Linear k C] [IsFusion k C] :
    globalDim k C = 1 ↔ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) := by
  classical
  refine ⟨fun h X hX => ?_, globalDim_eq_one_of_forall_iso_unit k⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hs : Simple (𝟙_ C) := IsFusion.simple_unit k C
  let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  let a₀ : SimpleClass C := SimpleClass.mk (𝟙_ C)
  -- the squared norm of the unit object is one
  have h₀ : squaredNormOf k (ψ a₀) = 1 := by
    have hL : Pivotal.leftTrace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (1 : k) • 𝟙 (𝟙_ C) := by
      unfold Pivotal.leftTrace
      change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = _
      simp
    have hR : Pivotal.rightTrace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (1 : k) • 𝟙 (𝟙_ C) := by
      unfold Pivotal.rightTrace
      change (ρ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = _
      simp
    rw [← squaredNorm_eq_squaredNormOf k a₀.out (ψ a₀),
      squaredNorm_eq_of_iso k (SimpleClass.nonempty_out_mk_iso (𝟙_ C)).some,
      squaredNorm_eq_mul_of_exactPairing k (𝟙_ C) (𝟙_ C) hL hR, mul_one]
  -- every squared norm is an algebraic number with a positive image under an embedding
  have hint : ∀ a, IsIntegral ℚ (squaredNormOf k (ψ a)) := fun a => by
    obtain ⟨P, hP, hroot, -⟩ := exists_monic_aeval_squaredNormOf_out k C ψ a
    exact (show IsIntegral ℤ (squaredNormOf k (ψ a)) from ⟨P, hP, hroot⟩).tower_top
  let x : SimpleClass C → algebraicClosure ℚ k := fun a => ⟨squaredNormOf k (ψ a), hint a⟩
  have hK : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  let φ : algebraicClosure ℚ k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hpos : ∀ a, 0 < (φ (x a)).re := fun a => by
    obtain ⟨P, -, hroot, hnonneg⟩ := exists_monic_aeval_squaredNormOf_out k C ψ a
    have h1 : Polynomial.aeval (x a) P = 0 := by
      apply Subtype.val_injective
      have := Polynomial.aeval_algHom_apply
        ((algebraicClosure ℚ k).val.restrictScalars ℤ) (x a) P
      exact (this.symm.trans hroot).trans rfl
    have h2 : Polynomial.aeval (φ (x a)) P = 0 := by
      rw [show φ (x a) = (φ.restrictScalars ℤ) (x a) from rfl, Polynomial.aeval_algHom_apply, h1,
        map_zero]
    obtain ⟨r, hr, hr'⟩ := hnonneg _ h2
    rw [hr', Complex.ofReal_re]
    refine lt_of_le_of_ne hr fun h0 => ?_
    rw [← h0, Complex.ofReal_zero, ← map_zero φ] at hr'
    exact endScalar_quantumTrace_mul_ne_zero k (ψ a)
      ((squaredNormOf_eq k (ψ a)).symm.trans (congrArg Subtype.val (φ.injective hr')))
  -- the sum of the squared norms of the other classes vanishes, so there is no other class
  have hsum : x a₀ + ∑ a ∈ Finset.univ.erase a₀, x a = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    apply Subtype.val_injective
    rw [IntermediateField.coe_sum]
    exact (globalDim_eq_sum_squaredNormOf k C ψ).symm.trans h
  have h1 : x a₀ = 1 := Subtype.val_injective h₀
  rw [h1, add_eq_left] at hsum
  have hempty : ∀ a : SimpleClass C, a = a₀ := fun a => by
    by_contra ha
    have hz := congrArg (fun y => (φ y).re) hsum
    simp only [map_sum, Complex.re_sum, map_zero, Complex.zero_re] at hz
    exact (Finset.sum_pos (fun b _ => hpos b)
      ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩⟩).ne' hz
  exact (SimpleClass.mk_eq_mk_iff X (𝟙_ C)).1 ((hempty _).trans (hempty _).symm)

omit [RightRigidCategory C] in
/-- In a fusion category whose simple objects are all isomorphic to the unit object, the identity
of every object is a finite sum of morphisms through the unit object. -/
theorem exists_sum_comp_eq_id_of_forall_iso_unit (k : Type w) [Field k] [IsAlgClosed k]
    [Linear k C] [IsFusion k C] (h : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) (X : C) :
    ∃ (n : ℕ) (i : Fin n → (𝟙_ C ⟶ X)) (p : Fin n → (X ⟶ 𝟙_ C)), ∑ j, p j ≫ i j = 𝟙 X := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := exists_bicone_simple k X
  have e : ∀ j, S j ≅ 𝟙_ C := fun j => (h (S j) (hS j)).some
  refine ⟨n, fun j => (e j).inv ≫ b.ι j ≫ φ.inv, fun j => φ.hom ≫ b.π j ≫ (e j).hom, ?_⟩
  calc ∑ j, (φ.hom ≫ b.π j ≫ (e j).hom) ≫ (e j).inv ≫ b.ι j ≫ φ.inv
      = ∑ j, φ.hom ≫ (b.π j ≫ b.ι j) ≫ φ.inv := by simp
    _ = φ.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ φ.inv := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by
        rw [IsBilimit.total hb]
        simp

/-- A braided fusion category over an algebraically closed field of characteristic zero is braided
equivalent to finite-dimensional vector spaces if and only if its global dimension is `1`. -/
theorem isBraidedEquivalent_fgModuleCat_iff_globalDim_eq_one (k : Type v) [Field k]
    [IsAlgClosed k] [CharZero k] [Linear k C] [BraidedCategory C] [IsFusion k C] :
    IsBraidedEquivalent k C (FGModuleCat.{v} k) ↔ globalDim k C = 1 := by
  rw [globalDim_eq_one_iff_forall_iso_unit]
  constructor
  · rintro ⟨F, hFb, hF, hFe⟩ X hX
    have := hF.additive
    have : Simple (F.obj X) := simple_obj F X
    exact ⟨(F.preimageIso ((fgModuleCat_simple_iso (F.obj X)).some ≪≫ Functor.Monoidal.εIso F))⟩
  · intro h
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    have := IsMultitensor.monoidalLinear (k := k) (C := C)
    have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
    have hunit : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C) := by
      have e : (fun a : k => a • 𝟙 (𝟙_ C)) = algebraMap k (End (𝟙_ C)) := by
        funext a
        rw [Algebra.algebraMap_eq_smul_one]
        rfl
      rw [e]
      exact IsFusion.unit_end
    exact isBraidedEquivalent_fgModuleCat_of_unit hunit
      (exists_sum_comp_eq_id_of_forall_iso_unit k h)

end TensorCat

import Canon.Other.Proofs.Category.BraidRepresentation
import Canon.Other.Proofs.Lemmas.Category.Unitary.Hilbert
import Canon.Other.Proofs.Lemmas.Category.BraidRepresentation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unitarity of the braid group actions on tensor powers

In a unitary braided category the braids act on tensor powers by unitary isomorphisms, so that an
inner product given by the dagger on the morphisms out of a tensor power is invariant. For
finite-dimensional Hilbert spaces the morphisms into the line carry such an inner product.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

namespace Canon.UnitaryStructure

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] (U : UnitaryStructure C)

theorem dagger_id (X : C) : U.dagger (𝟙 X) = 𝟙 X := by
  have h := U.dagger_comp (U.dagger (𝟙 X)) (𝟙 X)
  rw [Category.comp_id, U.dagger_dagger, Category.comp_id] at h
  exact h.symm

theorem dagger_inv {X Y : C} (e : X ≅ Y) (h : U.dagger e.hom = e.inv) :
    U.dagger e.inv = e.hom := by
  rw [← h, U.dagger_dagger]

theorem dagger_headBraiding (X Y : C) :
    U.dagger (headBraiding X Y).hom = (headBraiding X Y).inv := by
  simp only [headBraiding, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, U.dagger_comp]
  rw [U.dagger_associator, U.dagger_inv _ (U.dagger_associator _ _ _), ← tensorHom_id,
    U.dagger_tensorHom, U.dagger_id, U.dagger_braiding, tensorHom_id, Category.assoc]

theorem dagger_tensorPowBraiding (X : C) :
    ∀ n i : ℕ, U.dagger (tensorPowBraiding X n i).hom = (tensorPowBraiding X n i).inv
  | 0, _ => U.dagger_id _
  | 1, 0 => U.dagger_id _
  | n + 2, 0 => U.dagger_headBraiding X (tensorPow X n)
  | n + 1, i + 1 => by
    have h := dagger_tensorPowBraiding X n i
    show U.dagger (X ◁ (tensorPowBraiding X n i).hom) = X ◁ (tensorPowBraiding X n i).inv
    rw [← id_tensorHom, U.dagger_tensorHom, U.dagger_id, h, id_tensorHom]

/-- Braids act by unitary isomorphisms. -/
theorem dagger_tensorPowBraidRep (X : C) (n : ℕ) (b : BraidGroup n) :
    U.dagger (tensorPowBraidRep X n b).hom = (tensorPowBraidRep X n b).inv := by
  induction b using BraidGroup.induction_on with
  | one => rw [map_one]; exact U.dagger_id _
  | σ_mul i b ih =>
    rw [map_mul, tensorPowBraidRep_σ]
    show U.dagger ((tensorPowBraidRep X n b).hom ≫ (tensorPowBraiding X n i).hom) = _
    rw [U.dagger_comp, ih, U.dagger_tensorPowBraiding]
    rfl
  | inv_σ_mul i b ih =>
    rw [map_mul, map_inv, tensorPowBraidRep_σ]
    show U.dagger ((tensorPowBraidRep X n b).hom ≫ (tensorPowBraiding X n i).inv) = _
    rw [U.dagger_comp, ih, U.dagger_inv _ (U.dagger_tensorPowBraiding _ _ _)]
    rfl

/-- A parametrisation of the morphisms out of a tensor power that carries the inner product to
the form of the dagger carries the braid action to a unitary one. -/
theorem exists_unitary_action {X Y : C} {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (L : H ≃ₗ[ℂ] (tensorPow X n ⟶ Y)) (hY : 𝟙 Y ≠ 0)
    (hL : ∀ x y : H, U.dagger (L x) ≫ L y = inner ℂ x y • 𝟙 Y) :
    ∃ ρ : BraidGroup n →* (H ≃ₗᵢ[ℂ] H), ∀ b x, L (ρ b x) = homBraidRep ℂ X n Y b (L x) := by
  let T : BraidGroup n → H →ₗ[ℂ] H := fun b =>
    L.symm.toLinearMap ∘ₗ homBraidRep ℂ X n Y b ∘ₗ L.toLinearMap
  have hT : ∀ b x, L (T b x) = homBraidRep ℂ X n Y b (L x) := fun b x =>
    L.apply_symm_apply _
  have hinner : ∀ b x y, inner ℂ (T b x) (T b y) = inner ℂ x y := fun b x y =>
    smul_left_injective ℂ hY <| by
      show _ • 𝟙 Y = _ • 𝟙 Y
      rw [← hL, ← hL, hT, hT, homBraidRep_apply, homBraidRep_apply, U.dagger_comp,
        U.dagger_inv _ (U.dagger_tensorPowBraidRep X n b), Category.assoc]
      exact congrArg (U.dagger (L x) ≫ ·) (Iso.hom_inv_id_assoc _ _)
  have hmul : ∀ a b x, T (a * b) x = T a (T b x) := fun a b x => L.injective <| by
    rw [hT, hT, hT, map_mul]
    rfl
  have h1 : ∀ x, T 1 x = x := fun x => L.injective <| by
    rw [hT, map_one]
    rfl
  refine ⟨{
    toFun := fun b =>
      { LinearEquiv.ofBijective (T b)
          ⟨fun x y h => by simpa [← hmul, h1] using congrArg (T b⁻¹) h,
            fun x => ⟨T b⁻¹ x, by rw [← hmul, mul_inv_cancel, h1]⟩⟩ with
        norm_map' := fun x => by
          show ‖T b x‖ = ‖x‖
          rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner] }
    map_one' := LinearIsometryEquiv.ext h1
    map_mul' := fun a b => LinearIsometryEquiv.ext (hmul a b) }, hT⟩

end Canon.UnitaryStructure

namespace Canon.Witness.HilbertSpace

/-- The morphisms from a tensor power into the line, with the inner product of the dagger and the
unitary braid action. -/
theorem exists_functional_action (X : Hilb) (n : ℕ) :
    ∃ (L : EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n).carrier)) ≃ₗ[ℂ]
          (tensorPow X n ⟶ (𝟙_ Hilb)))
      (ρ : BraidGroup n →* (EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n).carrier)) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n).carrier)))),
      (∀ x y, unitaryStructure.dagger (L x) ≫ L y = inner ℂ x y • 𝟙 (𝟙_ Hilb)) ∧
        ∀ b x, L (ρ b x) = homBraidRep ℂ X n (𝟙_ Hilb) b (L x) := by
  let e := stdOrthonormalBasis ℂ (tensorPow X n).carrier
  let L : EuclideanSpace ℂ (Fin (Module.finrank ℂ (tensorPow X n).carrier)) ≃ₗ[ℂ]
      (tensorPow X n ⟶ (𝟙_ Hilb)) :=
    { toFun := fun x => ofLin (e.toBasis.constr ℂ fun i => x i)
      map_add' := fun x y => hom_ext <| e.toBasis.ext fun i => by
        show e.toBasis.constr ℂ (fun i => (x + y) i) (e.toBasis i) =
          e.toBasis.constr ℂ (fun i => x i) (e.toBasis i) +
            e.toBasis.constr ℂ (fun i => y i) (e.toBasis i)
        simp only [Module.Basis.constr_basis]
        rfl
      map_smul' := fun z x => hom_ext <| e.toBasis.ext fun i => by
        show e.toBasis.constr ℂ (fun i => (z • x) i) (e.toBasis i) =
          z • e.toBasis.constr ℂ (fun i => x i) (e.toBasis i)
        simp only [Module.Basis.constr_basis]
        rfl
      invFun := fun f => WithLp.toLp 2 fun i => lin f (e i)
      left_inv := fun x => by
        ext i
        show e.toBasis.constr ℂ (fun j => x j) (e i) = x i
        rw [← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis]
      right_inv := fun f => hom_ext <| e.toBasis.ext fun i => by
        show e.toBasis.constr ℂ (fun j => lin f (e j)) (e.toBasis i) = lin f (e.toBasis i)
        rw [Module.Basis.constr_basis, OrthonormalBasis.coe_toBasis] }
  have hL : ∀ x y, unitaryStructure.dagger (L x) ≫ L y = inner ℂ x y • 𝟙 (𝟙_ Hilb) := by
    intro x y
    refine hom_ext <| LinearMap.ext_ring ?_
    let a := LinearMap.adjoint (e.toBasis.constr ℂ fun i => x i) (1 : ℂ)
    have ha : ∀ i, inner ℂ (e i) a = conj (x i) := fun i => by
      show inner ℂ (e i) (LinearMap.adjoint (e.toBasis.constr ℂ fun i => x i) (1 : ℂ)) = _
      rw [LinearMap.adjoint_inner_right, ← OrthonormalBasis.coe_toBasis,
        Module.Basis.constr_basis]
      simp [RCLike.inner_apply]
    show e.toBasis.constr ℂ (fun i => y i) a = inner ℂ x y • (1 : ℂ)
    conv_lhs => rw [← e.sum_repr' a]
    rw [map_sum, PiLp.inner_apply, smul_eq_mul, mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis,
      OrthonormalBasis.coe_toBasis, ha, smul_eq_mul, RCLike.inner_apply, mul_comm]
  obtain ⟨ρ, hρ⟩ := unitaryStructure.exists_unitary_action L (fun h => one_ne_zero (α := ℂ) <|
    (LinearMap.congr_fun (congrArg lin h) (1 : ℂ))) hL
  exact ⟨L, ρ, hL, hρ⟩

end Canon.Witness.HilbertSpace

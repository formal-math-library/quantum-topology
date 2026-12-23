import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint

/-!
# Maps of the coadjoint representation keep nilpotent vectors

A map between the duals of representations is the transpose of a map that commutes with the points
of the group. So the invariant polynomials on the coadjoint representation pull back to invariant
ones along its endomorphisms, and these map nilpotent vectors to nilpotent vectors.

## Main results

* `SatakeTheory.MainEquivalence.exists_transpose`: maps between dual representations.
* `SatakeTheory.MainEquivalence.isNilpotentCoadjoint_lTensor`: nilpotent vectors.
-/

universe u

open CategoryTheory HopfAlgebra
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **A map between dual representations** is the transpose of a linear map that commutes with the
points of the group. -/
theorem exists_transpose {M N : FDComod k H} (g : M.dual ⟶ N.dual) :
    ∃ γ : N →ₗ[k] M, (∀ (φ : Module.Dual k M) (v : N),
        (show Module.Dual k N from FDComod.Hom.toLinearMap g φ) v = φ (γ v)) ∧
      ∀ (x : WithConv (H →ₐ[k] k)) (v : N),
        γ (FDComod.act x.ofConv.toLinearMap N v) = FDComod.act x.ofConv.toLinearMap M (γ v) := by
  let L : Module.Dual k M →ₗ[k] Module.Dual k N := FDComod.Hom.toLinearMap g
  let γ : N →ₗ[k] M := (Module.evalEquiv k M).symm.toLinearMap ∘ₗ L.dualMap ∘ₗ Module.Dual.eval k N
  have hγ (φ v) : L φ v = φ (γ v) :=
    (Module.apply_evalEquiv_symm_apply k M φ (L.dualMap (Module.Dual.eval k N v))).symm
  have hd (V : FDComod k H) (φ v) : dualTensorHom k V H (FDComod.dualCoact V φ) v =
      antipode k (FDComod.coeffMap V φ v) := by
    change dualTensorHomEquiv k V H (FDComod.dualCoact V φ) v = _
    simp [FDComod.dualCoact]
  have hL (t : Module.Dual k M ⊗[k] H) (v : N) :
      dualTensorHom k N H (L.rTensor H t) v = dualTensorHom k M H t (γ v) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul ψ a => simp [hγ]
  have key (φ v) : antipode k (FDComod.coeffMap N (L φ) v) =
      antipode k (FDComod.coeffMap M φ (γ v)) := by
    rw [← hd, ← hd, ← hL]
    exact congrArg (dualTensorHom k N H · v) (LinearMap.congr_fun (FDComod.Hom.comm g) φ)
  refine ⟨γ, hγ, fun x v => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)⟩
  rw [map_sub, sub_eq_zero, ← hγ, FDComod.apply_act, FDComod.apply_act, ← inv_inv x]
  exact congrArg x⁻¹.ofConv (key φ v)

/-- **Endomorphisms of the coadjoint representation keep nilpotent vectors.** -/
theorem isNilpotentCoadjoint_lTensor [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (g : coadjointComodule k H ⟶ coadjointComodule k H) {A : Type u} [CommRing A] [Algebra k A]
    {s : A ⊗[k] Module.Dual k (PointDerivation k H)} (hs : IsNilpotentCoadjoint s) :
    IsNilpotentCoadjoint ((show
      Module.Dual k (PointDerivation k H) →ₗ[k] Module.Dual k (PointDerivation k H) from
        FDComod.Hom.toLinearMap g).lTensor A s) := by
  let L : Module.Dual k (PointDerivation k H) →ₗ[k] Module.Dual k (PointDerivation k H) :=
    FDComod.Hom.toLinearMap g
  obtain ⟨γ, h₁, h₂⟩ : ∃ γ : PointDerivation k H →ₗ[k] PointDerivation k H,
      (∀ f ξ, L f ξ = f (γ ξ)) ∧ ∀ x ξ, γ (lieAdjointRepresentation k H x ξ) =
        lieAdjointRepresentation k H x (γ ξ) := by
    obtain ⟨γ, h₁, h₂⟩ := exists_transpose g
    exact ⟨γ, h₁, fun x ξ => (congrArg γ (convAction_adjointComodule_point x.ofConv ξ).symm).trans
      ((h₂ x ξ).trans (convAction_adjointComodule_point x.ofConv (γ ξ)))⟩
  have hL (t) : coadjointValue (L.lTensor A t) = coadjointValue t ∘ₗ γ := by
    induction t with
    | zero => simp [coadjointValue]
    | tmul a f => exact LinearMap.ext fun ξ => congrArg (· • a) (h₁ f ξ)
    | add t t' h h' =>
      rw [map_add, coadjointValue, map_add, coadjointValue, map_add, LinearMap.add_comp]
      exact congrArg₂ _ h h'
  let Γ := SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ γ)
  refine isNilpotentCoadjoint_iff_points.2 fun n hn f hf hinv => ?_
  have hΓ : SymmetricAlgebra.lift (coadjointValue (L.lTensor A s)) =
      (SymmetricAlgebra.lift (coadjointValue s)).comp Γ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by simp [Γ, hL])
  refine (AlgHom.congr_fun hΓ f).trans
    (isNilpotentCoadjoint_iff_points.1 hs n hn (Γ f) ?_ fun x => ?_)
  · refine (?_ : Submodule.map Γ.toLinearMap _ ≤ _) (Submodule.mem_map_of_mem hf)
    rw [Submodule.map_pow, ← LinearMap.range_comp]
    refine pow_le_pow_left' ?_ n
    rintro _ ⟨ξ, rfl⟩
    exact ⟨γ ξ, by simp [Γ]⟩
  · have h : (adjointOnPolynomials x).comp Γ = Γ.comp (adjointOnPolynomials x) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by simp [Γ, adjointOnPolynomials, h₂])
    exact (AlgHom.congr_fun h f).trans (congrArg Γ (hinv x))

end SatakeTheory.MainEquivalence

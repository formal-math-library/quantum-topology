/-
Flasque complexes of functors on algebras: Galois extensions of fields.
-/
import Canon.AlgebraicGeometry.Morphisms.GaloisCovering
import Canon.Lemmas.StatementNotions.EtaleCohomology.Descent
import Canon.Lemmas.StatementNotions.EtaleCohomology.Products
import Mathlib.RingTheory.Etale.Field

/-!
# Values of flasque complexes at Galois extensions

Let `M / F` be a finite Galois extension with group `G`. For a flasque complex `J` the group `J(M)`
has `J(F)` for its invariants, and its identity is a trace.

## Main results

* `EtaleCohomology.FlasqueComplex.galoisAction`.
* `EtaleCohomology.FlasqueComplex.exists_sum_galoisAction_eq`: the identity is a trace.
* `EtaleCohomology.FlasqueComplex.exists_map_eq_of_galoisAction`: invariants.
-/

universe u

open TensorProduct Function

namespace StatementNotions.EtaleCohomology

/-- A finite separable extension of fields is étale. -/
theorem etale_of_isSeparable (F M : Type*) [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] [Algebra.IsSeparable F M] : Algebra.Etale F M where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable F M
  finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance

namespace FlasqueComplex

variable {k : Type u} [CommRing k] (J : FlasqueComplex k) (n : ℕ) (F M : Type u) [Field F] [Field M]
  [Algebra k F] [Algebra k M] [Algebra F M] [IsScalarTower k F M]

/-- The Galois group acts on the values of a complex of functors. -/
def galoisAction : Gal(M/F) →* AddMonoid.End (J.obj n M) where
  toFun σ := J.map n ((σ : M →ₐ[F] M).restrictScalars k)
  map_one' := AddMonoidHom.ext fun x => J.map_id n x
  map_mul' σ τ := AddMonoidHom.ext fun x => J.map_comp n ((σ : M →ₐ[F] M).restrictScalars k)
    ((τ : M →ₐ[F] M).restrictScalars k) x

variable {F M} in
theorem galoisAction_apply (σ : Gal(M/F)) (x : J.obj n M) :
    J.galoisAction n F M σ x = J.map n ((σ : M →ₐ[F] M).restrictScalars k) x :=
  rfl

variable {F M} in
/-- The differential is equivariant. -/
theorem d_galoisAction (σ : Gal(M/F)) (x : J.obj n M) :
    J.d n M (J.galoisAction n F M σ x) = J.galoisAction (n + 1) F M σ (J.d n M x) :=
  J.d_map n _ x

variable [FiniteDimensional F M] [IsGalois F M]

variable (k) in
/-- The projections of `M ⊗[F] M = ∏ M`. -/
noncomputable def tensorProj (τ : Gal(M/F)) : M ⊗[F] M →ₐ[k] M :=
  (Pi.evalAlgHom k (fun _ : Gal(M/F) => M) τ).comp
    ((IsGalois.tensorEquivPi F M).restrictScalars k)

variable {F M} in
theorem tensorProj_tmul (τ : Gal(M/F)) (a b : M) : tensorProj k F M τ (a ⊗ₜ b) = a * τ b := by
  change Algebra.galoisTensorHom F M Gal(M/F) (a ⊗ₜ b) τ = _
  simp [Algebra.galoisTensorHom]

/-- The values at `M ⊗[F] M` are functions on the Galois group. -/
theorem bijective_tensorProj :
    Bijective fun (x : J.obj n (M ⊗[F] M)) τ => J.map n (tensorProj k F M τ) x := by
  have h := (J.bijective_pi n fun _ : Gal(M/F) => M).comp
    (J.bijective_map_algEquiv n ((IsGalois.tensorEquivPi F M).restrictScalars k))
  convert h using 3
  exact J.map_comp _ _ _ _

/-- The identity of the values at a Galois extension is a trace. -/
theorem exists_sum_galoisAction_eq : ∃ θ : J.obj n M →+ J.obj n M, ∀ x,
    ∑ σ, J.galoisAction n F M σ (θ (J.galoisAction n F M σ⁻¹ x)) = x := by
  classical
  have := etale_of_isSeparable F M
  obtain ⟨ρ, h1, h2⟩ := J.exists_retraction n F M
  let e : J.obj n (M ⊗[F] M) ≃+ (Gal(M/F) → J.obj n M) :=
    AddEquiv.ofBijective (AddMonoidHom.pi fun τ => J.map n (tensorProj k F M τ))
      (J.bijective_tensorProj n F M)
  refine ⟨(ρ M).comp (e.symm.toAddMonoidHom.comp
    (AddMonoidHom.single (fun _ : Gal(M/F) => J.obj n M) 1)), fun x => ?_⟩
  have h4 : ∀ (σ τ : Gal(M/F)) (y : Gal(M/F) → J.obj n M), J.map n (tensorProj k F M τ)
      (J.map n ((Algebra.TensorProduct.map (σ : M →ₐ[F] M) (AlgHom.id F M)).restrictScalars k)
        (e.symm y)) = J.galoisAction n F M σ (y (σ⁻¹ * τ)) := fun σ τ y => by
    have h : (tensorProj k F M τ).comp ((Algebra.TensorProduct.map (σ : M →ₐ[F] M)
        (AlgHom.id F M)).restrictScalars k) =
        ((σ : M →ₐ[F] M).restrictScalars k).comp (tensorProj k F M (σ⁻¹ * τ)) := by
      refine AlgHom.ext fun z => ?_
      induction z with
      | zero => simp only [map_zero]
      | add a b ha hb => rw [map_add, ha, hb, map_add]
      | tmul a b =>
        refine (tensorProj_tmul (k := k) τ _ _).trans ?_
        refine Eq.trans ?_ (congrArg σ (tensorProj_tmul (k := k) (σ⁻¹ * τ) a b)).symm
        rw [map_mul, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ, mul_inv_cancel]
        rfl
    rw [← J.map_comp, h, J.map_comp]
    exact congrArg _ (congrFun (e.apply_symm_apply y) _)
  have h3 : ∑ σ : Gal(M/F), J.map n ((Algebra.TensorProduct.map (σ : M →ₐ[F] M)
      (AlgHom.id F M)).restrictScalars k) (e.symm (Pi.single 1 (J.galoisAction n F M σ⁻¹ x))) =
      J.map n (Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[F] M) x := by
    refine e.injective (funext fun τ => ?_)
    change J.map n (tensorProj k F M τ) _ = J.map n (tensorProj k F M τ) _
    have h : (tensorProj k F M τ).comp Algebra.TensorProduct.includeLeft = AlgHom.id k M :=
      AlgHom.ext fun a => (tensorProj_tmul (k := k) τ a 1).trans (by simp)
    rw [map_sum, ← J.map_comp, h, J.map_id, Finset.sum_eq_single τ]
    · rw [h4, inv_mul_cancel, Pi.single_eq_same]
      exact (DFunLike.congr_fun (map_mul (J.galoisAction n F M) τ τ⁻¹) x).symm.trans (by simp)
    · intro σ _ hσ
      rw [h4, Pi.single_eq_of_ne fun h => hσ (inv_mul_eq_one.1 h), map_zero]
    · simp
  refine Eq.trans ?_ (h1 M x)
  rw [← h3, map_sum]
  exact Finset.sum_congr rfl fun σ _ => h2 M M (σ : M →ₐ[F] M) _

variable {F M} in
/-- The values at a field are the invariants of the values at a Galois extension. -/
theorem exists_map_eq_of_galoisAction {x : J.obj n M} (hx : ∀ σ, J.galoisAction n F M σ x = x) :
    ∃ y, J.map n (IsScalarTower.toAlgHom k F M) y = x := by
  have := etale_of_isSeparable F M
  refine J.exists_map_eq n ((J.bijective_tensorProj n F M).1 (funext fun τ => ?_))
  change J.map n _ _ = J.map n _ _
  rw [← J.map_comp, ← J.map_comp]
  have h1 : (tensorProj k F M τ).comp Algebra.TensorProduct.includeLeft = AlgHom.id k M :=
    AlgHom.ext fun a => (tensorProj_tmul (k := k) τ a 1).trans (by simp)
  have h2 : (tensorProj k F M τ).comp ((Algebra.TensorProduct.includeRight :
      M →ₐ[F] M ⊗[F] M).restrictScalars k) = (τ : M →ₐ[F] M).restrictScalars k :=
    AlgHom.ext fun a => (tensorProj_tmul (k := k) τ 1 a).trans (one_mul _)
  rw [h1, h2, J.map_id]
  exact (hx τ).symm

end FlasqueComplex

end StatementNotions.EtaleCohomology

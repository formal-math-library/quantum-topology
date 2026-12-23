import Canon.RepresentationTheory.Stratified.Basic

/-!
# The dual of a module twisted by an anti-automorphism: first properties

The dual `Module.TwistedDual ψ M` of the zero module is zero, isomorphic modules have isomorphic
duals, and the dual of a direct sum is the direct sum of the duals.
-/

namespace Module.TwistedDual

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] (ψ : A ≃ₐ[k] Aᵐᵒᵖ)
  {M M' : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup M'] [Module k M'] [Module A M'] [IsScalarTower k A M']

omit [Module A M] [IsScalarTower k A M] in
/-- The dual of the zero module is zero. -/
theorem subsingleton [Subsingleton M] : Subsingleton (TwistedDual ψ M) :=
  ⟨fun f g => LinearMap.ext fun m => by
    rw [Subsingleton.elim m 0]
    exact ((show Module.Dual k M from f).map_zero).trans (show Module.Dual k M from g).map_zero.symm⟩

/-- Isomorphic modules have isomorphic duals: a functional `f` on `M` goes to `f ∘ e⁻¹`. -/
def congr (e : M ≃ₗ[A] M') : TwistedDual ψ M ≃ₗ[A] TwistedDual ψ M' where
  toFun f := (show Module.Dual k M from f) ∘ₗ e.symm.toLinearMap.restrictScalars k
  invFun g := (show Module.Dual k M' from g) ∘ₗ e.toLinearMap.restrictScalars k
  map_add' _ _ := rfl
  map_smul' a f := LinearMap.ext fun m' => by
    show (show Module.Dual k M from f) ((ψ a).unop • e.symm m') =
      (show Module.Dual k M from f) (e.symm ((ψ a).unop • m'))
    rw [e.symm.map_smul]
  left_inv f := LinearMap.ext fun m => by
    show (show Module.Dual k M from f) (e.symm (e m)) = (show Module.Dual k M from f) m
    rw [e.symm_apply_apply]
  right_inv g := LinearMap.ext fun m' => by
    show (show Module.Dual k M' from g) (e (e.symm m')) = (show Module.Dual k M' from g) m'
    rw [e.apply_symm_apply]

/-- The dual of a direct sum is the direct sum of the duals: a functional `f` on `M × M'` goes
to its restrictions to the two summands. -/
def prodEquiv : TwistedDual ψ (M × M') ≃ₗ[A] TwistedDual ψ M × TwistedDual ψ M' where
  toFun f := ((show Module.Dual k (M × M') from f) ∘ₗ LinearMap.inl k M M',
    (show Module.Dual k (M × M') from f) ∘ₗ LinearMap.inr k M M')
  invFun g := (show Module.Dual k M from g.1).coprod (show Module.Dual k M' from g.2)
  map_add' _ _ := rfl
  map_smul' a f := Prod.ext
    (LinearMap.ext fun m => by
      show (show Module.Dual k (M × M') from f) ((ψ a).unop • (m, (0 : M'))) =
        (show Module.Dual k (M × M') from f) ((ψ a).unop • m, (0 : M'))
      rw [Prod.smul_mk, smul_zero])
    (LinearMap.ext fun m' => by
      show (show Module.Dual k (M × M') from f) ((ψ a).unop • ((0 : M), m')) =
        (show Module.Dual k (M × M') from f) ((0 : M), (ψ a).unop • m')
      rw [Prod.smul_mk, smul_zero])
  left_inv f := LinearMap.ext fun x => by
    show (show Module.Dual k (M × M') from f) (x.1, 0) +
      (show Module.Dual k (M × M') from f) (0, x.2) = (show Module.Dual k (M × M') from f) x
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv g := Prod.ext
    (LinearMap.ext fun m => by
      show (show Module.Dual k M from g.1) m + (show Module.Dual k M' from g.2) 0 =
        (show Module.Dual k M from g.1) m
      rw [map_zero, add_zero])
    (LinearMap.ext fun m' => by
      show (show Module.Dual k M from g.1) 0 + (show Module.Dual k M' from g.2) m' =
        (show Module.Dual k M' from g.2) m'
      rw [map_zero, zero_add])

end Module.TwistedDual

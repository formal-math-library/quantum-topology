import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Cycles modulo boundaries along a linear equivalence

Two descriptions of the homology of a complex of modules are compared: the kernel of the outgoing
differential modulo the image of the incoming one, and the image of the cycles in the quotient
of the chains by the boundaries.

## Main definitions

* `LinearMap.kerQuotRangeEquivMapMkQ`: for `f : L → M` and `g : M → N` with `g ∘ f = 0` and a
  linear equivalence `e : M ≃ M'`, the quotient `ker g / range f` is the image of `e (ker g)` in
  `M' / e (range f)`.

## Main results

* `LinearMap.kerQuotRangeEquivMapMkQ_mk`: the class of a cycle `z` goes to the class of `e z`.
* `HomologicalComplex.exists_ker_eq_iCycles_and_homologyπ`: in a complex of modules, the homology
  class of a cycle is the class of the corresponding element of the kernel.
-/

universe u

open CategoryTheory

section LinearAlgebra

variable {R L M N M' : Type*} [Ring R] [AddCommGroup L] [Module R L] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']

/-- Cycles modulo boundaries are carried along a linear equivalence of the middle terms: for
`f : L → M` and `g : M → N` with `g ∘ f = 0` and a linear equivalence `e : M ≃ M'`, the quotient
of the kernel of `g` by the image of `f` is the image of `Z' = e (ker g)` in the quotient of
`M'` by `B' = e (range f)`. -/
noncomputable def LinearMap.kerQuotRangeEquivMapMkQ (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hgf : ∀ x, f x ∈ LinearMap.ker g) (e : M ≃ₗ[R] M') (Z' B' : Submodule R M')
    (hZ : (LinearMap.ker g).map (e : M →ₗ[R] M') = Z')
    (hB : (LinearMap.range f).map (e : M →ₗ[R] M') = B') :
    (LinearMap.ker g ⧸ LinearMap.range (f.codRestrict (LinearMap.ker g) hgf)) ≃ₗ[R]
      Z'.map B'.mkQ :=
  have hker : LinearMap.ker (B'.mkQ ∘ₗ (e : M →ₗ[R] M') ∘ₗ (LinearMap.ker g).subtype) =
      LinearMap.range (f.codRestrict (LinearMap.ker g) hgf) := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, ← hB, Submodule.mem_map,
      LinearEquiv.coe_coe, Submodule.subtype_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩
      exact ⟨x, Subtype.ext (e.injective hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩
  have hrange : LinearMap.range (B'.mkQ ∘ₗ (e : M →ₗ[R] M') ∘ₗ (LinearMap.ker g).subtype) =
      Z'.map B'.mkQ := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, hZ]
  (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((LinearMap.quotKerEquivRange _).trans (LinearEquiv.ofEq _ _ hrange))

/-- Under `LinearMap.kerQuotRangeEquivMapMkQ` the class of a cycle `z` goes to the class of
`e z`. -/
theorem LinearMap.kerQuotRangeEquivMapMkQ_mk (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hgf : ∀ x, f x ∈ LinearMap.ker g) (e : M ≃ₗ[R] M') (Z' B' : Submodule R M')
    (hZ : (LinearMap.ker g).map (e : M →ₗ[R] M') = Z')
    (hB : (LinearMap.range f).map (e : M →ₗ[R] M') = B') (z : LinearMap.ker g) :
    (LinearMap.kerQuotRangeEquivMapMkQ f g hgf e Z' B' hZ hB (Submodule.Quotient.mk z) :
      M' ⧸ B') = B'.mkQ (e z) :=
  rfl

end LinearAlgebra

/-- In a complex of modules, the homology class of a cycle `z` corresponds, in the description
of the homology as the kernel of the outgoing differential modulo the image of the incoming one,
to the class of `z` as an element of the kernel. -/
theorem HomologicalComplex.exists_ker_eq_iCycles_and_homologyπ {R : Type*} [Ring R] {ι : Type*}
    {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{u} R) c) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) (z : K.cycles j) :
    ∃ w : LinearMap.ker (K.d j k).hom, (w : K.X j) = (K.iCycles j).hom z ∧
      (K.homologyIsoSc' i j k hi hk ≪≫ (K.sc' i j k).moduleCatHomologyIso).hom.hom
        ((K.homologyπ j).hom z) = Submodule.Quotient.mk w := by
  have h1 : K.homologyπ j ≫ (K.homologyIsoSc' i j k hi hk ≪≫
      (K.sc' i j k).moduleCatHomologyIso).hom =
      (K.cyclesIsoSc' i j k hi hk).hom ≫ (K.sc' i j k).moduleCatCyclesIso.hom ≫
        (K.sc' i j k).moduleCatLeftHomologyData.π := by
    rw [Iso.trans_hom, ← Category.assoc, K.π_homologyIsoSc'_hom i j k hi hk, Category.assoc,
      ShortComplex.π_moduleCatCyclesIso_hom]
  have h2 : (K.cyclesIsoSc' i j k hi hk).hom ≫ (K.sc' i j k).moduleCatCyclesIso.hom ≫
      (K.sc' i j k).moduleCatLeftHomologyData.i = K.iCycles j := by
    rw [ShortComplex.moduleCatCyclesIso_hom_i, K.cyclesIsoSc'_hom_iCycles i j k hi hk]
  exact ⟨(K.sc' i j k).moduleCatCyclesIso.hom.hom ((K.cyclesIsoSc' i j k hi hk).hom.hom z),
    congrArg (fun f => f.hom z) h2, congrArg (fun f => f.hom z) h1⟩

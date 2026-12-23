import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Cokernels of transposed maps of lattices

An injective map of lattices with finite cokernel and its transpose are given by one diagonal matrix
in suitable bases. So their cokernels are isomorphic.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_quotient_dualMap_addEquiv`
-/

open Module

namespace SatakeTheory.MainEquivalence

/-- Two maps of lattices with the same diagonal matrix have isomorphic cokernels. -/
theorem nonempty_quotient_addEquiv_of_bases {ι M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup M'] [AddCommGroup N'] {f : M →+ N} {f' : M' →+ N'} {a : ι → ℤ}
    (c : Basis ι ℤ M) (b : Basis ι ℤ N) (h : ∀ i, f (c i) = a i • b i) (c' : Basis ι ℤ M')
    (b' : Basis ι ℤ N') (h' : ∀ i, f' (c' i) = a i • b' i) :
    Nonempty (N ⧸ f.range ≃+ N' ⧸ f'.range) := by
  let e := b.equiv b' (.refl ι)
  let s := c.equiv c' (.refl ι)
  have hs : (e : N →+ N').comp f = f'.comp (s : M →+ M') := by
    have : e.toLinearMap ∘ₗ f.toIntLinearMap = f'.toIntLinearMap ∘ₗ s.toLinearMap :=
      c.ext fun i ↦ by simp [e, s, h, h']
    exact congrArg LinearMap.toAddMonoidHom this
  refine ⟨QuotientAddGroup.congr _ _ e.toAddEquiv
    ((AddMonoidHom.map_range _ _).trans ((congrArg AddMonoidHom.range hs).trans ?_))⟩
  rw [← AddMonoidHom.map_range, AddMonoidHom.range_eq_top.2 s.surjective,
    ← AddMonoidHom.range_eq_map]

/-- **A map of lattices with finite cokernel and its transpose have isomorphic cokernels.** -/
theorem nonempty_quotient_dualMap_addEquiv {M N : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {f : M →+ N}
    (hf : Function.Injective f) [Finite (N ⧸ f.range)] :
    Nonempty (N ⧸ f.range ≃+
      Module.Dual ℤ M ⧸ (f.toIntLinearMap.dualMap.toAddMonoidHom).range) := by
  classical
  let g := f.toIntLinearMap
  have : Finite (N ⧸ LinearMap.range g) := ‹Finite (N ⧸ f.range)›
  obtain ⟨b, a, d, hd⟩ := (LinearMap.range g).exists_smith_normal_form_of_rank_eq
    (Free.chooseBasis ℤ N) ((Submodule.finiteQuotient_iff _).1 this)
  let c := d.map (LinearEquiv.ofInjective g hf).symm
  have h (i) : f (c i) = a i • b i := (congrArg Subtype.val
    ((LinearEquiv.ofInjective g hf).apply_symm_apply (d i))).trans (hd i)
  refine nonempty_quotient_addEquiv_of_bases c b h b.dualBasis c.dualBasis fun i ↦ c.ext fun j ↦ ?_
  change b.dualBasis i (f (c j)) = a i • c.dualBasis i (c j)
  rw [h, map_zsmul, b.dualBasis_apply_self, c.dualBasis_apply_self]
  split_ifs with hij
  · rw [hij]
  · rw [smul_zero, smul_zero]

end SatakeTheory.MainEquivalence

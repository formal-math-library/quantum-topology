import Canon.MainEquivalence.Isogeny
import Canon.MainEquivalence.Product

/-!
# Doubled groups

A doubled group of `G` is a group `M` with an isogeny `G × G × Z → M` for a torus `Z`, such that the
diagonal of the dual group `Ĝ` is a homomorphism to the dual group of `M`.  The example is the Levi
subgroup of `PGL₂ₙ` with two blocks, for `G = SLₙ`.

## Main definitions

* `MainEquivalence.DoubledGroup`: doubled groups, on functions.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd']

/-- **A doubled group**: an isogeny `hom` from `G × G × Z` to `M` for a torus `Z`, with the dual
isogeny `dualHom`, on functions.  The kernel embeds in `Z` and acts trivially on the representations
`V ⊗ V`, `V` a representation of `G`.  The dual group of `M` maps to that of `G` in two ways, `fst`
and `snd`, and both have the section `diagonal`. -/
structure DoubledGroup (Z : Type u) [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
    (P : Pinning k H Λ) (Pd : Pinning k Hd (Module.Dual ℤ Λ)) (P' : Pinning k H' Λ')
    (Pd' : Pinning k Hd' (Module.Dual ℤ Λ')) where
  hom : H' →ₐc[k] (H ⊗[k] H) ⊗[k] AddMonoidAlgebra k Z
  characters : Λ' →+ (Λ × Λ) × Z
  dualHom : (Hd ⊗[k] Hd) ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z) →ₐc[k] Hd'
  fst : Hd →ₐc[k] Hd'
  snd : Hd →ₐc[k] Hd'
  diagonal : Hd' →ₐc[k] Hd
  exists_isIsogeny : ∃ (PP : Pinning k (H ⊗[k] H) (Λ × Λ)) (T : Pinning k (AddMonoidAlgebra k Z) Z)
    (Q : Pinning k ((H ⊗[k] H) ⊗[k] AddMonoidAlgebra k Z) ((Λ × Λ) × Z)),
    IsProduct P P PP (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧
      Function.Injective T.torus ∧
      IsProduct PP T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _) ∧ IsIsogeny Q P' hom characters
  exists_isIsogeny_dual : ∃ (PP : Pinning k (Hd ⊗[k] Hd) (Module.Dual ℤ (Λ × Λ)))
    (T : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z))
    (Q : Pinning k ((Hd ⊗[k] Hd) ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z))
      (Module.Dual ℤ ((Λ × Λ) × Z))),
    IsProduct Pd Pd PP (LinearMap.fst ℤ Λ Λ).dualMap.toAddMonoidHom
        (LinearMap.snd ℤ Λ Λ).dualMap.toAddMonoidHom ∧
      Function.Injective T.torus ∧
      IsProduct PP T Q (LinearMap.fst ℤ (Λ × Λ) Z).dualMap.toAddMonoidHom
        (LinearMap.snd ℤ (Λ × Λ) Z).dualMap.toAddMonoidHom ∧
      IsIsogeny Pd' Q dualHom characters.toIntLinearMap.dualMap.toAddMonoidHom
  exists_mem_range : ∀ x, ∃ c, (x, c) ∈ characters.range
  mem_range : ∀ x, ((x, x), 0) ∈ characters.range
  fst_apply : ∀ a, fst a = dualHom ((a ⊗ₜ 1) ⊗ₜ 1)
  snd_apply : ∀ a, snd a = dualHom ((1 ⊗ₜ a) ⊗ₜ 1)
  diagonal_apply : ∀ a b c, diagonal (dualHom ((a ⊗ₜ b) ⊗ₜ c)) = counit (R := k) c • (a * b)

end MainEquivalence

end

import Canon.NumberTheory.ClassFieldTheory.FunctionField
import Canon.NumberTheory.ClassFieldTheory.Reciprocity
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open scoped TensorProduct

universe u v

namespace FunctionField

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The norm subgroup `N(J_F) ⊆ J_K` of a finite extension `F/K` of function fields over `k`: the
idèles `a` of `K` such that at every place `v` of `K`, `a_v` is the norm of a unit of
`K_v ⊗_K F = ∏_{w | v} F_w`, i.e. a product of local norms from the `F_w`, `w | v`. It is the
image of the idèle norm `J_F → J_K`. For `F/K` not finite it is trivial (the norm is `1`).
See more: milne-adt, §A, unnumbered, prose after Lemma A.10.
See more: frenkel-lectures-langlands-cft, p. 14, prose.
Catalogue: nt-def-reciprocity-law-class-field-theory. -/
def IdeleGroup.localNormSubgroup (F : Type v) [Field F] [Algebra K F] :
    Subgroup (IdeleGroup k K) :=
  ⨅ w : Place k K, ((Units.map (Algebra.norm w.Completion :
      w.Completion ⊗[K] F →* w.Completion)).range).comap
    (Units.map (RestrictedProduct.evalMonoidHom (fun x : Place k K => x.Completion) w))

variable (Ks : Type v) [Field Ks] [Algebra K Ks]

/-- The reciprocity law holds for `K/k`, for a given homomorphism `r : J_K → Gal(K^ab/K)`, with
`K^ab` the maximal abelian extension of `K` in a separable closure `Ks` of `K`: for
every finite abelian extension `F ⊆ K^ab` of `K`, the map `(·, F/K) : a ↦ r(a)|_F` induces an
isomorphism `C_K/N C_F ≅ Gal(F/K)`. That is, it is onto `Gal(F/K)` and its kernel is
`K^× · N(J_F)`, the preimage of `N C_F` in `J_K`.
Here `r` is an arbitrary homomorphism and is otherwise unconstrained: no Frobenius or
local-global normalisation (no compatibility with local reciprocity maps) is imposed. Since the
target is abelian, `a ↦ r(a)⁻¹` satisfies the predicate whenever `r` does, so the predicate does
not single out Milne's `(·, K)`, and asserting that some `r` satisfies it is a weaker statement.
See more: milne-adt, §A, unnumbered, prose after Lemma A.10.
See more: frenkel-lectures-langlands-cft, p. 14, prose.
Catalogue: nt-def-reciprocity-law-class-field-theory. -/
def IsReciprocityLaw [IsSepClosure K Ks]
    (r : IdeleGroup k K →* Gal(↥(maximalAbelianExtension K Ks)/K)) : Prop :=
  ∀ (F : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K F]
    [IsAbelianGalois K F],
    Function.Surjective ((AlgEquiv.restrictNormalHom F).comp r) ∧
      ((AlgEquiv.restrictNormalHom F).comp r).ker =
        IdeleGroup.principal k K ⊔ IdeleGroup.localNormSubgroup k K F

end FunctionField

namespace GaussianInt

open scoped Classical in
/-- The quartic (biquadratic) residue symbol `⟨α/π⟩` of Gauss, for `α ∈ ℤ[i]` and a prime `π` of
`ℤ[i]` with `π ∤ 2` and `π ∤ α`: the unique fourth root of unity `u ∈ {1, i, -1, -i}` with
`u ≡ α^{(Nπ-1)/4} mod π`, `Nπ = |ℤ[i]/(π)|` the norm. It is `i^k` for the first
`k ∈ {0, 1, 2}` with `π ∣ α^{(Nπ-1)/4} - i^k`, and `i^3 = -i` when there is none (then
`π ∣ α^{(Nπ-1)/4} + i`).
Original citation: Milne (2020), Class Field Theory, p. 243.
See more: Sharifi, Algebraic Number Theory, Definition 13.10.2 (n = 4, K = Q(i)).
Catalogue: nt-def-quartic-residue-symbol. -/
def quarticResidueSymbol (α π : GaussianInt) (_hπ : Prime π) (_h2 : ¬π ∣ 2) (_hα : ¬π ∣ α) :
    rootsOfUnity 4 GaussianInt :=
  (⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, by
    rw [mem_rootsOfUnity]; exact Units.ext (by decide)⟩ : rootsOfUnity 4 GaussianInt) ^
    (if π ∣ α ^ ((π.norm.natAbs - 1) / 4) - 1 then 0
      else if π ∣ α ^ ((π.norm.natAbs - 1) / 4) - ⟨0, 1⟩ then 1
      else if π ∣ α ^ ((π.norm.natAbs - 1) / 4) + 1 then 2 else 3 : ℕ)

end GaussianInt

end

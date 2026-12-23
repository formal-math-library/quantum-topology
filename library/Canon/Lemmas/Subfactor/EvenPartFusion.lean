import Canon.Lemmas.Subfactor.EvenPartRigid
import Canon.Lemmas.Subfactor.EvenPartSemisimple
import Canon.Lemmas.Subfactor.PowerClass
import Canon.Lemmas.Subfactor.TensorPowerIterate
import Canon.Lemmas.Subfactor.TensorPowerRank
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.ModuleLength
import Canon.Subfactor.PrincipalGraph

/-!
# The even part of a subfactor of finite depth is a fusion category

Let `N` be a subalgebra of a complex algebra `M`. If the tensor powers `M ⊗_N ⋯ ⊗_N M` are
finitely generated semisimple bimodules over `N` whose simple sub-bimodules have only scalar
endomorphisms, then every even bimodule is a finite direct sum of simple even bimodules, and the
simple even bimodules form a Schur class with finite-dimensional spaces of maps. If moreover `N`
has finite depth, there are finitely many of them up to isomorphism; if `M` has a bimodule map
onto `N` with a finite dual basis, the even bimodules have duals; and if the centre of `N` is
`ℂ`, the endomorphisms of the unit bimodule are the scalars. Together these say that the
category of the even bimodules is a fusion category (`Subfactor.isFusion_evenBimod`).

The even bimodules are direct summands of finite direct sums of tensor powers of `M` over `N`,
and the statements of this file are those of `Canon.Lemmas.Subfactor.PowerClass` for the class
of the even bimodules.

All the hypotheses hold for a subfactor `N ≤ M` of finite index and finite depth of factors of
type II₁, whose even part is therefore a fusion category (`Subfactor.isFusion_evenPart`, in
`Canon.Subfactor.EvenPart.Proofs.Fusion`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The even bimodules are direct summands of finite direct sums of tensor powers of the
bimodule `M` over `N`. -/
theorem isEvenBimodule_le_summandOfPowers :
    IsEvenBimodule N ≤ SummandOfPowers (subalgebraBimod N) :=
  fun _ hX => summandOfPowers_of_isEvenBimodule N hX

/-! ### Even bimodules are finitely generated semisimple modules -/

section Semisimple

variable (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
  (hfg : ∀ j : ℕ, Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))

include hss hfg in
/-- If the tensor powers are finitely generated semisimple bimodules over `N`, then every even
bimodule is a finitely generated semisimple module over the enveloping algebra of `N`. -/
theorem isSemisimpleModule_and_finite_of_isEvenBimodule {X : BimodCatB ℂ N}
    (hX : IsEvenBimodule N X) :
    IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat ∧
      Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X.toModuleCat :=
  isSemisimpleModule_and_finite_of_summandOfPowers N hss hfg
    (isEvenBimodule_le_summandOfPowers N X hX)

include hss hfg in
/-- If the tensor powers are finitely generated semisimple bimodules over `N`, then every even
bimodule is a direct sum of finitely many simple even bimodules. -/
theorem exists_bicone_simple_of_isEvenBimodule {X : BimodCatB ℂ N} (hX : IsEvenBimodule N X) :
    ∃ (n : ℕ) (S : Fin n → BimodCatB ℂ N) (b : Bicone S),
      (∀ i, Simple (S i) ∧ IsEvenBimodule N (S i)) ∧ Nonempty b.IsBilimit ∧
        Nonempty (X ≅ b.pt) :=
  exists_bicone_simple_of_le_summandOfPowers N hss hfg (IsEvenBimodule N)
    (isEvenBimodule_le_summandOfPowers N) hX

/-- Every simple even bimodule is isomorphic to a simple sub-bimodule of one of the tensor
powers: it is a direct summand of a finite direct sum of iterated tensor products, so it has a
non-zero map to one of them, which is injective. -/
theorem exists_linearEquiv_submodule_of_simple {X : BimodCatB ℂ N} (hX : IsEvenBimodule N X)
    (hs : Simple X) :
    ∃ (j : ℕ) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)),
      IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S ∧
        Nonempty (S ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X.toModuleCat) :=
  exists_linearEquiv_submodule_of_simple_of_summandOfPowers N
    (isEvenBimodule_le_summandOfPowers N X hX) hs

end Semisimple

/-! ### The simple even bimodules -/

section Simple

variable (hsch : ∀ (j : ℕ) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)),
  IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S →
    ∀ f : S →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S, ∃ z : ℂ, f = z • LinearMap.id)

include hsch in
/-- If the simple sub-bimodules of the tensor powers have only scalar endomorphisms, then so
have the simple even bimodules. -/
theorem exists_eq_smul_id_of_simple {X : BimodCatB ℂ N} (hX : IsEvenBimodule N X)
    (hs : Simple X) (f : X ⟶ X) : ∃ z : ℂ, f = z • 𝟙 X :=
  exists_eq_smul_id_of_simple_of_summandOfPowers N hsch
    (isEvenBimodule_le_summandOfPowers N X hX) hs f

include hsch in
/-- If the simple sub-bimodules of the tensor powers have only scalar endomorphisms, then the
space of maps between two simple even bimodules is finite dimensional: it is zero or spanned by
an isomorphism. -/
theorem finite_hom_of_simple {S T : BimodCatB ℂ N} (hS : Simple S ∧ IsEvenBimodule N S)
    (hT : Simple T) : Module.Finite ℂ (S ⟶ T) :=
  finite_hom_of_simple_of_summandOfPowers N hsch hS.1
    (isEvenBimodule_le_summandOfPowers N S hS.2) hT

end Simple

/-! ### The fusion category -/

/-- **The even bimodules of a subalgebra of finite depth form a fusion category.** Let `N` be a
subalgebra of a non-zero complex algebra `M` such that

* the tensor powers `M ⊗_N ⋯ ⊗_N M` are finitely generated semisimple bimodules over `N`, and
  their simple sub-bimodules have only scalar endomorphisms;
* `N` has finite depth in `M`;
* there are a map `E : M → N` of bimodules over `N` and a finite dual basis `b`, `bs` of `M`
  over `N`;
* the centre of `N` is `ℂ`.

Then the category of the even bimodules of `N` in `M` is a fusion category over `ℂ`. -/
theorem isFusion_evenBimod [Nontrivial M]
    (hss : ∀ j : ℕ, IsSemisimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (hfg : ∀ j : ℕ, Module.Finite (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (hsch : ∀ (j : ℕ) (S : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N j)),
      IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S →
        ∀ f : S →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] S, ∃ z : ℂ, f = z • LinearMap.id)
    (hfd : IsFiniteDepth N) {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
    (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x) (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)
    {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
    (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
    (hc : ∀ z : ↥N, (∀ a : ↥N, a * z = z * a) → ∃ c : ℂ, z = c • (1 : ↥N)) :
    TensorCat.IsFusion ℂ (EvenBimod N) :=
  isFusion_bimodClass N (IsEvenBimodule N) (isEvenBimodule_le_summandOfPowers N)
    (isEvenBimodule_inclusionBimodule N) hEN hEl hEr b bs hb hbs
    (fun j => ⟨hss j, hfg j, hsch j⟩) hc hfd

end Subfactor

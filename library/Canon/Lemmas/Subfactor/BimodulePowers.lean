import Canon.Lemmas.Subfactor.BimoduleInduction
import Canon.Lemmas.Subfactor.TensorPowerSnoc
import Canon.Subfactor.PrincipalGraph
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The tensor powers of an algebra over a subalgebra as bimodules over two subalgebras

For a subalgebra `N` of a complex algebra `M` and subalgebras `P`, `Q` of `M`, the tensor powers
`M ⊗_N ⋯ ⊗_N M` are bimodules over `P` and `Q`. This file names the objects that the study of
the principal graphs uses.

## Main definitions

* `Subfactor.TensorPowerSucc.bimod N P Q k`: the tensor power with `k + 1` factors as an object
  of the category of `P`-`Q`-bimodules.
* `Subfactor.TensorPowerSucc.IsSchurSemisimple N P Q`: every tensor power is a semisimple
  finitely generated `P`-`Q`-bimodule whose simple sub-bimodules have only scalar endomorphisms.
* `Subfactor.topInclusion N`: the inclusion of `N` in the subalgebra `⊤` of `M`.
* `Subfactor.topLeftBimod N`, `Subfactor.topRightBimod N`: the algebra `M` (as the subalgebra
  `⊤`) as a bimodule over `⊤` and `N`, and over `N` and `⊤`.
* `Subfactor.SubBimodule.obj S`: a sub-bimodule of a tensor power as an object.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

namespace TensorPowerSucc

/-- The tensor power `M ⊗_N ⋯ ⊗_N M` with `k + 1` factors as a bimodule over the subalgebras `P`
and `Q` of `M`, an object of the category of modules over `P ⊗[ℂ] Qᵐᵒᵖ`. -/
noncomputable def bimod (P Q : Subalgebra ℂ M) (k : ℕ) : ModuleCat.{u} (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) :=
  ModuleCat.of (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)

/-- The identification of the tensor power with the underlying additive group of the
bimodule. -/
noncomputable def bimod.equiv (P Q : Subalgebra ℂ M) (k : ℕ) :
    TensorPowerSucc N k ≃+ bimod N P Q k :=
  AddEquiv.refl _

/-- The identification respects the action of the enveloping algebra. -/
theorem bimod.smul_equiv (P Q : Subalgebra ℂ M) (k : ℕ) (e : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ)
    (t : TensorPowerSucc N k) : e • bimod.equiv N P Q k t = bimod.equiv N P Q k (e • t) := rfl

/-- The action of a pure tensor of the enveloping algebra of `P` and `Q` is that of the same
pure tensor of the enveloping algebra of `M`. -/
theorem bimod.tmul_smul_equiv (P Q : Subalgebra ℂ M) (k : ℕ) (p : P) (q : Q)
    (t : TensorPowerSucc N k) :
    (p ⊗ₜ[ℂ] op q : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) • bimod.equiv N P Q k t =
      bimod.equiv N P Q k (((p : M) ⊗ₜ[ℂ] op (q : M)) • t) := rfl

/-- The identification respects the action of the complex numbers. -/
theorem bimod.equiv_base_smul (P Q : Subalgebra ℂ M) (k : ℕ) (c : ℂ) (t : TensorPowerSucc N k) :
    bimod.equiv N P Q k (c • t) = c • bimod.equiv N P Q k t := by
  rw [bimodTensor.base_smul_def, bimod.smul_equiv, algebraMap_smul]

/-- The tensor powers `M ⊗_N ⋯ ⊗_N M` are semisimple as bimodules over `P` and `Q`, in the
strong form that the study of the principal graphs uses: each of them is a semisimple and
finitely generated module over `P ⊗[ℂ] Qᵐᵒᵖ`, and the endomorphisms of each of its simple
submodules are the scalars. -/
def IsSchurSemisimple (P Q : Subalgebra ℂ M) : Prop :=
  ∀ k : ℕ, IsSemisimpleModule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k) ∧
    Module.Finite (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k) ∧
    ∀ S : Submodule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k),
      IsSimpleModule (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) S →
        ∀ f : S →ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ] S, ∃ z : ℂ, f = z • LinearMap.id

end TensorPowerSucc

/-- The inclusion of the subalgebra `N` in the subalgebra `⊤` of `M`. -/
noncomputable abbrev topInclusion : ↥N →ₐ[ℂ] ↥(⊤ : Subalgebra ℂ M) :=
  Subalgebra.inclusion le_top

/-- The algebra `M`, as the subalgebra `⊤`, as a bimodule over `⊤` on the left and `N` on the
right. Tensoring with it on the right restricts a right action of `M` to `N`. -/
noncomputable abbrev topLeftBimod : ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) :=
  algBimod (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N)

/-- The algebra `M`, as the subalgebra `⊤`, as a bimodule over `N` on the left and `⊤` on the
right. Tensoring with it on the right induces a right action of `N` to `M`. -/
noncomputable abbrev topRightBimod : ModuleCat.{u} (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) :=
  algBimod (topInclusion N) (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M))

variable {N}

/-- A sub-bimodule of a tensor power, as an object of the category of bimodules. -/
noncomputable def SubBimodule.obj {P Q : Subalgebra ℂ M} (S : SubBimodule N P Q) :
    ModuleCat.{u} (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) :=
  ModuleCat.of (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) ↥S.2

end Subfactor

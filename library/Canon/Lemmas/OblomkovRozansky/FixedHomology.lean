import Canon.Lemmas.OblomkovRozansky.CechHom
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The homology of the fixed elements of a periodic complex

The elements of a periodic complex which `B` fixes, of a degree and a parity, form a complex with
functorial homology.  For the Čech resolution this is the hypercohomology on the quotient.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.FixedHomology P q t ε`, with `fixedHomologyMap`.
* `OblomkovRozansky.PeriodicComplex.fixedHomologyCech`: that of the Čech resolution, an isomorphism
  by `OblomkovRozansky.PeriodicComplex.bijective_fixedHomologyCech`.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2)

/-- The closed elements that `B` fixes, of degree `q^q t^t` and parity `ε`. -/
def fixedCycles : Submodule ℂ P.carrier :=
  P.homogeneous q t ε ⊓ (LinearMap.ker P.differential).restrictScalars ℂ

/-- The exact elements that `B` fixes, of degree `q^q t^t` and parity `ε`. -/
def fixedBoundaries : Submodule ℂ P.carrier :=
  (P.homogeneous q (t - 1) (ε + 1)).map (P.differential.restrictScalars ℂ)

/-- The homology of the elements that `B` fixes, of degree `q^q t^t` and parity `ε`. -/
abbrev FixedHomology : Type :=
  P.fixedCycles q t ε ⧸ (P.fixedBoundaries q t ε).submoduleOf (P.fixedCycles q t ε)

variable {P} {Q R : PeriodicComplex n} {q t ε}

theorem map_mem_homogeneous (f : P ⟶ Q) {m : P.carrier} (hm : m ∈ P.homogeneous q t ε) :
    f.linear m ∈ Q.homogeneous q t ε :=
  ⟨by rw [← f.map_sign, hm.1, LinearMap.map_smul_of_tower],
    fun h => by rw [← f.map_rep, hm.2, LinearMap.map_smul_of_tower]⟩

variable (q t ε) in
/-- The map on the homology of the fixed elements. -/
def fixedHomologyMap (f : P ⟶ Q) : P.FixedHomology q t ε →ₗ[ℂ] Q.FixedHomology q t ε :=
  Submodule.mapQ _ _
    ((f.linear.restrictScalars ℂ).restrict fun m hm => ⟨map_mem_homogeneous f hm.1, by
      show Q.differential (f.linear m) = 0
      rw [← f.map_differential, show P.differential m = 0 from hm.2, map_zero]⟩)
    fun x ⟨y, hy, hyx⟩ => ⟨f.linear y, map_mem_homogeneous f hy,
      (f.map_differential y).symm.trans (congrArg f.linear hyx)⟩

theorem fixedHomologyMap_id :
    fixedHomologyMap q t ε (𝟙 P) = LinearMap.id :=
  Submodule.linearMap_qext _ rfl

theorem fixedHomologyMap_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    fixedHomologyMap q t ε (f ≫ g) = fixedHomologyMap q t ε g ∘ₗ fixedHomologyMap q t ε f :=
  Submodule.linearMap_qext _ rfl

variable (P) in
/-- The elements of the Čech resolution as cochains. -/
def cechCochains : P.cechResolution.carrier →ₗ[ℂ] ∀ J, P.Local J where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P q t ε) in
/-- The fixed elements of the Čech resolution compute the hypercohomology on the quotient. -/
def fixedHomologyCech :
    P.cechResolution.FixedHomology q t ε →ₗ[ℂ] P.QuotientHypercohomology q t ε :=
  Submodule.mapQ _ _
    (P.cechCochains.restrict fun x hx =>
      ⟨mem_homogeneous_cechResolution_iff.1 hx.1,
        (coe_differential_cechResolution x).symm.trans (congrArg Subtype.val hx.2)⟩)
    fun _ ⟨y, hy, hyx⟩ => ⟨y.1, mem_homogeneous_cechResolution_iff.1 hy,
      (coe_differential_cechResolution y).symm.trans (congrArg Subtype.val hyx)⟩

theorem bijective_fixedHomologyCech : Function.Bijective (P.fixedHomologyCech q t ε) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    let y' : P.cechResolution.carrier := ⟨y, hy.1⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y', mem_homogeneous_cechResolution_iff.2 hy,
      Subtype.ext ((coe_differential_cechResolution y').trans hyx)⟩
  · obtain ⟨⟨x, hx, hd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    let x' : P.cechResolution.carrier := ⟨x, hx.1⟩
    exact ⟨Submodule.Quotient.mk ⟨x', mem_homogeneous_cechResolution_iff.2 hx,
      Subtype.ext ((coe_differential_cechResolution x').trans hd)⟩, rfl⟩

end OblomkovRozansky.PeriodicComplex

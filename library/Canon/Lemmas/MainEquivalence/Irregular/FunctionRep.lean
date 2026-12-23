/-
The functions on a group as a weighted representation under right translations.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Functions on a group under right translations

The Lie algebra of a group acts on the functions by the left-invariant derivations. For a group
with a triangular frame this is a weighted representation of its based root datum, by derivations.

## Main definition

* `HopfAlgebra.TriangularFrame.functionRep`: the functions as a weighted representation.

## Main results

* `HopfAlgebra.leftInvariant_coeffMap`: the action on matrix coefficients.
-/

noncomputable section

open scoped TensorProduct
open RootPairing Coalgebra

universe u v w

namespace HopfAlgebra

open PointDerivation (leftInvariant leftInvariant_apply leftInvariant_lie)

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The Lie algebra acts on matrix coefficients by its action on vectors. -/
theorem leftInvariant_coeffMap (M : FDComod k H) (η : M →ₗ[k] k) (ξ : PointDerivation k H) (v : M) :
    leftInvariant ξ (FDComod.coeffMap M η v) = FDComod.coeffMap M η (M.lieAction ξ v) :=
  (FDComod.coeffMap_act _ _ _ _).symm

/-- A vector of the Lie algebra that is an eigenvector of another one shifts the eigenvalues. -/
theorem leftInvariant_leftInvariant {ζ ξ : PointDerivation k H} {c : k} (hξ : ⁅ζ, ξ⁆ = c • ξ) {d : k}
    {a : H} (ha : leftInvariant ζ a = d • a) :
    leftInvariant ζ (leftInvariant ξ a) = (d + c) • leftInvariant ξ a := by
  have h := leftInvariant_lie ζ ξ a
  rw [hξ, ha, Derivation.map_smul, eq_sub_iff_add_eq] at h
  rw [← h, add_comm, add_smul, leftInvariant_apply (c • ξ), map_smul, LinearMap.lTensor_smul,
    LinearMap.smul_apply, map_smul, ← leftInvariant_apply]

namespace TriangularFrame

variable {X : Type w} [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base}

variable (φ) in
/-- The functions of one weight under right translations by the torus. -/
def functionWeight (χ : X) : Submodule k H :=
  ⨅ l : X →+ k, Module.End.eigenspace (leftInvariant (torusLie φ l)).toLinearMap (l χ)

theorem mem_functionWeight {χ : X} {a : H} :
    a ∈ functionWeight φ χ ↔ ∀ l : X →+ k, leftInvariant (torusLie φ l) a = l χ • a := by
  simp only [functionWeight, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  rfl

/-- Matrix coefficients of weight vectors. -/
theorem coeffMap_mem_functionWeight (M : FDComod k H) (η : M →ₗ[k] k) {χ : X} {v : M}
    (hv : v ∈ FDComod.weightSpace φ M χ) : FDComod.coeffMap M η v ∈ functionWeight φ χ :=
  mem_functionWeight.2 fun l => by
    rw [leftInvariant_coeffMap, M.lieAction_torusLie_of_mem hv, map_smul]

theorem iSup_functionWeight : ⨆ χ, functionWeight φ χ = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  refine (iSup_le fun η => ?_ : FDComod.coeffSpan M ≤ _) hM
  rw [LinearMap.range_eq_map, ← FDComod.iSup_weightSpace φ M, Submodule.map_iSup]
  refine iSup_mono fun χ => ?_
  rintro _ ⟨v, hv, rfl⟩
  exact coeffMap_mem_functionWeight M η hv

variable [CharZero k] [Module.Free ℤ X]

theorem iSupIndep_functionWeight : iSupIndep (functionWeight φ) := by
  let f (l : X →+ k) : Module.End k H := (leftInvariant (torusLie φ l)).toLinearMap
  have hf {χ : X} {a : H} (ha : a ∈ functionWeight φ χ) (l : X →+ k) : f l a = l χ • a :=
    mem_functionWeight.1 ha l
  have hc (l m : X →+ k) : Commute (f l) (f m) := by
    refine LinearMap.ext fun a => ?_
    have ha : a ∈ ⨆ χ, functionWeight φ χ := iSup_functionWeight (φ := φ) ▸ Submodule.mem_top
    rw [Module.End.mul_apply, Module.End.mul_apply]
    induction ha using Submodule.iSup_induction' with
    | mem χ a ha => rw [hf ha, hf ha, map_smul, map_smul, hf ha, hf ha, smul_comm]
    | zero => simp only [map_zero]
    | add a c _ _ ha hc => simp only [map_add, ha, hc]
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    fun l m c => Module.End.mapsTo_maxGenEigenspace_of_comm (hc m l) c
  have hinj : Function.Injective fun (χ : X) (l : X →+ k) => l χ := fun χ ψ h => by
    by_contra hne
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hne
    exact hl (congrFun h l)
  exact (h.comp hinj).mono fun χ => iInf_mono fun l => Module.End.eigenspace_le_maxGenEigenspace

variable (F : TriangularFrame φ b)

/-- **Functions on the group under right translations** as a weighted representation. -/
def functionRep : Base.WeightRep k b H where
  wt := functionWeight φ
  e i := (leftInvariant (F.e i)).toLinearMap
  f i := (leftInvariant (F.f i)).toLinearMap
  iSupIndep_wt := iSupIndep_functionWeight
  iSup_wt := iSup_functionWeight
  e_mem i μ x hx := mem_functionWeight.2 fun l => by
    rw [map_add]
    exact leftInvariant_leftInvariant (F.lie_torus_e l i) (mem_functionWeight.1 hx l)
  f_mem i μ x hx := mem_functionWeight.2 fun l => by
    rw [map_sub, sub_eq_add_neg]
    exact leftInvariant_leftInvariant (F.lie_torus_f l i) (mem_functionWeight.1 hx l)
  comm i j μ x hx := by
    refine (leftInvariant_lie (F.e i) (F.f j) x).symm.trans ?_
    rw [F.lie_e_f]
    split_ifs with h
    · subst h
      exact mem_functionWeight.1 hx _
    · rw [leftInvariant_apply, map_zero, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]

end TriangularFrame

end HopfAlgebra

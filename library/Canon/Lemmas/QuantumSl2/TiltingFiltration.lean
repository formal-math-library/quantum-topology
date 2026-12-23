/-
The tilting modules of quantum `sl₂` by their Weyl filtrations and dual Weyl filtrations.
-/
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.NaturalSummand
import Canon.Lemmas.QuantumSl2.TiltingRealization

/-!
# The tilting modules of quantum `sl₂` by their filtrations

The tilting modules `QuantumSl2.IsTilting q` are the direct summands of finite direct sums of tensor
powers of the fundamental module.  Over a field of characteristic zero, and for every `q`, these are
the weight modules with divided powers that are realised by a representation of Lusztig's form with
a Weyl filtration and a dual Weyl filtration.

## Main results

* `QuantumSl2.LusztigModule.IsRealization.isTilting_iff`: for a module that is realised by the
  representation `M`, to be a summand of tensor powers means that `M` has the two filtrations.
* `QuantumSl2.isTilting_iff_exists_rep`: a weight module with divided powers is a tilting module if
  and only if its matrices are those of a representation with the two filtrations.
-/

namespace QuantumSl2

open QuantumGroup CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] [Algebra ℚ k] {q : kˣ}

namespace LusztigModule

/-- A weight module with divided powers that is realised by a representation `M` of Lusztig's form
is a direct summand of a finite direct sum of tensor powers of the fundamental module if and only if
`M` has a Weyl filtration and a dual Weyl filtration. -/
theorem IsRealization.isTilting_iff {X : LusztigModule q} {M : Hopf.FDRep k (LusztigForm q)}
    {b : Module.Basis X.obj.ι k M.V} (hX : IsRealization X M b) :
    IsTilting q X ↔ Tilting.isTilting (CartanDatum.typeA 1) q M := by
  rw [FurtherTheorems.VerlindeTilting.isTilting_iff_isNaturalSummand]
  choose c hc using (isRealization_std (q := q)).exists_tensorPow
  constructor
  · rintro ⟨J, _, a, i, p, h⟩
    refine ⟨J, inferInstance, a, fun j => hX.hom (hc (a j)) (i j),
      fun j => (hc (a j)).hom hX (p j), ?_⟩
    simp only [← IsRealization.hom_comp]
    refine (map_sum (hX.homEquiv hX) (fun j => i j ≫ p j) Finset.univ).symm.trans ?_
    rw [h]
    exact hX.hom_id
  · rintro ⟨J, _, a, i, p, h⟩
    refine ⟨J, inferInstance, a, fun j => hX.ofHom (hc (a j)) (i j),
      fun j => (hc (a j)).ofHom hX (p j), ?_⟩
    simp only [← IsRealization.ofHom_comp]
    refine (map_sum (hX.homEquiv hX).symm (fun j => i j ≫ p j) Finset.univ).symm.trans ?_
    rw [h, LinearEquiv.symm_apply_eq]
    exact hX.hom_id.symm

end LusztigModule

/-- A weight module `X` with divided powers is a direct summand of a finite direct sum of tensor
powers of the fundamental module if and only if its matrices are those of a representation of
Lusztig's form on the coordinate space of `X` that has a Weyl filtration and a dual Weyl
filtration. -/
theorem isTilting_iff_exists_rep {X : LusztigModule q} :
    IsTilting q X ↔ ∃ ρ : LusztigForm q →ₐ[k] Module.End k (X.obj.ι → k),
      LusztigModule.IsRealization X { V := X.obj.ι → k, ρ := ρ } (Pi.basisFun k X.obj.ι) ∧
        letI : Module (LusztigForm q) (X.obj.ι → k) := Module.compHom _ ρ.toRingHom
        Tilting.IsTilting (CartanDatum.typeA 1) k q (X.obj.ι → k) := by
  refine ⟨fun h => ?_, fun ⟨ρ, hX, h⟩ => hX.isTilting_iff.2 ⟨hX.isTypeOne, h⟩⟩
  obtain ⟨J, _, a, i, p, h'⟩ := id h
  choose c hc using (LusztigModule.isRealization_std (q := q)).exists_tensorPow
  have hX := LusztigModule.isRealization_retractRep i p (fun j => hc (a j)) h'
  exact ⟨_, hX, (hX.isTilting_iff.1 h).2⟩

end QuantumSl2

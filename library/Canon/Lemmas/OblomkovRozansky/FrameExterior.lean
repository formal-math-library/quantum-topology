/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.StrictMap
import Canon.Lemmas.OblomkovRozansky.GaugeFactorisation
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.OblomkovRozansky.FreeHilbertBundle

/-!
# Exterior powers of the dual of the standard representation on the configurations

The group `GL n × T_sc` acts on the dual of `ℂⁿ` contragrediently to `(g, λ, μ) v = λ g v`, so the
exterior powers of the dual give constant factorisations of zero on every space of configurations.
On the closure, where the element of `GL n` is that of the Borel subgroup, they are the exterior
powers of the dual of the tautological bundle.

## Main definitions

* `OblomkovRozansky.frameExteriorRep n ℓ k`: the representation.
* `OblomkovRozansky.frameExteriorObj n ℓ k`: the factorisation of zero.
* `OblomkovRozansky.exteriorTwist k X`: the tensor product of a factorisation of the potential
  with it.
-/

noncomputable section

open Matrix MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The standard representation with the scaling `λ`. -/
def frameRep (n ℓ : ℕ) : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) (Fin n → ℂ) where
  toFun h := (h.2.2.1 : ℂ) • Matrix.mulVecLin h.1.val
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp [smul_smul, Matrix.mulVec_mulVec, mul_comm]

/-- The exterior power of the dual of the standard representation. -/
def frameExteriorRep (n ℓ k : ℕ) :
    Representation ℂ (EquivGroup (GL (Fin n) ℂ) n ℓ) (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) where
  toFun h := exteriorPower.map k ((frameRep n ℓ).dual h)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp _ _

theorem frameRep_closureHom (h : EquivGroup Unit n 1) :
    frameRep n 2 (closureHom n h) = tautologicalRep n h :=
  rfl

theorem frameExteriorRep_closureHom (k : ℕ) (h : EquivGroup Unit n 1) :
    frameExteriorRep n 2 k (closureHom n h) = exteriorDualRep n k h := by
  show exteriorPower.map k ((frameRep n 2).dual _) = exteriorPower.map k _
  rw [Representation.dual_apply, Representation.dual_apply, ← map_inv, frameRep_closureHom]

theorem frameDual_mem (φ : Module.Dual ℂ (Fin n → ℂ)) :
    (fun g => (frameRep n ℓ).dual g φ) ∈ regularMaps
      (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ) (Module.Dual ℂ (Fin n → ℂ)) := by
  have hl : (fun h : EquivGroup (GL (Fin n) ℂ) n ℓ => ((h.2.2.1 : ℂ))⁻¹) ∈
      equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hg : ∀ i j, (fun h : EquivGroup (GL (Fin n) ℂ) n ℓ => (h.1⁻¹).val i j) ∈
      equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ := fun i j =>
    fst_mem_equivGroupRing (regularFunctions_inv_mem (a := fun g => g.val i j)
      (Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)))
  convert Submodule.sum_mem (regularMaps (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ)
      (Module.Dual ℂ (Fin n → ℂ))) (t := Finset.univ) fun (p : Fin n × Fin n) _ =>
    smul_vec_mem_regularMaps (Subalgebra.mul_mem _ hl (hg p.1 p.2))
      ((φ (Pi.single p.1 1)) • (LinearMap.proj p.2 : (Fin n → ℂ) →ₗ[ℂ] ℂ) :
        Module.Dual ℂ (Fin n → ℂ)) using 1
  funext g
  refine LinearMap.ext fun w => ?_
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    Finset.sum_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  conv_lhs => rw [pi_eq_sum_univ' (frameRep n ℓ g⁻¹ w), map_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, smul_eq_mul, frameRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
    Matrix.mulVecLin_apply, Pi.smul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
    Prod.fst_inv, Prod.snd_inv, Units.val_inv_eq_inv_val]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.mul_apply]; ring

theorem isRationalRep_frameExteriorRep (k : ℕ) :
    IsRationalRep (regularFunctions (Fin n) ℂ) (frameExteriorRep n ℓ k) := by
  intro x
  have hspan : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    let b := Module.finBasis ℂ (Module.Dual ℂ (Fin n → ℂ))
    convert Submodule.sum_mem
        (regularMaps (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ)
          (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))) (t := Finset.univ)
      fun (r : Fin k → Fin (Module.finrank ℂ (Module.Dual ℂ (Fin n → ℂ)))) _ =>
        smul_vec_mem_regularMaps
          (Subalgebra.prod_mem _ fun i (_ : i ∈ Finset.univ) =>
            regularMaps_complex.1 (linearMap_comp_mem_regularMaps (b.coord (r i))
              (frameDual_mem (f i))))
          (exteriorPower.ιMulti ℂ k fun i => b (r i)) using 1
    funext h
    simp only [frameExteriorRep, MonoidHom.coe_mk, OneHom.coe_mk, exteriorPower.map_apply_ιMulti,
      Finset.sum_apply, Finset.prod_apply]
    conv_lhs => rw [show (⇑((frameRep n ℓ).dual h) ∘ f) =
      fun i => ∑ l, b.coord l ((frameRep n ℓ).dual h (f i)) • b l from
        funext fun i => (b.sum_repr _).symm]
    show (exteriorPower.ιMulti ℂ k).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => by
      rw [MultilinearMap.map_smul_univ]; rfl
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => simpa [Pi.add_def] using add_mem hy hz
  | smul c y _ hy => simpa [Pi.smul_def] using Submodule.smul_mem _ c hy

/-- The exterior power as a factorisation of zero. -/
def frameExteriorObj (n ℓ k : ℕ) :
    MixedFactorization (configurationSpace n ℓ) (0 : ConfigPoint n ℓ → ℂ) :=
  EquivariantFactorization.constantObj _ (frameExteriorRep n ℓ k) (isRationalRep_frameExteriorRep k)

/-- A factorisation of the potential of `𝒳_2` tensored with an exterior power. -/
def exteriorTwist (k : ℕ)
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  EquivariantFactorization.ofPotentialEqObj
    (fun z => show potential n z + (0 : ConfigPoint n 2 → ℂ) z = potential n z from add_zero _)
    (EquivariantFactorization.tensorObj X (frameExteriorObj n 2 k))

end OblomkovRozansky

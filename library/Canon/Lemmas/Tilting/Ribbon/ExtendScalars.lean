/-
The extension of the scalars of a representation of the restricted quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBaseChange

/-!
# Extension of the scalars of a representation of the restricted quantum group

A representation over a field `k` of the restricted quantum group at `ζ` gives a representation over
an extension field `K` of the restricted quantum group at the image of `ζ`.
-/

universe u v

namespace Tilting.IsRibbonStructure

open QuantumGroup TensorProduct

variable {I : Type v} {C : CartanDatum I} {k : Type u} [Field k]

/-- The extension of scalars to a field `K` of a representation `ρ` over `k` of the restricted
quantum group at `ζ`: the representation on `K ⊗ V` of the restricted quantum group at the image `ξ`
of `ζ` in which `1 ⊗ u`, for `u` in Lusztig's integral form, acts as `1 ⊗ ρ (1 ⊗ u)`. -/
noncomputable def extendScalars (K : Type*) [Field K] [Algebra k K] {ζ : kˣ} {ξ : Kˣ}
    (h : Units.map (algebraMap k K : k →* K) ζ = ξ) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) :
    RestrictedUq (RootDatum.rootLattice C) K ξ →ₐ[K] Module.End K (K ⊗[k] V) :=
  letI := specializationAlgebra K ξ
  (Algebra.TensorProduct.lift (Algebra.ofId K (Module.End K (K ⊗[k] V)))
    ({ toRingHom := (Module.End.baseChangeHom k K V).toRingHom.comp
        (ρ.toRingHom.comp (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) k ζ))
       commutes' := fun a => by
        change Module.End.baseChangeHom k K V (ρ (RestrictedUq.ofLusztigForm _ k ζ
          (algebraMap (laurentSubalgebra ℤ ℚ) _ a))) =
          algebraMap K _ (RestrictedUq.specializationHom K ξ a)
        subst h
        rw [Algebra.algebraMap_eq_smul_one, RestrictedUq.ofLusztigForm_smul, map_one, map_smul,
          map_one, map_smul, map_one, ← RestrictedUq.comp_specializationHom,
          Algebra.algebraMap_eq_smul_one, RingHom.comp_apply, algebraMap_smul] } :
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) →ₐ[laurentSubalgebra ℤ ℚ]
        Module.End K (K ⊗[k] V))
    (fun b _ => Algebra.commute_algebraMap_left b _) :
    K ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) →ₐ[K] _)

/-- If `t` is a root of order `D` of `s` in an extension field, then `t ^ L` is a root of order `D`
of `s ^ L`. -/
theorem map_zpow_eq {K : Type*} [Field K] [Algebra k K] {s : kˣ} {t : Kˣ} {D : ℤ}
    (h : t ^ D = Units.map (algebraMap k K : k →* K) s) (L : ℤ) :
    Units.map (algebraMap k K : k →* K) (s ^ L) = (t ^ L) ^ D := by
  rw [map_zpow, ← h, zpow_comm]

end Tilting.IsRibbonStructure

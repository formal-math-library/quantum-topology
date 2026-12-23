import Canon.Lemmas.MainEquivalence.DeepBundles.Logarithm
import Canon.Lemmas.SatakeTheory.Parabolic.Layer

/-!
# Tangent vectors of subgroups and of unipotent groups

A tangent vector of a closed subgroup is one of the group, and the logarithm on a unipotent subgroup
commutes with conjugation. Tangent vectors of a unipotent group are given by their values at
generators of the functions.

## Main definitions

* `PositiveGradedBialgebra.subgroupTangent`: a tangent vector of a subgroup in the group.

## Main results

* `PositiveGradedBialgebra.subgroupTangent_log`: the logarithm commutes with conjugation.
* `PositiveGradedBialgebra.Generators.exists_tangent`: tangent vectors with given values.
-/

noncomputable section

open Polynomial HopfAlgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace PositiveGradedBialgebra

section Subgroup

variable {k H B : Type*} [Field k] [CommRing H] [HopfAlgebra k H] (J : Ideal H) [J.IsHopfIdeal k]
  [CommRing B] [Algebra k B]

/-- A tangent vector of a closed subgroup as a tangent vector of the group. -/
def subgroupTangent : tangentSpace k (H ⧸ J) B →ₗ[B] tangentSpace k H B where
  toFun D := ⟨(D : H ⧸ J →ₗ[k] B) ∘ₗ (Ideal.Quotient.mkₐ k J).toLinearMap, fun a b ↦ by
    have h := D.2 (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b)
    rw [counit_mk, counit_mk] at h
    exact h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a tangent vector of a closed subgroup at a function on the group. -/
theorem subgroupTangent_apply (D : tangentSpace k (H ⧸ J) B) (a : H) :
    (subgroupTangent J D : H →ₗ[k] B) a = (D : H ⧸ J →ₗ[k] B) (Ideal.Quotient.mk J a) := rfl

/-- Different tangent vectors of a closed subgroup are different tangent vectors of the group. -/
theorem subgroupTangent_injective :
    Function.Injective (subgroupTangent J : tangentSpace k (H ⧸ J) B → tangentSpace k H B) :=
  fun D D' h ↦ Subtype.ext (LinearMap.ext fun a ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (fun E : tangentSpace k H B ↦ (E : H →ₗ[k] B) a) h)

/-- The point of a tangent vector of a subgroup. -/
theorem tangentPoint_subgroupTangent (D : tangentSpace k (H ⧸ J) B) :
    tangentPoint (subgroupTangent J D) = subgroupPoints J (tangentPoint D) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
  rw [toAlgHom_tangentPoint]
  change _ = (tangentPoint D).toAlgHom (Ideal.Quotient.mk J a)
  rw [toAlgHom_tangentPoint]
  exact TrivSqZeroExt.ext (by rw [fst_tangentAlgHom, fst_tangentAlgHom, counit_mk])
    (by rw [snd_tangentAlgHom, snd_tangentAlgHom]; rfl)

/-- **The logarithm commutes with conjugation.** -/
theorem subgroupTangent_log [CharZero k] {X : Type*} [AddCommGroup X] [DecidableEq X]
    {deg : X →+ ℤ} {𝒜 : X → Submodule k (H ⧸ J)} [GradedAlgebra 𝒜]
    (hA : IsPositiveGrading deg 𝒜) {t : Points k H B} {g g' : Points k (H ⧸ J) B}
    (h : subgroupPoints J g' = t * subgroupPoints J g * t⁻¹) :
    subgroupTangent J (hA.log g') = tangentAdjoint t (subgroupTangent J (hA.log g)) := by
  obtain ⟨γ, hγ⟩ := hA.exists_flow g
  obtain ⟨γ', hγ'⟩ := hA.exists_flow g'
  have hC (m : ℕ) : pointsMap k H (evalNat k B m) (pointsMap k H (CAlgHom (R := k)) t) = t := by
    refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
    change evalNat k B m (C (t.toAlgHom a)) = _
    rw [evalNat_apply, eval_C]
  have hε : pointsMap k H (evalEps k B) (pointsMap k H (CAlgHom (R := k)) t) =
      pointsMap k H (inlAlgHom k B) t := by
    refine Points.toAlgHom_injective (AlgHom.ext fun a ↦ ?_)
    change evalEps k B (C (t.toAlgHom a)) = inlAlgHom k B (t.toAlgHom a)
    exact TrivSqZeroExt.ext (by simp [fst_evalEps]) (by simp [snd_evalEps])
  have key : subgroupPoints J γ' = pointsMap k H (CAlgHom (R := k)) t * subgroupPoints J γ *
      (pointsMap k H (CAlgHom (R := k)) t)⁻¹ := points_ext_evalNat fun m ↦ by
    rw [map_mul, map_mul, map_inv, hC, pointsMap_subgroupPoints, pointsMap_subgroupPoints, hγ, hγ',
      map_pow, map_pow, h, conj_pow]
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentAdjoint, tangentPoint_subgroupTangent, tangentPoint_subgroupTangent,
    hA.tangentPoint_log hγ, hA.tangentPoint_log hγ', ← pointsMap_subgroupPoints, key, map_mul,
    map_mul, map_inv, hε, pointsMap_subgroupPoints]

end Subgroup

namespace Generators

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {B : Type*} [CommRing B] [Algebra k B] {I : Type*} (G : Generators (k := k) 𝒜 I)

/-- A tangent vector is determined by its values at the generators. -/
theorem tangent_ext (hA : IsPositiveGrading deg 𝒜) {D D' : tangentSpace k H B}
    (h : ∀ i, (D : H →ₗ[k] B) (G.elem i) = (D' : H →ₗ[k] B) (G.elem i)) : D = D' := by
  refine tangentPoint_injective (G.ext_coord hA fun i ↦ TrivSqZeroExt.ext ?_ ?_)
  · exact (fst_tangentAlgHom _ _).trans (fst_tangentAlgHom _ _).symm
  · exact (snd_tangentAlgHom _ _).trans ((h i).trans (snd_tangentAlgHom _ _).symm)

/-- A tangent vector vanishes at the homogeneous functions of a degree if it does so at the
generators of this degree. -/
theorem tangent_eq_zero (hA : IsPositiveGrading deg 𝒜) {D : tangentSpace k H B} {x : X}
    (h : ∀ i, G.degree i = x → (D : H →ₗ[k] B) (G.elem i) = 0) {a : H} (ha : a ∈ 𝒜 x) :
    (D : H →ₗ[k] B) a = 0 := by
  by_cases hx : x = 0
  · subst hx
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 (hA.zero_le ha)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, tangentSpace_apply_one, smul_zero]
  · suffices hle : 𝒜 x ≤ LinearMap.ker (D : H →ₗ[k] B) from hle ha
    refine (G.le_sup x hx).trans (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
    · rintro _ ⟨y, z, -, hy, hz, a, ha, b, hb, rfl⟩
      change (D : H →ₗ[k] B) (a * b) = 0
      rw [D.2 a b, hA.counit_eq_zero hy ha, hA.counit_eq_zero hz hb]
      simp
    · rintro _ ⟨i, hi, rfl⟩
      exact h i hi

variable [CharZero k]

/-- The values of a tangent vector at the generators are arbitrary. -/
theorem exists_tangent (hA : IsPositiveGrading deg 𝒜) (b : I → B) :
    ∃ D : tangentSpace k H B, ∀ i, (D : H →ₗ[k] B) (G.elem i) = b i := by
  let g : Points k H (DualNumber B) := (G.pointsEquiv hA).symm fun i ↦ TrivSqZeroExt.inr (b i)
  have hg (i : I) : G.coord g i = TrivSqZeroExt.inr (b i) :=
    congrFun (G.coord_pointsEquiv_symm hA _) i
  obtain ⟨D, hD⟩ := exists_tangentPoint_eq (g := g) (G.ext_coord hA fun i ↦ by
    rw [coord_pointsMap, hg, G.coord_one hA, fstAlgHom_apply, TrivSqZeroExt.fst_inr])
  refine ⟨D, fun i ↦ ?_⟩
  rw [← snd_tangentAlgHom, ← toAlgHom_tangentPoint, hD]
  exact (congrArg TrivSqZeroExt.snd (hg i)).trans (TrivSqZeroExt.snd_inr _ _)

end Generators

end PositiveGradedBialgebra

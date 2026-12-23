/-
Regular points of a torus and its normaliser.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.CommutingPairs.NormalForm
import Canon.Lemmas.StatementNotions.GenusOne.TorusEigenvalues
import Canon.Lemmas.StatementNotions.GenusOne.TorusNormaliser

/-!
# Regular points of the torus

A point of a maximal torus is *regular* when no root has the value `1` there. A point that
conjugates a point of the torus to a regular one normalises the torus.

* `StatementNotions.GenusOne.mem_torusNormaliser`
-/

noncomputable section

open AffineGroup StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [AddCommGroup Y]
  {R : RootDatum ι Λ Y} {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

open SatakeCategory in
/-- The tangent vectors that a regular point of the torus fixes. -/
theorem mem_range_of_adjoint_eq (F : RootDecomposition φ₀ R)
    {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hτ : ∀ i, characterValue (R.root i) τ ≠ 1)
    {ξ : PointDerivation ℂ H} (hξ : PointDerivation.adjoint (torusPoints φ₀ τ).hom ξ = ξ) :
    ξ ∈ (PointDerivation.map φ₀).range := by
  let W := LinearMap.range (PointDerivation.map φ₀).toLinearMap
  let A : Module.End ℂ (PointDerivation ℂ H) :=
    PointDerivation.adjoint (torusPoints φ₀ τ).hom - LinearMap.id
  have hA (x) : A (PointDerivation.map φ₀ x) = 0 := sub_eq_zero.2 (adjoint_comp_map_eq_self τ.hom x)
  have hW : W ≤ W.comap A := by
    rintro _ ⟨x, rfl⟩
    change A (PointDerivation.map φ₀ x) ∈ W
    rw [hA]
    exact W.zero_mem
  let B : Module.End ℂ (PointDerivation ℂ H ⧸ W) := W.mapQ W A hW
  have hB : Function.Surjective B := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← W.range_mkQ, LinearMap.range_eq_map,
      ← F.span_eq_top, range_torusLieHom, Submodule.map_sup, sup_le_iff, Submodule.map_span_le]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨0, (map_zero B).trans ((Submodule.Quotient.mk_eq_zero W).2 hw).symm⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨(characterValue (R.root i) τ - 1)⁻¹ • W.mkQ (F.rootVec i), ?_⟩
      have h : A (F.rootVec i) = (characterValue (R.root i) τ - 1) • F.rootVec i := by
        rw [sub_smul, one_smul]
        exact congrArg (· - F.rootVec i)
          (adjoint_torusPoints_eq_smul (F.rootVec_mem_weightSpace i) τ)
      rw [map_smul]
      have h' : B (W.mkQ (F.rootVec i)) =
          (characterValue (R.root i) τ - 1) • W.mkQ (F.rootVec i) :=
        (congrArg W.mkQ h).trans (map_smul _ _ _)
      rw [h', inv_smul_smul₀ (sub_ne_zero.2 (hτ i))]
  have h : B (W.mkQ ξ) = 0 := (congrArg W.mkQ (sub_eq_zero.2 hξ)).trans (map_zero _)
  exact (Submodule.Quotient.mk_eq_zero W).1
    (LinearMap.injective_iff_surjective.2 hB (h.trans (map_zero B).symm))

/-- **A point that conjugates a regular point of the torus into the torus** normalises the torus. -/
theorem mem_torusNormaliser [Module.Finite ℤ Λ] (F : RootDecomposition φ₀ R)
    {σ τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hσ : ∀ i, characterValue (R.root i) σ ≠ 1)
    {n : Points ℂ H ℂ} (h : n * torusPoints φ₀ τ * n⁻¹ = torusPoints φ₀ σ) :
    n ∈ torusNormaliser φ₀ := by
  let ρ : Representation ℂ (Points ℂ H ℂ) (PointDerivation ℂ H) := lieAdjointRepresentation ℂ H
  let W := (PointDerivation.map φ₀).range
  have h1 : ∀ ξ ∈ W, ρ n ξ ∈ W := by
    rintro _ ⟨x, rfl⟩
    refine mem_range_of_adjoint_eq F hσ ?_
    change ρ (torusPoints φ₀ σ) (ρ n (PointDerivation.map φ₀ x)) = ρ n (PointDerivation.map φ₀ x)
    rw [← Module.End.mul_apply, ← map_mul, ← h, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
    exact congrArg _ (adjoint_comp_map_eq_self τ.hom x)
  have h2 : ∀ ξ ∈ W, ρ n⁻¹ ξ ∈ W := fun ξ hξ => by
    have h3 : W.toSubmodule.map (ρ n) = W.toSubmodule := by
      have h4 : Function.Injective (ρ n) := fun x y hxy => by
        rw [← Representation.inv_self_apply ρ n x, hxy, Representation.inv_self_apply]
      exact Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 h1)
        (Submodule.equivMapOfInjective (ρ n) h4 W.toSubmodule).finrank_eq.symm
    obtain ⟨η, hη, rfl⟩ := h3.ge hξ
    rwa [Representation.inv_self_apply]
  refine Subgroup.mem_normalizer_iff.2 fun y => ⟨?_, fun ⟨τ', hy⟩ => ?_⟩
  · rintro ⟨τ', rfl⟩
    obtain ⟨τ'', h3⟩ := exists_conj_torusPoints_eq F.surjective (fun x => h1 _ ⟨x, rfl⟩) τ'
    exact ⟨τ'', h3.symm⟩
  · obtain ⟨τ'', h3⟩ := exists_conj_torusPoints_eq F.surjective (fun x => h2 _ ⟨x, rfl⟩) τ'
    refine ⟨τ'', h3.symm.trans ?_⟩
    rw [hy]
    group

end StatementNotions.GenusOne

end

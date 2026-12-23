import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical
import Canon.Lemmas.LanglandsStatement.WeightParity
import Canon.Lemmas.MainEquivalence.Reduced.Poles
import Canon.Lemmas.MainEquivalence.Regular.BorelForm
import Canon.Lemmas.MainEquivalence.Regular.IntegralForms
import Canon.Lemmas.MainEquivalence.Regular.TorusConjugates

/-!
# Degrees of a bundle with a covector on the opposite unipotent radical

A torsor on a curve has a Borel form, and in its frame a linear form on the adjoint bundle is a
combination of the coordinates at the roots opposite to the simple ones. The degrees of the form at
these roots are at most the degree of the differentials.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.degree_root_le`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra KaehlerDifferential TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {T : TwoChartTorsor H C k} {ι : Type u} {Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype ι]
  {D : CellDatum k H ι X Y} {b : D.P.Base}

/-- **The degrees of a bundle at the roots opposite to the simple ones** are at most the degree of
the differentials, if an integral form vanishes where the coordinates at negative roots do. -/
theorem degree_root_le {n : ℕ} (V : WeightRep D.torus n) {s : T.RationalPoint ψ}
    {Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]} (hΦ : s.IsIntegralForm Φ) {β : D.BorelForm F b}
    (hβ : ∀ x, (s.act (β.point x)).IsRegularAt x) {p : ι} (hp : b.height p = -1)
    (hp₀ : Φ ((D.isRootHom p).rootTangent F) ≠ 0)
    (h₀ : ∀ c a, (∀ i, b.height i < 0 → a i = 0) → Φ (bigCellTangent D.isRootHom (c, a)) = 0) :
    β.degree (D.P.root p) ≤ 2 * genus k F - 2 := by
  let η := Φ ((D.isRootHom p).rootTangent F)
  have h (x : Place k F) : -ord x (β.torus x (.ofAdd (D.P.root p))) ≤ formOrder x η := by
    have h₁ := hΦ x _ (hβ x) ((D.isRootHom p).rootTangent x.ring)
    obtain ⟨w, hw, hvw⟩ := V.exists_tangentAdjoint_eq_add b (β.unipotent_mem x)
      (V.tangentMat_rootTangent_mem (R := F) b p)
    obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq w
    have h₂ : tangentAdjoint (D.tor (β.torus x)) ((D.isRootHom p).rootTangent F) =
        β.torus x (.ofAdd (D.P.root p)) • (D.isRootHom p).rootTangent F :=
      (D.isRootHom p).tangentAdjoint_torusPoint_rootTangent _
    have h₃ : Φ (tangentAdjoint (β.point x) ((D.isRootHom p).rootTangent F)) =
        β.torus x (.ofAdd (D.P.root p)) • η := by
      rw [CellDatum.BorelForm.point, tangentAdjoint_mul, LinearMap.comp_apply, h₂, map_smul, hvw,
        map_smul, map_add, h₀ c a fun i hi ↦ (V.coord_eq_zero_of_mem_raising b hw).2 i (by omega),
        add_zero]
    rw [← one_smul x.ring ((D.isRootHom p).rootTangent x.ring),
      (D.isRootHom p).tangentMap_smul_rootTangent, map_one, one_smul, h₃,
      smul_mem_regularForms_iff x hp₀, mem_ordGE] at h₁
    exact neg_le.1 (h₁.resolve_left ((β.torus x).toHomUnits _).ne_zero)
  have h₁ := finsum_le_finsum' ?_ ?_ h
  · rw [finsum_neg_distrib] at h₁
    exact h₁.trans_eq ((degree_eq_finsum (formDivisor η)).symm.trans (degree_formDivisor hp₀))
  · exact β.finite_torus.subset fun x hx h ↦ hx (by simp [h])
  · exact finite_setOf_formOrder_ne_zero η

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

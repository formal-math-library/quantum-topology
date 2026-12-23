import Canon.Lemmas.MainEquivalence.Covectors.FrameForms
import Canon.Lemmas.MainEquivalence.Higgs.Forms
import Canon.Lemmas.MainEquivalence.Regular.RegularFrames
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount

/-!
# Linear forms on vertical derivations in a rational frame

A linear form on the vertical derivations of a torsor over the overlap of two charts of a curve that
kills those which extend to a chart is a sum of residues. In a rational frame these are the residues
of a linear map from the tangent vectors of the group to the differentials.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.exists_frameForm`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra KaehlerDifferential Module RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor

open AffineTorsor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k}

/-- **A linear form on the vertical derivations in a rational frame** is the sum of the residues off
the first chart of a linear map on the tangent vectors of the group. -/
theorem AdjointForm.exists_frameForm (l : T.AdjointForm) (s : T.RationalPoint ψ)
    (hψ : TwoChartCurve.IsFunctionField ψ) :
    let e := finBasis k (adjointComodule k H)
    ∃ (hL : IsLatticeFamily (T.lattice ψ (adjointCoeff e)))
      (φ : T.Fibre ψ (adjointCoeff e) →ₗ[F] Ω[F⁄k]) (v : T.generic ψ →ₐ[k] F)
      (Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]), φ ∈ dualForms (T.lattice ψ (adjointCoeff e)) ∧
        (∀ w : T.P.rows (adjointCoeff e), l.toFun (rowsEquivVertical e T.P w) =
          formPairing hL φ (poleAdele _ (ψ (C.coord k)) (T.toFibre ψ _ w))) ∧
        v.comp (T.genericHom ψ).toAlgHom = s.eval ∧ (∀ a, v (algebraMap F _ a) = a) ∧
        (∀ b, Φ (adjointValue e v b) = φ b) ∧
        ∀ κ : T.P.vertical, l.toFun κ = ∑ᶠ (y : Place k F) (_ : ψ (C.coord k) ∉ y.ring),
          placeResidue y (Φ (verticalValue s.eval κ)) := by
  classical
  intro e
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hL := T.isLatticeFamily_lattice hψ
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨φ, hφ, hφl⟩ := l.exists_dualForms_eq e hψ hL
  obtain ⟨v, hv, hv'⟩ := s.exists_frame
  let V₀ : T.Fibre ψ (adjointCoeff e) →ₗ[F] tangentSpace k H F :=
    { toFun := adjointValue e v
      map_add' := map_add _
      map_smul' := fun a r ↦ (adjointValue_smul e v a r).trans
        (congrArg (· • adjointValue e v r) (hv' a)) }
  let V := LinearEquiv.ofBijective V₀ (bijective_adjointValue e hv')
  let Φ := φ ∘ₗ V.symm.toLinearMap
  have hΦ (b) : Φ (adjointValue e v b) = φ b := congrArg φ (V.symm_apply_apply b)
  refine ⟨hL, φ, v, Φ, hφ, hφl, hv, hv', hΦ, fun κ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (rowsEquivVertical e T.P).surjective κ
  have h : Φ (verticalValue s.eval (rowsEquivVertical e T.P w)) = φ (T.toFibre ψ _ w) := by
    refine (congrArg Φ (congrArg (adjointValue e s.eval)
      ((rowsEquivVertical e T.P).symm_apply_apply w))).trans ?_
    rw [← hv]
    exact (congrArg Φ (adjointValue_mapRows e (T.genericHom ψ) v w).symm).trans (hΦ _)
  rw [hφl, formPairing_apply, h]
  refine finsum_congr fun y ↦ ?_
  by_cases hy : ψ (C.coord k) ∈ y.ring
  · rw [poleAdele_of_mem _ _ _ hy, map_zero, map_zero, finsum_eq_if, if_neg (not_not.2 hy)]
  · rw [poleAdele_of_notMem _ _ _ hy, finsum_eq_if, if_pos hy]

end ClassicalLanglands.BunG.TwoChartTorsor

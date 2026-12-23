import Canon.Lemmas.MainEquivalence.Higgs.FrameResidues
import Canon.Lemmas.MainEquivalence.Regular.FrameResidues
import Canon.Lemmas.MainEquivalence.Regular.OverlapResidues

/-!
# Linear forms on vertical derivations are regular in regular frames

A linear form on the vertical derivations of a torsor on a curve that kills those which extend to a
chart is a sum of residues of a linear map from the tangent vectors of the group, in a rational
frame, to the differentials. In all regular frames this map takes integral tangent vectors to
regular differentials.

## Main definition

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.IsIntegralForm`: linear maps that are
  regular in regular frames.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.exists_isIntegralForm`
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.isIntegralForm`: all such maps are integral.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra KaehlerDifferential RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {T : TwoChartTorsor H C k}

namespace RationalPoint

/-- A linear map from the tangent vectors of the group, in a rational frame, to the differentials is
*integral* if it takes integral tangent vectors of regular frames to regular differentials. -/
def IsIntegralForm (s : T.RationalPoint ψ) (Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]) : Prop :=
  ∀ (x : Place k F) (g : Points k H F), (s.act g).IsRegularAt x → ∀ v : tangentSpace k H x.ring,
    Φ (tangentAdjoint g (tangentBaseChange (IsScalarTower.toAlgHom k x.ring F) v)) ∈ regularForms x

/-- Integral linear maps in a translated frame. -/
theorem IsIntegralForm.act {s : T.RationalPoint ψ} {Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]}
    (h : s.IsIntegralForm Φ) (q : Points k H F) :
    (s.act q).IsIntegralForm (Φ ∘ₗ tangentAdjoint q) := fun x g hg v ↦ by
  have h := h x (q * g) (by simpa only [RationalPoint.act, T.P.act_mul] using hg) v
  rwa [tangentAdjoint_mul] at h

end RationalPoint

open AffineTorsor

variable [CharZero k] [Algebra.FiniteType k H] (hψ : TwoChartCurve.IsFunctionField ψ)

include hψ

/-- **A linear form on the vertical derivations in a rational frame** is the sum of the residues off
the first chart of a linear map that is integral. -/
theorem AdjointForm.exists_isIntegralForm (l : T.AdjointForm) (s : T.RationalPoint ψ) :
    ∃ Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k], s.IsIntegralForm Φ ∧ ∀ κ : T.P.vertical,
      l.toFun κ = ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring),
        placeResidue x (Φ (verticalValue s.eval κ)) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨-, φ, v, Φ, hφ, -, hv, hv', hΦ, h⟩ := l.exists_frameForm s hψ
  refine ⟨Φ, fun x g hg w ↦ ?_, h⟩
  obtain ⟨b, hb⟩ := (bijective_adjointValue (Module.finBasis k (adjointComodule k H)) hv').2
    (tangentAdjoint g (tangentBaseChange (IsScalarTower.toAlgHom k x.ring F) w))
  rw [← hb, hΦ]
  exact hφ x _ (hg.mem_adjointLattice hψ hv hv' hb)

/-- A linear map with these residues is unique, so it is integral. -/
theorem AdjointForm.isIntegralForm {l : T.AdjointForm} {s : T.RationalPoint ψ}
    {Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]} (h : ∀ κ : T.P.vertical, l.toFun κ =
      ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring),
        placeResidue x (Φ (verticalValue s.eval κ))) : s.IsIntegralForm Φ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨Φ', hΦ', h'⟩ := l.exists_isIntegralForm hψ s
  have hfin := finite_setOf_notMem (k := k) (ψ (C.coord k))
  have h₁ (κ : T.P.vertical) : (Φ - Φ') (verticalValue s.eval κ) = 0 := by
    refine hψ.eq_zero_of_finsum_placeResidue fun a ↦ Eq.trans (finsum_congr fun y ↦
      finsum_congr fun _ ↦ ?_) ((finsum_mem_sub_distrib _ _ hfin).trans
        (sub_eq_zero.2 ((h (a • κ)).symm.trans (h' (a • κ)))))
    rw [← map_sub (placeResidue y), ← LinearMap.sub_apply, verticalValue_smul, s.eval_algebraMap,
      map_smul (Φ - Φ')]
  have h₂ : Φ - Φ' = 0 := by
    let e := Module.finBasis k (adjointComodule k H)
    refine LinearMap.ext_on (span_range_adjointValue e s.eval) ?_
    rintro _ ⟨r, rfl⟩
    have h₃ := h₁ (rowsEquivVertical e T.P r)
    rwa [show verticalValue s.eval (rowsEquivVertical e T.P r) = adjointValue e s.eval r from
      congrArg (adjointValue e s.eval) ((rowsEquivVertical e T.P).symm_apply_apply r)] at h₃
  rwa [sub_eq_zero.1 h₂]

end ClassicalLanglands.BunG.TwoChartTorsor

/-
Proportionality from the orientation of the group and the local classes of straight simplices.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer
import Canon.Manifold3.GromovNorm.Proofs.Ends.Clauses
import Canon.Manifold3.GromovNorm.Proofs.Ends.Existence
import Canon.Manifold3.GromovNorm.Proofs.Proportionality
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Domain
import Canon.Manifold3.GromovNorm.Proofs.Smearing.LowerBound
import Canon.Manifold3.GromovNorm.Proofs.Smearing.RegularVolume
import Canon.Manifold3.GromovNorm.Proofs.UpperBound

/-!
# Assembly of the proportionality principle

For a hyperbolic 3-manifold whose group preserves orientation and in which straight simplices
have the local classes given by their signed covering, the smeared cycles and the straightened
cycles are carried to every compact manifold with this interior, and give `Vol = v₃ ‖M, ∂M‖`.

## Main results

* `Manifold3.GromovThurston.exists_smeared_cycle`: cycles of norm at most `Vol / (v₃ - η)`.
* `Manifold3.GromovThurston.toReal_volume_eq_of_localClass`: the equation for one manifold.
-/

noncomputable section

open TopManifold AlgebraicTopology SingularSubdivision Set MeasureTheory
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume)
open Hyperbolic.UpperHalfSpace (toOther)

universe u

namespace Manifold3.GromovThurston

variable {X : Type u} [TopologicalSpace X] (S : Hyperbolic.CompleteStructure X)

/-- If straight simplices have the local classes given by their signed lifts, up to one common
sign, then over every compact set with non-empty interior there is a cycle of norm at most
`Vol / (v₃ - η)` with the class of the orientation at one of its points. -/
theorem exists_smeared_cycle (μ : ROrientation ℤ 3 X)
    (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving) (hvol : S.volume ≠ ⊤)
    (hloc : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ v : Fin 4 → Hyperbolic.UpperHalfSpace, ∀ᵐ q,
      relativeClass ({S.proj q}ᶜ : Set X)
          (Finsupp.single ((Straighten.projMap S).comp (Straighten.straightSimplex v)) (1 : ℤ)) =
        (e * ∑ᶠ γ : S.Γ, Canon.coneSign (fun l => lorentzPoint (toOther (γ.1 (v l))))
          (lorentzPoint (toOther q))) • (μ.toFun (S.proj q)).val)
    {K : Set X} (hK : IsCompact K) (hne : (interior K).Nonempty) {η : ℝ} (hη : 0 < η)
    (hη' : η < Hyperbolic.v3) :
    ∃ c : (singularChainComplexB ℝ (univ : Set X)).X 3,
      IsCycleModulo ℝ univ Kᶜ (subset_univ _) 3 c ∧
      relativeChainNorm univ Kᶜ 3 c ≤ S.volume.toReal / (Hyperbolic.v3 - η) ∧
      ∃ x ∈ interior K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) 3 c =
          relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) 3
            (μ.toFun x).val := by
  obtain ⟨D, hD, hDv⟩ := exists_isSmearDomain S hΓ hvol
  obtain ⟨C, B, hC, hB, hBne, hBC, hdisj, hKC, hBK⟩ :=
    exists_compact_forall_proj_mem_iff S hK hne
  obtain ⟨x, hx⟩ := exists_lt_straightVolume (ε := η) hη
  obtain ⟨c, hc, hcn, y, hy, hcy⟩ := exists_smeared_cycle_of_domain S μ hΓ hloc hD hC hB hBne hBC
    hdisj (fun p hp => (hKC p).1 hp) (x := x) (lt_trans (by linarith) hx)
  refine ⟨c, hc, hcn.trans ?_, _, hBK y hy, hcy⟩
  rw [hDv]
  exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by linarith) hx.le

/-- **Proportionality for one manifold**, given the local classes of straight simplices. -/
theorem toReal_volume_eq_of_localClass [ConnectedSpace X]
    (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving) (hvol : S.volume ≠ ⊤)
    (hloc : ∀ μ : ROrientation ℤ 3 X,
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ v : Fin 4 → Hyperbolic.UpperHalfSpace, ∀ᵐ q,
        relativeClass ({S.proj q}ᶜ : Set X)
            (Finsupp.single ((Straighten.projMap S).comp (Straighten.straightSimplex v)) (1 : ℤ)) =
          (e * ∑ᶠ γ : S.Γ, Canon.coneSign (fun l => lorentzPoint (toOther (γ.1 (v l))))
            (lorentzPoint (toOther q))) • (μ.toFun (S.proj q)).val)
    {M : Type u} [TopologicalSpace M] [CompactSpace M] (hM : IsTopologicalManifold 3 M)
    (h : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ) :
    S.volume.toReal = Hyperbolic.v3 * simplicialVolume μ := by
  obtain ⟨μX, hμX⟩ := exists_chain_relativeChainNorm_le h hM μ
  obtain ⟨μX', K, hK, hne, hup⟩ := exists_isCompact_simplicialVolume_le h hM μ
  refine toReal_eq_v3_mul_of_bounds hvol
    (Real.sInf_nonneg (by rintro r ⟨_, -, -, rfl⟩; exact gromovNorm_nonneg _))
    (Straighten.volume_le_v3_mul_of_cycles S hΓ hvol μX hμX) fun η hη hη' => ?_
  obtain ⟨c, hc, hcn, x, hx, hcx⟩ :=
    exists_smeared_cycle S μX' hΓ hvol (hloc μX') hK hne hη hη'
  exact (hup c hc x (interior_subset hx) hcx).trans hcn

end Manifold3.GromovThurston

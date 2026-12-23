/-
Regular forms by exact perturbations away from the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.CountableFields
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Transfer
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Regularisation.Perturbed
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Regularisation.Representative
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Regularisation.Residual

/-!
# Data made regular by an exact perturbation

Countably many end fields represent all of them, and every monopole is conjugate to one of one of
these fields which tends to the constant solution along the ends.  There the linearised operator
is Fredholm and conjugations carry its kernel to weak solutions, so a datum is regular as soon as
the monopoles of countably many fields with this limit are non-degenerate, which an arbitrarily
small exact perturbation away from the ends achieves.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.regular_of_countable`: the reduction to
  countably many fields.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_data_addExact`: small perturbations
  to regular data.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_data`: regular data of one class.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **Non-degeneracy is a condition on countably many fields and one limit**: if the monopoles
tending to the constant solution of fields representing all end fields are non-degenerate, so
are all monopoles. -/
theorem regular_of_countable {S : Set P.Field}
    (hSF : ∀ v ∈ S, IsEndField d.isFrame d.endField v)
    (hS : ∀ u, IsEndField d.isFrame d.endField u → ∃ v ∈ S, ∃ (m : ℕ) (g : P.carrier → ℍ[ℝ]),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      (∀ x, imQ (direction d.isFrame v x) = star (g x) * imQ (direction d.isFrame u x) * g x) ∧
      ∀ x, (m : ℝ) < d.exhaustion x → g x = 1 ∧
        direction d.isFrame u x = direction d.isFrame d.endField x ∧
        direction d.isFrame v x = direction d.isFrame d.endField x)
    (hreg : ∀ v ∈ S, ∀ f, IsEndMonopole d.isFrame v (d.form v) d.reference f →
      Tendsto f (comap d.exhaustion atTop)
        (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) →
      ∀ J : ↥(frameSobolevJets V₈ d.isFrame), (∀ᵐ x ∂frameVolume d.frame,
        linearizationSymbol d.isFrame v x (f x).1 (f x).2 (J.1 x) = 0) → J = 0)
    (u : P.Field) (f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    (J : ↥(frameSobolevJets V₈ d.isFrame))
    (hJ : ∀ᵐ x ∂frameVolume d.frame,
      linearizationSymbol d.isFrame u x (f x).1 (f x).2 (J.1 x) = 0) : J = 0 := by
  obtain ⟨v, hvS, f', T, hconj, hf', hdir, hlim⟩ := d.exists_good_representative hS hu hf
  have hv := hSF v hvS
  have hc := d.memLp_top_linearizationField_of_tendsto hdir hv hf'.contMDiff.continuous hlim
  refine eq_zero_of_isConjugate hconj ⟨hu.contMDiff, hu.ne_zero⟩ ⟨hv.contMDiff, hv.ne_zero⟩
    (d.isCylindricalEnd hdir)
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 d.strength_pos).ne') hc
    (by rwa [d.comap_exhaustion_sub]) (fun K hK => hreg v hvS f' hf' hlim K ?_) J hJ
  filter_upwards [coeFn_boundedLinearization hc K,
    Lp.coeFn_zero TripleSpace 2 (frameVolume d.frame)] with x hx h0
  rw [hK, h0] at hx
  exact tripleEquiv.map_eq_zero_iff.1 hx.symm

variable [ConnectedSpace P.carrier]

/-- **Arbitrarily small exact perturbations away from the ends give regular data.** -/
theorem exists_data_addExact {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set P.carrier) (c : P.carrier → Fin 3 → ℝ) (hK : IsCompact K)
      (hKd : Disjoint K {x | 0 < d.exhaustion x}) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
      (hc0 : ∀ x ∉ K, c x = 0),
      (∀ x k, |frameCurl d.isFrame (fun i y => c y i) k x| ≤ ε) ∧
        ∃ d' : P.Data b, d'.toPreData = d.addExact hK hKd hc hc0 := by
  obtain ⟨S, hSc, hSF, hS⟩ := exists_countable_endFields d.isFrame d.endField
    d.contMDiff_exhaustion.continuous d.isCompact_le
  obtain ⟨K, c, hK, hKd, hc, hc0, hcε, hreg⟩ := d.exists_exact_forall_injective hSc hSF hε
  exact ⟨K, c, hK, hKd, hc, hc0, hcε,
    ⟨d.addExact hK hKd hc hc0, (d.addExact hK hKd hc hc0).regular_of_countable hSF hS hreg⟩, rfl⟩

/-- **Regular data of one class**, with the same coordinates of the ends and strength. -/
theorem exists_data :
    ∃ d' : P.Data b,
      d'.periods = d.periods ∧ d'.endCoord = d.endCoord ∧ d'.strength = d.strength := by
  obtain ⟨K, c, hK, hKd, hc, hc0, -, d', hd'⟩ := d.exists_data_addExact one_pos
  exact ⟨d', (congrArg PreData.periods hd').trans rfl, (congrArg PreData.endCoord hd').trans rfl,
    (congrArg PreData.strength hd').trans rfl⟩

end SeibergWitten.TorsionSide.TorusManifold.PreData

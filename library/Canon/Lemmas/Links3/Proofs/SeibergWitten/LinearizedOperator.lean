/-
The infinitesimal gauge action and the principal symbol of the linearised Seiberg-Witten operator in
the proofs are the official ones.
-/
import Canon.Lemmas.Links3.Proofs.SeibergWitten.TripleFibre
import Canon.Lemmas.SeibergWitten.GaugeOrthogonality
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Triple
import Canon.Published3.SeibergWitten.InfinitesimalGauge

/-!
# The linearised Seiberg-Witten operator: gauge directions and principal symbol

* The direction in which an infinitesimal gauge transformation moves a configuration is the same in
  the proofs and in the official notion, which takes only the spinor of the configuration.
* The proofs write the principal part of the linearised operator along a frame field `e i` as
  `D σ_i D`, where `σ_i` satisfy the Clifford relations and `D (φ, b, f) = (φ, b, 2 f)`.  The
  official principal symbol at the covector `e i` is `D σ_i D`, and at a general covector the
  corresponding combination.

## Main results

* `Published3.Links.LinearizedSeibergWitten.gaugeDirectionField_eq`
* `Published3.Links.LinearizedSeibergWitten.monopolePrincipalSymbol_single`,
  `monopolePrincipalSymbol_eq_sum`
* `Published3.Links.LinearizedSeibergWitten.tripleClifford_eq`
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold SeibergWitten

noncomputable section

namespace Published3.Links.LinearizedSeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The gauge directions agree**: the variation of a configuration by an infinitesimal gauge
transformation in the proofs is the official one, which depends on the spinor only. -/
theorem gaugeDirectionField_eq (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (f : M → ℍ[ℝ] × (Fin 3 → ℝ)) (w : M → ℝ) :
    gaugeDirectionField he u f w =
      Published3.SeibergWitten.infinitesimalGauge he u (fun x => (f x).1) w := by
  funext x
  refine Prod.ext ?_ rfl
  simp [gaugeDirectionField, Published3.SeibergWitten.infinitesimalGauge, gaugeBlock, spinorSMul]

variable (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) (ψ : ℍ[ℝ])
  (a : Fin 3 → ℝ)

/-- The official principal symbol at a general covector is the combination of the Clifford
generators of the proofs, with the function doubled before and after. -/
theorem monopolePrincipalSymbol_eq_sum (ξ : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    monopolePrincipalSymbol he u x ψ a ξ v =
      ∑ i, ξ i • scaleFunction 2 (tripleClifford i (scaleFunction 2 v)) := by
  rw [← TripleFibre.torusPrincipalEnd_eq, torusPrincipalEnd_apply]
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [torusPrincipal, tripleClifford, Fin.sum_univ_three]
    ext <;> simp [clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · simp only [torusPrincipal, tripleClifford, Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  · simp [torusPrincipal, tripleClifford, Fin.sum_univ_three]
    ring

/-- **The principal symbols agree**: the official symbol at the covector of the `i`-th frame field
is the Clifford generator of the proofs, with the function doubled before and after. -/
theorem monopolePrincipalSymbol_single (i : Fin 3) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    monopolePrincipalSymbol he u x ψ a (Pi.single i 1) v =
      scaleFunction 2 (tripleClifford i (scaleFunction 2 v)) := by
  rw [monopolePrincipalSymbol_eq_sum, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]

/-- The Clifford generator of the proofs is the official principal symbol at the covector of the
`i`-th frame field, with the function halved before and after. -/
theorem tripleClifford_eq (i : Fin 3) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleClifford i v = scaleFunction 2⁻¹
      (monopolePrincipalSymbol he u x ψ a (Pi.single i 1) (scaleFunction 2⁻¹ v)) := by
  rw [monopolePrincipalSymbol_single]
  simp

end Published3.Links.LinearizedSeibergWitten

/-
The relations of the figure-eight complement carried along a semilinear map.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.FigureEightRelation
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Transfer of relations along a semilinear map

A semilinear map whose image spans and which intertwines the threaded curves carries a vector
killed by the relation of the figure-eight knot, three elements spanning over the meridian and
their matrix of relations to the same data.

## Main results

* `Skein.transfer_figureEight_relations`
-/

noncomputable section

open Polynomial

namespace Skein

open QuantumTorus DAHA.RankOne

variable {R R' : Type*} [CommRing R] [CommRing R'] {f : R →+* R'}
  {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R' V']

/-- A semilinear map intertwining two endomorphisms intertwines their polynomials. -/
theorem semilinear_map_aeval (g : V →ₛₗ[f] V') (μ : Module.End R V) (μ' : Module.End R' V')
    (hμ : ∀ u, g (μ u) = μ' (g u)) (P : R[X]) (u : V) :
    g (aeval μ P u) = aeval μ' (P.map f) (g u) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, aeval_C, aeval_C, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smulₛₗ]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, Polynomial.map_add,
      map_add, LinearMap.add_apply]
  | monomial n a hn =>
    rw [pow_succ', mul_left_comm, map_mul, aeval_X, Module.End.mul_apply, hμ, hn]
    simp only [Polynomial.map_mul, Polynomial.map_X, map_mul, aeval_X, Module.End.mul_apply]

variable {A : Rˣ} {A' : R'ˣ} {ρ : symmetricSubalgebra A detForm →ₐ[R] Module.End R V}
  {ρ' : symmetricSubalgebra A' detForm →ₐ[R'] Module.End R' V'}

/-- A semilinear map intertwining the threaded curves intertwines the relation elements. -/
theorem semilinear_map_relationElement (g : V →ₛₗ[f] V') (hA : f (A : R) = (A' : R'))
    (hg : ∀ v u, g (ρ (threaded A detForm v) u) = ρ' (threaded A' detForm v) (g u)) (u : V) :
    g (ρ (FigureEight.relationElement A) u) = ρ' (FigureEight.relationElement A') (g u) := by
  have hpow : ∀ e : ℤ, f ((A ^ e : Rˣ) : R) = ((A' ^ e : R'ˣ) : R') := fun e => by
    rw [show A' = Units.map (f : R →* R') A from Units.ext hA.symm, ← map_zpow]
    rfl
  simp only [FigureEight.relationElement, FigureEight.relationTerms, FigureEight.relationTail,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_smul, add_zero,
    LinearMap.add_apply, LinearMap.smul_apply, map_smulₛₗ, hg, map_sub, map_neg, hpow]

/-- **The transfer.** -/
theorem transfer_figureEight_relations (g : V →ₛₗ[f] V') (hA : f (A : R) = (A' : R'))
    (hspan' : Submodule.span R' (Set.range g) = ⊤)
    (hg : ∀ v u, g (ρ (threaded A detForm v) u) = ρ' (threaded A' detForm v) (g u))
    {v₀ : V} {v₀' : V'} (h0 : g v₀ = v₀') (hz : ρ (FigureEight.relationElement A) v₀ = 0)
    (S : Fin 3 → V)
    (hspan : ∀ v, ∃ d : Fin 3 → R[X], v = ∑ j, aeval (ρ (threaded A detForm (1, 0))) (d j) (S j))
    (c : Matrix (Fin 3) (Fin 3) R[X])
    (hc : ∀ i, ρ (![1, threaded A detForm (0, 1), threaded A detForm (1, 1)] i) v₀ =
      ∑ j, aeval (ρ (threaded A detForm (1, 0))) (c i j) (S j)) :
    ρ' (FigureEight.relationElement A') v₀' = 0 ∧
    (∀ v, ∃ d : Fin 3 → R'[X],
      v = ∑ j, aeval (ρ' (threaded A' detForm (1, 0))) (d j) (g (S j))) ∧
    ∀ i, ρ' (![1, threaded A' detForm (0, 1), threaded A' detForm (1, 1)] i) v₀' =
      ∑ j, aeval (ρ' (threaded A' detForm (1, 0))) ((c.map (Polynomial.map f)) i j) (g (S j)) := by
  set μ := ρ (threaded A detForm (1, 0))
  set μ' := ρ' (threaded A' detForm (1, 0))
  have hμ : ∀ P u, g (aeval μ P u) = aeval μ' (P.map f) (g u) :=
    semilinear_map_aeval g μ μ' (hg _)
  refine ⟨?_, fun v => ?_, fun i => ?_⟩
  · rw [← h0, ← semilinear_map_relationElement g hA hg, hz, map_zero]
  · have hv : v ∈ Submodule.span R' (Set.range g) := hspan' ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, rfl⟩ := hv
      obtain ⟨d, rfl⟩ := hspan u
      exact ⟨fun j => (d j).map f, by simp only [map_sum, hμ]⟩
    | zero => exact ⟨0, by simp⟩
    | add u w _ _ hu hw =>
      obtain ⟨d, rfl⟩ := hu
      obtain ⟨d', rfl⟩ := hw
      exact ⟨d + d', by simp [Finset.sum_add_distrib]⟩
    | smul a u _ hu =>
      obtain ⟨d, rfl⟩ := hu
      exact ⟨fun j => Polynomial.C a * d j, by simp [Finset.smul_sum]⟩
  · rw [show ρ' (![1, threaded A' detForm (0, 1), threaded A' detForm (1, 1)] i) v₀' =
        g (ρ (![1, threaded A detForm (0, 1), threaded A detForm (1, 1)] i) v₀) by
      subst h0
      fin_cases i <;> simp [hg], hc i, map_sum]
    exact Finset.sum_congr rfl fun j _ => hμ _ _

end Skein

end

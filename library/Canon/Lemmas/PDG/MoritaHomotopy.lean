import Canon.Lemmas.PDG.Homotopy
import Canon.Lemmas.PDG.MatrixUnits

/-!
# Homotopies on spaces of equivariant maps

Composition with a homotopy on modules is a homotopy on spaces of maps
(`PComplex.llcomp_sum_homotopy`), and so is its average over matrix units
(`PComplex.averageHom_sum_homotopy`). Hence a map of modules that is a homotopy equivalence of
`p`-complexes induces one between the spaces of equivariant maps when the rank is invertible.
-/

open Finset Module

namespace PComplex

variable {k U M M' : Type*} [CommRing k] [AddCommGroup U] [Module k U] [AddCommGroup M]
  [Module k M] [AddCommGroup M'] [Module k M'] {p : ℕ} (dU : Module.End k U) (dM : M →ₗ[k] M)
  (dM' : M' →ₗ[k] M')

/-- Composition with a homotopy sum is the homotopy sum of the compositions, for the differentials
`f ↦ d f - f dU` on spaces of maps. -/
theorem llcomp_sum_homotopy (hp : p.Prime) (hpk : (p : k) = 0) (h : M →ₗ[k] M') :
    LinearMap.llcomp k U M M' (∑ i ∈ range p, (dM' ^ (p - 1 - i)).comp (h.comp (dM ^ i))) =
      ∑ i ∈ range p,
        ((LinearMap.llcomp k U M' M' dM' - LinearMap.lcomp k M' dU) ^ (p - 1 - i)).comp
          ((LinearMap.llcomp k U M M' h).comp
            ((LinearMap.llcomp k U M M dM - LinearMap.lcomp k M dU) ^ i)) := by
  exact map_sum_homotopy dM dM' hp hpk _ _ (LinearMap.llcomp k U M M')
    (fun g => LinearMap.ext fun f => LinearMap.ext fun u => by simp) h

variable {A ι : Type*} [Ring A] [Algebra k A] [Module A M'] [IsScalarTower k A M']
  [SMulCommClass A k M'] [Fintype ι] (j : Module.End k U →ₐ[k] A) (b : Basis ι k U)

variable {dU dM dM'} in
/-- Averaging of the composition with a homotopy sum is the homotopy sum of the averaged
compositions. -/
theorem averageHom_sum_homotopy (hp : p.Prime) (hpk : (p : k) = 0)
    (hd : ∀ (e : Module.End k U) (m : M'),
      dM' (j e • m) = j (dU * e - e * dU) • m + j e • dM' m) (c : k) (h : M →ₗ[k] M') :
    (averageHom j b c).comp (LinearMap.llcomp k U M M'
        (∑ i ∈ range p, (dM' ^ (p - 1 - i)).comp (h.comp (dM ^ i)))) =
      ∑ i ∈ range p,
        ((LinearMap.llcomp k U M' M' dM' - LinearMap.lcomp k M' dU) ^ (p - 1 - i)).comp
          (((averageHom j b c).comp (LinearMap.llcomp k U M M' h)).comp
            ((LinearMap.llcomp k U M M dM - LinearMap.lcomp k M dU) ^ i)) := by
  have hr : Commute (averageHom j b c)
      (LinearMap.llcomp k U M' M' dM' - LinearMap.lcomp k M' dU) :=
    LinearMap.ext fun f => averageHom_commutator j b hd c f
  rw [llcomp_sum_homotopy dU dM dM' hp hpk]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  exact LinearMap.congr_fun (hr.pow_right _).eq _

end PComplex

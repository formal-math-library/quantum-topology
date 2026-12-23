/-
A gauge fixing with representatives moved by exact forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Representatives
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.FieldTheoryResults.BV.PropagatorFacts

/-!
# Moving the representatives of a gauge fixing

Exact forms with Dirichlet conditions added to the representatives of dual bases, and to the
propagator a form whose derivative is the change of the kernel, give again a gauge fixing, with
representatives linear in the class.

## Main results

* `QuantisationTheory.BVBFV.exists_gaugeFixing_moved`
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair Module

variable {n : ℕ} {P : PolarisedManifold n}

/-- A linear map with given closed exact values on the bases of all degrees. -/
theorem exists_exactSections {s : Set P.N} {hs : IsOpen s} {r d : Fin (n + 2) → ℕ}
    (hd : Function.Injective d)
    (e : ∀ p, Basis (Fin (r p)) ℝ (P.dirichletCohomology ⟨s, hs⟩ (d p)))
    (δ : ∀ p, Fin (r p) →
      LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (d p)))
    (hδ : ∀ p i, P.dirichletClass ⟨s, hs⟩ (d p) (δ p i) = 0) :
    ∃ L : ∀ q, P.dirichletCohomology ⟨s, hs⟩ q →ₗ[ℝ]
        LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q),
      (∀ q x, P.dirichletClass ⟨s, hs⟩ q (L q x) = 0) ∧
        ∀ p i, L (d p) (e p i) = δ p i := by
  have key : ∀ q, ∃ L : P.dirichletCohomology ⟨s, hs⟩ q →ₗ[ℝ]
      LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q),
      (∀ x, P.dirichletClass ⟨s, hs⟩ q (L x) = 0) ∧
        ∀ p (h : d p = q) i, L (h ▸ e p i) = h ▸ δ p i := fun q => by
    by_cases h : ∃ p, d p = q
    · obtain ⟨p, rfl⟩ := h
      refine ⟨(e p).constr ℝ (δ p), LinearMap.congr_fun ((e p).ext (f₁ :=
        P.dirichletClass ⟨s, hs⟩ (d p) ∘ₗ (e p).constr ℝ (δ p)) (f₂ := 0)
          fun i => by simpa using hδ p i), fun p' h i => ?_⟩
      obtain rfl := hd h
      simp
    · exact ⟨0, fun x => by simp, fun p hp => absurd ⟨p, hp⟩ h⟩
  choose L hL using key
  exact ⟨L, fun q => (hL q).1, fun p i => (hL (d p)).2 p rfl i⟩

/-- **A gauge fixing with representatives moved by exact forms.** -/
theorem exists_gaugeFixing_moved {g₀ : GaugeFixing P} (c : ResidualBases g₀)
    (δA : ∀ t : c.gaugeData.Res,
      relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (c.gaugeData.deg t))
    (δB : ∀ t : c.gaugeData.Res,
      relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - c.gaugeData.deg t))
    (hA : ∀ t, (δA t).1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (c.gaugeData.deg t))
    (hB : ∀ t, (δB t).1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - c.gaugeData.deg t))
    {ν : P.PairForm n} (hν : ν ∈ FieldTheoryResults.BV.pairForms P n)
    (hdν : ∀ (x : P.M × P.M)
      (w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ν x w =
        ∑ r, (-1) ^ (n + (n + 1) * c.gaugeData.deg r) *
          (crossValue ((c.gaugeData.chi r + (δA r).1) x.1)
              ((c.gaugeData.chiDual r + (δB r).1) x.2) w -
            crossValue (c.gaugeData.chi r x.1) (c.gaugeData.chiDual r x.2) w)) :
    ∃ gf : GaugeFixing P, gf.propagator = g₀.propagator + ν ∧
      (∀ t, (gf.repA _ (c.basisA t.1 t.2)).1.1 = c.gaugeData.chi t + (δA t).1) ∧
      ∀ t, (gf.repB _ (c.basisB t.1 t.2)).1.1 = c.gaugeData.chiDual t + (δB t).1 := by
  have hclA : ∀ t, (δA t) ∈ LinearMap.ker
      (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart _) := fun t =>
    LinearMap.mem_ker.2 (extDeriv_eq_zero_of_exact (hA t))
  have hclB : ∀ t, (δB t) ∈ LinearMap.ker
      (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart _) := fun t =>
    LinearMap.mem_ker.2 (extDeriv_eq_zero_of_exact (hB t))
  obtain ⟨LA, hLA0, hLA⟩ := exists_exactSections (d := fun p : Fin (n + 2) => (p : ℕ))
    Fin.val_injective c.basisA (fun p i => ⟨δA ⟨p, i⟩, hclA _⟩)
    fun p i => (Submodule.Quotient.mk_eq_zero _).2 (hA ⟨p, i⟩)
  obtain ⟨LB, hLB0, hLB⟩ := exists_exactSections (d := fun p : Fin (n + 2) => n + 1 - (p : ℕ))
    (fun p p' h => Fin.ext (by have := p.2; have := p'.2; simp only at h; omega))
    c.basisB (fun p i => ⟨δB ⟨p, i⟩, hclB _⟩)
    fun p i => (Submodule.Quotient.mk_eq_zero _).2 (hB ⟨p, i⟩)
  have hν' := FieldTheoryResults.BV.isRegular_of_mem_pairForms hν
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  let W := moveRepresentatives (ResidualSpace.ofBases c) δA δB (fun _ _ => rfl) hA hB ν
    hν'.smooth.isSmoothForm
    (fun z hz y u w => (hν _ (mem_univ _)).2.1 ⟨z, hz, rfl⟩ _ fun i => hb z (u i))
    (fun z hz x u w => (hν _ (mem_univ _)).2.2 ⟨z, hz, rfl⟩ _ fun i => hb z (u i)) hdν
  let rA := fun q => g₀.repA q + LA q
  let rB := fun q => g₀.repB q + LB q
  have hrA : ∀ p i, (rA _ (c.basisA p i)).1.1 = (W.chi ⟨p, i⟩).1 := fun p i =>
    congrArg (fun β : P.closedA p => (g₀.repA _ (c.basisA p i)).1.1 + β.1.1) (hLA p i)
  have hrB : ∀ p i, (rB _ (c.basisB p i)).1.1 = (W.chiDual ⟨p, i⟩).1 := fun p i =>
    congrArg (fun β : P.closedB (n + 1 - p) => (g₀.repB _ (c.basisB p i)).1.1 + β.1.1) (hLB p i)
  refine ⟨{ repA := rA
            classA_repA := fun q x => by
              show P.classA q (g₀.repA q x + LA q x) = x
              rw [map_add, g₀.classA_repA]
              exact (congrArg (x + ·) (hLA0 q x)).trans (add_zero x)
            repB := rB
            classB_repB := fun q x => by
              show P.classB q (g₀.repB q x + LB q x) = x
              rw [map_add, g₀.classB_repB]
              exact (congrArg (x + ·) (hLB0 q x)).trans (add_zero x)
            propagator := W.propagator
            isPropagator := ⟨W.smooth_propagator, W.propagator_aPart, W.propagator_bPart,
              ⟨c.rank, c.basisA, c.basisB, fun p i j => ?_, fun x hx w => ?_⟩,
              W.propagator_sphere⟩ }, rfl, fun t => hrA t.1 t.2, fun t => hrB t.1 t.2⟩
  · rw [hrA, hrB]
    have h := W.duality ⟨p, i⟩ ⟨p, j⟩ rfl
    by_cases e : i = j
    · subst e
      exact (h.1 rfl).trans (if_pos rfl).symm
    · exact (h.2 fun h' => e (eq_of_heq (Sigma.mk.inj h').2)).trans (if_neg e).symm
  · rw [W.extDeriv_propagator x hx w]
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hrA, hrB]; rfl

end QuantisationTheory.BVBFV

end

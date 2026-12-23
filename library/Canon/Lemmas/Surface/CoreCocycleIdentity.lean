/-
The cocycle identity of the core cocycle of the Casson invariant.
-/
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Lemmas.Surface.MeyerFormSignature
import Canon.Surface.CoreCocycle

/-!
# The core cocycle is a two-cocycle

For a crossed homomorphism `k` the function `(φ, ψ) ↦ k(φ⁻¹) · k(ψ)` is a two-cocycle, as the
intersection form is invariant, and so is Meyer's function.

## Main results

* `Surface.apply_crossed_inv_cocycle`: the cocycle identity of `Q(k(φ⁻¹), k(ψ))`.
* `Surface.coreCocycle_mem_cocycles₂`: the core cocycle is a two-cocycle.
-/

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

/-- For a biadditive invariant pairing the function `(φ, ψ) ↦ Q(k(φ⁻¹), k(ψ))` of a crossed
homomorphism `k` is a two-cocycle. -/
theorem apply_crossed_inv_cocycle {G M : Type*} [Group G] [AddCommGroup M] (act : G → M → M)
    (Q : M → M → ℤ) (hone : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (hl : ∀ x y z, Q (x + y) z = Q x z + Q y z) (hr : ∀ x y z, Q x (y + z) = Q x y + Q x z)
    (hQ : ∀ φ x y, Q (act φ x) (act φ y) = Q x y) (k : G → M)
    (hk : ∀ g h, k (g * h) = act g (k h) + k g) (φ ψ χ : G) :
    Q (k φ⁻¹) (k (ψ * χ)) + Q (k ψ⁻¹) (k χ) =
      Q (k (φ * ψ)⁻¹) (k χ) + Q (k φ⁻¹) (k ψ) := by
  have e : Q (k φ⁻¹) (act ψ (k χ)) = Q (act ψ⁻¹ (k φ⁻¹)) (k χ) := by
    rw [← hQ ψ⁻¹, ← hmul, inv_mul_cancel, hone]
  rw [hk ψ χ, mul_inv_rev, hk ψ⁻¹ φ⁻¹, hr, hl, e]
  ring

/-- **The core cocycle is a two-cocycle**, with or without boundary. -/
theorem coreCocycle_mem_cocycles₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {g : ℕ}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁ (Rep.of ((HomeoMod.homologyAction o).comp
      (Mod.toHomeoMod o (∅ : Set S))))) :
    coreCocycle o hQ hb k ∈
      groupCohomology.cocycles₂ (Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ) := by
  refine (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ) _).2 fun φ ψ χ => ?_
  have hτ := (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℤ (HomeoMod o (∅ : Set S)) ℤ) _).1
      (meyerCocycle_mem_cocycles₂ fun φ =>
        HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb φ)
      (Mod.toHomeoMod _ _ φ) (Mod.toHomeoMod _ _ ψ) (Mod.toHomeoMod _ _ χ)
  have hk := (groupCohomology.mem_cocycles₁_iff k.1).1 k.2
  have hc := apply_crossed_inv_cocycle
    (fun (φ : Mod o (∅ : Set S)) x =>
      HomeoMod.homologyAction o (Mod.toHomeoMod _ _ φ) x) (fun x y => Q x y)
    (fun x => by simp only [map_one, Module.End.one_apply])
    (fun g h x => by simp only [map_mul, Module.End.mul_apply])
    (fun x y z => LinearMap.map_add₂ Q x y z) (fun x y z => map_add (Q x) y z)
    (fun φ x y => HomeoMod.apply_homologyAction hQ (Mod.toHomeoMod _ _ φ) x y) (fun φ => k φ) hk φ ψ χ
  simp only [coreCocycle, map_mul]
  simp only [Representation.trivial_apply] at hτ ⊢
  linarith

end Surface

end

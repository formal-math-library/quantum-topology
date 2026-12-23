/-
Irreducibility and the order of the fibre in the large case.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverIrreducible
import Canon.Manifold3.SeifertInvariants.Proofs.FibreCover
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.FibreSubgroup

/-!
# The manifold of a large fibration

A manifold with a large fibration that is not excluded is irreducible, having a cover by the
plane times the circle, and the core of every regular tube of the fibration is injective on
fundamental groups, the fibre class having infinite order.

## Main results

* `Manifold3.SeifertFibration.isIrreducible_of_large`
* `Manifold3.SeifertFibration.injective_map_core_of_large`
-/

open scoped Manifold
open NormalSurfaces.SeifertClass Finset FundamentalGroup Function

noncomputable section

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}

/-- **Irreducibility.** -/
theorem isIrreducible_of_large (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (he : ¬ I.IsIsotopyExcluded) (hs : ¬ I.IsSmallBase) : IsIrreducible M := by
  have := S.isOrientableManifold.1
  have hg := genus_ne_zero_of_hasInvariants hS
  obtain ⟨r, α, β, hp, ⟨P⟩⟩ := exists_markedPresentation hS
  have := I.infinite_orbifoldGroup_of_large hI hg he hs hp
  have h2 := two_le_of_pairs hI hp
  obtain ⟨C, -⟩ := exists_fibreCover P (fun i => by have := h2 i; omega) fun i =>
    orderOf_orbifold_cone h2 hg (fun ho h0 => by
      by_contra hr
      exact he (Or.inl ⟨ho, h0, by simp [hp]; omega⟩)) i
  exact C.isIrreducible

/-- **The core of a regular tube is injective on fundamental groups.** -/
theorem injective_map_core_of_large (hI : I.IsNormalised) (hS : S.HasInvariants o I)
    (he : ¬ I.IsIsotopyExcluded) (hs : ¬ I.IsSmallBase) {p : ℤ} {φ : ℂ × Circle → M}
    (h : S.IsTube p 1 φ) : Injective (FundamentalGroup.map (⟨fun z => φ (0, z),
      h.isOpenEmbedding.continuous.comp (by fun_prop)⟩ : C(Circle, M)) 1) := by
  set f : C(Circle, M) := ⟨fun z => φ (0, z),
    h.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  set a : ℂ × Circle := (0, 1)
  set d := FundamentalGroup.map f 1 (Circle.positiveGenerator 1) with hd
  have hfib : IsFibreClass S d := by
    refine ⟨p, 1, φ, h, a, (rfl : φ a = f 1), Or.inl ?_⟩
    rw [← mapOfEq_orbit (p := p) (q := 1) (a := a)]
    refine Eq.trans ?_ (mapOfEq_mapOfEq (NormalSurfaces.SeifertClass.tubeMap h) (orbit p 1 a)
      orbit_one _ _).symm
    exact (mapOfEq_rfl f _).symm.trans (mapOfEq_congr (ContinuousMap.ext fun θ => by
      simp [f, a, NormalSurfaces.SeifertClass.tubeMap, orbit, tubeAct]) _ _ _)
  have hinf := (fibreClass_eq_or_eq_inv_of_large hI hS he hs hI hS he hfib hfib).1
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  set e := Circle.fundamentalGroupEquiv 1
  have hn : g = Circle.positiveGenerator 1 ^ Multiplicative.toAdd (e g) := e.injective (by
    rw [map_zpow, Circle.fundamentalGroupEquiv_positiveGenerator, ← ofAdd_zsmul]
    simp)
  rw [hn, map_zpow, ← hd] at hg
  have h0 : Multiplicative.toAdd (e g) = 0 := by
    by_contra h0
    exact hinf (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, h0, hg⟩)
  rw [hn, h0, zpow_zero]

end Manifold3.SeifertFibration

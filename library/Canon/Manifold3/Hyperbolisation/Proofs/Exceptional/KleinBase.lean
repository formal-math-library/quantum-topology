/-
The base of a twisted interval bundle with a maximal torus group.
-/
import Canon.Lemmas.Surface.ClosedTypes.Classification
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.SmallTypesNull
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.SurfaceGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable

/-!
# Surfaces with the group of the Klein bottle

A compact connected surface whose fundamental group has a subgroup of index two isomorphic to
`ℤ²` containing every other such subgroup is the Klein bottle.

* `Canon.isNonorientableOfGenus_two_of_index_eq_two`.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Bruschlinsky
open scoped Manifold ContDiff

namespace Canon

/-- A logarithm makes every winding number vanish. -/
theorem map_eq_one_of_isNull {F : Type*} [TopologicalSpace F] {u : C(F, Circle)} (h : IsNull u)
    (x : F) (γ : FundamentalGroup F x) : FundamentalGroup.map u x γ = 1 := by
  obtain ⟨Q, hQ⟩ := h
  exact Circle.map_eq_one_of_lift u Q (fun a => (hQ a).symm) x γ

/-- A map with vanishing winding numbers has a logarithm. -/
theorem isNull_of_map_eq_one {F : Type*} [TopologicalSpace F] [PathConnectedSpace F]
    [LocallyPathConnectedSpace F] (u : C(F, Circle)) (x : F)
    (h : ∀ γ : FundamentalGroup F x, FundamentalGroup.map u x γ = 1) : IsNull u := by
  obtain ⟨Q, hQ⟩ := Circle.exists_lift_of_forall_map_eq_one u x h
  exact ⟨Q, fun a => (hQ a).symm⟩

/-- The winding numbers of a map to the circle. -/
private noncomputable def winding {F : Type*} [TopologicalSpace F] (u : C(F, Circle)) (x : F) :
    FundamentalGroup F x →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (u x)).toMonoidHom.comp (FundamentalGroup.map u x)

/-- The winding numbers of a power. -/
private theorem winding_zpow {F : Type*} [TopologicalSpace F] (u : C(F, Circle)) (x : F) (n : ℤ)
    (γ : FundamentalGroup F x) : winding (u ^ n) x γ = winding u x γ ^ n := by
  have h0 : winding (1 : C(F, Circle)) x γ = 1 := by
    show Circle.fundamentalGroupEquiv _ (FundamentalGroup.map 1 x γ) = 1
    rw [Circle.map_eq_one_of_lift (1 : C(F, Circle)) 0 (fun a => by simp) x γ, map_one]
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, zpow_zero, h0]
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, ← ih]
    exact Circle.fundamentalGroupEquiv_map_mul _ u x γ
  | pred k ih =>
    rw [zpow_sub_one, zpow_sub_one, ← ih]
    refine (Circle.fundamentalGroupEquiv_map_mul _ u⁻¹ x γ).trans ?_
    exact congrArg₂ (· * ·) rfl (Circle.fundamentalGroupEquiv_map_inv' u x γ)

/-- **A compact surface whose group has a maximal `ℤ²` of index two is the Klein bottle.** -/
theorem isNonorientableOfGenus_two_of_index_eq_two {F : Type} [TopologicalSpace F] [CompactSpace F]
    [ConnectedSpace F] (hF : IsTopologicalManifoldWithBoundary 2 F) (x : F)
    {P : Subgroup (FundamentalGroup F x)} (e : P ≃* Multiplicative (ℤ × ℤ)) (h2 : P.index = 2)
    (hmax : ∀ H : Subgroup (FundamentalGroup F x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) → H ≤ P) :
    Surface.IsNonorientableOfGenus F 2 := by
  have hint := manifoldBoundary_eq_empty_iff.1 (manifoldBoundary_eq_empty_of_prod_subgroup hF x e)
  have := hF.t2Space
  have := hF.secondCountable
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface hint
  let := cs
  have := hcs
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨φ, hφ⟩ := exists_hom_ne_one_of_index_eq_two x e h2 hmax
  have hdep := Subgroup.exists_zpow_mul_zpow_eq_one_of_index_eq_two e h2 hmax
  -- a map to the circle without a logarithm
  obtain ⟨u₀, hu₀⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) F) φ
  have hnn : ¬ IsNull u₀ := fun h => hφ (MonoidHom.ext fun γ => by
    rw [← hu₀ γ, map_eq_one_of_isNull h, map_one, MonoidHom.one_apply])
  let _ : ChartedSpace ℂ (EuclideanSpace ℝ (Fin 2)) :=
    (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
      |>.toOpenPartialHomeomorph).singletonChartedSpace rfl
  let _ : ChartedSpace ℂ F := ChartedSpace.comp ℂ (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨b, g, hg⟩ := Surface.exists_closedType F
  cases b
  · simp only [Bool.false_eq_true, if_false] at hg
    suffices h : g = 2 from h ▸ hg
    have hpos := hg.1
    have hne : g ≠ 1 := fun h => hnn ((h ▸ hg).isNull_of_one u₀)
    have hrank := hg.finrank_H1
    have hle : Module.finrank ℤ (H1 F) ≤ 1 := by
      by_contra hlt
      obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℤ) (M := H1 F) (n := 2)
        (by omega)
      obtain ⟨u, hu⟩ := cls_surjective (v 0)
      obtain ⟨w, hw⟩ := cls_surjective (v 1)
      obtain ⟨a, b, hab, h⟩ := hdep (winding u x) (winding w x)
      have hz : IsNull (u ^ a * w ^ b) := isNull_of_map_eq_one _ x fun γ => by
        refine (Circle.fundamentalGroupEquiv ((u ^ a * w ^ b) x)).injective ?_
        rw [map_one, Circle.fundamentalGroupEquiv_map_mul]
        exact (congrArg₂ (· * ·) (winding_zpow u x a γ) (winding_zpow w x b γ)).trans (h γ)
      have h0 := cls_eq_zero_iff.2 hz
      rw [cls_mul, cls_zsmul, cls_zsmul, hu, hw] at h0
      have hli : LinearIndependent ℤ ![v 0, v 1] := by
        convert hv using 1
        ext i
        fin_cases i <;> rfl
      exact hab.elim (absurd (LinearIndependent.pair_iff.1 hli a b h0).1)
        (absurd (LinearIndependent.pair_iff.1 hli a b h0).2)
    omega
  · simp only [if_true] at hg
    exfalso
    obtain ⟨a⟩ := hg.nonempty_addEquiv_abelianization_of_closed x
    have := subsingleton_of_dependent_homs (a.trans AddEquiv.prodUnique.symm :
      Additive (Abelianization (FundamentalGroup F x)) ≃+ (Fin (2 * g) → ℤ) × Unit) hdep
    have hg0 : g = 0 := by
      by_contra h
      exact absurd (Subsingleton.elim (⟨0, by omega⟩ : Fin (2 * g)) ⟨1, by omega⟩) (by simp)
    exact hnn ((hg0 ▸ hg).isNull_of_genus_zero u₀)

end Canon

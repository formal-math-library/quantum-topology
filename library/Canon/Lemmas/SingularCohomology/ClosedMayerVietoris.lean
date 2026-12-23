/-
The Mayer-Vietoris sequence for two subsets with open thickenings.
-/
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# Mayer-Vietoris for thickened subsets

Let `X` be covered by open sets `U ⊇ S` and `V ⊇ T` such that the inclusions of `S`, `T` and
`S ∩ T` into `U`, `V` and `U ∩ V` are bijective in cohomology, as they are for homotopy
equivalences.  Then the Mayer-Vietoris statements hold for `S` and `T` in place of `U` and `V`.

## Main results

* `AlgebraicTopology.singularCohomologyB.exists_map_eq_of_thickening`: exactness at the middle.
* `AlgebraicTopology.singularCohomologyB.eq_zero_of_thickening`,
  `AlgebraicTopology.singularCohomologyB.eq_zero_of_thickening_zero`: injectivity.
-/

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A] {S T U V : Set X}

/-- Restricting along two inclusions one after the other is restricting along the composite. -/
theorem singularCohomologyB.map_inclusionMap_trans {P Q W : Set X} (h : P ⊆ Q) (h' : Q ⊆ W)
    (k : ℕ) (α : singularCohomologyB R W A k) :
    singularCohomologyB.map R A k (inclusionMap h) (singularCohomologyB.map R A k (inclusionMap h')
      α) = singularCohomologyB.map R A k (inclusionMap (h.trans h')) α := by
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  rfl

/-- Restricting to a subset and then along an inclusion is restricting to the smaller subset. -/
theorem singularCohomologyB.map_inclusionMap_subsetInclusion {P Q : Set X} (h : P ⊆ Q) (k : ℕ)
    (α : singularCohomologyB R X A k) :
    singularCohomologyB.map R A k (inclusionMap h)
      (singularCohomologyB.map R A k (subsetInclusion Q) α) =
        singularCohomologyB.map R A k (subsetInclusion P) α := by
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  rfl

/-- An inclusion that is a homotopy equivalence is bijective in cohomology. -/
theorem singularCohomologyB.bijective_map_of_homotopyEquiv {Y : Type u} [TopologicalSpace Y]
    {Z : Type u} [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv Y Z) (f : C(Y, Z))
    (hf : e.toFun = f) (k : ℕ) : Function.Bijective (singularCohomologyB.map R A k f) :=
  hf ▸ (singularCohomologyB.equivOfHomotopyEquiv R A k e).bijective

variable (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (hSU : S ⊆ U) (hTV : T ⊆ V)
include hU hV hUV

/-- **Mayer-Vietoris for thickened subsets, exactness at the middle.**  Two classes of `S` and `T`
with the same restriction to `S ∩ T` are the restrictions of a class of `X`. -/
theorem singularCohomologyB.exists_map_eq_of_thickening {k : ℕ}
    (hbS : Function.Bijective (singularCohomologyB.map R A k (inclusionMap hSU)))
    (hbT : Function.Bijective (singularCohomologyB.map R A k (inclusionMap hTV)))
    (hbI : Function.Bijective
      (singularCohomologyB.map R A k (inclusionMap (Set.inter_subset_inter hSU hTV))))
    (α : singularCohomologyB R S A k) (β : singularCohomologyB R T A k)
    (h : singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α =
      (singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β :
        singularCohomologyB R ↥(S ∩ T) A k)) :
    ∃ γ : singularCohomologyB R X A k,
      singularCohomologyB.map R A k (subsetInclusion S) γ = α ∧
        singularCohomologyB.map R A k (subsetInclusion T) γ = β := by
  obtain ⟨α', rfl⟩ := hbS.2 α
  obtain ⟨β', rfl⟩ := hbT.2 β
  obtain ⟨γ, rfl, rfl⟩ := exists_map_eq_of_openCover hU hV hUV α' β' (hbI.1 (by
    rw [map_inclusionMap_trans, map_inclusionMap_trans]
    rw [map_inclusionMap_trans, map_inclusionMap_trans] at h
    exact h))
  exact ⟨γ, (map_inclusionMap_subsetInclusion hSU k γ).symm,
    (map_inclusionMap_subsetInclusion hTV k γ).symm⟩

/-- **Mayer-Vietoris for thickened subsets, injectivity.**  If every class of `S ∩ T` in degree
`k` is a sum of classes restricted from `S` and from `T`, a class of degree `k + 1` of `X` that
restricts to zero on `S` and on `T` is zero. -/
theorem singularCohomologyB.eq_zero_of_thickening {k : ℕ}
    (hbS : ∀ j, Function.Bijective (singularCohomologyB.map R A j (inclusionMap hSU)))
    (hbT : ∀ j, Function.Bijective (singularCohomologyB.map R A j (inclusionMap hTV)))
    (hbI : ∀ j, Function.Bijective
      (singularCohomologyB.map R A j (inclusionMap (Set.inter_subset_inter hSU hTV))))
    (hsurj : ∀ g : singularCohomologyB R ↥(S ∩ T) A k,
      ∃ (α : singularCohomologyB R S A k) (β : singularCohomologyB R T A k),
      singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α +
        singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β = g)
    (γ : singularCohomologyB R X A (k + 1))
    (hγS : singularCohomologyB.map R A (k + 1) (subsetInclusion S) γ = 0)
    (hγT : singularCohomologyB.map R A (k + 1) (subsetInclusion T) γ = 0) : γ = 0 := by
  refine eq_zero_of_openCover hU hV hUV (fun g => ?_) γ ((hbS (k + 1)).1 ?_) ((hbT (k + 1)).1 ?_)
  · obtain ⟨α, β, hg⟩ := hsurj
      (singularCohomologyB.map R A k (inclusionMap (Set.inter_subset_inter hSU hTV)) g)
    obtain ⟨α', rfl⟩ := (hbS k).2 α
    obtain ⟨β', rfl⟩ := (hbT k).2 β
    refine ⟨α', β', (hbI k).1 ?_⟩
    rw [map_add, map_inclusionMap_trans, map_inclusionMap_trans]
    rw [map_inclusionMap_trans, map_inclusionMap_trans] at hg
    exact hg
  · rw [map_inclusionMap_subsetInclusion, map_zero]
    exact hγS
  · rw [map_inclusionMap_subsetInclusion, map_zero]
    exact hγT

/-- **Mayer-Vietoris for thickened subsets, injectivity in degree zero.** -/
theorem singularCohomologyB.eq_zero_of_thickening_zero
    (hbS : Function.Bijective (singularCohomologyB.map R A 0 (inclusionMap hSU)))
    (hbT : Function.Bijective (singularCohomologyB.map R A 0 (inclusionMap hTV)))
    (γ : singularCohomologyB R X A 0)
    (hγS : singularCohomologyB.map R A 0 (subsetInclusion S) γ = 0)
    (hγT : singularCohomologyB.map R A 0 (subsetInclusion T) γ = 0) : γ = 0 := by
  refine eq_zero_of_openCover_zero hU hV hUV γ (hbS.1 ?_) (hbT.1 ?_)
  · rw [map_inclusionMap_subsetInclusion, map_zero]
    exact hγS
  · rw [map_inclusionMap_subsetInclusion, map_zero]
    exact hγT

end AlgebraicTopology

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.AddEnds

/-!
# Sums over the lifts of a tangle with two distinguished wall ends

Let the wall ends of a stated tangle transverse to the wall of a cut map be the union of a closed
set `E₀` and two segments `A`, `B`.  A labelling of the wall ends is a labelling of `E₀` together
with a state of `A` and a state of `B` (`Skein.IsWallLabelling.addEnds`,
`Skein.IsWallLabelling.exists_eq_addEnds`); so the lifts of the tangle are indexed by the
labellings of `E₀` and two states, and a sum over the lifts is a sum over the labellings of `E₀`
of sums over the two states.  This is the bookkeeping of the moves at the wall which replace two
wall ends by two others, like the height exchange on the wall.

## Main results

* `Skein.IsCutMap.exists_lifts_wallLabels_addEnds`: the lifts with the labellings made of a
  labelling of `E₀` and two states.
* `Skein.IsCutMap.finsum_lifts_eq_finsum_addEnds`: a sum over the lifts as a sum over the
  labellings of `E₀`.
* `Skein.IsCutMap.finsum_lifts_eq_of_addEnds`: two tangles whose wall ends differ in two
  segments have the same sum over their lifts as soon as the sums over the two states agree for
  every labelling of the common wall ends.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S₁] {j : S₁ → S} {W : Set S}
  {T T' : StatedSurfaceTangle (𝓡∂ 2) S} {E₀ A B A' B' : Set (S × ℝ)}

open IsSplittingHom

namespace IsCutMap

/-- **The lifts with two distinguished wall ends.**  Let the wall ends of the transverse tangle
`T` be `E₀ ∪ A ∪ B`, with `A`, `B` closed and the three sets pairwise disjoint.  Then every
labelling `Λ₀` of `E₀` and every pair of states `μ`, `ν` has a lift of `T` whose states over the
wall are `Λ₀` on `E₀`, `μ` on `A` and `ν` on `B`. -/
theorem exists_lifts_wallLabels_addEnds (hj : IsCutMap j W) (hT : T.IsWallTransverse W)
    (hW : wallEnds W T = E₀ ∪ A ∪ B) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hAE : Disjoint A E₀) (hBE : Disjoint B E₀) :
    ∃ ℓ : (ℤˣ → Set (S × ℝ)) → ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S₁,
      ∀ Λ₀, IsWallLabelling E₀ Λ₀ → ∀ μ ν, ℓ Λ₀ μ ν ∈ lifts j T ∧
        wallLabels (fun _ : Unit => j) W (fun _ => ℓ Λ₀ μ ν) = addEnds Λ₀ A B μ ν := by
  have hex : ∀ Λ₀, IsWallLabelling E₀ Λ₀ → ∀ μ ν, ∃ T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁,
      T₁ ∈ lifts j T ∧ wallLabels (fun _ : Unit => j) W (fun _ => T₁) = addEnds Λ₀ A B μ ν := by
    intro Λ₀ hΛ₀ μ ν
    have hΛ : IsWallLabelling (wallEnds W T) (addEnds Λ₀ A B μ ν) := by
      rw [hW]
      exact hΛ₀.addEnds hA hB hAB hAE hBE μ ν
    exact (hj.existsUnique_mem_lifts hT hΛ).exists
  have : Nonempty (StatedSurfaceTangle (𝓡∂ 2) S₁) := ⟨StatedTangle.empty _ _ _⟩
  choose! ℓ hℓ using hex
  exact ⟨ℓ, hℓ⟩

/-- **A sum over the lifts as a sum over the labellings of the other wall ends.**  Let the wall
ends of the transverse tangle `T` be `E₀ ∪ A ∪ B`, with `E₀` closed, `A`, `B` closed, connected
and not empty, and the three sets pairwise disjoint.  If for every labelling `Λ₀` of `E₀` the
sum of `g` over the four lifts with the states `Λ₀` on `E₀` is `G Λ₀`, then the sum of `g` over
all lifts of `T` is the sum of `G` over the labellings of `E₀`. -/
theorem finsum_lifts_eq_finsum_addEnds (hj : IsCutMap j W) (hT : T.IsWallTransverse W)
    (hW : wallEnds W T = E₀ ∪ A ∪ B) (hE₀ : IsClosed E₀) (hA : IsClosed A)
    (hAc : IsPreconnected A) (hAne : A.Nonempty) (hB : IsClosed B) (hBc : IsPreconnected B)
    (hBne : B.Nonempty) (hAB : Disjoint A B) (hAE : Disjoint A E₀) (hBE : Disjoint B E₀)
    {M : Type*} [AddCommMonoid M] (g : StatedSurfaceTangle (𝓡∂ 2) S₁ → M)
    (G : (ℤˣ → Set (S × ℝ)) → M)
    (key : ∀ Λ₀, IsWallLabelling E₀ Λ₀ → ∀ L : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S₁,
      (∀ μ ν, L μ ν ∈ lifts j T ∧
        wallLabels (fun _ : Unit => j) W (fun _ => L μ ν) = addEnds Λ₀ A B μ ν) →
      ∑ μ, ∑ ν, g (L μ ν) = G Λ₀) :
    ∑ᶠ T₁ ∈ lifts j T, g T₁ = ∑ᶠ Λ₀ ∈ {Λ₀ | IsWallLabelling E₀ Λ₀}, G Λ₀ := by
  classical
  obtain ⟨ℓ, hℓ⟩ := hj.exists_lifts_wallLabels_addEnds hT hW hA hB hAB hAE hBE
  set D : Set (ℤˣ → Set (S × ℝ)) := {Λ₀ | IsWallLabelling E₀ Λ₀}
  have hinj : ∀ Λ₀ ∈ D, ∀ Λ₀' ∈ D, ∀ μ ν μ' ν', ℓ Λ₀ μ ν = ℓ Λ₀' μ' ν' →
      Λ₀ = Λ₀' ∧ μ = μ' ∧ ν = ν' := by
    intro Λ₀ h Λ₀' h' μ ν μ' ν' e
    refine IsWallLabelling.eq_of_addEnds_eq h h' hAne hBne hAB hAE hBE ?_
    rw [← (hℓ Λ₀ h μ ν).2, ← (hℓ Λ₀' h' μ' ν').2, e]
  have hDfin : D.Finite := by
    refine Set.Finite.of_injOn (f := fun Λ₀ => ℓ Λ₀ 1 1) (fun Λ₀ h => (hℓ Λ₀ h 1 1).1) ?_
      (finite_lifts j T)
    intro Λ₀ h Λ₀' h' e
    exact (hinj Λ₀ h Λ₀' h' 1 1 1 1 e).1
  have hbij : BijOn (fun x : (ℤˣ → Set (S × ℝ)) × ℤˣ × ℤˣ => ℓ x.1 x.2.1 x.2.2)
      (D ×ˢ (univ : Set (ℤˣ × ℤˣ))) (lifts j T) := by
    refine ⟨fun x hx => (hℓ x.1 hx.1 x.2.1 x.2.2).1, fun x hx y hy e => ?_, fun T₁ hT₁ => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hinj x.1 hx.1 y.1 hy.1 _ _ _ _ e
      exact Prod.ext h1 (Prod.ext h2 h3)
    · have hΛ := hj.isWallLabelling_wallLabels hT hT₁
      rw [hW] at hΛ
      obtain ⟨Λ₀, μ, ν, hΛ₀, e⟩ := hΛ.exists_eq_addEnds hE₀ hAc hBc hAne hBne
      exact ⟨(Λ₀, μ, ν), ⟨hΛ₀, mem_univ _⟩,
        hj.eq_of_wallLabels_eq (hℓ Λ₀ hΛ₀ μ ν).1 hT₁ ((hℓ Λ₀ hΛ₀ μ ν).2.trans e.symm)⟩
  rw [← finsum_mem_eq_of_bijOn _ hbij fun _ _ => rfl,
    finsum_mem_eq_finite_toFinset_sum _ (hDfin.prod finite_univ),
    finsum_mem_eq_finite_toFinset_sum _ hDfin]
  have hset : (hDfin.prod (finite_univ : (univ : Set (ℤˣ × ℤˣ)).Finite)).toFinset =
      hDfin.toFinset ×ˢ (Finset.univ : Finset (ℤˣ × ℤˣ)) := by
    ext x
    simp
  rw [hset, Finset.sum_product]
  refine Finset.sum_congr rfl fun Λ₀ hΛ₀ => ?_
  rw [← Finset.univ_product_univ, Finset.sum_product]
  have hΛ₀D : Λ₀ ∈ D := hDfin.mem_toFinset.1 hΛ₀
  exact key Λ₀ hΛ₀D (ℓ Λ₀) (hℓ Λ₀ hΛ₀D)

/-- **Two tangles whose wall ends differ in two segments.**  Let the wall ends of the transverse
tangles `T` and `T'` be `E₀ ∪ A ∪ B` and `E₀ ∪ A' ∪ B'`.  If for every labelling `Λ₀` of the
common wall ends `E₀` the sum of `g` over the four lifts of `T` with the states `Λ₀` on `E₀`
equals the sum of `g'` over the four lifts of `T'` with these states, then the sums over all
lifts agree. -/
theorem finsum_lifts_eq_of_addEnds (hj : IsCutMap j W) (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (hW : wallEnds W T = E₀ ∪ A ∪ B)
    (hW' : wallEnds W T' = E₀ ∪ A' ∪ B') (hE₀ : IsClosed E₀) (hA : IsClosed A)
    (hAc : IsPreconnected A) (hAne : A.Nonempty) (hB : IsClosed B) (hBc : IsPreconnected B)
    (hBne : B.Nonempty) (hAB : Disjoint A B) (hAE : Disjoint A E₀) (hBE : Disjoint B E₀)
    (hA' : IsClosed A') (hAc' : IsPreconnected A') (hAne' : A'.Nonempty) (hB' : IsClosed B')
    (hBc' : IsPreconnected B') (hBne' : B'.Nonempty) (hAB' : Disjoint A' B')
    (hAE' : Disjoint A' E₀) (hBE' : Disjoint B' E₀)
    {M : Type*} [AddCommMonoid M] (g g' : StatedSurfaceTangle (𝓡∂ 2) S₁ → M)
    (key : ∀ Λ₀, IsWallLabelling E₀ Λ₀ → ∀ L L' : ℤˣ → ℤˣ → StatedSurfaceTangle (𝓡∂ 2) S₁,
      (∀ μ ν, L μ ν ∈ lifts j T ∧
        wallLabels (fun _ : Unit => j) W (fun _ => L μ ν) = addEnds Λ₀ A B μ ν) →
      (∀ μ ν, L' μ ν ∈ lifts j T' ∧
        wallLabels (fun _ : Unit => j) W (fun _ => L' μ ν) = addEnds Λ₀ A' B' μ ν) →
      ∑ μ, ∑ ν, g (L μ ν) = ∑ μ, ∑ ν, g' (L' μ ν)) :
    ∑ᶠ T₁ ∈ lifts j T, g T₁ = ∑ᶠ T₁ ∈ lifts j T', g' T₁ := by
  obtain ⟨ℓ', hℓ'⟩ := hj.exists_lifts_wallLabels_addEnds hT' hW' hA' hB' hAB' hAE' hBE'
  rw [hj.finsum_lifts_eq_finsum_addEnds hT hW hE₀ hA hAc hAne hB hBc hBne hAB hAE hBE g
      (fun Λ₀ => ∑ μ, ∑ ν, g' (ℓ' Λ₀ μ ν)) fun Λ₀ hΛ₀ L hL => key Λ₀ hΛ₀ L (ℓ' Λ₀) hL (hℓ' Λ₀ hΛ₀),
    hj.finsum_lifts_eq_finsum_addEnds hT' hW' hE₀ hA' hAc' hAne' hB' hBc' hBne' hAB' hAE' hBE'
      g' (fun Λ₀ => ∑ μ, ∑ ν, g' (ℓ' Λ₀ μ ν)) fun Λ₀ hΛ₀ L hL => ?_]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [hj.eq_of_wallLabels_eq (hL μ ν).1 (hℓ' Λ₀ hΛ₀ μ ν).1
    ((hL μ ν).2.trans (hℓ' Λ₀ hΛ₀ μ ν).2.symm)]

end IsCutMap

end Skein

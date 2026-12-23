/-
Dual families of spheres made to cross once.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Main
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.Middle
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Assembly

/-!
# Dual families of spheres cross once

## Main results

* `SimplyConnectedFour.exists_crossesOnce`: a homeomorphism making dual families cross once.
-/

open Set Function Metric Topology SingularHomology AlgebraicTopology Manifold
open HandleCalculus.Wall
open TopManifold.SphereSurgery (CrossesOnce)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : ClosedFour} {n : ℕ}

/-- **Dual families cross once.** Two families of disjoint spheres with simply connected
complements whose classes pair to the identity matrix become, by a homeomorphism fixed off a
compact part of the set, families which cross once each in pairs and are otherwise disjoint:
they are put in position, then the excess crossings are removed along flat Whitney discs. -/
theorem exists_crossesOnce [SimplyConnectedSpace M.carrier] {O : Set M.carrier}
    (hO : IsOpen O) (hend : HasTameEnd O) {F G : Fin n → SphereModel → M.carrier}
    (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j)))
    (hFO : ∀ i, sphereCore (F i) ⊆ O) (hGO : ∀ j, sphereCore (G j) ⊆ O)
    (hA : IsSimplyConnected (O \ ⋃ i, sphereCore (F i)))
    (hB : IsSimplyConnected (O \ ⋃ j, sphereCore (G j)))
    (hH : ∀ i, Subsingleton (integralH1 ↥(sphereCore (F i))ᶜ))
    (hH' : ∀ j, Subsingleton (integralH1 ↥(sphereCore (G j))ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {γ : H₂ S2} (hγ : ∀ y, ∃ k : ℤ, y = k • γ)
    (hd : ∀ i j, Q (push₂ (hF i).coreMap γ) (push₂ (hG j).coreMap γ) = if i = j then 1 else 0) :
    ∃ (ψ : M.carrier ≃ₜ M.carrier) (C : Set M.carrier), IsCompact C ∧ C ⊆ O ∧ EqOn ψ id Cᶜ ∧
      (∀ i, CrossesOnce (F i) (ψ ∘ G i)) ∧ (∀ i, CrossesOnce (ψ ∘ G i) (F i)) ∧
      Pairwise fun i j => Disjoint (F i '' {q | q.2 = 0}) (ψ ∘ G j '' {q | q.2 = 0}) := by
  obtain ⟨Φ, Θ, hΦ, hΘ, hcr, hS⟩ := exists_position hF hG hFd hGd hO hend hFO hGO hA hB hH hQ hγ hd
  obtain ⟨φ, C, hC, hCO, hφ, hone, hoff⟩ := exists_homeomorph_whitney_of_flatDiscs hO hF
    (G := fun j => Θ 1 ∘ Φ 1 ∘ G j)
    (fun j => hΘ.sphereTube 1 (hΦ.sphereTube 1 (hG j))) hFd
    (fun i j hij => by
      show Disjoint (sphereCore (Θ 1 ∘ Φ 1 ∘ G i)) (sphereCore (Θ 1 ∘ Φ 1 ∘ G j))
      simp only [sphereCore, image_comp]
      exact (disjoint_image_iff (Θ 1).injective).2
        ((disjoint_image_iff (Φ 1).injective).2 (hGd hij))) hFO
    (fun j => hΘ.sphereCore_subset 1 (hΦ.sphereCore_subset 1 (hGO j))) hcr
    (fun j => subsingleton_integralH1_compl_comp (Θ 1).toHomeomorph
      (subsingleton_integralH1_compl_comp (Φ 1).toHomeomorph (hH' j))) hQ hγ
    (fun i j => by
      rw [hΘ.push₂_coreMap 1 (hΦ.sphereTube 1 (hG j)), hΦ.push₂_coreMap 1 (hG j)]
      exact hd i j) hS
    (fun o => fun f T g hf hT hfd h1 h2 h3 =>
      DiscEmbedding.exists_flatDiscs_of_dualSpheres o f g hf hT hfd h1 h2 h3)
  obtain ⟨C₁, hC₁, hC₁O, hfix₁⟩ := hΦ.support
  obtain ⟨C₂, hC₂, hC₂O, hfix₂⟩ := hΘ.support
  refine ⟨((Φ 1).toHomeomorph.trans (Θ 1).toHomeomorph).trans φ, C ∪ C₂ ∪ C₁,
    (hC.union hC₂).union hC₁, union_subset (union_subset hCO hC₂O) hC₁O, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [mem_compl_iff, mem_union, not_or] at hx
    show φ (Θ 1 (Φ 1 x)) = x
    rw [hfix₁ 1 x hx.2, hfix₂ 1 x hx.1.2]
    exact hφ hx.1.1
  · exact fun i => (crossesOnce_of_removed hF
      (fun j => hΘ.sphereTube 1 (hΦ.sphereTube 1 (hG j))) (fun i => hcr i i) φ hC.isClosed hφ
      hone i).1
  · exact fun i => (crossesOnce_of_removed hF
      (fun j => hΘ.sphereTube 1 (hΦ.sphereTube 1 (hG j))) (fun i => hcr i i) φ hC.isClosed hφ
      hone i).2
  · intro i j hij
    show Disjoint (sphereCore (F i)) ((φ ∘ (Θ 1 ∘ Φ 1 ∘ G j)) '' {q | q.2 = 0})
    rw [image_comp]
    exact hoff hij

end SimplyConnectedFour

/-
From dual families of sphere tubes to families with simply connected complement, and from there to
tubes which cross once.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.CoresFG
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.CrossesOnce
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.Families
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.FingerAssembly
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.Moved

/-!
# The position of two dual families

Let two families of sphere tubes with dual classes lie in an open set with tame end, the
complement in it of the cores of either family being simply connected.  An ambient isotopy in the
set crosses the families along fibres, a second one makes the complement of all cores simply
connected.  Once a homeomorphism fixed near one crossing of each dual pair has removed all other
crossings, the tubes cross once.

## Main results

* `SimplyConnectedFour.exists_position`: the isotopy.
* `SimplyConnectedFour.crossesOnce_of_removed`: the last step.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology SingularHomology
open HandleCalculus.Wall
open TopManifold.SphereSurgery (CrossesOnce)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : ClosedFour} {n : ℕ} {F G : Fin n → SphereModel → M.carrier} {O : Set M.carrier}

/-- **The position of two dual families**: an ambient isotopy in the open set crosses them along
fibres and leaves a simply connected complement of all cores. -/
theorem exists_position (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j))) (hO : IsOpen O)
    (hend : HasTameEnd O) (hFO : ∀ i, sphereCore (F i) ⊆ O) (hGO : ∀ j, sphereCore (G j) ⊆ O)
    (hA : IsSimplyConnected (O \ ⋃ i, sphereCore (F i)))
    (hB : IsSimplyConnected (O \ ⋃ j, sphereCore (G j)))
    (hH : ∀ i, Subsingleton (integralH1 ↥(sphereCore (F i))ᶜ))
    {Q : LinearMap.BilinForm ℤ (H₂ M.carrier)} (hQ : IsHomologyIntersectionForm M.orientation Q)
    {γ : H₂ S2} (hγ : ∀ y, ∃ k : ℤ, y = k • γ)
    (hd : ∀ i j, Q (push₂ (hF i).coreMap γ) (push₂ (hG j).coreMap γ) = if i = j then 1 else 0) :
    ∃ (Φ Θ : ℝ → M.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ M.carrier),
      IsAmbientIsotopy M O Φ ∧ IsAmbientIsotopy M O Θ ∧
      (∀ i j, ∃ s, IsCrossed (F i) (Θ 1 ∘ Φ 1 ∘ G j) s) ∧
      IsSimplyConnected (O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ j, sphereCore (Θ 1 ∘ Φ 1 ∘ G j))) := by
  obtain ⟨Φ, hΦ, hcr⟩ := exists_isotopy_crossed_families hF hG hFd hGd hO hFO hGO
  have hGd' : Pairwise (Disjoint on fun j => sphereCore (Φ 1 ∘ G j)) := fun i j hij => by
    show Disjoint (sphereCore (Φ 1 ∘ G i)) (sphereCore (Φ 1 ∘ G j))
    simp only [sphereCore, image_comp]
    exact (disjoint_image_iff (Φ 1).injective).2 (hGd hij)
  have hB' : IsSimplyConnected (O \ ⋃ j, sphereCore (Φ 1 ∘ G j)) := by
    have h := hΦ.isSimplyConnected_diff_image 1 hB
    rwa [show (⋃ j, sphereCore (Φ 1 ∘ G j)) = Φ 1 '' ⋃ j, sphereCore (G j) by
      simp only [sphereCore, image_comp, image_iUnion]]
  obtain ⟨Θ, hΘ, hcr', hS⟩ := exists_isotopy_isSimplyConnected hO hF
    (fun j => hΦ.sphereTube 1 (hG j)) hFd hGd' hFO (fun j => hΦ.sphereCore_subset 1 (hGO j)) hcr hA
    hB' hH (fg_fundamentalGroup_diff_cores hF (fun j => hΦ.sphereTube 1 (hG j)) hFd hGd' hcr hO
      hend hFO (fun j => hΦ.sphereCore_subset 1 (hGO j)) hA hB') hQ hγ
    (fun i j => by rw [hΦ.push₂_coreMap 1 (hG j)]; exact hd i j)
  exact ⟨Φ, Θ, hΦ, hΘ, hcr', hS⟩

/-- **Crossed tubes after the removal of the other crossings** cross once. -/
theorem crossesOnce_of_removed (hF : ∀ i, IsSphereTube M (F i)) (hG : ∀ j, IsSphereTube M (G j))
    (hcr : ∀ i, ∃ s, IsCrossed (F i) (G i) s) (φ : M.carrier ≃ₜ M.carrier) {C : Set M.carrier}
    (hC : IsClosed C) (hφ : EqOn φ id Cᶜ)
    (hone : ∀ i, ∃ p : S2, F i (p, 0) ∈ sphereCore (G i) ∧ F i (p, 0) ∉ C ∧
      sphereCore (F i) ∩ φ '' sphereCore (G i) = {F i (p, 0)}) (i : Fin n) :
    CrossesOnce (F i) (φ ∘ G i) ∧ CrossesOnce (φ ∘ G i) (F i) := by
  obtain ⟨p, hpG, hpC, hmeet⟩ := hone i
  obtain ⟨s, hs, hloc⟩ := hcr i
  obtain ⟨p', hp', he⟩ : F i (p, 0) ∈ (fun p => F i (p, 0)) '' ↑s := hs ▸ ⟨⟨_, rfl, rfl⟩, hpG⟩
  have hpp : p' = p := congrArg Prod.fst ((hF i).injective he)
  subst hpp
  obtain ⟨U, hU, hpU, hfib⟩ := hloc p' hp'
  refine crossesOnce_and_swap_of_fibre (hF i) (hG i) (hU.inter hC.isOpen_compl) ⟨hpU, hpC⟩ ?_ φ
    (fun x hx => hφ hx.2) hmeet
  rw [← inter_assoc, ← inter_assoc, hfib]

end SimplyConnectedFour

end

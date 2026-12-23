/-
The first two homology groups of a space made of a contractible piece and a second piece.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.TwoPieces

/-!
# A contractible piece glued along a seam

If one of two collared pieces is contractible and the seam is path connected, the first homology
of the union is that of the second piece modulo the seam; if also the second homology of the seam
vanishes, the second homology of the second piece injects, and the connecting map identifies the
cokernel with the first classes of the seam which die in the second piece.

## Main results

* `SingularHomology.homology_of_contractiblePiece`.
-/

open CategoryTheory AlgebraicTopology Function Set Topology

noncomputable section

namespace SingularHomology

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- **A contractible piece.**  Two closed pieces `e₁`, `e₂`, the first contractible, cover a space
and meet in a collared path connected seam.  Then `e₂` is onto on the first homology with kernel
the image of the seam; if the second homology of the seam vanishes, `e₂` is injective on the
second homology and a connecting map has kernel its image and image the kernel of the seam in
the second piece. -/
theorem homology_of_contractiblePiece {X₁ X₂ P : Type} [TopologicalSpace X₁]
    [ContractibleSpace X₁] [TopologicalSpace X₂] [TopologicalSpace P] [PathConnectedSpace P]
    {e₁ : C(X₁, X)} {e₂ : C(X₂, X)}
    (he₁ : IsClosedEmbedding e₁) (he₂ : IsClosedEmbedding e₂)
    (hcov : range e₁ ∪ range e₂ = univ) {s₁ : C(P, X₁)} {s₂ : C(P, X₂)} (hs₁ : IsEmbedding s₁)
    (hseam : ∀ p, e₁ (s₁ p) = e₂ (s₂ p))
    (hmeet : ∀ x y, e₁ x = e₂ y → ∃ p, s₁ p = x ∧ s₂ p = y) {Q₁ : Set X₁} {Q₂ : Set X₂}
    (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂) (hsQ₁ : range s₁ ⊆ Q₁) (hsQ₂ : range s₂ ⊆ Q₂)
    (hd₁ : Q₁.DeformsInto (range s₁)) (hd₂ : Q₂.DeformsInto (range s₂)) :
    (Surjective ((ModuleCat.Hom.hom
        (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).map (TopCat.ofHom e₂))))) ∧
      (∀ v, (ModuleCat.Hom.hom
        (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).map (TopCat.ofHom e₂))) v = 0 ↔
          ∃ z, (ModuleCat.Hom.hom
            (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).map
              (TopCat.ofHom s₂))) z = v) ∧
      (Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).obj (TopCat.of P)) →
        Injective ((ModuleCat.Hom.hom
          (((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).map (TopCat.ofHom e₂)))) ∧
        ∃ δ : (((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).obj (TopCat.of X))
            →ₗ[R] (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj (TopCat.of P)),
          LinearMap.ker δ = LinearMap.range (ModuleCat.Hom.hom
            (((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).map (TopCat.ofHom e₂))) ∧
          LinearMap.range δ = LinearMap.ker (ModuleCat.Hom.hom
            (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).map (TopCat.ofHom s₂)))) := by
  obtain ⟨hagree, hδ⟩ := mayerVietoris_of_pieces M he₁ he₂ hcov hs₁ hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂
    hd₁ hd₂
  have hz : ∀ n, n ≠ 0 → ∀ a b : (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).obj
      (TopCat.of X₁)), a = b := fun n hn a b =>
    (subsingleton_singularHomology_of_contractibleSpace M hn X₁).elim a b
  refine ⟨fun y => ?_, fun v => ⟨fun hv => ?_, ?_⟩, fun hP => ⟨?_, ?_⟩⟩
  · obtain ⟨δ, hker, hrange⟩ := hδ 0
    obtain ⟨u, v, rfl⟩ := (hker y).1 (injective_map_zero_of_pathConnectedSpace M s₁
      (((hrange _).1 ⟨y, rfl⟩).1.trans (map_zero _).symm))
    exact ⟨v, by rw [hz 1 one_ne_zero u 0, map_zero, zero_add]⟩
  · obtain ⟨z, -, rfl⟩ := (hagree 1 0 v).1 (by rw [map_zero, hv])
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    rw [← (hagree 1 _ _).2 ⟨z, hz 1 one_ne_zero _ 0, rfl⟩, map_zero]
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨z, -, rfl⟩ := (hagree 2 0 v).1 (by rw [map_zero, hv])
    rw [Subsingleton.elim z 0, map_zero]
  · obtain ⟨δ, hker, hrange⟩ := hδ 1
    refine ⟨δ, ?_, ?_⟩
    · ext y
      rw [LinearMap.mem_ker, hker, LinearMap.mem_range]
      constructor
      · rintro ⟨u, v, rfl⟩
        exact ⟨v, by rw [hz 2 two_ne_zero u 0, map_zero, zero_add]⟩
      · rintro ⟨v, rfl⟩
        exact ⟨0, v, by rw [map_zero, zero_add]⟩
    · ext z
      rw [LinearMap.mem_range, hrange, LinearMap.mem_ker]
      exact and_iff_right (hz 1 one_ne_zero _ _)

end SingularHomology

end

import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.SolidTorusDiscs
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.TorusDiagram
import Canon.Other.Proofs.Lemmas.Knot.StandardTube
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# The torus of the genus-one splitting of the three-sphere

The torus between the standard solid torus and its complement carries the diagram of genus one:
the alpha circle bounds a meridian disc of the standard solid torus and the beta circle one of the
other.
-/

noncomputable section

open Metric Set Function Topology

namespace Canon.Floer.Heegaard.Examples

/-- The flat torus as the common boundary of the two standard solid tori, its first coordinate
going around the meridian of the standard one. -/
def cliffordEmbedding (x : T2) : SphereThree :=
  standardTube (SolidTorus.boundaryMap (circleProdHomeomorph x).swap)

theorem circleProdHomeomorph_apply (x : T2) : circleProdHomeomorph x =
    (AddCircle.homeomorphCircle one_ne_zero (x 0), AddCircle.homeomorphCircle one_ne_zero (x 1)) :=
  rfl

theorem isEmbedding_cliffordEmbedding : IsEmbedding cliffordEmbedding :=
  isTube_standardTube.isEmbedding.comp
    ((SolidTorus.continuous_boundaryMap.isClosedEmbedding
      SolidTorus.boundaryMap_injective).isEmbedding.comp
      ((Homeomorph.prodComm Circle Circle).isEmbedding.comp circleProdHomeomorph.isEmbedding))

theorem range_cliffordEmbedding :
    range cliffordEmbedding = standardTube '' SolidTorus.boundary := by
  show range (standardTube ∘ SolidTorus.boundaryMap ∘ Prod.swap ∘ circleProdHomeomorph) = _
  rw [range_comp, range_comp, range_comp, circleProdHomeomorph.surjective.range_eq,
    image_univ, Prod.swap_surjective.range_eq, image_univ]
  rfl

theorem homeomorphCircle_eq_one_iff {t : UnitAddCircle} :
    AddCircle.homeomorphCircle one_ne_zero t = 1 ↔ t = 0 := by
  rw [AddCircle.homeomorphCircle_apply, ← AddCircle.toCircle_zero (T := (1 : ℝ)),
    (AddCircle.injective_toCircle one_ne_zero).eq_iff]

/-- The alpha circle goes around the meridian of the standard solid torus. -/
theorem cliffordEmbedding_alpha : cliffordEmbedding '' {x | x 1 = 0} =
    standardTube '' (SolidTorus.boundaryMap '' SolidTorus.meridian) := by
  ext q
  constructor
  · rintro ⟨x, hx : x 1 = 0, rfl⟩
    refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
    show (circleProdHomeomorph x).2 = 1
    rw [circleProdHomeomorph_apply, homeomorphCircle_eq_one_iff]
    exact hx
  · rintro ⟨-, ⟨⟨z, w⟩, rfl : z = 1, rfl⟩, rfl⟩
    refine ⟨circleProdHomeomorph.symm (w, 1), ?_, by simp [cliffordEmbedding]⟩
    have h := congrArg Prod.snd (circleProdHomeomorph.apply_symm_apply (w, 1))
    rw [circleProdHomeomorph_apply, homeomorphCircle_eq_one_iff] at h
    exact h

/-- The beta circle goes around the meridian of the complementary solid torus. -/
theorem cliffordEmbedding_beta : cliffordEmbedding '' {x | x 0 = 0} =
    (planeSwap ∘ standardTube) '' (SolidTorus.boundaryMap '' SolidTorus.meridian) := by
  ext q
  constructor
  · rintro ⟨x, hx : x 0 = 0, rfl⟩
    refine ⟨_, mem_image_of_mem _ (show circleProdHomeomorph x ∈ SolidTorus.meridian from ?_),
      planeSwap_standardTube_boundaryMap _ _⟩
    show (circleProdHomeomorph x).1 = 1
    rw [circleProdHomeomorph_apply, homeomorphCircle_eq_one_iff]
    exact hx
  · rintro ⟨-, ⟨⟨z, w⟩, rfl : z = 1, rfl⟩, rfl⟩
    refine ⟨circleProdHomeomorph.symm (1, w), ?_, by
      simp [cliffordEmbedding, planeSwap_standardTube_boundaryMap]⟩
    have h := congrArg Prod.fst (circleProdHomeomorph.apply_symm_apply (1, w))
    rw [circleProdHomeomorph_apply, homeomorphCircle_eq_one_iff] at h
    exact h

/-- The meridian disc of an embedded solid torus cuts it into a ball. -/
theorem boundsDiscSystem_solidTorus {M : Type*} [TopologicalSpace M] {f : SolidTorus → M}
    (hf : IsEmbedding f) {F : Set M} (hF : F = f '' SolidTorus.boundary) (c : Fin 1 → Set M)
    (hc : ∀ i, c i = f '' (SolidTorus.boundaryMap '' SolidTorus.meridian)) :
    BoundsDiscSystem (range f) F c :=
  boundsDiscSystem_divisions hf hF one_pos c fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : divisionPoint 1 (0 : Fin 1) = 1 := by
      rw [divisionPoint]
      exact homeomorphCircle_eq_one_iff.2 (by simp)
    rw [hc, h]
    rfl

/-- The genus-one diagram presents the three-sphere, given that the standard solid torus and its
complement split it. -/
theorem definesManifold_torusDiagram_of_split
    (h : IsHeegaardSplitting 1 (range standardTube) (range (planeSwap ∘ standardTube))) :
    torusDiagram.DefinesManifold SphereThree := by
  have hi : range standardTube ∩ range (planeSwap ∘ standardTube) =
      standardTube '' SolidTorus.boundary := by
    rw [← knotExterior_standardTube, inter_comm,
      isTube_standardTube.knotExterior_inter_range]
  have hi' : standardTube '' SolidTorus.boundary =
      (planeSwap ∘ standardTube) '' SolidTorus.boundary := by
    simp only [SolidTorus.boundary, ← range_comp]
    ext q
    constructor
    · rintro ⟨⟨z, w⟩, rfl⟩
      exact ⟨(w, z), planeSwap_standardTube_boundaryMap w z⟩
    · rintro ⟨⟨z, w⟩, rfl⟩
      exact ⟨(w, z), (planeSwap_standardTube_boundaryMap z w).symm⟩
  refine ⟨cliffordEmbedding, _, _, isEmbedding_cliffordEmbedding, h,
    range_cliffordEmbedding.trans hi.symm, ?_, ?_⟩
  · exact boundsDiscSystem_solidTorus isTube_standardTube.isEmbedding hi _
      fun _ => cliffordEmbedding_alpha
  · exact boundsDiscSystem_solidTorus (planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding)
      (hi.trans hi') _ fun _ => cliffordEmbedding_beta

end Canon.Floer.Heegaard.Examples

end

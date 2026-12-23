/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Spherical
import Canon.Lemmas.StateSum.Examples

/-!
# Sums over labellings for the pointed category of a finite abelian group

The pointed category of a finite abelian group `G` with the pivotal structure of a character with
values `±1` is a finite semisimple spherical category in which every object is simple and
isomorphic objects are equal.  This file records the ingredients of its state sum on two
triangulations of the 3-sphere, in terms of the state sum model `StateSum.categoryModel` of the
category and of its trace `StateSum.sphericalTrace`, for use in examples and counterexamples:

* `TensorCat.Pointed.existsUnique_mem_univ`: the set of all simple objects has exactly one
  member in each isomorphism class;
* `TensorCat.Pointed.finsum_sphericalTrace_sq`: the squares of the dimensions of the simple
  objects add up to `|G|`;
* `TensorCat.Pointed.finsum_sphericalTrace`: the dimensions themselves add up to `∑ κ`;
* `TensorCat.Pointed.finsum_simplicialInvariant_sphere`: on the boundary of the 4-simplex the
  sum over the labellings of the simplicial invariants, weighted by the dimensions of the labels
  of the edges, is `|G|⁴`;
* `TensorCat.Pointed.finsum_simplicialInvariant_stellarSphere`: on the subdivided 3-sphere the
  sum over the labellings of the simplicial invariants, without weights, is `|G|² (∑ κ)³`.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex StateSum

universe u v

namespace TensorCat

namespace Pointed

attribute [local instance] Pointed.finite_hom

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (c : Bicharacter G k)
  (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- In a pointed category isomorphic objects are equal, so the set of all simple objects
contains exactly one object from each isomorphism class of simple objects. -/
theorem existsUnique_mem_univ (X : Pointed c) (hX : IsSimpleObject k X) :
    ∃! a : {X : Pointed c // IsSimpleObject k X},
      a ∈ (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) ∧
        Nonempty (X ≅ (a : Pointed c)) := by
  refine ⟨⟨X, hX⟩, ⟨trivial, ⟨Iso.refl _⟩⟩, fun b hb => Subtype.ext ?_⟩
  obtain ⟨e⟩ := hb.2
  have h := Pointed.deg_eq_of_iso e
  obtain ⟨⟨g⟩, hg⟩ := b
  obtain ⟨x⟩ := X
  exact congrArg Pointed.mk h.symm

/-- For the pointed category of a finite abelian group `G` with the pivotal structure of a
character with values `±1`, the squares of the dimensions of the simple objects, the traces of
their identities, add up to `|G|`: each of the `|G|` simple objects has dimension `±1`. -/
theorem finsum_sphericalTrace_sq [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    ∑ᶠ a : (Set.univ : Set {X : Pointed c // IsSimpleObject k X}),
      sphericalTrace k ((a : {X : Pointed c // IsSimpleObject k X}) : Pointed c) (𝟙 _) ^ 2 =
        (Nat.card G : k) := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  simp only [sphericalTrace_id]
  exact Pointed.categoryDim_simpleObjects κ hκ h2

/-- For the pointed category of a finite abelian group `G` with the pivotal structure of a
character `κ` with values `±1`, the dimensions of the simple objects, the traces of their
identities, add up to the sum of the values of `κ`. -/
theorem finsum_sphericalTrace [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    ∑ᶠ a : (Set.univ : Set {X : Pointed c // IsSimpleObject k X}),
      sphericalTrace k ((a : {X : Pointed c // IsSimpleObject k X}) : Pointed c) (𝟙 _) =
        ∑ᶠ g, (κ g : k) := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  simp only [sphericalTrace_id]
  rw [← finsum_comp_equiv (Pointed.equivSimpleObjects c)]
  exact finsum_congr fun g => Pointed.scalarDim_of_mul_self_eq_one κ hκ h2 ⟨g⟩

/-- **The 3-sphere.**  For the pointed category of a finite abelian group `G` with the pivotal
structure of a character with values `±1`, the sum over the labellings of the edges of the
boundary of the 4-simplex by simple objects of the simplicial invariants of the state sum model
of the category, weighted by the dimensions of the labels of the edges, is `|G|⁴`. -/
theorem finsum_simplicialInvariant_sphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    ∑ᶠ ℓ : (skeleton (Fin 5) 3).OrdEdge →
        (Set.univ : Set {X : Pointed c // IsSimpleObject k X}),
      simplicialInvariant (categoryModel k (Pointed c)) (skeleton (Fin 5) 3)
          (simplexBoundaryOrientation 4)
          (fun e => (ℓ e : {X : Pointed c // IsSimpleObject k X})) *
        ∏ᶠ e : (skeleton (Fin 5) 3).OrdEdge,
          sphericalTrace k ((ℓ e : {X : Pointed c // IsSimpleObject k X}) : Pointed c) (𝟙 _) =
      (Nat.card G : k) ^ 4 := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  have h4 : labelSum (familyModel (scalarTraceForm k)
      fun a : (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) => (a.1.1 : Pointed c))
      (fun a => PivotalCategoryB.scalarDim k (a.1.1 : Pointed c)) (skeleton (Fin 5) 3)
      (simplexBoundaryOrientation 4) = (Nat.card G : k) ^ 4 :=
    (labelSum_familyModel_comp (scalarTraceForm k) _ (Pointed.equivSimpleObjects c) _ _
      _).symm.trans (Pointed.labelSum_sphere (c := c) κ hκ h2)
  unfold labelSum at h4
  rw [← sphericalTrace_eq_scalarTraceForm] at h4
  rw [← h4]
  refine finsum_congr fun ℓ => ?_
  congr 1
  exact finprod_congr fun e => sphericalTrace_id k _

/-- **A second triangulation of the 3-sphere.**  For the pointed category of a finite abelian
group `G` with the pivotal structure of a character `κ` with values `±1`, the sum over the
labellings of the edges of the subdivided 3-sphere by simple objects of the simplicial
invariants of the state sum model of the category, without the dimensions of the labels of the
edges as weights, is `|G|² (∑ κ)³`. -/
theorem finsum_simplicialInvariant_stellarSphere [Finite G] (h2 : ∀ g, κ g * κ g = 1) :
    letI := Pointed.pivotalOfCharacter (b := c) κ hκ
    haveI := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
    ∑ᶠ ℓ : stellarSphere.OrdEdge → (Set.univ : Set {X : Pointed c // IsSimpleObject k X}),
      simplicialInvariant (categoryModel k (Pointed c)) stellarSphere stellarSphereOrientation
        (fun e => (ℓ e : {X : Pointed c // IsSimpleObject k X})) =
      (Nat.card G : k) ^ 2 * (∑ᶠ g, (κ g : k) * 1) ^ 3 := by
  let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
  have := Pointed.isAdditiveSpherical_pivotalOfCharacter (c := c) κ hκ h2
  have h4 : labelSum (familyModel (scalarTraceForm k)
      fun a : (Set.univ : Set {X : Pointed c // IsSimpleObject k X}) => (a.1.1 : Pointed c))
      (fun _ => 1) stellarSphere stellarSphereOrientation =
        (Nat.card G : k) ^ 2 * (∑ᶠ g, (κ g : k) * 1) ^ 3 :=
    (labelSum_familyModel_comp (scalarTraceForm k) _ (Pointed.equivSimpleObjects c) _ _
      _).symm.trans (Pointed.labelSum_stellarSphere (c := c) κ hκ h2 (fun _ => (1 : k))
        (fun _ _ => (one_mul 1).symm) (fun _ => one_mul 1))
  unfold labelSum at h4
  rw [← sphericalTrace_eq_scalarTraceForm] at h4
  rw [← h4]
  refine finsum_congr fun ℓ => ?_
  rw [finprod_one, mul_one]
  rfl

end Pointed

end TensorCat

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RelativeModular.Spherical
import Canon.RelativeModular.Spherical.BasicData

/-!
# Generic simple objects and basic data

The simple objects of the degrees outside `X` are, up to isomorphism, the objects of the basic data
of these degrees, each of them once.

## Main results

* `RelativeModular.IsGenericSimple.existsUnique_iso`: a generic simple object is isomorphic to
  exactly one object of the basic data of generic degree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {G : Type w₁}
  {𝒞 : G → ObjectProperty C} {X : Set G}

/-- **The generic simple objects are those of basic data**: if every object of a degree `g` outside
`X` is a finite direct sum of objects `V i` of degree `g`, then every generic simple object is
isomorphic to exactly one `V i`, which is generic too. -/
theorem IsGenericSimple.existsUnique_iso {I : Type*} {V : I → C} (D : FurtherTheory.BasicData k V)
    (hI : ∀ g ∉ X, ∀ W : C, 𝒞 g W → ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)})
      (b : Bicone fun q => V (s q)), b.pt = W ∧ Nonempty b.IsBilimit)
    {W : C} (hW : IsGenericSimple k 𝒞 X W) :
    ∃! i, IsGenericSimple k 𝒞 X (V i) ∧ Nonempty (W ≅ V i) := by
  obtain ⟨hs, g, hg, hgW⟩ := hW
  obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := hI g hg W hgW
  obtain ⟨q, ⟨e⟩⟩ := FurtherTheorems.RelativeSpherical.exists_iso_of_isBilimit hs hl hb
  refine ⟨s q, ⟨⟨D.isSimple _, g, hg, (s q).2⟩, ⟨e⟩⟩, fun j ⟨_, ⟨e'⟩⟩ => by_contra fun hj => ?_⟩
  exact hs.id_ne_zero (by rw [← e'.hom_inv_id, ← Category.comp_id e'.inv, ← e.hom_inv_id,
    reassoc_of% D.hom_eq_zero j _ hj (e'.inv ≫ e.hom)]; simp)

end RelativeModular

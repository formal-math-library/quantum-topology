import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.DrinfeldCenter.ToricTwist

/-!
# The twist of the Drinfeld centre of vector spaces graded by the group with two elements

The category `TensorCat.VecG k 1` of vector spaces graded by the group with two elements has
its canonical pivotal structure (`TensorCat.VecG.pivotalCategory`), and its Drinfeld centre
inherits a pivotal structure and hence, with its braiding, a twist: `TensorCat.pivotalTwist`.
This file computes that twist on the four simple objects of the centre: its values are
`1, 1, 1, -1` (`TensorCat.VecG.exists_toric_simples_drinfeldCenter_pivotalTwist`).

The proof feeds the point data of `TensorCat.VecG.zmodTwoPointData` and the braiding of the
trivial abelian 3-cocycle to `ToricCenter.PointData.exists_toric_simples_pivotalTwist`; the
hypothesis that the twist of the pivotal structure of the graded vector spaces is the identity
on the odd line holds because that twist is the twist by the scalars `c g g = 1`
(`TensorCat.VecG.pivotalTwist_eq_twist`).

No declaration of this file is a notion of a source.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

/-- For the trivial abelian 3-cocycle, the twist of the pivotal structure of the graded vector
spaces is the identity on every object. -/
theorem pivotalTwist_hom_app_one {k : Type u} [CommRing k] {G : Type*} [CommGroup G]
    (X : VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) :
    (pivotalTwist (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)))
      pivotalIso pivotalIso_naturality).hom.app
      X = 𝟙 X := by
  rw [pivotalTwist_eq_twist, twist_hom_app, id_eq_mono]
  exact mono_congr (fun _ => rfl) (fun _ => rfl)

/-- The Drinfeld centre of the category of vector spaces graded by the group with two elements,
with trivial associativity constraint and its canonical pivotal structure, over a field in
which `2` is invertible: there are four simple objects, indexed by `ZMod 2 × ZMod 2`, such that
every simple object is isomorphic to exactly one of them; the tensor product of two of them is
the one whose index is the sum; the twist of the pivotal structure that the centre inherits
has the values `1, 1, 1, -1` on them; their braidings with themselves are the same signs; the
double braiding of the objects of indices `(1, 0)` and `(0, 1)` is `-1`; and the object of
index `0` is the unit of the centre. -/
theorem exists_toric_simples_drinfeldCenter_pivotalTwist (k : Type u) [Field k]
    (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter
          (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      (∀ t, (pivotalTwist (DrinfeldCenter
            (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
              pivotalIso pivotalIso_naturality).hom.app
          (X t) = ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (X t)) ∧
      (∀ t, (β_ (X t) (X t)).hom = ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (X t ⊗ X t)) ∧
      (β_ (X (1, 0)) (X (0, 1))).hom ≫ (β_ (X (0, 1)) (X (1, 0))).hom =
        (-1 : k) • 𝟙 (X (1, 0) ⊗ X (0, 1)) ∧
      Nonempty (X 0 ≅ 𝟙_ (DrinfeldCenter
        (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))) := by
  let _ : BraidedCategory
      (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) :=
    braidedCategory (1 : groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)
  exact (zmodTwoPointData k 1).exists_toric_simples_pivotalTwist h2
    (braiding_single_single_one zmodTwoGen) (pivotalTwist_hom_app_one _)

end VecG

end TensorCat

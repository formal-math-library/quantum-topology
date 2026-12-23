/-
The modular data of the Drinfeld centre of the vector spaces graded by the group with two
elements.
-/
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.Lemmas.TensorCat.VecG.Rigid

/-!
# Braidings and dimensions in the centre of the `ℤ/2`-graded vector spaces

The Drinfeld centre of the category of vector spaces graded by the group with two elements has
four simple objects `X t`, `t ∈ ℤ/2 × ℤ/2` (`Canon.Lemmas.TensorCat.VecG.ToricCenter`). This
file adds the data from which its matrix `s` is read off: the double braiding of `X s` and
`X t` is the sign `(-1) ^ (s₁ t₂ + s₂ t₁)`, and every `X t` has dimension one for the twist
with values `1, 1, 1, -1`.

The dimension is stated without double duals, as the composite
`𝟙 ⟶ X ⊗ X^* ⟶ X ⊗ X^* ⟶ X^* ⊗ X ⟶ 𝟙` of the coevaluation, the twist, the braiding with
the dual and the evaluation, for the duals of the centre of
`Canon.TensorCat.DrinfeldCenter.Rigid`. Nothing here depends on the definitions of traces and
of the matrix `s`, so that their tests can quote this file.

* `ToricCenter.PointData.halfBraiding_of_iso_pt`: the half-braiding of a central object with
  scalar monodromy at an object isomorphic to a point object.
* `ToricCenter.PointData.coev_twist_braiding_ev_anyon`: the dimension of the four central
  objects of a category with point data.
* `ToricCenter.PointData.braiding_toricAnyon_sq`: their double braidings.
* `TensorCat.VecG.coev_braiding_ev_single_one`: the one-dimensional graded vector spaces have
  dimension one for the trivial abelian 3-cocycle.
* `TensorCat.VecG.exists_toric_modular_data_drinfeldCenter`: the summary for the centre of the
  vector spaces graded by the group with two elements.
-/

namespace ToricCenter

open CategoryTheory MonoidalCategory TensorCat
open DrinfeldCenter

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (D : PointData k C)

namespace PointData

/-- The half-braiding of a central object with scalar monodromy, at an object isomorphic to a
point object, is the braiding of the category, multiplied by the scalar when the point object
is `g`. -/
theorem halfBraiding_of_iso_pt {E : DrinfeldCenter C} {ε : k} (hE : psi D.m E = ε • 𝟙 _)
    {b : Bool} {U : C} (w : D.pt b ≅ U) :
    (halfBraiding E U).hom = (cond b ε 1 : k) • (β_ ((forget C).obj E) U).hom := by
  have hv : 𝟙 ((forget C).obj E) ≫ psi D.m E = ε • 𝟙 _ := by rw [Category.id_comp, hE]
  have h := D.eigen_halfBraiding E (𝟙 _) hv w.hom
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, ← BraidedCategory.braiding_naturality_right] at h
  rw [← cancel_epi ((forget C).obj E ◁ w.hom), h, Linear.comp_smul]

variable [RigidCategory C]

/-- The dimension of the four central objects for the twist of the centre, in the form
without double duals: the composite of the coevaluation, the twist, the braiding with the
dual and the evaluation is the identity of the unit, as soon as the same composite without
twist is the identity for the point object in `C`. -/
theorem coev_twist_braiding_ev_anyon (h2 : (2 : k) ≠ 0) (a s : Bool)
    (w : D.pt a ≅ (D.pt a)ᘁ)
    (hdim : η_ (D.pt a) (D.pt a)ᘁ ≫ (β_ (D.pt a) (D.pt a)ᘁ).hom ≫ ε_ (D.pt a) (D.pt a)ᘁ =
      𝟙 (𝟙_ C)) :
    η_ (D.anyon a s) (D.anyon a s)ᘁ ≫ (D.twist h2).hom.app (D.anyon a s) ▷ (D.anyon a s)ᘁ ≫
        (β_ (D.anyon a s) (D.anyon a s)ᘁ).hom ≫ ε_ (D.anyon a s) (D.anyon a s)ᘁ =
      𝟙 (𝟙_ (DrinfeldCenter C)) := by
  apply (forget C).map_injective
  have hb : (halfBraiding (D.anyon a s) ((D.pt a)ᘁ)).hom =
      (cond a (D.sgn s) 1 : k) • (β_ (D.pt a) (D.pt a)ᘁ).hom :=
    D.halfBraiding_of_iso_pt (D.psi_anyon a s) w
  have hsq : (cond a (D.sgn s) 1 : k) * cond a (D.sgn s) 1 = 1 := by
    cases a
    · exact one_mul 1
    · exact D.sgn_mul_self s
  have key : η_ (D.pt a) (D.pt a)ᘁ ≫ ((cond a (D.sgn s) 1 : k) • 𝟙 (D.pt a)) ▷ (D.pt a)ᘁ ≫
      ((cond a (D.sgn s) 1 : k) • (β_ (D.pt a) (D.pt a)ᘁ).hom) ≫ ε_ (D.pt a) (D.pt a)ᘁ =
      𝟙 (𝟙_ C) := by
    rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, Linear.smul_comp,
      Category.id_comp, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, hsq,
      one_smul, hdim]
  rw [D.twist_anyon h2 a s]
  change η_ (D.pt a) (D.pt a)ᘁ ≫
    (forget C).map ((cond a (D.sgn s) 1 : k) • 𝟙 (D.anyon a s)) ▷ (D.pt a)ᘁ ≫
      (halfBraiding (D.anyon a s) ((D.pt a)ᘁ)).hom ≫ ε_ (D.pt a) (D.pt a)ᘁ = 𝟙 (𝟙_ C)
  rw [forget_map_smul, hb]
  exact key

omit [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- The sign attached to two pairs of residues modulo two. -/
theorem toric_sign_mul (s t : ZMod 2 × ZMod 2) :
    (cond (decide (t.2 = 1)) (D.sgn (decide (s.1 = 1))) 1 *
        cond (decide (s.2 = 1)) (D.sgn (decide (t.1 = 1))) 1 : k) =
      (-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val) := by
  obtain ⟨x, y⟩ := s
  obtain ⟨x', y'⟩ := t
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> rcases h x' with rfl | rfl <;>
    rcases h y' with rfl | rfl <;> simp [ZMod.val_one]

omit [RigidCategory C] in
/-- The double braiding of two of the four central objects indexed by `ℤ/2 × ℤ/2` is the sign
`(-1) ^ (s₁ t₂ + s₂ t₁)`. -/
theorem braiding_toricAnyon_sq (hgg : (β_ D.g D.g).hom = 𝟙 _) (s t : ZMod 2 × ZMod 2) :
    (β_ (D.toricAnyon s) (D.toricAnyon t)).hom ≫ (β_ (D.toricAnyon t) (D.toricAnyon s)).hom =
      ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) •
        𝟙 (D.toricAnyon s ⊗ D.toricAnyon t) := by
  rw [← D.toric_sign_mul]
  exact D.braiding_anyon_sq hgg _ _ _ _

end PointData

end ToricCenter


namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology ToricCenter

universe u v

section Dimension

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]

/-- For the trivial abelian 3-cocycle, the composite of the coevaluation of a one-dimensional
graded vector space, the braiding with its dual and the evaluation is the identity of the
unit object: the one-dimensional objects have dimension one. -/
theorem coev_braiding_ev_single_one (a : G) :
    η_ (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)
        (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)ᘁ ≫
      (β_ (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)
        (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)ᘁ).hom ≫
      ε_ (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)
        (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)ᘁ =
      𝟙 (𝟙_ _) := by
  have hβ : (β_ (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)
      (single k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a)ᘁ).hom =
      mono (Equiv.prodComm _ _) (degPreserving_prodComm _ _) (fun _ => ((1 : kˣ) : k)) := rfl
  have hev : (evScalar (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a : k) =
      1 := by
    have h1 : ∀ x y z : G,
        (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)).1 x y z = 1 :=
      fun _ _ _ => rfl
    rw [evScalar, h1, h1, h1]
    simp
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_comp_apply]
  change ∑ p : PUnit × PUnit, _ = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, hβ, mat_mono_comp,
    mat_rightCoev, mat_rightEv, mat_id, Matrix.one_apply_eq]
  change (if (PUnit.unit : PUnit) = PUnit.unit then (1 : k) else 0) * (((1 : kˣ) : k) *
    (if (PUnit.unit : PUnit) = PUnit.unit then
      (evScalar (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ)) a : k) else 0)) = 1
  rw [if_pos rfl, if_pos rfl, hev, Units.val_one, mul_one, mul_one]

end Dimension

section Model

/-- The modular data of the Drinfeld centre of the category of vector spaces graded by the
group with two elements, with trivial associativity constraint, over a field in which `2` is
invertible: there are four simple objects `X t`, indexed by `ZMod 2 × ZMod 2`, and an
automorphism `θ` of the identity functor such that every simple object is isomorphic to
exactly one `X t`; `X (s + t) ≅ X s ⊗ X t`; `θ` satisfies the balancing axiom and takes the
values `1, 1, 1, -1` on the `X t`; the double braiding of `X s` and `X t` is the sign
`(-1) ^ (s₁ t₂ + s₂ t₁)`; and every `X t` has dimension one for `θ`: the composite of the
coevaluation, `θ`, the braiding with the dual and the evaluation is the identity of the unit
object. -/
theorem exists_toric_modular_data_drinfeldCenter (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ (X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
      (θ : 𝟭 (DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) ≅ 𝟭 _),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      (∀ Y Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        θ.hom.app (Y ⊗ Z) = (β_ Y Z).hom ≫ (β_ Z Y).hom ≫ (θ.hom.app Y ⊗ₘ θ.hom.app Z)) ∧
      (∀ t, θ.hom.app (X t) = ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (X t)) ∧
      (∀ s t, (β_ (X s) (X t)).hom ≫ (β_ (X t) (X s)).hom =
        ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) • 𝟙 (X s ⊗ X t)) ∧
      ∀ t, η_ (X t) (X t)ᘁ ≫ θ.hom.app (X t) ▷ (X t)ᘁ ≫ (β_ (X t) (X t)ᘁ).hom ≫
        ε_ (X t) (X t)ᘁ = 𝟙 (𝟙_ _) := by
  let _ : BraidedCategory (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) :=
    braidedCategory (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ)
  have hgg := braiding_single_single_one (k := k) zmodTwoGen
  obtain ⟨h₁, h₂, h₃, ⟨h₄, h₅⟩, -, -, -⟩ := (zmodTwoPointData k 1).toric_simples h2 hgg
  refine ⟨(zmodTwoPointData k 1).toricAnyon, (zmodTwoPointData k 1).twist h2, h₁, h₂, h₃, h₄, h₅,
    (zmodTwoPointData k 1).braiding_toricAnyon_sq hgg, fun t => ?_⟩
  have hw : ∀ a : Bool, Nonempty ((zmodTwoPointData k 1).pt a ≅
      ((zmodTwoPointData k 1).pt a)ᘁ) := by
    intro a
    cases a
    · exact ⟨eqToIso (congrArg (single k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))
        (inv_one (G := Multiplicative (ZMod 2))).symm)⟩
    · exact ⟨Iso.refl _⟩
  have hdim : ∀ a : Bool, η_ ((zmodTwoPointData k 1).pt a) ((zmodTwoPointData k 1).pt a)ᘁ ≫
      (β_ ((zmodTwoPointData k 1).pt a) ((zmodTwoPointData k 1).pt a)ᘁ).hom ≫
      ε_ ((zmodTwoPointData k 1).pt a) ((zmodTwoPointData k 1).pt a)ᘁ = 𝟙 (𝟙_ _) := by
    intro a
    cases a
    · exact coev_braiding_ev_single_one (1 : Multiplicative (ZMod 2))
    · exact coev_braiding_ev_single_one zmodTwoGen
  obtain ⟨w⟩ := hw (decide (t.2 = 1))
  exact (zmodTwoPointData k 1).coev_twist_braiding_ev_anyon h2 _ _ w (hdim _)

end Model

end VecG

end TensorCat

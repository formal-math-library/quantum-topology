import Canon.TensorCat.Simples
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.PointedSimples

/-!
# Fusion multiplicities in vector spaces and in pointed categories

The values of `TensorCat.fusionCoeff` in two families of categories where they can be computed by
hand:

* in the category of finite-dimensional vector spaces over a field `k` the unit object is, up to
  isomorphism, the only simple object (`TensorCat.fgModuleCat_simple_unit`,
  `TensorCat.fgModuleCat_simple_iso_unit`, `TensorCat.rank_fgModuleCat`) and its multiplicity in
  its own tensor square is one (`TensorCat.fusionCoeff_fgModuleCat_unit`);
* in the pointed category `TensorCat.Pointed b` of a bicharacter on an abelian group `G` the
  multiplicity of `z` in `x ⊗ y` is one when the degrees satisfy `deg x + deg y = deg z` and zero
  otherwise (`TensorCat.Pointed.fusionCoeff_eq`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Module

universe v u

section Vec

variable (k : Type u) [Field k]

/-- The unit object of the category of finite-dimensional vector spaces is simple. -/
theorem fgModuleCat_simple_unit : Simple (𝟙_ (FGModuleCat.{u} k)) :=
  fgModuleCat_simple_field

/-- Every simple finite-dimensional vector space is isomorphic to the unit object. -/
theorem fgModuleCat_simple_iso_unit (V : FGModuleCat.{u} k) [Simple V] :
    Nonempty (V ≅ 𝟙_ (FGModuleCat.{u} k)) :=
  fgModuleCat_simple_iso V

/-- The endomorphisms of the unit object of the category of finite-dimensional vector spaces
form a space of dimension one. -/
theorem finrank_fgModuleCat_unit_end :
    finrank k (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) = 1 := by
  have e : k ≃ₗ[k] End (𝟙_ (FGModuleCat.{u} k)) :=
    LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ (FGModuleCat.{u} k))))
      fgModuleCat_unit_end
  exact e.symm.finrank_eq.trans (finrank_self k)

/-- In the category of finite-dimensional vector spaces the unit object occurs once in its
tensor square. -/
theorem fusionCoeff_fgModuleCat_unit :
    fusionCoeff k (𝟙_ (FGModuleCat.{u} k)) (𝟙_ (FGModuleCat.{u} k)) (𝟙_ (FGModuleCat.{u} k)) =
      1 := by
  rw [fusionCoeff, (Linear.homCongr k (Iso.refl (𝟙_ (FGModuleCat.{u} k)))
    (λ_ (𝟙_ (FGModuleCat.{u} k)))).finrank_eq]
  exact finrank_fgModuleCat_unit_end k

/-- The category of finite-dimensional vector spaces has rank one. -/
theorem rank_fgModuleCat : rank (FGModuleCat.{u} k) = 1 := by
  have := fgModuleCat_simple_unit k
  have hsub : Subsingleton (SimpleClass (FGModuleCat.{u} k)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨⟨X, hX⟩, rfl⟩ := Quotient.exists_rep a
    obtain ⟨⟨Y, hY⟩, rfl⟩ := Quotient.exists_rep b
    obtain ⟨e⟩ := fgModuleCat_simple_iso_unit k X
    obtain ⟨f⟩ := fgModuleCat_simple_iso_unit k Y
    exact Quotient.sound ⟨e ≪≫ f.symm⟩
  have : Unique (SimpleClass (FGModuleCat.{u} k)) :=
    { default := SimpleClass.mk (𝟙_ (FGModuleCat.{u} k))
      uniq := fun a => Subsingleton.elim _ _ }
  rw [rank]
  exact Nat.card_unique

end Vec

namespace Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

/-- In the pointed category of a bicharacter the multiplicity of `z` in `x ⊗ y` is one when the
degree of `z` is the sum of the degrees of `x` and `y`, and zero otherwise. -/
theorem fusionCoeff_eq [DecidableEq G] (x y z : Pointed b) :
    fusionCoeff k x y z = if x.deg + y.deg = z.deg then 1 else 0 := by
  rw [fusionCoeff]
  split_ifs with h
  · have e : (z ⟶ x ⊗ y) ≃ₗ[k] k :=
      { toFun := scalar
        invFun := fun a => ofScalar a h.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => hom_ext (by simp)
        right_inv := fun _ => by simp }
    rw [e.finrank_eq, Module.finrank_self]
  · have h' : z.deg ≠ (x ⊗ y).deg := fun hz => h hz.symm
    have : Subsingleton (z ⟶ x ⊗ y) :=
      ⟨fun f g => hom_ext (by rw [scalar_eq_zero f h', scalar_eq_zero g h'])⟩
    exact Module.finrank_zero_of_subsingleton

/-- Every object of the pointed category is the object of its degree. -/
theorem eq_mk_deg (x : Pointed b) : x = ⟨x.deg⟩ :=
  rfl

end Pointed

end TensorCat

/-
The equivariantization is faithful on transformations.
-/
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapTwoCell

/-!
# Faithfulness on 2-morphisms

A transformation of functors of braided `G`-crossed fusion categories is determined by its
components at the underlying objects of the equivariant objects, every object being a retract of
one of them.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat.BraidedGCrossedFusion

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G]

/-- A transformation is determined by its components at the underlying objects of the
equivariant objects. -/
theorem hom₂_eq_of_underlying {X X' : BraidedGCrossedFusion.{w, w, v, u} k G} {F F' : X ⟶ X'}
    {τ τ' : F ⟶ F'}
    (h : ∀ A : Equivariant X.crossed.action, τ.app.app A.obj = τ'.app.app A.obj) : τ = τ' := by
  have : Fintype G := Fintype.ofFinite G
  have : HasFiniteBiproducts X.carrier := IsLocallyFinite.hasFiniteBiproducts k X.carrier
  have : ∀ g, (X.crossed.action.F g).Additive :=
    fun g => ⟨fun {_ _ f f'} => X.crossed.map_add g f f'⟩
  exact hom₂_ext (Equivariant.natTrans_ext_of_underlying X.crossed.action h)

end TensorCat.BraidedGCrossedFusion

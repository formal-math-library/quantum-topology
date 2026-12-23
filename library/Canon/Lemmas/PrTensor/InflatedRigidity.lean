/-
The flip and the twisted half-braidings on the representations of the Klein four-group are not
exchanged by a monoidal functor that is compatible with an action.
-/
import Canon.Lemmas.PrTensor.ActionUnit
import Canon.Lemmas.PrTensor.InflatedRebraid

/-!
# The two central structures on the representations of the Klein four-group are inequivalent

The functors `inflFlipFunctor k` and `inflKleinFunctor k` put two half-braidings on the tensor
product of two inflated representations: the flip (`inflFlipHalfBraiding_β_hom_eq_braiding`) and
that of the twisted braiding. No monoidal functor from the representations of the Klein four-group
to themselves that respects the actions `m ⊗ Ρ a` carries the one to the other
(`not_carries_inflFlip_to_inflKlein`). Without the actions there is such a functor: the identity
with the tensor constraint of a two-cocycle.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

variable (k : Type u) [Field k]

/-- The half-braiding `inflFlipHalfBraiding k x y` is the flip. -/
theorem inflFlipHalfBraiding_β_hom_eq_braiding (x y : Action (ModuleCat.{u} k) ℤˣ)
    (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    ((inflFlipHalfBraiding k x y).β U).hom =
      (β_ ((inflSnd k).obj x ⊗ (inflSnd k).obj y) U).hom := by
  have h : (β_ U ((inflSnd k).obj y)).inv = (β_ ((inflSnd k).obj y) U).hom := by
    rw [← cancel_epi (β_ U ((inflSnd k).obj y)).hom, Iso.hom_inv_id, SymmetricCategory.symmetry]
  rw [inflFlipHalfBraiding_β_hom, BraidedCategory.braiding_tensor_left_hom, h]

variable [NeZero (2 : k)]

/-- A monoidal functor from the representations of the Klein four-group to themselves that carries
one functor of two variables with a unit constraint to another does not carry the flip to the
half-braiding of the twisted braiding. -/
theorem not_carries_inflFlip_to_inflKlein {A : Type*} [Category* A] [MonoidalCategory A]
    {B B' : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) × A ⥤ Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)}
    {_ : B.Monoidal} {_ : B'.Monoidal} (c : UnitConstraint B) (c' : UnitConstraint B')
    (G : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) ⥤ Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))
    (_ : G.Monoidal) (θ : B ⋙ G ≅ B') (_ : NatTrans.IsMonoidal θ.hom)
    (x y : Action (ModuleCat.{u} k) ℤˣ)
    (i : 𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) ≅ (inflSnd k).obj x)
    (j : (inflSnd k).obj y ≅ charRep (kleinChar₂ k))
    (e : G.obj ((inflSnd k).obj x ⊗ (inflSnd k).obj y) ≅ (inflSnd k).obj x ⊗ (inflSnd k).obj y)
    (h : ∀ q, e.hom ▷ G.obj q ≫ ((inflKleinHalfBraiding k x y).β (G.obj q)).hom =
      μ G ((inflSnd k).obj x ⊗ (inflSnd k).obj y) q ≫
        G.map ((inflFlipHalfBraiding k x y).β q).hom ≫
          δ G q ((inflSnd k).obj x ⊗ (inflSnd k).obj y) ≫ G.obj q ◁ e.hom) : False := by
  refine inflFlipHalfBraiding_β_hom_ne k x y i j ?_
  rw [inflFlipHalfBraiding_β_hom_eq_braiding]
  refine (UnitConstraint.halfBraiding_eq_braiding c c' G θ (inflKleinHalfBraiding k x y) e
    (fun q => ?_) (charRep (kleinChar₁ k))).symm
  rw [h q, inflFlipHalfBraiding_β_hom_eq_braiding]

end PrTensorLemmas

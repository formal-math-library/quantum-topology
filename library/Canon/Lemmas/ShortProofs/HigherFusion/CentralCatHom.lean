import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarLines

/-!
# Morphisms of linear Gray categories over a braided category keep half-braidings

On the lines over `ℤ/2` a half-braiding is a scalar.  A morphism of linear Gray categories over
`E`, along whatever strict functor, carries the scalar at an object to the scalar at its image.
In particular no morphism leads from a central functor with a non-trivial character to one whose
half-braidings are all `1`.

## Main results

* `ShortProofs.HigherFusion.LinearTwoFun.map_val`: a linear 2-functor of lines keeps scalars.
* `ShortProofs.HigherFusion.CentralCatHom.halfBraiding_val`: a morphism keeps half-braidings.
* `ShortProofs.HigherFusion.CentralCatHom.isEmpty`: central functors that are told apart by their
  scalars have no morphism from one to the other.
-/

open CategoryTheory Bicategory HigherFusion HigherFusion.ScalarTwoCat

namespace ShortProofs.HigherFusion

/-- A linear 2-functor keeps the scalar of a 2-morphism between equal 1-morphisms. -/
theorem LinearTwoFun.map_val {K M A : Type} [Field K] [AddCommMonoid A]
    {t : twoCat K M A → twoCat K M A}
    (F : LinearTwoFun (twoCat K M A) (twoCat K M A) t) {a b : twoCat K M A} {p q : a ⟶ b}
    (η : p ⟶ q) (h : p = q) : ((F.map a b).map η).val = η.val := by
  subst h
  have hη : η = η.val • 𝟙 p := cell_ext (mul_one _).symm
  have := (F.linear a b).2
  rw [hη, Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

namespace CentralCatHom

variable {E : Type} [Category.{0} E] [Preadditive E] [Linear ℚ E] [MonoidalCategory E]
  [BraidedCategory E] {J J' : (lines 1).CentralFunctor E}

/-- A morphism over `E` carries the scalar of a half-braiding to that at the image object. -/
theorem halfBraiding_val
    (f : CentralCat.Hom (⟨lines 1, J⟩ : CentralCat.{0, 0} ℚ (Fin 1) E) ⟨lines 1, J'⟩) (e : E)
    (x : (lines 1).hom (0 : Fin 1) 0) :
    Cell.val (J.halfBraiding e x).hom =
      Cell.val (J'.halfBraiding e (f.functor.obj 0 0 x)).hom := by
  have h := ((comp_eqToHom_comp_val _ _ _).symm.trans
    (congrArg Cell.val (f.compat.halfBraiding e x))).trans (eqToHom_comp_val _ _ _)
  have hm := LinearTwoFun.map_val (f.functor.fn 0 0) (J.halfBraiding e x).hom
    (act_eq _ _ rfl)
  have hc : Cell.val ((f.compat.iso 0).hom.app e) ≠ 0 := fun h0 => by
    have h' : Cell.val ((f.compat.iso 0).hom.app e) * Cell.val ((f.compat.iso 0).inv.app e) =
        (1 : ℚ) := congrArg Cell.val (((f.compat.iso 0).app e).hom_inv_id)
    rw [h0, zero_mul] at h'
    exact zero_ne_one h'
  have h₁ : Cell.val (J.halfBraiding e x).hom * Cell.val ((f.compat.iso 0).hom.app e) =
      Cell.val ((f.compat.iso 0).hom.app e) *
        Cell.val (J'.halfBraiding e (f.functor.obj 0 0 x)).hom :=
    ((congrArg₂ (· * ·) hm.symm (actLeft_map_val _ _).symm).trans h).trans
      (congrArg (· * _) (actRight_map_val _ _))
  exact mul_right_cancel₀ hc (h₁.trans (mul_comm _ _))

/-- If some half-braiding of `J` differs from `1` and those of `J'` are all `1`, no strict functor
carries `J` to `J'`. -/
theorem isEmpty (e : E) (x : (lines 1).hom (0 : Fin 1) 0)
    (hJ : Cell.val (J.halfBraiding e x).hom ≠ 1)
    (hJ' : ∀ y : (lines 1).hom (0 : Fin 1) 0, Cell.val (J'.halfBraiding e y).hom = 1) :
    IsEmpty (CentralCat.Hom (⟨lines 1, J⟩ : CentralCat.{0, 0} ℚ (Fin 1) E) ⟨lines 1, J'⟩) :=
  ⟨fun f => hJ ((halfBraiding_val f e x).trans (hJ' _))⟩

end CentralCatHom

end ShortProofs.HigherFusion

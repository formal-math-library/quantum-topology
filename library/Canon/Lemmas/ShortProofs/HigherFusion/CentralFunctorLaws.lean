import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.HigherFusion.FusionTwo.CentralEndTransparent
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarLines

/-!
# Consequences of the laws of a central functor

A central functor is braided and has transparent values, so it trivialises double braidings.  On
the lines over `ℤ/2` its half-braidings are scalars that multiply along the tensor product of the
source, it keeps the scalars of `ℚ`, and the components of a compatibility are `1` at the unit.

## Main results

* `ShortProofs.HigherFusion.CentralFunctorLaws.map_doubleBraiding`: double braidings go to
  identities.
* `ShortProofs.HigherFusion.CentralFunctorLaws.halfBraiding_tensor_val`: half-braidings multiply.
* `ShortProofs.HigherFusion.CentralFunctorLaws.map_smul_id_val`: scalars are kept.
* `ShortProofs.HigherFusion.CentralFunctorLaws.compat_unit_val`: compatibilities are normalised.
-/

open CategoryTheory MonoidalCategory HigherFusion HigherFusion.ScalarTwoCat
open CategoryTheory.Functor.LaxMonoidal

universe w u v₁ u₁

namespace ShortProofs.HigherFusion.CentralFunctorLaws

/-- A central functor sends every double braiding to an identity. -/
theorem map_doubleBraiding {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι}
    {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [BraidedCategory E] (J : D.CentralFunctor E) (i : ι) (e e' : E) :
    (J.fn i).map ((β_ e e').hom ≫ (β_ e' e).hom) = 𝟙 ((J.fn i).obj (e ⊗ e')) := by
  have h := LinearGrayCat.CentralEnd.mugerCenter_app (J.obj e) i ((J.fn i).obj e') trivial
  change (β_ ((J.fn i).obj e) ((J.fn i).obj e')).hom ≫
    (β_ ((J.fn i).obj e') ((J.fn i).obj e)).hom = 𝟙 _ at h
  rw [Functor.map_comp, Functor.map_braiding, Functor.map_braiding]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [reassoc_of% h]
  simp

variable {E : Type} [Category.{0} E] [Preadditive E] [Linear ℚ E] [MonoidalCategory E]
  [BraidedCategory E] (J : (lines 1).CentralFunctor E)

/-- On lines the half-braiding of a tensor product is the product of the half-braidings. -/
theorem halfBraiding_tensor_val (e e' : E) {i j : Fin 1} (x : (lines 1).hom i j) :
    Cell.val (J.halfBraiding (e ⊗ e') x).hom =
      Cell.val (J.halfBraiding e x).hom * Cell.val (J.halfBraiding e' x).hom := by
  obtain rfl : i = j := Subsingleton.elim _ _
  have h := (congrArg Cell.val (J.monoidal e e' x)).trans (eqToHom_comp₂_val _ _ _ _ _)
  have h' : Cell.val (μ (J.fn i) e e') * Cell.val (J.halfBraiding (e ⊗ e') x).hom =
      Cell.val (J.halfBraiding e x).hom * Cell.val (J.halfBraiding e' x).hom *
        Cell.val (μ (J.fn i) e e') :=
    ((congrArg (· * _) (actRight_map_val x _)).symm.trans h).trans
      (congrArg (_ * ·) (actLeft_map_val x _))
  have hμ : Cell.val (μ (J.fn i) e e') ≠ 0 := fun h0 => by
    have h1 : Cell.val (μ (J.fn i) e e') * Cell.val (Functor.OplaxMonoidal.δ (J.fn i) e e') =
        (1 : ℚ) := congrArg Cell.val (Functor.Monoidal.μ_δ (J.fn i) e e')
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hμ (h'.trans (mul_comm _ _))

/-- On lines a central functor keeps scalars. -/
theorem map_smul_id_val (i : Fin 1) (e : E) (r : ℚ) :
    Cell.val ((J.fn i).map (r • 𝟙 e)) = r := by
  have := (J.linear i).2
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  exact mul_one r

/-- On lines a compatibility of a central functor with itself has scalar `1` at the unit. -/
theorem compat_unit_val (c : LinearGrayCat.CentralFunctor.Compat (𝟙 (lines 1)) J J) (i : Fin 1) :
    Cell.val ((c.iso i).hom.app (𝟙_ E)) = (1 : ℚ) := by
  have := c.isMonoidal i
  have h := congrArg Cell.val (NatTrans.IsMonoidal.unit (τ := (c.iso i).hom))
  have hε : Cell.val (ε (J.fn i)) ≠ 0 := fun h0 => by
    have h1 : Cell.val (ε (J.fn i)) * Cell.val (Functor.OplaxMonoidal.η (J.fn i)) = (1 : ℚ) :=
      congrArg Cell.val (Functor.Monoidal.ε_η (J.fn i))
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h' : Cell.val (ε (J.fn i)) * Cell.val ((c.iso i).hom.app (𝟙_ E)) =
      Cell.val (ε (J.fn i)) := by
    refine Eq.trans ?_ h
    refine Eq.symm ((comp_val _ _).trans ?_)
    refine congrArg (· * _) ((comp_val _ _).trans ?_)
    exact (congrArg₂ (· * ·)
      (eqToHom_val (LinearGrayCat.Functor.endMap_id (𝟙 (lines 1)) i).symm) rfl).trans (one_mul _)
  exact mul_left_cancel₀ hε (h'.trans (mul_one _).symm)

end ShortProofs.HigherFusion.CentralFunctorLaws

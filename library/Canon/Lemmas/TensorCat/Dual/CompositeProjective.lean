/-
On a composite along vector spaces of an exact left module category and an exact right module
category, projective objects act from both sides by projective objects.
-/
import Canon.Lemmas.TensorCat.Dual.DeligneProjective
import Canon.Lemmas.TensorCat.Dual.DeligneSimpleRetract
import Canon.Lemmas.TensorCat.Dual.ProjectiveActionExact
import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne

/-!
# Projective two-sided actions on a composite along vector spaces

Let `M` be a finite bimodule category from `A` to the finite tensor category of vector spaces
over a perfect field `k`, and `N` one from vector spaces to `B`. Suppose that the projective
objects of `A` act on `M` by projective objects and those of `B` act on `N` by projective
objects. Then, on every composite `Z` of `M` and `N`, the object `(P ⊙ₗ z) ⊙ᵣ Q` is projective
for every object `z` and all projective objects `P` of `A` and `Q` of `B`. This is the
hypothesis under which every 2-morphism out of `Z` is exact and has a left adjoint
(`TensorCat.FinBimodCat.exists_leftAdjoint_of_projective`), as in the proof of Theorem
3.3.1 of Douglas, Schommer-Pries and Snyder, *Dualizable tensor categories*.

The functor `z ↦ (P ⊙ₗ z) ⊙ᵣ Q` is exact, so the objects it sends to projective objects are
closed under extensions and under retracts. A pure tensor `m ⊠ n` is among them: it is sent to
`(P ⊙ₗ m) ⊠ (n ⊙ᵣ Q)`, a pure tensor of projective objects in a Deligne tensor product
(`TensorCat.IsDeligneTensorProduct.projective_obj_obj`; over vector spaces the composite is
one, `TensorCat.FinBimodCat.Composite.isDeligneTensorProduct_vect`). Over a perfect field
every simple object of `Z` is a retract of a pure tensor
(`TensorCat.IsDeligneTensorProduct.exists_retract_of_simple`), and every object has finite
length.

* `TensorCat.projective_map_of_hasFiniteLength`: an exact functor that sends simple objects to
  projective objects sends objects of finite length to projective objects.
* `TensorCat.FinBimodCat.Composite.projective_action_obj_obj`: the case of pure tensors, over
  any field.
* `TensorCat.FinBimodCat.Composite.projective_action_of_vect`: the statement above.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v' u'

/-- An exact additive functor between abelian categories that sends every simple object to a
projective object sends every object of finite length to a projective object: a projective
quotient splits off, so the objects sent to projective objects are closed under
extensions. -/
theorem projective_map_of_hasFiniteLength {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ S : C, Simple S → Projective (F.obj S)) {X : C} (hX : HasFiniteLength X) :
    Projective (F.obj X) := by
  induction hX with
  | zero X h => exact ⟨fun f e _ => ⟨0, (F.map_isZero h).eq_of_src _ _⟩⟩
  | @step X Y Z i p w hi hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    let S : ShortComplex C := ShortComplex.mk i p w
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S hp
        mono_f := hi
        epi_g := epi_of_isColimit_cofork hp }
    have hS' : (S.map F).ShortExact := hS.map_of_exact F
    have : Projective (S.map F).X₃ := hF Z hZ
    have : Projective (S.map F).X₁ := ih
    exact Projective.of_iso hS'.splittingOfProjective.isoBinaryBiproduct.symm inferInstance

namespace FinBimodCat.Composite

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}
  {M : FinBimodCat k A (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) B}
  {Z : FinBimodCat k A B}

/-- In a composite `Z` along vector spaces of finite bimodule categories `M` and `N`, acting
on a pure tensor `m ⊠ n` with `P` on the left and `Q` on the right gives a projective object
as soon as `P ⊙ₗ m` and `n ⊙ᵣ Q` are projective: the result is the pure tensor
`(P ⊙ₗ m) ⊠ (n ⊙ᵣ Q)` of two projective objects in a Deligne tensor product. -/
theorem projective_action_obj_obj (c : Composite M N Z) (P : A.carrier) (Q : B.carrier)
    (m : M.carrier) (n : N.carrier) (hm : Projective (P ⊙ₗ m)) (hn : Projective (n ⊙ᵣ Q)) :
    Projective ((P ⊙ₗ (c.functor.functor.obj m).obj n) ⊙ᵣ Q) := by
  have h := c.isDeligneTensorProduct_vect.projective_obj_obj hm hn
  let e₁ : P ⊙ₗ (c.functor.functor.obj m).obj n ≅ (c.functor.functor.obj (P ⊙ₗ m)).obj n :=
    Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) P m
  let e₂ : (c.functor.functor.obj (P ⊙ₗ m)).obj n ⊙ᵣ Q ≅
      (c.functor.functor.obj (P ⊙ₗ m)).obj (n ⊙ᵣ Q) :=
    Functor.RightLinear.μᵣIso (c.functor.functor.obj (P ⊙ₗ m)) n Q
  exact Projective.of_iso
    ((MonoidalRightAction.actionRight Z.carrier Q).mapIso e₁ ≪≫ e₂).symm h

/-- **Projective objects act on a composite of exact module categories by projective
objects.** Over a perfect field `k`, let `M` be a finite bimodule category from `A` to vector
spaces on which the projective objects of `A` act by projective objects, and `N` one from
vector spaces to `B` on which the projective objects of `B` act by projective objects. Then
on every composite `Z` of `M` and `N` the object `(P ⊙ₗ z) ⊙ᵣ Q` is projective, for every
object `z` of `Z` and all projective objects `P` of `A` and `Q` of `B`. -/
theorem projective_action_of_vect [PerfectField k] (c : Composite M N Z)
    (hM : ∀ (P : A.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m))
    (hN : ∀ (n : N.carrier) (Q : B.carrier), Projective Q → Projective (n ⊙ᵣ Q))
    (P : A.carrier) (Q : B.carrier) (z : Z.carrier) (hP : Projective P) (hQ : Projective Q) :
    Projective ((P ⊙ₗ z) ⊙ᵣ Q) := by
  let _ := IsLocallyFinite.toAbelian k Z.carrier
  obtain ⟨_⟩ := A.rigid
  let F₁ : Z.carrier ⥤ Z.carrier := MonoidalLeftAction.actionLeft Z.carrier P
  let F₂ : Z.carrier ⥤ Z.carrier := MonoidalRightAction.actionRight Z.carrier Q
  have h₁ : IsRightExactLinear k F₁ := Z.leftAction_bilinear.1 P
  have h₂ : IsRightExactLinear k F₂ := Z.rightAction_bilinear.1 Q
  have := h₁.1
  have := h₁.2.2
  have := h₂.1
  have := h₂.2.2
  have : PreservesFiniteLimits F₁ := TensorCat.preservesFiniteLimits_actionLeft Z.carrier P
  have : PreservesFiniteLimits F₂ := Z.preservesFiniteLimits_actionRight Q
  have := comp_preservesFiniteLimits F₁ F₂
  have := comp_preservesFiniteColimits F₁ F₂
  refine projective_map_of_hasFiniteLength (F₁ ⋙ F₂) (fun S hS => ?_)
    (Z.isFiniteAbelian.hasFiniteLength z)
  obtain ⟨m, n, s, r, hsr⟩ := c.isDeligneTensorProduct_vect.exists_retract_of_simple S hS
  have : Projective ((F₁ ⋙ F₂).obj ((c.functor.functor.obj m).obj n)) :=
    c.projective_action_obj_obj P Q m n (hM P m hP) (hN n Q hQ)
  exact ((Retract.mk s r hsr).map (F₁ ⋙ F₂)).projective

end FinBimodCat.Composite

end TensorCat

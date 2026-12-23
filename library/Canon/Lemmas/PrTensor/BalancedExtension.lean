/-
Extension of cocontinuous balanced functors out of a relative Deligne–Kelly tensor product,
functorially in the balanced functor, and the continuity of the extension in parameters.
-/
import Canon.Lemmas.PrTensor.BalancedFamily
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.InducedTransformationExistence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Extension out of a relative Deligne–Kelly tensor product

Let `B : M × N → Q` exhibit `Q` as a relative Deligne–Kelly tensor product over `A` and let
`L` be locally presentable.

* `PrTensor.IsRelativeDeligneKellyProduct.extend`: the functor that takes a cocontinuous
  balanced functor `M × N → L` to a cocontinuous linear functor `Q ⥤ L`, and
  `extendIso`: its values at the objects `m ⊠ n`, naturally in all variables.
* `PrTensor.IsRelativeDeligneKellyProduct.hom_ext_app`: transformations are compared at
  the objects `m ⊠ n`, one component at a time.
* `PrTensor.IsRelativeDeligneKellyProduct.isCocontinuousLinear_flip_obj`: a family of
  cocontinuous linear functors on `Q` depends cocontinuously and linearly on its parameter
  at every object as soon as it does at the objects `m ⊠ n`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace PrTensor

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]
variable {B : TensorCat.BalancedFunctor k A M N Q}

namespace IsRelativeDeligneKellyProduct

section Transformations

variable (hB : IsRelativeDeligneKellyProduct k B) {G G' : Q ⥤ L}
  (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')

include hB hG hG'

/-- Two natural transformations of cocontinuous linear functors that agree at the objects
`m ⊠ n` agree at every object. -/
theorem hom_ext_app {θ θ' : G ⟶ G'}
    (h : ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = θ'.app ((B.functor.obj m).obj n)) (q : Q) :
    θ.app q = θ'.app q :=
  congrArg (fun t => t.app q) (hB.natTrans_ext hG hG' θ θ' h)

end Transformations

/-- Let `V` assign to each object of `J` a cocontinuous linear functor on `Q`. If for all
`m ⊠ n` the value at `m ⊠ n` is cocontinuous and linear in the parameter, then so is the
value at every object of `Q`. -/
theorem isCocontinuousLinear_flip_obj (hB : IsRelativeDeligneKellyProduct k B)
    {J : Type (u + 1)} [Category.{u} J] [Preadditive J] [Linear k J] (V : J ⥤ Q ⥤ L)
    (hV : ∀ j, IsCocontinuousLinear k (V.obj j))
    (hpure : ∀ (m : M) (n : N),
      IsCocontinuousLinear k (V.flip.obj ((B.functor.obj m).obj n))) (q : Q) :
    IsCocontinuousLinear k (V.flip.obj q) := by
  have : HasColimitsOfSize.{u, u} L :=
    PrTensorLemmas.hasColimits_of_isLocallyPresentable ‹IsLocallyPresentable.{u} L›
  refine ⟨⟨fun {j j'} f g => ?_⟩, ⟨fun {j j'} f r => ?_⟩,
    ⟨fun {J'} _ => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩⟩
  · have e : V.map (f + g) = V.map f + V.map g :=
      hB.natTrans_ext (hV j) (hV j') _ _ fun m n => by
        have := (hpure m n).1
        simpa using (V.flip.obj ((B.functor.obj m).obj n)).map_add (f := f) (g := g)
    simpa using congrArg (fun t => t.app q) e
  · have e : V.map (r • f) = r • V.map f :=
      hB.natTrans_ext (hV j) (hV j') _ _ fun m n => by
        have := (hpure m n).2.1
        simpa using (V.flip.obj ((B.functor.obj m).obj n)).map_smul (R := k) (r := r) (f := f)
    simpa using congrArg (fun t => t.app q) e
  · have hH := PrTensorLemmas.isCocontinuousLinear_colimit (k := k) (K ⋙ V) fun j => hV (K.obj j)
    have : IsIso ((colimit.isColimit (K ⋙ V)).desc (V.mapCocone c)) := by
      refine PrTensorLemmas.isIso_of_isIso_balanced hB hH (hV c.pt) _ fun m n => ?_
      let E := (evaluation Q L).obj ((B.functor.obj m).obj n)
      have := (hpure m n).2.2
      have h₁ : IsColimit (E.mapCocone (V.mapCocone c)) :=
        isColimitOfPreserves (V.flip.obj ((B.functor.obj m).obj n)) hc
      have h₂ : IsColimit (E.mapCocone (colimit.cocone (K ⋙ V))) :=
        isColimitOfPreserves E (colimit.isColimit _)
      have e : E.map ((colimit.isColimit (K ⋙ V)).desc (V.mapCocone c)) =
          (h₂.coconePointUniqueUpToIso h₁).hom :=
        h₂.hom_ext fun j => by
          rw [IsColimit.comp_coconePointUniqueUpToIso_hom]
          exact congrArg (fun t => NatTrans.app t ((B.functor.obj m).obj n))
            ((colimit.isColimit (K ⋙ V)).fac (V.mapCocone c) j)
      change IsIso (E.map _)
      rw [e]
      infer_instance
    exact ⟨isColimitOfPreserves ((evaluation Q L).obj q)
      ((colimit.isColimit (K ⋙ V)).ofPointIso (t := V.mapCocone c))⟩

section Extend

variable (hB : IsRelativeDeligneKellyProduct k B)

/-- The cocontinuous linear functor on a relative Deligne–Kelly tensor product through
which a cocontinuous balanced functor factors, functorially in the balanced functor: an
inverse of composition with the universal balanced functor. -/
noncomputable def extend :
    (cocontinuousBalanced k A M N L).FullSubcategory ⥤ Q ⥤ L :=
  haveI := hB.isEquivalence L
  (postcompBalanced k L B hB.isCocontinuousBilinear).inv ⋙ (cocontinuousLinear k Q L).ι

/-- The extension of a cocontinuous balanced functor is cocontinuous and linear. -/
theorem isCocontinuousLinear_extend (F : (cocontinuousBalanced k A M N L).FullSubcategory) :
    IsCocontinuousLinear k (hB.extend.obj F) :=
  haveI := hB.isEquivalence L
  ((postcompBalanced k L B hB.isCocontinuousBilinear).inv.obj F).property

/-- The isomorphism of balanced functors between the extension composed with `B` and the
given balanced functor. -/
noncomputable def extendBalancedIso (F : (cocontinuousBalanced k A M N L).FullSubcategory) :
    B.postcomp (hB.extend.obj F) (hB.isCocontinuousLinear_extend F).isRightExactLinear ≅ F.obj :=
  haveI := hB.isEquivalence L
  (cocontinuousBalanced k A M N L).ι.mapIso
    ((postcompBalanced k L B hB.isCocontinuousBilinear).asEquivalence.counitIso.app F)

/-- The value of the extension at `m ⊠ n`. -/
noncomputable def extendIso (F : (cocontinuousBalanced k A M N L).FullSubcategory) (m : M)
    (n : N) :
    (hB.extend.obj F).obj ((B.functor.obj m).obj n) ≅ (F.obj.functor.obj m).obj n :=
  ((TensorCat.BalancedFunctor.functorIso (hB.extendBalancedIso F)).app m).app n

/-- The values of the extension are natural in the balanced functor. -/
@[reassoc]
theorem extendIso_naturality {F F' : (cocontinuousBalanced k A M N L).FullSubcategory}
    (η : F ⟶ F') (m : M) (n : N) :
    (hB.extend.map η).app ((B.functor.obj m).obj n) ≫ (hB.extendIso F' m n).hom =
      (hB.extendIso F m n).hom ≫ (η.hom.natTrans.app m).app n := by
  have := hB.isEquivalence L
  exact congrArg (fun t => (t.hom.natTrans.app m).app n)
    ((postcompBalanced k L B hB.isCocontinuousBilinear).asEquivalence.counitIso.hom.naturality η)

/-- The values of the extension are natural in the first variable. -/
@[reassoc]
theorem extendIso_naturality_left (F : (cocontinuousBalanced k A M N L).FullSubcategory)
    {m m' : M} (f : m ⟶ m') (n : N) :
    (hB.extend.obj F).map ((B.functor.map f).app n) ≫ (hB.extendIso F m' n).hom =
      (hB.extendIso F m n).hom ≫ (F.obj.functor.map f).app n :=
  congrArg (fun t => t.app n) ((hB.extendBalancedIso F).hom.natTrans.naturality f)

/-- The values of the extension are natural in the second variable. -/
@[reassoc]
theorem extendIso_naturality_right (F : (cocontinuousBalanced k A M N L).FullSubcategory)
    (m : M) {n n' : N} (g : n ⟶ n') :
    (hB.extend.obj F).map ((B.functor.obj m).map g) ≫ (hB.extendIso F m n').hom =
      (hB.extendIso F m n).hom ≫ (F.obj.functor.obj m).map g :=
  ((hB.extendBalancedIso F).hom.natTrans.app m).naturality g

/-- The values of the extension take the balancing of `B` to that of the given functor. -/
@[reassoc]
theorem extendIso_balancing (F : (cocontinuousBalanced k A M N L).FullSubcategory)
    (m : M) (a : A) (n : N) :
    (hB.extend.obj F).map (B.balancing m a n).hom ≫ (hB.extendIso F m (a ⊙ₗ n)).hom =
      (hB.extendIso F (m ⊙ᵣ a) n).hom ≫ (F.obj.balancing m a n).hom :=
  (hB.extendBalancedIso F).hom.comm m a n

end Extend

end IsRelativeDeligneKellyProduct

end PrTensor

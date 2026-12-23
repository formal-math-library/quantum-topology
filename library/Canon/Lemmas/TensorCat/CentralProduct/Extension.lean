/-
Extension of balanced functors out of a relative Deligne tensor product.
-/
import Canon.TensorCat.RelativeDeligne

/-!
# Extension out of a relative Deligne tensor product

Let `T : M × N → P`, written `(m, n) ↦ m ⊠ n`, exhibit `P` as the relative Deligne tensor product of
`M` and `N` over `B`, and let `L` be a linear abelian category.

* `TensorCat.IsRelativeDeligneProduct.extend`: the functor that takes a balanced functor `M × N → L`
  to a right exact linear functor `P ⥤ L`.
* `TensorCat.IsRelativeDeligneProduct.extendIso`: its values at the objects `m ⊠ n`, naturally in
  all variables.
-/

namespace TensorCat.IsRelativeDeligneProduct

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]
  {T : BalancedFunctor k B M N P} (hT : IsRelativeDeligneProduct k T)

/-- The right exact linear functor on a relative Deligne tensor product through which a balanced
functor factors, functorially in the balanced functor: an inverse of composition with the universal
balanced functor. -/
noncomputable def extend : BalancedFunctor k B M N L ⥤ P ⥤ L :=
  haveI := hT.isEquivalence L
  (T.postcompFunctor L).inv ⋙ (rightExactLinear k P L).ι

/-- The extension of a balanced functor is right exact and linear. -/
theorem isRightExactLinear_extend (F : BalancedFunctor k B M N L) :
    IsRightExactLinear k (hT.extend.obj F) :=
  haveI := hT.isEquivalence L
  ((T.postcompFunctor L).inv.obj F).property

/-- The extension followed by the universal balanced functor is the given balanced functor. -/
noncomputable def extendBalancedIso (F : BalancedFunctor k B M N L) :
    T.postcomp (hT.extend.obj F) (hT.isRightExactLinear_extend F) ≅ F :=
  haveI := hT.isEquivalence L
  (T.postcompFunctor L).asEquivalence.counitIso.app F

/-- The value of the extension at `m ⊠ n`. -/
noncomputable def extendIso (F : BalancedFunctor k B M N L) (m : M) (n : N) :
    (hT.extend.obj F).obj ((T.functor.obj m).obj n) ≅ (F.functor.obj m).obj n :=
  ((BalancedFunctor.functorIso (hT.extendBalancedIso F)).app m).app n

/-- The values of the extension are natural in the balanced functor. -/
@[reassoc]
theorem extendIso_naturality {F F' : BalancedFunctor k B M N L} (η : F ⟶ F') (m : M) (n : N) :
    (hT.extend.map η).app ((T.functor.obj m).obj n) ≫ (hT.extendIso F' m n).hom =
      (hT.extendIso F m n).hom ≫ (η.natTrans.app m).app n := by
  have := hT.isEquivalence L
  exact congrArg (fun t => (t.natTrans.app m).app n)
    ((T.postcompFunctor L).asEquivalence.counitIso.hom.naturality η)

/-- The values of the extension are natural in the first variable. -/
@[reassoc]
theorem extendIso_naturality_left (F : BalancedFunctor k B M N L) {m m' : M} (f : m ⟶ m') (n : N) :
    (hT.extend.obj F).map ((T.functor.map f).app n) ≫ (hT.extendIso F m' n).hom =
      (hT.extendIso F m n).hom ≫ (F.functor.map f).app n :=
  congrArg (fun t => t.app n) ((hT.extendBalancedIso F).hom.natTrans.naturality f)

/-- The values of the extension are natural in the second variable. -/
@[reassoc]
theorem extendIso_naturality_right (F : BalancedFunctor k B M N L) (m : M) {n n' : N}
    (g : n ⟶ n') :
    (hT.extend.obj F).map ((T.functor.obj m).map g) ≫ (hT.extendIso F m n').hom =
      (hT.extendIso F m n).hom ≫ (F.functor.obj m).map g :=
  ((hT.extendBalancedIso F).hom.natTrans.app m).naturality g

/-- The values of the extension take the balancing of `T` to that of the given functor. -/
@[reassoc]
theorem extendIso_balancing (F : BalancedFunctor k B M N L) (m : M) (b : B) (n : N) :
    (hT.extend.obj F).map (T.balancing m b n).hom ≫ (hT.extendIso F m (b ⊙ₗ n)).hom =
      (hT.extendIso F (m ⊙ᵣ b) n).hom ≫ (F.balancing m b n).hom :=
  (hT.extendBalancedIso F).hom.comm m b n

end TensorCat.IsRelativeDeligneProduct

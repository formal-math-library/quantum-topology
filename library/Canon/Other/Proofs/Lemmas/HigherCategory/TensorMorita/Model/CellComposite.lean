import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellCollage
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.RelativeTransport

/-!
# The collages of composites of finite bimodule categories

A balanced functor of finite bimodule categories compatible with the outer actions gives a collage
on `[2]` with the collages of the three bimodule categories as faces. It is a diagram of the Morita
3-category when the balanced functor is a relative tensor product.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w u

/-- A left action is determined by its objects, its action on morphisms of either kind and its
constraints. -/
theorem leftAction_ext_of_heq {C D : Type*} [Category C] [Category D] {P Q : MonoidalCategory C}
    (monoidal : P = Q) {I : @MonoidalLeftAction C D _ _ P}
    {J : @MonoidalLeftAction C D _ _ Q} (obj : I.actionObj = J.actionObj)
    (left : HEq (@I.actionHomLeft) (@J.actionHomLeft))
    (right : HEq (@I.actionHomRight) (@J.actionHomRight))
    (assoc : HEq (@I.actionAssocIso) (@J.actionAssocIso))
    (unit : HEq (@I.actionUnitIso) (@J.actionUnitIso)) : HEq I J := by
  subst monoidal
  obtain @⟨⟨o, hl, hr, h, a, u⟩, d, _⟩ := I
  obtain @⟨⟨o', hl', hr', h', a', u'⟩, d', _⟩ := J
  cases obj; cases left; cases right; cases assoc; cases unit
  obtain rfl : @h = @h' := by
    funext c c' m m' f g
    exact (d f g).trans (d' f g).symm
  rfl

/-- A right action is determined by its objects, its action on morphisms of either kind and its
constraints. -/
theorem rightAction_ext_of_heq {C D : Type*} [Category C] [Category D] {P Q : MonoidalCategory C}
    (monoidal : P = Q) {I : @MonoidalRightAction C D _ _ P}
    {J : @MonoidalRightAction C D _ _ Q} (obj : I.actionObj = J.actionObj)
    (left : HEq (@I.actionHomLeft) (@J.actionHomLeft))
    (right : HEq (@I.actionHomRight) (@J.actionHomRight))
    (assoc : HEq (@I.actionAssocIso) (@J.actionAssocIso))
    (unit : HEq (@I.actionUnitIso) (@J.actionUnitIso)) : HEq I J := by
  subst monoidal
  obtain @⟨⟨o, hr, hl, h, a, u⟩, d, _⟩ := I
  obtain @⟨⟨o', hr', hl', h', a', u'⟩, d', _⟩ := J
  cases obj; cases left; cases right; cases assoc; cases unit
  obtain rfl : @h = @h' := by
    funext c c' m m' f g
    exact (d f g).trans (d' f g).symm
  rfl

namespace Collage

variable {k : Type w} [Field k] {A B C M N R : FiniteCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorRight X)]
  [IB : MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : B.Obj, PreservesFiniteColimits (tensorRight X)]
  [MonoidalCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C.Obj, PreservesFiniteColimits (tensorRight X)]
  [MonoidalLeftAction A.Obj M.Obj] [IR : MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IL : MonoidalLeftAction B.Obj N.Obj] [MonoidalRightAction C.Obj N.Obj]
  [BimoduleCategory k B.Obj C.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction C.Obj R.Obj]
  [BimoduleCategory k A.Obj C.Obj R.Obj]
  (F : BimoduleBalancedFunctor k A.Obj B.Obj C.Obj M.Obj N.Obj R.Obj)

attribute [local instance] monoidal leftAction rightAction

/-- The middle composition in the collage of a composite is universal when the balanced functor
is a relative tensor product. -/
theorem isRelativeTensor_composite (hF : F.toBalancedFunctor.IsRelativeTensor) :
    ((composite A B C M N R F).balanced (i := 0) (j := 1) (l := 2)
      (by decide) (by decide)).IsRelativeTensor := by
  obtain ⟨⟨f₀, r₁, r₂, b₀, n₁, n₂, n₃, p, t⟩, hF₀, hFe⟩ :
      ∃ F₀ : BalancedFunctor k B.Obj M.Obj N.Obj R.Obj,
        F₀.IsRelativeTensor ∧ F₀ = F.toBalancedFunctor := ⟨_, hF, rfl⟩
  have key : ∀ (I : MonoidalCategory B.Obj) (J : @MonoidalLeftAction B.Obj N.Obj _ _ I)
      (K : @MonoidalRightAction B.Obj M.Obj _ _ I)
      (G : @BalancedFunctor k _ B.Obj _ I M.Obj _ _ _ K N.Obj _ _ _ J R.Obj _ _ _),
      I = IB → HEq J IL → HEq K IR → G.toFunctor = f₀ → HEq (@G.balance) @b₀ →
      G.IsRelativeTensor := by
    intro I J K G hI hl hr hf hb
    subst hI
    cases hl; cases hr; cases G; cases hf; cases hb
    exact hF₀
  have hB : (composite A B C M N R F).monoidal 1 = IB :=
    monoidalCategory_ext_of_heq rfl HEq.rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl
  refine key _ _ _ _ hB ?_ ?_ ?_ ?_
  · exact leftAction_ext_of_heq (J := IL) hB rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  · exact rightAction_ext_of_heq (J := IR) hB rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  · exact (congrArg BalancedFunctor.toFunctor hFe).symm
  · exact (congr_arg_heq (fun G ↦ G.balance) hFe).symm

/-- The collage of a relative tensor product of coded bimodule categories between rigid coded
tensor categories is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_composite [RigidCategory A.Obj] [RigidCategory B.Obj]
    [RigidCategory C.Obj] (hF : F.toBalancedFunctor.IsRelativeTensor) :
    (composite A B C M N R F).IsMoritaDiagram := by
  refine Collage.isMoritaDiagram_of_ne _ (fun i ↦ ?_) fun {i j l} h h' hij hjl ↦ ?_
  · match i with
    | 0 => exact (isMoritaDiagram_point A).rigid 0
    | 1 => exact (isMoritaDiagram_point B).rigid 0
    | 2 => exact (isMoritaDiagram_point C).rigid 0
  · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 := by
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at *
    exact isRelativeTensor_composite F hF

end Collage

namespace BimoduleBalancedFunctor

section

variable {k : Type w} [Field k] {C D E : FiniteTensorCat.{w, w, u} k}
  {M : FiniteBimoduleCat.{w, w, u} k C.carrier D.carrier}
  {N : FiniteBimoduleCat.{w, w, u} k D.carrier E.carrier}
  {R : FiniteBimoduleCat.{w, w, u} k C.carrier E.carrier}
  (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)

/-- The collage on `[2]` of a balanced functor of finite bimodule categories compatible with the
outer actions. -/
def collage : CollageData k ⦋2⦌ :=
  Collage.composite C.code D.code E.code M.code N.code R.code B.coded

/-- The first face of the collage of a balanced functor is that of the first bimodule category. -/
theorem collage_first : B.collage.pullback (SimplexCategory.δ 2) = M.collage :=
  Collage.composite_pullback_first C.code D.code E.code M.code N.code R.code B.coded

/-- The second face of the collage of a balanced functor is that of the second bimodule
category. -/
theorem collage_second : B.collage.pullback (SimplexCategory.δ 0) = N.collage :=
  Collage.composite_pullback_second C.code D.code E.code M.code N.code R.code B.coded

/-- The middle face of the collage of a balanced functor is that of its target. -/
theorem collage_composed : B.collage.pullback (SimplexCategory.δ 1) = R.collage :=
  Collage.composite_pullback_composed C.code D.code E.code M.code N.code R.code B.coded

end

variable {k : Type w} [Field k] {C D E : FiniteTensorCat.{w, w, w + 1} k}
  {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
  {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}
  (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)

/-- The collage of a relative tensor product of finite bimodule categories is a diagram of the
Morita 3-category. -/
theorem isMoritaDiagram_collage (hB : B.toBalancedFunctor.IsRelativeTensor) :
    B.collage.IsMoritaDiagram :=
  Collage.isMoritaDiagram_composite B.coded (B.isRelativeTensor_coded hB)

end BimoduleBalancedFunctor

end Canon

end

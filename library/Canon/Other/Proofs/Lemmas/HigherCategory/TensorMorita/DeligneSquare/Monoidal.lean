import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.PairBase
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.DeligneTransport

/-!
# The tensor product on a Deligne product of finite tensor categories

Pairs of objects of two finite tensor categories, the second one with reversed tensor product, form
a monoidal category. Translating pairs is bilinear and right exact in each variable, so the tensor
product extends to any Deligne product of which the pairs form an extension base.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite

namespace Canon

universe w

variable {k : Type w} [Field k] {C D : FiniteTensorCat.{w, w, w + 1} k}
  {P : Type (w + 1)} [Category.{w} P] [Abelian P] [Linear k P]
  {box : C.carrier × D.carrierᴹᵒᵖ ⥤ P}

variable (h : IsPairBilinear k box)
include h

/-- Pairs translated from the left are bilinear and right exact in each variable. -/
theorem isPairBilinear_tensorLeft_comp (x : C.carrier × D.carrierᴹᵒᵖ) :
    IsPairBilinear k (tensorLeft x ⋙ box) where
  rightExactLinear_left c := by
    refine isRightExactLinear_of_natIso ?_ (isRightExactLinear_comp
        (FiniteTensorCat.isRightExactLinear_tensorRight (unmop x.2))
      (h.rightExactLinear_left (x.1 ⊗ c)))
    refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a a'} g ↦ ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg box.map (Prod.ext (whiskerLeft_id _ _).symm rfl)
  rightExactLinear_right d := by
    refine isRightExactLinear_of_natIso ?_ (isRightExactLinear_comp
        (FiniteTensorCat.isRightExactLinear_tensorLeft x.1)
      (h.rightExactLinear_right (d ⊗ unmop x.2)))
    refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a a'} g ↦ ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg box.map (Prod.ext rfl (whiskerLeft_id x.2 (mop d)).symm)

/-- Pairs translated from the right are bilinear and right exact in each variable. -/
theorem isPairBilinear_tensorRight_comp (y : C.carrier × D.carrierᴹᵒᵖ) :
    IsPairBilinear k (tensorRight y ⋙ box) where
  rightExactLinear_left c := by
    refine isRightExactLinear_of_natIso ?_ (isRightExactLinear_comp
        (FiniteTensorCat.isRightExactLinear_tensorLeft (unmop y.2))
      (h.rightExactLinear_left (c ⊗ y.1)))
    refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a a'} g ↦ ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg box.map (Prod.ext (id_whiskerRight _ _).symm rfl)
  rightExactLinear_right d := by
    refine isRightExactLinear_of_natIso ?_ (isRightExactLinear_comp
        (FiniteTensorCat.isRightExactLinear_tensorRight y.1)
      (h.rightExactLinear_right (unmop y.2 ⊗ d)))
    refine NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a a'} g ↦ ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg box.map (Prod.ext rfl (id_whiskerRight (mop d) y.2).symm)

omit h

/-- The tensor product of pairs extends to a Deligne product of which they are a base. -/
theorem nonempty_baseTensor_pairs
    (hd : IsDeligneProduct k
      (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box)))
    (hb : IsExtensionBase k box) : Nonempty (BaseTensor k box) :=
  nonempty_baseTensor hb
    (fun x ↦ exists_extension_of_isPairBilinear hd
      (isPairBilinear_tensorLeft_comp hd.isRightExactBilinear x))
    (fun y ↦ exists_extension_of_isPairBilinear hd
      (isPairBilinear_tensorRight_comp hd.isRightExactBilinear y))

end Canon

/-
The idempotent completion of the delooping of a monoidal category and of its double opposite.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bimod.TensorPseudofunctorEquivalence
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.TensorCat.Suspension

/-!
# The suspension as a completion

The double monoidal opposite of a monoidal category `C` is `C` with wrapped objects and
morphisms. Wrapping carries separable monads, bimodules and relative composites of the delooping
of `C` to those of the delooping of `Cᴹᵒᵖᴹᵒᵖ`, giving a biequivalence of idempotent completions.
With the theorem on the deloop of a multifusion category at `A = Bᴹᵒᵖ`, the completion of the
delooping of `B` is equivalent to the 2-category of finite semisimple left `B`-module categories.

Route: relative composites over two sections of one separable monad are compared through their
projections, both of which coequalise the two middle actions.

## Main results

* `CategoryTheory.Bicategory.MonadBimod.RelativeComposite.comparison`: two relative composites.
* `CategoryTheory.Bicategory.SeparableMonad.doubleMop`: the wrapping pseudofunctor.
* `TensorCat.exists_isEquivalence_separableMonad_semisimpleModuleCat_mop`: the equivalence.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory
open scoped MonObj

namespace CategoryTheory.Bicategory

namespace MonadBimod.RelativeComposite

variable {B : Type*} [Bicategory B] {a b c : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]
  {r : c ⟶ c} [MonObj r] {Δ Δ' : SeparabilitySection q} {M : MonadBimod p q}
  {N : MonadBimod q r} {K K' : MonadBimod p r}

/-- The map between two relative composites of the same bimodules, over any two sections. -/
def comparisonHom (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') : K ⟶ K' :=
  C.ιHom ≫ C'.πHom

/-- The comparison carries one projection to the other. -/
@[reassoc]
theorem π_comparisonHom (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') :
    C.π ≫ (comparisonHom C C').hom = C'.π := by
  simp only [comparisonHom, comp_hom', ιHom_hom, πHom_hom]
  rw [reassoc_of% C.π_ι]
  exact relIdem_comp_eq_self _ _ _ _ C'.balanced

/-- Two relative composites of the same bimodules are isomorphic. -/
def comparison (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') : K ≅ K' where
  hom := comparisonHom C C'
  inv := comparisonHom C' C
  hom_inv_id := hom_ext <| C.cancel_π <| by
    rw [comp_hom', π_comparisonHom_assoc, π_comparisonHom]
    exact (Category.comp_id _).symm
  inv_hom_id := hom_ext <| C'.cancel_π <| by
    rw [comp_hom', π_comparisonHom_assoc, π_comparisonHom]
    exact (Category.comp_id _).symm

/-- The comparison carries one projection to the other. -/
@[reassoc]
theorem π_comparison_hom (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') :
    C.π ≫ (comparison C C').hom.hom = C'.π :=
  π_comparisonHom C C'

/-- The inverse comparison carries the second projection to the first. -/
@[reassoc]
theorem π_comparison_inv (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') :
    C'.π ≫ (comparison C C').inv.hom = C.π :=
  π_comparisonHom C' C

end MonadBimod.RelativeComposite

namespace SeparableMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A 1-morphism of the delooping of `C` as one of the delooping of `Cᴹᵒᵖᴹᵒᵖ`. -/
@[reducible]
def doubleMopOne {a b : MonoidalSingleObj C} (X : a ⟶ b) :
    MonoidalSingleObj.star Cᴹᵒᵖᴹᵒᵖ ⟶ MonoidalSingleObj.star Cᴹᵒᵖᴹᵒᵖ :=
  mop (mop (X : C))

/-- A 2-morphism of the delooping of `C` as one of the delooping of `Cᴹᵒᵖᴹᵒᵖ`. -/
@[reducible]
def doubleMopTwo {a b : MonoidalSingleObj C} {X Y : a ⟶ b} (f : X ⟶ Y) :
    doubleMopOne X ⟶ doubleMopOne Y :=
  (Quiver.Hom.mop (C := C) f).mop

/-- A 1-morphism of the delooping of `Cᴹᵒᵖᴹᵒᵖ` as one of the delooping of `C`. -/
@[reducible]
def doubleUnmopOne {a b : MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ} (X : a ⟶ b) :
    MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C :=
  unmop (unmop (X : Cᴹᵒᵖᴹᵒᵖ))

/-- A 2-morphism of the delooping of `Cᴹᵒᵖᴹᵒᵖ` as one of the delooping of `C`. -/
@[reducible]
def doubleUnmopTwo {a b : MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ} {X Y : a ⟶ b} (f : X ⟶ Y) :
    doubleUnmopOne X ⟶ doubleUnmopOne Y :=
  (Quiver.Hom.unmop (C := Cᴹᵒᵖ) f).unmop

/-- A separable monad of the delooping of `C` as one of the delooping of `Cᴹᵒᵖᴹᵒᵖ`. -/
def doubleMopObj (P : SeparableMonad (MonoidalSingleObj C)) :
    SeparableMonad (MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ) :=
  let _ : MonObj (doubleMopOne P.p) :=
    { one := doubleMopTwo (monadUnit P.p)
      mul := doubleMopTwo (monadMul P.p)
      one_mul := congrArg doubleMopTwo P.monObj.one_mul
      mul_one := congrArg doubleMopTwo P.monObj.mul_one
      mul_assoc := congrArg doubleMopTwo P.monObj.mul_assoc }
  { obj := MonoidalSingleObj.star _
    p := doubleMopOne P.p
    separable := P.separable.elim fun Δ => ⟨
      { sec := doubleMopTwo Δ.sec
        sec_mul := congrArg doubleMopTwo Δ.sec_mul
        mul_sec_dom := congrArg doubleMopTwo Δ.mul_sec_dom
        mul_sec_cod := congrArg doubleMopTwo Δ.mul_sec_cod }⟩ }

/-- A separable monad of the delooping of `Cᴹᵒᵖᴹᵒᵖ` as one of the delooping of `C`. -/
def doubleUnmopObj (Q : SeparableMonad (MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ)) :
    SeparableMonad (MonoidalSingleObj C) :=
  letI : @MonObj (MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C) _
      (instMonoidalCategoryHom (MonoidalSingleObj.star C)) (doubleUnmopOne Q.p) :=
    @MonObj.mk (MonoidalSingleObj.star C ⟶ MonoidalSingleObj.star C) _
      (instMonoidalCategoryHom (MonoidalSingleObj.star C)) (doubleUnmopOne Q.p)
      (doubleUnmopTwo (monadUnit Q.p)) (doubleUnmopTwo (monadMul Q.p))
      (congrArg doubleUnmopTwo Q.monObj.one_mul) (congrArg doubleUnmopTwo Q.monObj.mul_one)
      (congrArg doubleUnmopTwo Q.monObj.mul_assoc)
  { obj := MonoidalSingleObj.star C
    p := doubleUnmopOne Q.p
    separable := Q.separable.elim fun Δ => ⟨
      { sec := doubleUnmopTwo Δ.sec
        sec_mul := congrArg doubleUnmopTwo Δ.sec_mul
        mul_sec_dom := congrArg doubleUnmopTwo Δ.mul_sec_dom
        mul_sec_cod := congrArg doubleUnmopTwo Δ.mul_sec_cod }⟩ }

/-- Every separable monad of the delooping of `Cᴹᵒᵖᴹᵒᵖ` comes from one of `C`. -/
theorem exists_doubleMopObj_eq (Q : SeparableMonad (MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ)) :
    ∃ P : SeparableMonad (MonoidalSingleObj C), doubleMopObj P = Q :=
  ⟨doubleUnmopObj Q, rfl⟩

variable {P Q R S : SeparableMonad (MonoidalSingleObj C)}

/-- A bimodule of the delooping of `C` as one of the delooping of `Cᴹᵒᵖᴹᵒᵖ`. -/
@[reducible]
def doubleMopBimod (M : MonadBimod P.p Q.p) :
    MonadBimod (doubleMopObj P).p (doubleMopObj Q).p where
  X := doubleMopOne M.X
  actDom := doubleMopTwo M.actDom
  actCod := doubleMopTwo M.actCod
  one_actDom := congrArg doubleMopTwo M.one_actDom
  mul_actDom := congrArg doubleMopTwo M.mul_actDom
  actCod_one := congrArg doubleMopTwo M.actCod_one
  actCod_assoc := congrArg doubleMopTwo M.actCod_assoc
  middle_assoc := congrArg doubleMopTwo M.middle_assoc

/-- The wrapping of bimodules as a functor. -/
@[reducible]
def doubleMopFunctor (P Q : SeparableMonad (MonoidalSingleObj C)) :
    MonadBimod P.p Q.p ⥤ MonadBimod (doubleMopObj P).p (doubleMopObj Q).p where
  obj := doubleMopBimod
  map f :=
    { hom := doubleMopTwo f.hom
      commDom := congrArg doubleMopTwo f.commDom
      commCod := congrArg doubleMopTwo f.commCod }

/-- The wrapping of bimodules is an equivalence of categories. -/
theorem doubleMopFunctor_isEquivalence (P Q : SeparableMonad (MonoidalSingleObj C)) :
    (doubleMopFunctor P Q).IsEquivalence := by
  have : (doubleMopFunctor P Q).Faithful := ⟨fun {M N f g} h => MonadBimod.Hom.ext
    (congrArg (fun t => doubleUnmopTwo (MonadBimod.Hom.hom t)) h)⟩
  have : (doubleMopFunctor P Q).Full := ⟨fun {M N} g => ⟨
    { hom := doubleUnmopTwo g.hom
      commDom := congrArg doubleUnmopTwo g.commDom
      commCod := congrArg doubleUnmopTwo g.commCod }, rfl⟩⟩
  have : (doubleMopFunctor P Q).EssSurj := ⟨fun N => ⟨
    { X := doubleUnmopOne N.X
      actDom := doubleUnmopTwo N.actDom
      actCod := doubleUnmopTwo N.actCod
      one_actDom := congrArg doubleUnmopTwo N.one_actDom
      mul_actDom := congrArg doubleUnmopTwo N.mul_actDom
      actCod_one := congrArg doubleUnmopTwo N.actCod_one
      actCod_assoc := congrArg doubleUnmopTwo N.actCod_assoc
      middle_assoc := congrArg doubleUnmopTwo N.middle_assoc },
    ⟨Iso.refl _⟩⟩⟩
  exact { }

variable [∀ a b : MonoidalSingleObj C, IsIdempotentComplete (a ⟶ b)]

/-- The section of a monad of `C` as a section of the wrapped monad. -/
@[reducible]
def doubleMopSec (P : SeparableMonad (MonoidalSingleObj C)) :
    SeparabilitySection (doubleMopObj P).p where
  sec := doubleMopTwo P.sep.sec
  sec_mul := congrArg doubleMopTwo P.sep.sec_mul
  mul_sec_dom := congrArg doubleMopTwo P.sep.mul_sec_dom
  mul_sec_cod := congrArg doubleMopTwo P.sep.mul_sec_cod

/-- A wrapped relative composite is a relative composite. -/
@[reducible]
def doubleMopRel (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    MonadBimod.RelativeComposite (doubleMopSec Q) (doubleMopBimod M) (doubleMopBimod N)
      (doubleMopBimod (IdempotentCompletion.comp M N)) where
  π := doubleMopTwo (IdempotentCompletion.rel M N).π
  ι := doubleMopTwo (IdempotentCompletion.rel M N).ι
  ι_π := congrArg doubleMopTwo (IdempotentCompletion.rel M N).ι_π
  π_ι := congrArg doubleMopTwo (IdempotentCompletion.rel M N).π_ι
  actDom_eq :=
    congrArg doubleMopTwo (IdempotentCompletion.rel M N).actDom_eq
  actCod_eq :=
    congrArg doubleMopTwo (IdempotentCompletion.rel M N).actCod_eq

variable [∀ a b : MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]

/-- The wrapped composite is the composite of the wrapped bimodules. -/
abbrev doubleMopComp (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    doubleMopBimod (IdempotentCompletion.comp M N) ≅
      IdempotentCompletion.comp (doubleMopBimod M) (doubleMopBimod N) :=
  MonadBimod.RelativeComposite.comparison (doubleMopRel M N) (IdempotentCompletion.rel _ _)

open IdempotentCompletion MonadBimod MonadBimod.RelativeComposite in
/-- **Wrapping is a pseudofunctor of idempotent completions.** -/
def doubleMop : SeparableMonad (MonoidalSingleObj C) ⥤ᵖ
    SeparableMonad (MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ) where
  obj := doubleMopObj
  map M := doubleMopBimod M
  map₂ {P Q} _ _ f := (doubleMopFunctor P Q).map f
  map₂_id M := (doubleMopFunctor _ _).map_id M
  map₂_comp f g := (doubleMopFunctor _ _).map_comp f g
  mapId _ := Iso.refl _
  mapComp M N := doubleMopComp M N
  map₂_whisker_left {P Q R} M {N N'} g := hom_ext <| (doubleMopRel M N).cancel_π <| by
    refine Eq.trans
      (congrArg doubleMopTwo (π_whiskerLeftHom M g)) ?_
    erw [π_comparison_hom_assoc, π_whiskerLeftHom_assoc, π_comparison_inv]
    rfl
  map₂_whisker_right {P Q R M M'} f N := hom_ext <| (doubleMopRel M N).cancel_π <| by
    refine Eq.trans
      (congrArg doubleMopTwo (π_whiskerRightHom f N)) ?_
    erw [π_comparison_hom_assoc, π_whiskerRightHom_assoc, π_comparison_inv]
    rfl
  map₂_associator {P Q R S} M N O := hom_ext <|
      (doubleMopRel (IdempotentCompletion.comp M N) O).cancel_π <| by
    have : IsSplitEpi ((doubleMopRel M N).π ▷ (doubleMopBimod O).X) :=
      IsSplitEpi.mk' ⟨(doubleMopRel M N).ι ▷ (doubleMopBimod O).X, by
        rw [← comp_whiskerRight, (doubleMopRel M N).ι_π, id_whiskerRight]⟩
    refine (cancel_epi ((doubleMopRel M N).π ▷ (doubleMopBimod O).X)).1 ?_
    refine Eq.trans (congrArg doubleMopTwo (π_assocHom M N O)) ?_
    erw [π_comparison_hom_assoc, π_whiskerRightHom_assoc]
    rw [← comp_whiskerRight_assoc]
    erw [π_comparison_hom, π_assocHom_assoc, π_whiskerLeftHom_assoc]
    rw [← whiskerLeft_comp_assoc]
    erw [π_comparison_inv, π_comparison_inv]
    rfl
  map₂_left_unitor M := hom_ext <| (doubleMopRel (regular _) M).cancel_π <| by
    refine Eq.trans (congrArg doubleMopTwo (π_leftUnitorHom M)) ?_
    erw [π_comparison_hom_assoc, π_whiskerRightHom_assoc, id_whiskerRight, Category.id_comp,
      π_leftUnitorHom]
    rfl
  map₂_right_unitor M := hom_ext <| (doubleMopRel M (regular _)).cancel_π <| by
    refine Eq.trans (congrArg doubleMopTwo (π_rightUnitorHom M)) ?_
    erw [π_comparison_hom_assoc, π_whiskerLeftHom_assoc, Bicategory.whiskerLeft_id,
      Category.id_comp, π_rightUnitorHom]
    rfl

/-- Wrapping is an equivalence on categories of 1-morphisms. -/
theorem doubleMop_mapFunctor_isEquivalence (P Q : SeparableMonad (MonoidalSingleObj C)) :
    ((doubleMop (C := C)).mapFunctor P Q).IsEquivalence :=
  doubleMopFunctor_isEquivalence P Q

end SeparableMonad

end CategoryTheory.Bicategory

namespace TensorCat

open CategoryTheory.Bicategory.SeparableMonad in
/-- **The suspension is the completion of the delooping.** The idempotent completion of the
delooping of a fusion category over an algebraically closed field of characteristic zero is
equivalent to the 2-category of its finite semisimple left module categories. -/
theorem exists_isEquivalence_separableMonad_semisimpleModuleCat_mop (k : Type w) [Field k]
    (B : Type (max u v)) [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [MonoidalPreadditive B] [MonoidalLinear k B] [IsAlgClosed k] [CharZero k]
    [TensorCat.IsFusion k B] :
    haveI := TensorCat.IsLocallyFinite.isIdempotentComplete k B
    haveI : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
      inferInstanceAs (IsIdempotentComplete B)
    letI : Preadditive Bᴹᵒᵖ := Preadditive.monoidalOpposite
    letI : Linear k Bᴹᵒᵖ := Linear.monoidalOpposite k
    haveI : MonoidalPreadditive Bᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
    haveI : MonoidalLinear k Bᴹᵒᵖ := MonoidalLinear.monoidalOpposite k
    ∃ S : SeparableMonad (MonoidalSingleObj B) ⥤ᵖ
        SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ, S.IsEquivalence := by
  let _ : Preadditive Bᴹᵒᵖ := Preadditive.monoidalOpposite
  let _ : Linear k Bᴹᵒᵖ := Linear.monoidalOpposite k
  have : MonoidalPreadditive Bᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
  have : MonoidalLinear k Bᴹᵒᵖ := MonoidalLinear.monoidalOpposite k
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k B
  have : ∀ a b : MonoidalSingleObj B, IsIdempotentComplete (a ⟶ b) := fun _ _ =>
    inferInstanceAs (IsIdempotentComplete B)
  have : (unmopFunctor B).Additive := ⟨rfl⟩
  have : (unmopFunctor B).Linear k := ⟨fun _ _ => rfl⟩
  have : TensorCat.IsMultifusion k Bᴹᵒᵖ := TensorCat.IsMultifusion.mop k
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k Bᴹᵒᵖ
  have : ∀ a b : MonoidalSingleObj Bᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b) := fun a b =>
    inferInstanceAs (IsIdempotentComplete
      ((show Bicategory.MonoidalDelooping Bᴹᵒᵖ from a) ⟶ b))
  have := TensorCat.IsMultitensor.hasCoequalizers k Bᴹᵒᵖ
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := Bᴹᵒᵖ)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := Bᴹᵒᵖ)
  refine ⟨(doubleMop (C := B)).comp (leftModPseudofunctor k Bᴹᵒᵖ),
    Pseudofunctor.IsBiequivalence.isEquivalence _ ⟨fun M => ?_, fun P Q => ?_⟩⟩
  · obtain ⟨Q, hQ⟩ := exists_leftModObj_equivalence k M
    obtain ⟨P, rfl⟩ := exists_doubleMopObj_eq Q
    exact ⟨P, hQ⟩
  · exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (doubleMop_mapFunctor_isEquivalence P Q)
      (leftModPseudofunctor_mapFunctor_isEquivalence k (doubleMopObj P) (doubleMopObj Q))

end TensorCat

end

import Canon.LanglandsSatake.PairingAssociativity
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.MapPairing

/-!
# Associated pairings from given comparisons

Pairings are associated as soon as their equation holds for comparisons of inverse images and of
external products with the values on sections, along maps that are equal to those of the
threefold product. A comparison of pairings followed by maps of the factors is the comparison
with the composite values on sections.

The equation of two composites of classes is first carried over between equal categories, so that
the groups of extensions of the products are never compared with each other.

## Main results

* `LanglandsSatake.isAssociatedPairings_of_comparisons`
* `LanglandsSatake.IsPairingPullback.comp_externalProduct_map`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  Opposite

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Composites

set_option linter.checkUnivs false in
/-- An abelian category with two objects. -/
structure AbelianEnds where
  {C : Type v}
  {cat : Category.{u} C}
  ab : Abelian C
  source : C
  target : C

/-- Families of classes between equal objects of equal categories. -/
def carryClasses {C D : Type v} {c : Category.{u} C} {d : Category.{u} D} {a : Abelian C}
    {b : Abelian D} {_ : HasExt.{u} C} {_ : HasExt.{u} D} {M N : C} {M' N' : D}
    (h : AbelianEnds.mk a M N = AbelianEnds.mk b M' N') (x : ∀ i, Abelian.Ext M N i) :
    ∀ i, Abelian.Ext M' N' i := by
  cases h
  exact x

set_option linter.checkUnivs false in
/-- The categories, functors and objects of two composites of classes, with conditions on the maps
between them. -/
structure CompositeData where
  {C₁ C₂ C₃ C₄ C₅ C₆ B W : Type v}
  {c₁ : Category.{u} C₁}
  {c₂ : Category.{u} C₂}
  {c₃ : Category.{u} C₃}
  {c₄ : Category.{u} C₄}
  {c₅ : Category.{u} C₅}
  {c₆ : Category.{u} C₆}
  {b : Category.{u} B}
  {w : Category.{u} W}
  a₁ : Abelian C₁
  a₂ : Abelian C₂
  a₃ : Abelian C₃
  a₄ : Abelian C₄
  a₅ : Abelian C₅
  a₆ : Abelian C₆
  E : C₁ ⥤ B ⥤ C₅
  m : B
  F : C₃ ⥤ C₆
  G : C₂ ⥤ C₅
  H : C₄ ⥤ C₆
  T : C₆ ⥤ C₅
  Q : W ⥤ C₅
  {M₁ N₁ : C₁}
  {M₂ N₂ : C₂}
  {M₃ N₃ : C₃}
  {M₄ N₄ : C₄}
  {S S₁ : W}
  {S₂ : C₆}
  α : S ⟶ S₁
  p₁ : (G.obj N₂ ⟶ (E.obj M₁).obj m) → Prop
  p₂ : (H.obj N₄ ⟶ F.obj M₃) → Prop
  p₃ : (Q.obj S ⟶ G.obj M₂) → Prop
  p₄ : (S₂ ⟶ H.obj M₄) → Prop
  p₅ : (Q.obj S₁ ⟶ T.obj S₂) → Prop
  p₆ : (T.obj (F.obj N₃) ⟶ (E.obj N₁).obj m) → Prop

variable
  {C₁ C₂ C₃ C₄ C₅ C₆ B W : Type v} {c₁ : Category.{u} C₁} {c₂ : Category.{u} C₂}
  {c₃ : Category.{u} C₃} {c₄ : Category.{u} C₄} {c₅ : Category.{u} C₅} {c₆ : Category.{u} C₆}
  {b : Category.{u} B} {w : Category.{u} W} {a₁ : Abelian C₁} {a₂ : Abelian C₂} {a₃ : Abelian C₃}
  {a₄ : Abelian C₄} {a₅ : Abelian C₅} {a₆ : Abelian C₆} {e₁ : HasExt.{u} C₁} {e₂ : HasExt.{u} C₂}
  {e₃ : HasExt.{u} C₃} {e₄ : HasExt.{u} C₄} {e₅ : HasExt.{u} C₅} {e₆ : HasExt.{u} C₆}
  {E : C₁ ⥤ B ⥤ C₅} {m : B} {F : C₃ ⥤ C₆} {G : C₂ ⥤ C₅} {H : C₄ ⥤ C₆} {T : C₆ ⥤ C₅} {Q : W ⥤ C₅}
  {M₁ N₁ : C₁} {M₂ N₂ : C₂} {M₃ N₃ : C₃} {M₄ N₄ : C₄} {S S₁ : W} {S₂ : C₆} {α : S ⟶ S₁}
  {p₁ : (G.obj N₂ ⟶ (E.obj M₁).obj m) → Prop} {p₂ : (H.obj N₄ ⟶ F.obj M₃) → Prop}
  {p₃ : (Q.obj S ⟶ G.obj M₂) → Prop} {p₄ : (S₂ ⟶ H.obj M₄) → Prop}
  {p₅ : (Q.obj S₁ ⟶ T.obj S₂) → Prop}
  {p₆ : (T.obj (F.obj N₃) ⟶ (E.obj N₁).obj m) → Prop}
  {C₁' C₂' C₃' C₄' C₅' C₆' B' W' : Type v} {c₁' : Category.{u} C₁'} {c₂' : Category.{u} C₂'}
  {c₃' : Category.{u} C₃'} {c₄' : Category.{u} C₄'} {c₅' : Category.{u} C₅'}
  {c₆' : Category.{u} C₆'}
  {b' : Category.{u} B'} {w' : Category.{u} W'} {a₁' : Abelian C₁'} {a₂' : Abelian C₂'}
  {a₃' : Abelian C₃'}
  {a₄' : Abelian C₄'} {a₅' : Abelian C₅'} {a₆' : Abelian C₆'} {e₁' : HasExt.{u} C₁'}
  {e₂' : HasExt.{u} C₂'}
  {e₃' : HasExt.{u} C₃'} {e₄' : HasExt.{u} C₄'} {e₅' : HasExt.{u} C₅'} {e₆' : HasExt.{u} C₆'}
  {E' : C₁' ⥤ B' ⥤ C₅'} {m' : B'} {F' : C₃' ⥤ C₆'} {G' : C₂' ⥤ C₅'} {H' : C₄' ⥤ C₆'}
  {T' : C₆' ⥤ C₅'} {Q' : W' ⥤ C₅'}
  {M₁' N₁' : C₁'} {M₂' N₂' : C₂'} {M₃' N₃' : C₃'} {M₄' N₄' : C₄'} {S' S₁' : W'} {S₂' : C₆'}
  {α' : S' ⟶ S₁'}
  {p₁' : (G'.obj N₂' ⟶ (E'.obj M₁').obj m') → Prop} {p₂' : (H'.obj N₄' ⟶ F'.obj M₃') → Prop}
  {p₃' : (Q'.obj S' ⟶ G'.obj M₂') → Prop} {p₄' : (S₂' ⟶ H'.obj M₄') → Prop}
  {p₅' : (Q'.obj S₁' ⟶ T'.obj S₂') → Prop}
  {p₆' : (T'.obj (F'.obj N₃') ⟶ (E'.obj N₁').obj m') → Prop}
  (h : CompositeData.mk a₁ a₂ a₃ a₄ a₅ a₆ E m F G H T Q α p₁ p₂ p₃ p₄ p₅ p₆ =
    CompositeData.mk a₁' a₂' a₃' a₄' a₅' a₆' E' m' F' G' H' T' Q' α' p₁' p₂' p₃' p₄' p₅' p₆')

include h in
/-- The functor of one variable stays additive. -/
theorem CompositeData.additive_flip_obj (hE : (E.flip.obj m).Additive) :
(E'.flip.obj m').Additive := by
  cases h
  exact hE

/-- **Two composites of classes agree between equal categories.** -/
theorem exists_comparisons_carryClasses [F'.Additive] [G'.Additive] [H'.Additive] [T'.Additive]
    (h₁ : AbelianEnds.mk a₁ M₁ N₁ = AbelianEnds.mk a₁' M₁' N₁')
    (h₂ : AbelianEnds.mk a₂ M₂ N₂ = AbelianEnds.mk a₂' M₂' N₂')
    (h₃ : AbelianEnds.mk a₃ M₃ N₃ = AbelianEnds.mk a₃' M₃' N₃')
    (h₄ : AbelianEnds.mk a₄ M₄ N₄ = AbelianEnds.mk a₄' M₄' N₄')
    (x : ∀ i, Abelian.Ext M₁ N₁ i) (y : ∀ i, Abelian.Ext M₂ N₂ i)
    (x' : ∀ i, Abelian.Ext M₃ N₃ i) (y' : ∀ i, Abelian.Ext M₄ N₄ i)
    [(E.flip.obj m).Additive] [F.Additive] [G.Additive] [H.Additive] [T.Additive]
    [PreservesFiniteLimits (E.flip.obj m)] [PreservesFiniteColimits (E.flip.obj m)]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {θ : G.obj N₂ ⟶ (E.obj M₁).obj m} {θ' : H.obj N₄ ⟶ F.obj M₃}
    {γ : Q.obj S ⟶ G.obj M₂} {γ' : S₂ ⟶ H.obj M₄} {γT : Q.obj S₁ ⟶ T.obj S₂}
    {a : T.obj (F.obj N₃) ⟶ (E.obj N₁).obj m}
    (hθ : p₁ θ) (hθ' : p₂ θ') (hγ : p₃ γ) (hγ' : p₄ γ') (hγT : p₅ γT) (ha : p₆ a)
    (heq : gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap G y) θ))
        (LanglandsSatake.gradedMap (E.flip.obj m) x) =
      gradedPre (Q.map α ≫ γT) (gradedPost (LanglandsSatake.gradedMap T
        (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap H y') θ'))
            (LanglandsSatake.gradedMap F x'))) a)) :
    haveI := CompositeData.additive_flip_obj h ‹_›
    ∃ (_ : PreservesFiniteLimits (E'.flip.obj m')) (_ : PreservesFiniteColimits (E'.flip.obj m'))
      (_ : PreservesFiniteLimits F') (_ : PreservesFiniteColimits F')
      (_ : PreservesFiniteLimits G') (_ : PreservesFiniteColimits G')
      (_ : PreservesFiniteLimits H') (_ : PreservesFiniteColimits H')
      (_ : PreservesFiniteLimits T') (_ : PreservesFiniteColimits T')
      (θ : G'.obj N₂' ⟶ (E'.obj M₁').obj m') (θ' : H'.obj N₄' ⟶ F'.obj M₃')
      (γ : Q'.obj S' ⟶ G'.obj M₂') (γ' : S₂' ⟶ H'.obj M₄') (γT : Q'.obj S₁' ⟶ T'.obj S₂')
      (a : T'.obj (F'.obj N₃') ⟶ (E'.obj N₁').obj m'),
      p₁' θ ∧ p₂' θ' ∧ p₃' γ ∧ p₄' γ' ∧ p₅' γT ∧ p₆' a ∧
        gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap G' (carryClasses h₂ y)) θ))
            (LanglandsSatake.gradedMap (E'.flip.obj m') (carryClasses h₁ x)) =
          gradedPre (Q'.map α' ≫ γT) (gradedPost (LanglandsSatake.gradedMap T'
            (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap H'
                (carryClasses h₄ y')) θ'))
              (LanglandsSatake.gradedMap F' (carryClasses h₃ x')))) a) := by
  cases h
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, θ, θ', γ, γ', γT, a, hθ, hθ', hγ,
    hγ', hγT, ha, heq⟩

/-- **Two composites of classes that agree between equal categories agree.** -/
theorem exists_comparisons_of_carryClasses [F'.Additive] [G'.Additive] [H'.Additive] [T'.Additive]
    (h₁ : AbelianEnds.mk a₁ M₁ N₁ = AbelianEnds.mk a₁' M₁' N₁')
    (h₂ : AbelianEnds.mk a₂ M₂ N₂ = AbelianEnds.mk a₂' M₂' N₂')
    (h₃ : AbelianEnds.mk a₃ M₃ N₃ = AbelianEnds.mk a₃' M₃' N₃')
    (h₄ : AbelianEnds.mk a₄ M₄ N₄ = AbelianEnds.mk a₄' M₄' N₄')
    (x : ∀ i, Abelian.Ext M₁ N₁ i) (y : ∀ i, Abelian.Ext M₂ N₂ i)
    (x' : ∀ i, Abelian.Ext M₃ N₃ i) (y' : ∀ i, Abelian.Ext M₄ N₄ i)
    [(E.flip.obj m).Additive] [F.Additive] [G.Additive] [H.Additive] [T.Additive]
    [PreservesFiniteLimits (E.flip.obj m)] [PreservesFiniteColimits (E.flip.obj m)]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (hex : haveI := CompositeData.additive_flip_obj h ‹_›
      ∃ (_ : PreservesFiniteLimits (E'.flip.obj m')) (_ : PreservesFiniteColimits (E'.flip.obj m'))
        (_ : PreservesFiniteLimits F') (_ : PreservesFiniteColimits F')
        (_ : PreservesFiniteLimits G') (_ : PreservesFiniteColimits G')
        (_ : PreservesFiniteLimits H') (_ : PreservesFiniteColimits H')
        (_ : PreservesFiniteLimits T') (_ : PreservesFiniteColimits T')
        (θ : G'.obj N₂' ⟶ (E'.obj M₁').obj m') (θ' : H'.obj N₄' ⟶ F'.obj M₃')
        (γ : Q'.obj S' ⟶ G'.obj M₂') (γ' : S₂' ⟶ H'.obj M₄') (γT : Q'.obj S₁' ⟶ T'.obj S₂')
        (a : T'.obj (F'.obj N₃') ⟶ (E'.obj N₁').obj m'),
        p₁' θ ∧ p₂' θ' ∧ p₃' γ ∧ p₄' γ' ∧ p₅' γT ∧ p₆' a ∧
          gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap G' (carryClasses h₂ y)) θ))
              (LanglandsSatake.gradedMap (E'.flip.obj m') (carryClasses h₁ x)) =
            gradedPre (Q'.map α' ≫ γT) (gradedPost (LanglandsSatake.gradedMap T'
              (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap H'
                  (carryClasses h₄ y')) θ'))
                (LanglandsSatake.gradedMap F' (carryClasses h₃ x')))) a)) :
    ∃ (θ : G.obj N₂ ⟶ (E.obj M₁).obj m) (θ' : H.obj N₄ ⟶ F.obj M₃)
      (γ : Q.obj S ⟶ G.obj M₂) (γ' : S₂ ⟶ H.obj M₄) (γT : Q.obj S₁ ⟶ T.obj S₂)
      (a : T.obj (F.obj N₃) ⟶ (E.obj N₁).obj m),
      p₁ θ ∧ p₂ θ' ∧ p₃ γ ∧ p₄ γ' ∧ p₅ γT ∧ p₆ a ∧
        gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap G y) θ))
            (LanglandsSatake.gradedMap (E.flip.obj m) x) =
          gradedPre (Q.map α ≫ γT) (gradedPost (LanglandsSatake.gradedMap T
            (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap H y') θ'))
                (LanglandsSatake.gradedMap F x'))) a) := by
  cases h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, r⟩ := hex
  exact r

end Composites

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

section Associated

variable {ext : ∀ X Y : Over (Spec (CommRingCat.of k)),
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
  [∀ X Y (M : SheafOfModules.{u} (differentialOperatorSheaf X)), ((ext X Y).obj M).Additive]
  [∀ X Y (N : SheafOfModules.{u} (differentialOperatorSheaf Y)), ((ext X Y).flip.obj N).Additive]
  {pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N)}
  {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom]
  [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  [PreservesFiniteLimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteColimits ((ext (P ⨯ Q) R).flip.obj MR)]
  [PreservesFiniteLimits ((ext P (Q ⨯ R)).obj MP)]
  [PreservesFiniteColimits ((ext P (Q ⨯ R)).obj MP)]
  {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
  {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
  {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i}
  {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
  {α : MW ⟶ MW'}

/-- **Associated pairings from given comparisons** along maps equal to those of the threefold
product. -/
theorem isAssociatedPairings_of_comparisons {g : (P ⨯ Q) ⨯ R ⟶ U ⨯ R}
    {g' : P ⨯ (Q ⨯ R) ⟶ P ⨯ V} {t : (P ⨯ Q) ⨯ R ⟶ P ⨯ (Q ⨯ R)}
    (hg : g = prod.map μPQ (𝟙 R)) (hg' : g' = prod.map (𝟙 P) μQR)
    (ht : t = (prod.associator P Q R).hom)
    [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
    [PreservesFiniteLimits (modulePullback g')] [PreservesFiniteColimits (modulePullback g')]
    [PreservesFiniteLimits (modulePullback t)] [PreservesFiniteColimits (modulePullback t)]
    {hgt : t ≫ g' ≫ μPV = g ≫ μUR}
    {θ : (modulePullback g).obj (((ext U R).obj MU).obj MR) ⟶
      ((ext (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU)}
    {θ' : (modulePullback g').obj (((ext P V).obj MP).obj MV) ⟶
      ((ext P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV)}
    {γ : (modulePullback (g ≫ μUR)).obj MW ⟶
      (modulePullback g).obj ((modulePullback μUR).obj MW)}
    {γ' : (modulePullback (g' ≫ μPV)).obj MW' ⟶
      (modulePullback g').obj ((modulePullback μPV).obj MW')}
    {γT : (modulePullback (g ≫ μUR)).obj MW' ⟶
      (modulePullback t).obj ((modulePullback (g' ≫ μPV)).obj MW')}
    {a : (modulePullback t).obj (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR)) ⟶
      ((ext (P ⨯ Q) R).flip.obj MR).obj (((ext P Q).obj MP).obj MQ)}
    (hθ : IsPairingPullback g (pair U R MU MR) (pair (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
      (fun _ => transferUnitOn μPQ MU le_rfl)
      (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ)
    (hθ' : IsPairingPullback g' (pair P V MP MV)
      (pair P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
      (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn μQR MV le_rfl) θ')
    (hγ : IsPullbackComposition (rfl : g ≫ μUR = _) MW γ)
    (hγ' : IsPullbackComposition (rfl : g' ≫ μPV = _) MW' γ')
    (hγT : IsPullbackComposition hgt MW' γT)
    (ha : IsPairingAssociator t (pair P Q MP MQ)
      (pair (P ⨯ Q) R (((ext P Q).obj MP).obj MQ) MR) (pair Q R MQ MR)
      (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) a)
    (h : gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap (modulePullback g) y) θ))
        (LanglandsSatake.gradedMap ((ext (P ⨯ Q) R).flip.obj MR) x) =
      gradedPre ((modulePullback (g ≫ μUR)).map α ≫ γT)
        (gradedPost (LanglandsSatake.gradedMap (modulePullback t)
          (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap (modulePullback g') y')
              θ'))
            (LanglandsSatake.gradedMap ((ext P (Q ⨯ R)).obj MP) x'))) a)) :
    IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α := by
  subst hg hg' ht
  refine exists_comparisons_carryClasses ?_ ?_ ?_ ?_ ?_ x y x' y' hθ hθ' hγ hγ' hγT ha h
  all_goals rfl

/-- **The comparisons of associated pairings**, and the equation of the two composites. -/
theorem exists_comparisons_of_isAssociatedPairings
    [PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R)))]
    [PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R)))]
    [PreservesFiniteLimits (modulePullback (prod.map (𝟙 P) μQR))]
    [PreservesFiniteColimits (modulePullback (prod.map (𝟙 P) μQR))]
    [PreservesFiniteLimits (modulePullback (prod.associator P Q R).hom)]
    [PreservesFiniteColimits (modulePullback (prod.associator P Q R).hom)]
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α) :
    ∃ (θ : (modulePullback (prod.map μPQ (𝟙 R))).obj (((ext U R).obj MU).obj MR) ⟶
        ((ext (P ⨯ Q) R).obj ((modulePullback μPQ).obj MU)).obj MR)
      (θ' : (modulePullback (prod.map (𝟙 P) μQR)).obj (((ext P V).obj MP).obj MV) ⟶
        ((ext P (Q ⨯ R)).obj MP).obj ((modulePullback μQR).obj MV))
      (γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
        (modulePullback (prod.map μPQ (𝟙 R))).obj ((modulePullback μUR).obj MW))
      (γ' : (modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW' ⟶
        (modulePullback (prod.map (𝟙 P) μQR)).obj ((modulePullback μPV).obj MW'))
      (γT : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW' ⟶
        (modulePullback (prod.associator P Q R).hom).obj
          ((modulePullback (prod.map (𝟙 P) μQR ≫ μPV)).obj MW'))
      (a : (modulePullback (prod.associator P Q R).hom).obj
          (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR)) ⟶
        ((ext (P ⨯ Q) R).obj (((ext P Q).obj MP).obj MQ)).obj MR),
      IsPairingPullback (prod.map μPQ (𝟙 R)) (pair U R MU MR)
        (pair (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
        (fun _ => transferUnitOn μPQ MU le_rfl)
        (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ ∧
      IsPairingPullback (prod.map (𝟙 P) μQR) (pair P V MP MV)
        (pair P (Q ⨯ R) MP ((modulePullback μQR).obj MV))
        (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn μQR MV le_rfl) θ' ∧
      IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW γ ∧
      IsPullbackComposition (rfl : prod.map (𝟙 P) μQR ≫ μPV = _) MW' γ' ∧
      IsPullbackComposition hμ MW' γT ∧
      IsPairingAssociator (prod.associator P Q R).hom (pair P Q MP MQ)
        (pair (P ⨯ Q) R (((ext P Q).obj MP).obj MQ) MR) (pair Q R MQ MR)
        (pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)) a ∧
      gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap
          (modulePullback (prod.map μPQ (𝟙 R))) y) θ))
          (LanglandsSatake.gradedMap ((ext (P ⨯ Q) R).flip.obj MR) x) =
        gradedPre ((modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).map α ≫ γT)
          (gradedPost (LanglandsSatake.gradedMap (modulePullback (prod.associator P Q R).hom)
            (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap
              (modulePullback (prod.map (𝟙 P) μQR)) y') θ'))
                (LanglandsSatake.gradedMap ((ext P (Q ⨯ R)).obj MP) x'))) a) := by
  refine exists_comparisons_of_carryClasses ?_ ?_ ?_ ?_ ?_ x y x' y' h
  all_goals rfl

end Associated

variable [CharZero k] {X Y Z X' Y' : Over (Spec (CommRingCat.of k))}
  [Smooth X'.hom] [Smooth Y'.hom] {p : Z ⟶ X} {q : Z ⟶ Y}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' M'' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  {N' N'' : SheafOfModules.{u} (differentialOperatorSheaf Y')}

/-- **A comparison of pairings followed by maps of the factors.** -/
theorem IsPairingPullback.comp_externalProduct_map {F : X' ⨯ Y' ⟶ Z} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {φ : DModulePairing p q M N E}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {u' : ∀ U : X.left.Opens, DSections M U →+ DSections M'' (a.left ⁻¹ᵁ U)}
    {v' : ∀ V : Y.left.Opens, DSections N V →+ DSections N'' (b.left ⁻¹ᵁ V)}
    {θ : transferPullback F E ⟶ ((externalProduct X' Y').obj M').obj N'}
    (hθ : IsPairingPullback F φ (externalPairing X' Y' M' N') u v θ) (f : M' ⟶ M'') (g : N' ⟶ N'')
    (hu : ∀ U m, f.val.app (op (a.left ⁻¹ᵁ U)) (u U m) = u' U m)
    (hv : ∀ V n, g.val.app (op (b.left ⁻¹ᵁ V)) (v V n) = v' V n) :
    IsPairingPullback F φ (externalPairing X' Y' M'' N'') u' v'
      (θ ≫ ((externalProduct X' Y').map f).app N' ≫ ((externalProduct X' Y').obj M'').map g) := by
  intro W U V m n hW hW'
  refine (congrArg ((((externalProduct X' Y').map f).app N' ≫
    ((externalProduct X' Y').obj M'').map g).val.app (op W)) (hθ W U V m n hW hW')).trans ?_
  refine (PresheafOfModules.naturality_apply _ (homOfLE hW').op _).trans ?_
  exact congrArg (fun z => restrictDSection (((externalProduct X' Y').obj M'').obj N'') hW' z)
    ((externalProduct_map_externalPairing f g _ _ _ _).trans
      (congrArg₂ (fun s t => (externalPairing X' Y' M'' N'').app _ _ s t) (hu U m) (hv V n)))

end SatakePackage.LanglandsSatake

end

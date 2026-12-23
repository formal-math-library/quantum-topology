import Canon.Lemmas.LanglandsSatake.Convolution.MemberFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.AssociatedOfComparisons
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphClassCategory
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothAssociatorSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSquare

/-!
# Associated families of the system of smooth spaces

Families of classes on smooth spaces whose composites along the two bracketings of a threefold
product agree in the system are associated pairings over the field, by the values of the
comparisons of the system on sections.

## Main results

* `LanglandsSatake.areAssociated_memberFamily`, `LanglandsSatake.isAssociatedPairings_of_classes`

## Implementation notes

The categories of modules on a product of spaces of the system and on the product over the field
are equal by definition but spelled differently. Families are moved between the spellings by
`LanglandsSatake.carryClasses`, along equations of constructor applications, so that the two
spellings of `HasExt` are never compared by unfolding. For the same reason composites of maps of
the system stand in definitions of their own.
-/

noncomputable section

universe w v u t v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  Opposite

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Carried

variable {C D : Type t} {c : Category.{v} C} {d : Category.{v} D} {a : Abelian C} {b : Abelian D}
  {e : HasExt.{v} C} {e' : HasExt.{v} D} {M N : C} {M' N' : D}

/-- A carried family is the family. -/
theorem carryClasses_heq (h : AbelianEnds.mk a M N = AbelianEnds.mk b M' N')
    (x : ∀ i, Ext M N i) : @carryClasses C D c d a b e e' M N M' N' h x ≍ x := by
  cases h
  rfl

/-- The family equal to a family in another spelling is the carried one. -/
theorem carryClasses_eq_of_heq {x : ∀ i, Ext M N i} {x' : ∀ i, Ext M' N' i} (hx : x ≍ x')
    (h : AbelianEnds.mk a M N = AbelianEnds.mk b M' N') : carryClasses h x = x' := by
  cases h
  exact eq_of_heq hx

end Carried

section Exists

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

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
  {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
  {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
  {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i}
  {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
  {α : MW ⟶ MW'}

/-- Associated pairings from comparisons on products given up to equality. -/
private theorem isAssociatedPairings_of_exists {PQ QR : Over (Spec (CommRingCat.of k))}
    [Smooth PQ.hom] [Smooth QR.hom] {p₁ : PQ ⟶ P} {q₁ : PQ ⟶ Q} {p₂ : QR ⟶ Q} {q₂ : QR ⟶ R}
    {m : PQ ⟶ U} {n : QR ⟶ V} {g : PQ ⨯ R ⟶ U ⨯ R} {g' : P ⨯ QR ⟶ P ⨯ V}
    {t : PQ ⨯ R ⟶ P ⨯ QR} (hPQ : PQ = (P ⨯ Q)) (hQR : QR = (Q ⨯ R))
    (hp₁ : p₁ ≍ (prod.fst : P ⨯ Q ⟶ P)) (hq₁ : q₁ ≍ (prod.snd : P ⨯ Q ⟶ Q))
    (hp₂ : p₂ ≍ (prod.fst : Q ⨯ R ⟶ Q)) (hq₂ : q₂ ≍ (prod.snd : Q ⨯ R ⟶ R))
    (hm : m ≍ μPQ) (hn : n ≍ μQR)
    (hg : g ≍ prod.map μPQ (𝟙 R)) (hg' : g' ≍ prod.map (𝟙 P) μQR)
    (ht : t ≍ (prod.associator P Q R).hom) {hgt : t ≫ g' ≫ μPV = g ≫ μUR}
    {X₁ X₂ : SheafOfModules.{u} (differentialOperatorSheaf PQ)}
    {X₃ X₄ : SheafOfModules.{u} (differentialOperatorSheaf QR)}
    (hX₁ : X₁ ≍ (modulePullback μPQ).obj MU) (hX₂ : X₂ ≍ ((ext P Q).obj MP).obj MQ)
    (hX₃ : X₃ ≍ (modulePullback μQR).obj MV) (hX₄ : X₄ ≍ ((ext Q R).obj MQ).obj MR)
    {u₁ : ∀ O : U.left.Opens, DSections MU O →+ DSections X₁ (m.left ⁻¹ᵁ O)}
    {u₃ : ∀ O : V.left.Opens, DSections MV O →+ DSections X₃ (n.left ⁻¹ᵁ O)}
    {φ₂ : DModulePairing p₁ q₁ MP MQ X₂} {φ₄ : DModulePairing p₂ q₂ MQ MR X₄}
    (hu₁ : u₁ ≍ fun O : U.left.Opens => transferUnitOn μPQ MU (le_rfl : μPQ.left ⁻¹ᵁ O ≤ _))
    (hu₃ : u₃ ≍ fun O : V.left.Opens => transferUnitOn μQR MV (le_rfl : μQR.left ⁻¹ᵁ O ≤ _))
    (hφ₂ : φ₂ ≍ pair P Q MP MQ) (hφ₄ : φ₄ ≍ pair Q R MQ MR)
    {z : ∀ i, Abelian.Ext X₁ X₂ i} {z' : ∀ i, Abelian.Ext X₃ X₄ i} (hz : z ≍ x) (hz' : z' ≍ x')
    (h : ∃ (_ : PreservesFiniteLimits ((ext PQ R).flip.obj MR))
      (_ : PreservesFiniteColimits ((ext PQ R).flip.obj MR))
      (_ : PreservesFiniteLimits ((ext P QR).obj MP))
      (_ : PreservesFiniteColimits ((ext P QR).obj MP))
      (_ : PreservesFiniteLimits (modulePullback g))
      (_ : PreservesFiniteColimits (modulePullback g))
      (_ : PreservesFiniteLimits (modulePullback g'))
      (_ : PreservesFiniteColimits (modulePullback g'))
      (_ : PreservesFiniteLimits (modulePullback t))
      (_ : PreservesFiniteColimits (modulePullback t))
      (θ : (modulePullback g).obj (((ext U R).obj MU).obj MR) ⟶ ((ext PQ R).obj X₁).obj MR)
      (θ' : (modulePullback g').obj (((ext P V).obj MP).obj MV) ⟶ ((ext P QR).obj MP).obj X₃)
      (γ : (modulePullback (g ≫ μUR)).obj MW ⟶
        (modulePullback g).obj ((modulePullback μUR).obj MW))
      (γ' : (modulePullback (g' ≫ μPV)).obj MW' ⟶
        (modulePullback g').obj ((modulePullback μPV).obj MW'))
      (γT : (modulePullback (g ≫ μUR)).obj MW' ⟶
        (modulePullback t).obj ((modulePullback (g' ≫ μPV)).obj MW'))
      (a : (modulePullback t).obj (((ext P QR).obj MP).obj X₄) ⟶ ((ext PQ R).obj X₂).obj MR),
      IsPairingPullback g (pair U R MU MR) (pair PQ R X₁ MR) u₁
        (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ ∧
      IsPairingPullback g' (pair P V MP MV) (pair P QR MP X₃)
        (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O)) u₃ θ' ∧
      IsPullbackComposition (rfl : g ≫ μUR = _) MW γ ∧
      IsPullbackComposition (rfl : g' ≫ μPV = _) MW' γ' ∧
      IsPullbackComposition hgt MW' γT ∧
      IsPairingAssociator t φ₂ (pair PQ R X₂ MR) φ₄ (pair P QR MP X₄) a ∧
      gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap (modulePullback g) y) θ))
          (LanglandsSatake.gradedMap ((ext PQ R).flip.obj MR) z) =
        gradedPre ((modulePullback (g ≫ μUR)).map α ≫ γT)
          (gradedPost (LanglandsSatake.gradedMap (modulePullback t)
            (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap (modulePullback g') y')
                θ'))
              (LanglandsSatake.gradedMap ((ext P QR).obj MP) z'))) a)) :
    IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α := by
  subst hPQ hQR
  obtain rfl := eq_of_heq hp₁
  obtain rfl := eq_of_heq hq₁
  obtain rfl := eq_of_heq hp₂
  obtain rfl := eq_of_heq hq₂
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hn
  obtain rfl := eq_of_heq hX₁
  obtain rfl := eq_of_heq hX₂
  obtain rfl := eq_of_heq hX₃
  obtain rfl := eq_of_heq hX₄
  subst hu₁ hu₃ hφ₂ hφ₄ hz hz'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, θ, θ', γ, γ', γT, a, hθ, hθ', hγ, hγ', hγT, ha, h⟩ := h
  exact isAssociatedPairings_of_comparisons (eq_of_heq hg) (eq_of_heq hg') (eq_of_heq ht) hθ hθ'
    hγ hγ' hγT ha h

end Exists

section Maps

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B ⥤ C)

/-- A map to a value of a bifunctor followed by a map of the second variable. -/
def compObjMap {Z : C} {a : A} {b b' : B} (θ : Z ⟶ (F.obj a).obj b) (β : b ⟶ b') :
    Z ⟶ (F.obj a).obj b' :=
  θ ≫ (F.obj a).map β

/-- A map to a value of a bifunctor followed by a map of the first variable. -/
def compMapApp {Z : C} {a a' : A} {b : B} (θ : Z ⟶ (F.obj a).obj b) (β : a ⟶ a') :
    Z ⟶ (F.obj a').obj b :=
  θ ≫ (F.map β).app b

end Maps

/-- The composites of two pairs of families along the two bracketings agree along a map. -/
def AreAssociated {V : Type t} [Category.{v} V] {M : V → Type (u + 1)}
    [∀ P, Category.{u} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]
    [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
    (N : AssociatorSystem E) {P Q R U T W : V} (μPQ : (E.tensor.obj P).obj Q ⟶ U)
    (μUR : (E.tensor.obj U).obj R ⟶ W) (μQR : (E.tensor.obj Q).obj R ⟶ T)
    (μPT : (E.tensor.obj P).obj T ⟶ W)
    (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPT = E.tmap μPQ (𝟙 R) ≫ μUR)
    {MP : M P} {MQ : M Q} {MR : M R} {MU : M U} {MT : M T} {MW MW' : M W}
    (x : ∀ i, Abelian.Ext ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) i)
    (y : ∀ i, Abelian.Ext ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) i)
    (x' : ∀ i, Abelian.Ext ((Φ.pull μQR).obj MT) (((E.ext Q R).obj MQ).obj MR) i)
    (y' : ∀ i, Abelian.Ext ((Φ.pull μPT).obj MW') (((E.ext P T).obj MP).obj MT) i)
    (α : MW ⟶ MW') : Prop :=
  gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app _)
      (gradedPost (LanglandsSatake.gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y)
          ((E.thetaLeft μPQ MR).app _)))
      (LanglandsSatake.gradedMap ((E.ext _ R).flip.obj MR) x) =
    gradedPre ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).map α ≫
        (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPT) _ hμ).app _)
      (gradedPost (LanglandsSatake.gradedMap (Φ.pull (N.assocV P Q R))
        (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).app _)
          (gradedPost (LanglandsSatake.gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y')
              ((E.thetaRight μQR MP).app _)))
          (LanglandsSatake.gradedMap ((E.ext P _).obj MP) x')))
        (N.assocM _ _ _))

set_option maxHeartbeats 1600000 in
-- eighteen arguments of two spellings are unified
/-- Associated families in another spelling of the categories. -/
theorem AreAssociated.exists_comparisons {V : Type t} [Category.{v} V] {M : V → Type (u + 1)}
    [∀ P, Category.{u} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{u} (M P)]
    [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
    {N : AssociatorSystem E} {P Q R U T W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
    {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ T}
    {μPT : (E.tensor.obj P).obj T ⟶ W}
    {hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPT = E.tmap μPQ (𝟙 R) ≫ μUR}
    {MP : M P} {MQ : M Q} {MR : M R} {MU : M U} {MT : M T} {MW MW' : M W}
    {x : ∀ i, Abelian.Ext ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) i}
    {y : ∀ i, Abelian.Ext ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) i}
    {x' : ∀ i, Abelian.Ext ((Φ.pull μQR).obj MT) (((E.ext Q R).obj MQ).obj MR) i}
    {y' : ∀ i, Abelian.Ext ((Φ.pull μPT).obj MW') (((E.ext P T).obj MP).obj MT) i}
    {α : MW ⟶ MW'} (h : AreAssociated N μPQ μUR μQR μPT hμ x y x' y' α)
    {C₁' C₂' C₃' C₄' C₅' C₆' B' W' : Type (u + 1)} {c₁' : Category.{u} C₁'}
    {c₂' : Category.{u} C₂'} {c₃' : Category.{u} C₃'} {c₄' : Category.{u} C₄'}
    {c₅' : Category.{u} C₅'} {c₆' : Category.{u} C₆'} {b' : Category.{u} B'} {w' : Category.{u} W'}
    {a₁' : Abelian C₁'} {a₂' : Abelian C₂'} {a₃' : Abelian C₃'} {a₄' : Abelian C₄'}
    {a₅' : Abelian C₅'} {a₆' : Abelian C₆'} {e₁' : HasExt.{u} C₁'} {e₂' : HasExt.{u} C₂'}
    {e₃' : HasExt.{u} C₃'} {e₄' : HasExt.{u} C₄'} {e₅' : HasExt.{u} C₅'} {e₆' : HasExt.{u} C₆'}
    {E' : C₁' ⥤ B' ⥤ C₅'} {m' : B'} {F' : C₃' ⥤ C₆'} {G' : C₂' ⥤ C₅'} {H' : C₄' ⥤ C₆'}
    {T' : C₆' ⥤ C₅'} {Q' : W' ⥤ C₅'}
    {M₁' N₁' : C₁'} {M₂' N₂' : C₂'} {M₃' N₃' : C₃'} {M₄' N₄' : C₄'} {S' S₁' : W'} {S₂' : C₆'}
    {α' : S' ⟶ S₁'}
    {p₁ : ((Φ.pull (E.tmap μPQ (𝟙 R))).obj (((E.ext U R).obj MU).obj MR) ⟶
      ((E.ext _ R).obj ((Φ.pull μPQ).obj MU)).obj MR) → Prop}
    {p₂ : ((Φ.pull (E.tmap (𝟙 P) μQR)).obj (((E.ext P T).obj MP).obj MT) ⟶
      ((E.ext P _).obj MP).obj ((Φ.pull μQR).obj MT)) → Prop}
    {p₃ : ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
      (Φ.pull (E.tmap μPQ (𝟙 R))).obj ((Φ.pull μUR).obj MW)) → Prop}
    {p₄ : ((Φ.pull (E.tmap (𝟙 P) μQR ≫ μPT)).obj MW' ⟶
      (Φ.pull (E.tmap (𝟙 P) μQR)).obj ((Φ.pull μPT).obj MW')) → Prop}
    {p₅ : ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).obj MW' ⟶
      (Φ.pull (N.assocV P Q R)).obj ((Φ.pull (E.tmap (𝟙 P) μQR ≫ μPT)).obj MW')) → Prop}
    {p₆ : ((Φ.pull (N.assocV P Q R)).obj (((E.ext P _).obj MP).obj (((E.ext Q R).obj MQ).obj MR)) ⟶
      ((E.ext _ R).obj (((E.ext P Q).obj MP).obj MQ)).obj MR) → Prop}
    {p₁' : (G'.obj N₂' ⟶ (E'.obj M₁').obj m') → Prop} {p₂' : (H'.obj N₄' ⟶ F'.obj M₃') → Prop}
    {p₃' : (Q'.obj S' ⟶ G'.obj M₂') → Prop} {p₄' : (S₂' ⟶ H'.obj M₄') → Prop}
    {p₅' : (Q'.obj S₁' ⟶ T'.obj S₂') → Prop}
    {p₆' : (T'.obj (F'.obj N₃') ⟶ (E'.obj N₁').obj m') → Prop}
    (hc : CompositeData.mk inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance (E.ext _ R) MR ((E.ext P _).obj MP) (Φ.pull (E.tmap μPQ (𝟙 R)))
      (Φ.pull (E.tmap (𝟙 P) μQR)) (Φ.pull (N.assocV P Q R)) (Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)) α
      p₁ p₂ p₃ p₄ p₅ p₆ =
      CompositeData.mk a₁' a₂' a₃' a₄' a₅' a₆' E' m' F' G' H' T' Q' α' p₁' p₂' p₃' p₄' p₅' p₆')
    (h₁ : AbelianEnds.mk inferInstance ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) =
      AbelianEnds.mk a₁' M₁' N₁')
    (h₂ : AbelianEnds.mk inferInstance ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) =
      AbelianEnds.mk a₂' M₂' N₂')
    (h₃ : AbelianEnds.mk inferInstance ((Φ.pull μQR).obj MT) (((E.ext Q R).obj MQ).obj MR) =
      AbelianEnds.mk a₃' M₃' N₃')
    (h₄ : AbelianEnds.mk inferInstance ((Φ.pull μPT).obj MW') (((E.ext P T).obj MP).obj MT) =
      AbelianEnds.mk a₄' M₄' N₄')
    [F'.Additive] [G'.Additive] [H'.Additive] [T'.Additive] [(E'.flip.obj m').Additive]
    (hθ : p₁ (compObjMap (E.ext _ R) (E.theta μPQ (𝟙 R) MU MR) ((Φ.idMap R).app MR)))
    (hθ' : p₂ (compMapApp (E.ext P _) (E.theta (𝟙 P) μQR MP MT) ((Φ.idMap P).app MP)))
    (hγ : p₃ ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW))
    (hγ' : p₄ ((Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).app MW'))
    (hγT : p₅ ((Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPT) _ hμ).app MW'))
    (ha : p₆ (N.assocM MP MQ MR)) :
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
              (LanglandsSatake.gradedMap F' (carryClasses h₃ x')))) a) :=
  exists_comparisons_carryClasses hc h₁ h₂ h₃ h₄ x y x' y'
    (θ := compObjMap (E.ext _ R) (E.theta μPQ (𝟙 R) MU MR) ((Φ.idMap R).app MR))
    (θ' := compMapApp (E.ext P _) (E.theta (𝟙 P) μQR MP MT) ((Φ.idMap P).app MP))
    (γ := (Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app MW)
    (γ' := (Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).app MW')
    (γT := (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPT) _ hμ).app MW')
    (a := N.assocM MP MQ MR) hθ hθ' hγ hγ' hγT ha h

section Members

variable {V : Type v} [Category.{v₁} V] {M : V → Type (u + 1)} [∀ P, Category.{u} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{u} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)
  {S : ℕ → ℕ → Type u₁} [∀ a b, Category.{v₂} (S a b)] (O : ℕ → ℕ → V)
  (L : ∀ a b, S a b ⥤ M (O a b))
  (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
  (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
    Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
      (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))
  (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
  (hpost : AssociatorSystem.IsPostStable E O L μ K)
  {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}
  {C : Type u₂} [Category.{w} C] {R : Window.Realisation U.product C} (T : R.Closure)
  {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
  (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h) {A B D : C} {a b c d : ℕ}

/-- The families of the products of objects in a closure are associated along the associator. -/
theorem areAssociated_memberFamily (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c)
    (hA : c + R.gap A ≤ d)
    (hμ : N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d) :
    AreAssociated N (μ b c d) (μ a b d) (μ a b c) (μ a c d) hμ
      (N.memberFamily O L μ K hpent hpre hpost T η hB hA)
      (N.memberFamily O L μ K hpent hpre hpost T η hD (T.gap_obj_le hB hA))
      (N.memberFamily O L μ K hpent hpre hpost T η hD hB)
      (N.memberFamily O L μ K hpent hpre hpost T η (T.gap_obj_le hD hB) hA)
      ((L a d).map ((L' (Window.Realisation.Closure.le_of_gap_le_gap hD (T.gap_obj_le hB hA))).map
            (X := ⟨_, T.lev_obj_le_sub hD (T.gap_obj_le hB hA)⟩)
            (Y := ⟨_, T.lev_obj_le_sub (T.gap_obj_le hD hB) hA⟩)
            (ObjectProperty.homMk (T.associator A B D).hom))) :=
  N.gradedComp_memberFamily_eq O L μ K hpent hpre hpost T η hD hB hA hμ

end Members

attribute [local instance] SheafOfModules.hasExt

attribute [local instance 10000] hasExt_modules hasSheafify_smooth wEqualsLocallyBijective_smooth

section Compare

variable {k : Type u} [Field k] [CharZero k] {X Y Z X' Y' : Over (Spec (CommRingCat.of k))}
  [Smooth X'.hom] [Smooth Y'.hom] {p : Z ⟶ X} {q : Z ⟶ Y}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' M'' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  {N' N'' : SheafOfModules.{u} (differentialOperatorSheaf Y')}

/-- A comparison of pairings followed by a map of the second factor. -/
private theorem comp_obj_map {F : X' ⨯ Y' ⟶ Z} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {φ : DModulePairing p q M N E}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {v' : ∀ V : Y.left.Opens, DSections N V →+ DSections N'' (b.left ⁻¹ᵁ V)}
    {θ : transferPullback F E ⟶ ((externalProduct X' Y').obj M').obj N'}
    (hθ : IsPairingPullback F φ (externalPairing X' Y' M' N') u v θ) (g : N' ⟶ N'')
    (hv : ∀ V n, g.val.app (op (b.left ⁻¹ᵁ V)) (v V n) = v' V n) :
    IsPairingPullback F φ (externalPairing X' Y' M' N'') u v'
      (compObjMap (externalProduct X' Y') θ g) := by
  have h := hθ.comp_externalProduct_map (u' := u) (𝟙 _) g (fun _ _ => rfl) hv
  rwa [(externalProduct X' Y').map_id, NatTrans.id_app, Category.id_comp] at h

/-- A comparison of pairings followed by a map of the first factor. -/
private theorem comp_map_app {F : X' ⨯ Y' ⟶ Z} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {φ : DModulePairing p q M N E}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {u' : ∀ U : X.left.Opens, DSections M U →+ DSections M'' (a.left ⁻¹ᵁ U)}
    {θ : transferPullback F E ⟶ ((externalProduct X' Y').obj M').obj N'}
    (hθ : IsPairingPullback F φ (externalPairing X' Y' M' N') u v θ) (f : M' ⟶ M'')
    (hu : ∀ U m, f.val.app (op (a.left ⁻¹ᵁ U)) (u U m) = u' U m) :
    IsPairingPullback F φ (externalPairing X' Y' M'' N') u' v
      (compMapApp (externalProduct X' Y') θ f) := by
  have h := hθ.comp_externalProduct_map (v' := v) f (𝟙 _) hu (fun _ _ => rfl)
  rwa [((externalProduct X' Y').obj _).map_id, Category.comp_id] at h

end Compare

variable {k : Type u} [Field k] [CharZero k] {P U Q W : SmoothSpace k}

/-- The comparison of the system on sections, in the words of the system. -/
private theorem isPairingPullback_theta' (f : P ⟶ U) (g : Q ⟶ W) (A : U.Modules) (B : W.Modules) :
    IsPairingPullback ((smoothExternalSystem k).tmap f g).map
      (externalPairing U.toOver W.toOver A B)
      (externalPairing P.toOver Q.toOver (((smoothPullbackSystem k).pull f).obj A)
        (((smoothPullbackSystem k).pull g).obj B))
      (fun _ => transferUnitOn f.map A le_rfl) (fun _ => transferUnitOn g.map B le_rfl)
      ((smoothExternalSystem k).theta f g A B) :=
  isPairingPullback_theta f g A B

/-- The comparison along `f × 1` carries `m ⊠ n` to `(1 ⊗ m) ⊠ n`. -/
private theorem isPairingPullback_left (f : P ⟶ U) (A : U.Modules) (B : Q.Modules)
    {β : ((smoothPullbackSystem k).pull (𝟙 Q)).obj B ⟶ B}
    (hβ : β = ((smoothPullbackSystem k).idMap Q).app B) :
    IsPairingPullback ((smoothExternalSystem k).tmap f (𝟙 Q)).map
      (externalPairing U.toOver Q.toOver A B)
      (externalPairing P.toOver Q.toOver (((smoothPullbackSystem k).pull f).obj A) B)
      (fun _ => transferUnitOn f.map A le_rfl)
      (fun O => restrictDSection B
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O))
      (compObjMap (externalProduct P.toOver Q.toOver) ((smoothExternalSystem k).theta f (𝟙 Q) A B)
        β) := by
  subst hβ
  exact comp_obj_map (isPairingPullback_theta' f (𝟙 Q) A B) _
    (fun _ n => idMap_app_transferUnitOn Q B le_rfl n)

/-- The comparison along `1 × f` carries `m ⊠ n` to `m ⊠ (1 ⊗ n)`. -/
private theorem isPairingPullback_right (f : P ⟶ U) (A : Q.Modules) (B : U.Modules)
    {β : ((smoothPullbackSystem k).pull (𝟙 Q)).obj A ⟶ A}
    (hβ : β = ((smoothPullbackSystem k).idMap Q).app A) :
    IsPairingPullback ((smoothExternalSystem k).tmap (𝟙 Q) f).map
      (externalPairing Q.toOver U.toOver A B)
      (externalPairing Q.toOver P.toOver A (((smoothPullbackSystem k).pull f).obj B))
      (fun O => restrictDSection A
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn f.map B le_rfl)
      (compMapApp (externalProduct Q.toOver P.toOver) ((smoothExternalSystem k).theta (𝟙 Q) f A B)
        β) := by
  subst hβ
  exact comp_map_app (isPairingPullback_theta' (𝟙 Q) f A B) _
    (fun _ n => idMap_app_transferUnitOn Q A le_rfl n)

/-- **Associated families of the system are associated pairings.** -/
theorem isAssociatedPairings_of_classes {P Q R U V W : SmoothSpace k}
    {p q r u v w : Over (Spec (CommRingCat.of k))}
    [Smooth p.hom] [Smooth q.hom] [Smooth r.hom] [Smooth u.hom] [Smooth v.hom]
    [Smooth (p ⨯ q).hom] [Smooth (q ⨯ r).hom]
    {μPQ : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ U}
    {μUR : ((smoothExternalSystem k).tensor.obj U).obj R ⟶ W}
    {μQR : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ V}
    {μPV : ((smoothExternalSystem k).tensor.obj P).obj V ⟶ W}
    (hμ : (smoothAssociatorSystem k).assocV P Q R ≫
        (smoothExternalSystem k).tmap (𝟙 P) μQR ≫ μPV =
      (smoothExternalSystem k).tmap μPQ (𝟙 R) ≫ μUR)
    {m₁ : p ⨯ q ⟶ u} {m₂ : u ⨯ r ⟶ w} {m₃ : q ⨯ r ⟶ v} {m₄ : p ⨯ v ⟶ w}
    {hm : (prod.associator p q r).hom ≫ prod.map (𝟙 p) m₃ ≫ m₄ = prod.map m₁ (𝟙 r) ≫ m₂}
    {MP : P.Modules} {MQ : Q.Modules} {MR : R.Modules} {MU : U.Modules} {MV : V.Modules}
    {MW MW' : W.Modules} {NP : SheafOfModules.{u} (differentialOperatorSheaf p)}
    {NQ : SheafOfModules.{u} (differentialOperatorSheaf q)}
    {NR : SheafOfModules.{u} (differentialOperatorSheaf r)}
    {NU : SheafOfModules.{u} (differentialOperatorSheaf u)}
    {NV : SheafOfModules.{u} (differentialOperatorSheaf v)}
    {NW NW' : SheafOfModules.{u} (differentialOperatorSheaf w)}
    {x₀ : ∀ i, Ext (((smoothPullbackSystem k).pull μPQ).obj MU)
      ((((smoothExternalSystem k).ext P Q).obj MP).obj MQ) i}
    {y₀ : ∀ i, Ext (((smoothPullbackSystem k).pull μUR).obj MW)
      ((((smoothExternalSystem k).ext U R).obj MU).obj MR) i}
    {x₁ : ∀ i, Ext (((smoothPullbackSystem k).pull μQR).obj MV)
      ((((smoothExternalSystem k).ext Q R).obj MQ).obj MR) i}
    {y₁ : ∀ i, Ext (((smoothPullbackSystem k).pull μPV).obj MW')
      ((((smoothExternalSystem k).ext P V).obj MP).obj MV) i}
    {α₀ : MW ⟶ MW'}
    {x : ∀ i, Ext ((modulePullback m₁).obj NU) (((externalProduct p q).obj NP).obj NQ) i}
    {y : ∀ i, Ext ((modulePullback m₂).obj NW) (((externalProduct u r).obj NU).obj NR) i}
    {x' : ∀ i, Ext ((modulePullback m₃).obj NV) (((externalProduct q r).obj NQ).obj NR) i}
    {y' : ∀ i, Ext ((modulePullback m₄).obj NW') (((externalProduct p v).obj NP).obj NV) i}
    {α : NW ⟶ NW'} (hx : HEq x₀ x) (hy : HEq y₀ y) (hx' : HEq x₁ x') (hy' : HEq y₁ y')
    (hα : HEq α₀ α)
    (h : AreAssociated (smoothAssociatorSystem k) μPQ μUR μQR μPV hμ x₀ y₀ x₁ y₁ α₀)
    (hP : P.toOver = p := by rfl) (hQ : Q.toOver = q := by rfl) (hR : R.toOver = r := by rfl)
    (hU : U.toOver = u := by rfl) (hV : V.toOver = v := by rfl) (hW : W.toOver = w := by rfl)
    (h₁ : HEq μPQ.map m₁ := by rfl) (h₂ : HEq μUR.map m₂ := by rfl)
    (h₃ : HEq μQR.map m₃ := by rfl) (h₄ : HEq μPV.map m₄ := by rfl)
    (eP : HEq MP NP := by rfl) (eQ : HEq MQ NQ := by rfl) (eR : HEq MR NR := by rfl)
    (eU : HEq MU NU := by rfl) (eV : HEq MV NV := by rfl) (eW : HEq MW NW := by rfl)
    (eW' : HEq MW' NW' := by rfl) :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) m₁ m₂ m₃ m₄ hm x y x'
      y' α := by
  subst hP hQ hR hU hV hW eP eQ eR eU eV eW eW' hα
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := carryClasses_eq_of_heq hy rfl
  obtain rfl := carryClasses_eq_of_heq hy' rfl
  refine isAssociatedPairings_of_exists
    (PQ := (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q)))
    (QR := (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)))
    (p₁ := prod.fst) (q₁ := prod.snd) (p₂ := prod.fst) (q₂ := prod.snd) (m := μPQ.map)
    (n := μQR.map) (g := ((smoothExternalSystem k).tmap μPQ (𝟙 R)).map)
    (g' := ((smoothExternalSystem k).tmap (𝟙 P) μQR).map)
    (t := ((smoothAssociatorSystem k).assocV P Q R).map) rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl (heq_of_eq (smoothExternalSystem_tmap_map _ _))
    (heq_of_eq (smoothExternalSystem_tmap_map _ _))
    (heq_of_eq (smoothAssociatorSystem_assocV _ _ _)) (hgt := congrArg SmoothSpace.Hom.map hμ)
    (X₁ := ((smoothPullbackSystem k).pull μPQ).obj MU)
    (X₂ := (((smoothExternalSystem k).ext P Q).obj MP).obj MQ)
    (X₃ := ((smoothPullbackSystem k).pull μQR).obj MV)
    (X₄ := (((smoothExternalSystem k).ext Q R).obj MQ).obj MR) HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (u₁ := fun _ => transferUnitOn μPQ.map MU le_rfl)
    (u₃ := fun _ => transferUnitOn μQR.map MV le_rfl)
    (φ₂ := externalPairing P.toOver Q.toOver MP MQ) (φ₄ := externalPairing Q.toOver R.toOver MQ MR)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    ((carryClasses_heq ?e₁ x₀).trans hx) ((carryClasses_heq ?e₃ x₁).trans hx') ?h
  case e₁ => rfl
  case e₃ => rfl
  refine AreAssociated.exists_comparisons h
    (p₁ := IsPairingPullback ((smoothExternalSystem k).tmap μPQ (𝟙 R)).map
      (externalPairing U.toOver R.toOver MU MR)
      (externalPairing (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q))
        R.toOver (((smoothPullbackSystem k).pull μPQ).obj MU) MR)
      (fun _ => transferUnitOn μPQ.map MU le_rfl)
      (fun O => restrictDSection MR
        (le_of_eq rfl : (𝟙 R.toOver : R.toOver ⟶ R.toOver).left ⁻¹ᵁ O ≤ O)))
    (p₂ := IsPairingPullback ((smoothExternalSystem k).tmap (𝟙 P) μQR).map
      (externalPairing P.toOver V.toOver MP MV)
      (externalPairing P.toOver
        (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) MP
        (((smoothPullbackSystem k).pull μQR).obj MV))
      (fun O => restrictDSection MP
        (le_of_eq rfl : (𝟙 P.toOver : P.toOver ⟶ P.toOver).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn μQR.map MV le_rfl))
    (p₃ := IsPullbackComposition rfl MW) (p₄ := IsPullbackComposition rfl MW')
    (p₅ := IsPullbackComposition (congrArg SmoothSpace.Hom.map hμ) MW')
    (p₆ := IsPairingAssociator ((smoothAssociatorSystem k).assocV P Q R).map
      (externalPairing P.toOver Q.toOver MP MQ)
      (externalPairing (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj P).obj Q)) R.toOver
        ((((smoothExternalSystem k).ext P Q).obj MP).obj MQ) MR)
      (externalPairing Q.toOver R.toOver MQ MR)
      (externalPairing P.toOver
        (SmoothSpace.toOver (((smoothExternalSystem k).tensor.obj Q).obj R)) MP
        ((((smoothExternalSystem k).ext Q R).obj MQ).obj MR)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact isPairingPullback_left μPQ MU MR rfl
  · exact isPairingPullback_right μQR MP MV rfl
  · exact isPullbackComposition_compMap k ((smoothExternalSystem k).tmap μPQ (𝟙 R)) μUR rfl MW
  · exact isPullbackComposition_compMap k ((smoothExternalSystem k).tmap (𝟙 P) μQR) μPV rfl MW'
  · exact isPullbackComposition_compMap k _ _ hμ MW'
  · exact isPairingAssociator_assocM MP MQ MR

end SatakePackage.LanglandsSatake

end

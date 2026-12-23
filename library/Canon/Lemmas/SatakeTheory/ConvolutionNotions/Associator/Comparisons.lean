import Canon.LanglandsSatake.PairingAssociativity

/-!
# The comparisons of associated pairings

Associated pairings agree on the threefold product along comparisons of external products and of
inverse images.  The comparisons are carried over to products `PQ` and `QR` that are equal to the
chosen ones, so that those of a system of spaces can be used.

## Main definitions

* `LanglandsSatake.HasComparisons`

## Main results

* `LanglandsSatake.hasComparisons_of_isAssociatedPairings`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] (ext : ∀ X Y : Over (Spec (CommRingCat.of k)),
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
  [∀ X Y (M : SheafOfModules.{u} (differentialOperatorSheaf X)), ((ext X Y).obj M).Additive]
  [∀ X Y (N : SheafOfModules.{u} (differentialOperatorSheaf Y)), ((ext X Y).flip.obj N).Additive]
  (pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N))
  {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom]
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {μUR : U ⨯ R ⟶ W} {μPV : P ⨯ V ⟶ W}

/-- The composites of two pairs of families agree for comparisons on products `PQ` and `QR`. -/
def HasComparisons {PQ QR : Over (Spec (CommRingCat.of k))}
    [Smooth PQ.hom] [Smooth QR.hom] {p₁ : PQ ⟶ P} {q₁ : PQ ⟶ Q} {p₂ : QR ⟶ Q} {q₂ : QR ⟶ R}
    (m : PQ ⟶ U) (n : QR ⟶ V) (g : PQ ⨯ R ⟶ U ⨯ R) (g' : P ⨯ QR ⟶ P ⨯ V)
    (t : PQ ⨯ R ⟶ P ⨯ QR) (hgt : t ≫ g' ≫ μPV = g ≫ μUR)
    {X₁ X₂ : SheafOfModules.{u} (differentialOperatorSheaf PQ)}
    {X₃ X₄ : SheafOfModules.{u} (differentialOperatorSheaf QR)}
    (u₁ : ∀ O : U.left.Opens, DSections MU O →+ DSections X₁ (m.left ⁻¹ᵁ O))
    (u₃ : ∀ O : V.left.Opens, DSections MV O →+ DSections X₃ (n.left ⁻¹ᵁ O))
    (φ₂ : DModulePairing p₁ q₁ MP MQ X₂) (φ₄ : DModulePairing p₂ q₂ MQ MR X₄)
    (x : ∀ i, Abelian.Ext X₁ X₂ i)
    (y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i)
    (x' : ∀ i, Abelian.Ext X₃ X₄ i)
    (y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i)
    (α : MW ⟶ MW') : Prop :=
  ∃ (_ : PreservesFiniteLimits ((ext PQ R).flip.obj MR))
    (_ : PreservesFiniteColimits ((ext PQ R).flip.obj MR))
    (_ : PreservesFiniteLimits ((ext P QR).obj MP))
    (_ : PreservesFiniteColimits ((ext P QR).obj MP))
    (_ : PreservesFiniteLimits (modulePullback g))
    (_ : PreservesFiniteColimits (modulePullback g))
    (_ : PreservesFiniteLimits (modulePullback g'))
    (_ : PreservesFiniteColimits (modulePullback g'))
    (_ : PreservesFiniteLimits (modulePullback t))
    (_ : PreservesFiniteColimits (modulePullback t))
    (θ : (modulePullback g).obj (((ext U R).obj MU).obj MR) ⟶ ((ext PQ R).flip.obj MR).obj X₁)
    (θ' : (modulePullback g').obj (((ext P V).obj MP).obj MV) ⟶ ((ext P QR).obj MP).obj X₃)
    (γ : (modulePullback (g ≫ μUR)).obj MW ⟶
      (modulePullback g).obj ((modulePullback μUR).obj MW))
    (γ' : (modulePullback (g' ≫ μPV)).obj MW' ⟶
      (modulePullback g').obj ((modulePullback μPV).obj MW'))
    (γT : (modulePullback (g ≫ μUR)).obj MW' ⟶
      (modulePullback t).obj ((modulePullback (g' ≫ μPV)).obj MW'))
    (a : (modulePullback t).obj (((ext P QR).obj MP).obj X₄) ⟶ ((ext PQ R).flip.obj MR).obj X₂),
    IsPairingPullback g (pair U R MU MR) (pair PQ R X₁ MR) u₁
      (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ ∧
    IsPairingPullback g' (pair P V MP MV) (pair P QR MP X₃)
      (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O)) u₃ θ' ∧
    IsPullbackComposition (rfl : g ≫ μUR = _) MW γ ∧
    IsPullbackComposition (rfl : g' ≫ μPV = _) MW' γ' ∧
    IsPullbackComposition hgt MW' γT ∧
    IsPairingAssociator t φ₂ (pair PQ R X₂ MR) φ₄ (pair P QR MP X₄) a ∧
    gradedComp (gradedPre γ (gradedPost (LanglandsSatake.gradedMap (modulePullback g) y) θ))
        (LanglandsSatake.gradedMap ((ext PQ R).flip.obj MR) x) =
      gradedPre ((modulePullback (g ≫ μUR)).map α ≫ γT)
        (gradedPost (LanglandsSatake.gradedMap (modulePullback t)
          (gradedComp (gradedPre γ' (gradedPost (LanglandsSatake.gradedMap (modulePullback g') y')
              θ'))
            (LanglandsSatake.gradedMap ((ext P QR).obj MP) x'))) a)

variable {ext pair} [Smooth (P ⨯ Q).hom] [Smooth (Q ⨯ R).hom]
  {μPQ : P ⨯ Q ⟶ U} {μQR : Q ⨯ R ⟶ V}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR}
  {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
  {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
  {x' : ∀ i, Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) i}
  {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
  {α : MW ⟶ MW'}

/-- The comparisons of associated pairings on products given up to equality. -/
theorem hasComparisons_of_isAssociatedPairings {PQ QR : Over (Spec (CommRingCat.of k))}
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
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y x' y' α) :
    HasComparisons ext pair m n g g' t hgt u₁ u₃ φ₂ φ₄ z y z' y' α := by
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
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hg'
  obtain rfl := eq_of_heq ht
  subst hu₁ hu₃ hφ₂ hφ₄ hz hz'
  exact h

end SatakePackage.LanglandsSatake

end

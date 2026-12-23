/-
The comparison with the braiding of alpha induction is natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaNatural
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CancelCell
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellNatural
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CrossTwist
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.CrossSquare

/-!
# The comparison with the braiding is natural

At `f` and `g` the cross square of a passing of alpha induction reads as the commutation past `f`
and past `g` one after the other, so as the commutation past both. So a comparison with the
components of `commuteJoin` is a modification.

* `FarTopology.Fusion.reads_crossSquare_alpha`: the cross square read at an object.
* `FarTopology.Fusion.uNatural_commuteJoin`: the law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {D : Type u} [Bicategory.{w, v} D] {a b c a' b' c' : D}

/-- Squares on changed legs commute with the cells that commute with the squares. -/
theorem core_squareComm_changeLegs {u u₂ : a ⟶ a'} {w w₂ : b ⟶ b'} {z : c ⟶ c'}
    {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'} {d d' : D} {w' : d ⟶ d'}
    {p : a ⟶ d} {p' : a' ⟶ d'} {q : d ⟶ c} {q' : d' ⟶ c'} (s : u₂ ≅ u) (t : w₂ ≅ w)
    {T : u ≫ x' ≅ x ≫ w} {I : w ≫ y' ≅ y ≫ z} {J : u ≫ p' ≅ p ≫ w'} {K : w' ≫ q' ≅ q ≫ z}
    {σ : x ≫ y ⟶ p ≫ q} {σ' : x' ≫ y' ⟶ p' ≫ q'}
    (h : SquareComm (pasteNat T I) (pasteNat J K) σ σ') :
    SquareComm
      (pasteNat (whiskerRightIso s x' ≪≫ T ≪≫ whiskerLeftIso x t.symm)
        (whiskerRightIso t y' ≪≫ I))
      (pasteNat (whiskerRightIso s p' ≪≫ J) K) σ σ' := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ (u₂ ◁ σ' ≫ s.hom ▷ (p' ≫ q')) ⊗≫
          J.hom ▷ q' ⊗≫ p ◁ K.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ (x' ≫ y') ⊗≫ (u ◁ σ' ≫ (α_ u p' q').inv ≫ J.hom ▷ q' ≫
          (α_ p w' q').hom ≫ p ◁ K.hom ≫ (α_ p q z).inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ s.hom ▷ (x' ≫ y') ⊗≫ T.hom ▷ y' ⊗≫ x ◁ ((t.inv ≫ t.hom) ▷ y') ⊗≫
          x ◁ I.hom ⊗≫ σ ▷ z ⊗≫ 𝟙 _ := by
      rw [h, Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator}

/-- Passing a 1-morphism through alpha induction is commuting past it. -/
theorem passNat_algActFunctor (H : Hexagonators β) {x x' : B} (y : B) (f : x ⟶ x')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    passNat (algActFunctor H y) f m =
      whiskerRightIso ((algModule MB μ η).actHomIso (Iso.refl f)
          ((algModule MB μ η).actIdIso y m)).symm _ ≪≫
        Twist.twistNat (algModule MB μ η) β f (𝟙 y) (𝟙 m) := by
  have e : (algActFunctor (μ := μ) (η := η) H y).toPseudofunctor.mapId m =
      (algModule MB μ η).actIdIso y m := Iso.ext (actBy_mapId _ y m)
  unfold passNat
  rw [e]
  exact congrArg (whiskerRightIso _ _ ≪≫ ·) (Iso.ext rfl)

/-- Commuting past `f` and past `g`, with the cells given, is commuting past both. -/
theorem crossTwist_of_eq {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*}
    [Bicategory M] (A : ModuleTwoCategory MC M) (γ : Braiding MC.toTensorAssociator)
    {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (m : M)
    {Γ : A.actHom f (𝟙 (A.actObj y' m)) ≫ Twist.twistApp A γ x' y' m ⟶
      Twist.twistApp A γ x y' m ≫ A.actHom (𝟙 y') (A.actHom f (𝟙 m))}
    {N : A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ≫ Twist.twistApp A γ x y' m ⟶
      Twist.twistApp A γ x y m ≫ A.actHom g (𝟙 (A.actObj x m))}
    (hΓ : Γ = (whiskerRightIso (A.actHomIso (Iso.refl f) (A.actIdIso y' m)).symm _ ≪≫
      Twist.twistNat A γ f (𝟙 y') (𝟙 m)).hom)
    (hN : N = (Twist.comparisonCell A γ g x m).inv) :
    (α_ (A.actHom (𝟙 x) (A.actHom g (𝟙 m))) (A.actHom f (𝟙 (A.actObj y' m)))
          (Twist.twistApp A γ x' y' m)).hom ≫
        A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ◁ Γ ≫ (α_ _ _ _).inv ≫
        N ▷ A.actHom (𝟙 y') (A.actHom f (𝟙 m)) ≫ (α_ _ _ _).hom ≫
        Twist.twistApp A γ x y m ◁ ((actTrans A g).naturality (A.actHom f (𝟙 m))).inv =
      (whiskerRightIso (splitNat A f g m) _ ≪≫ Twist.twistNat A γ f g (𝟙 m) ≪≫
        whiskerLeftIso _ (splitNat A g f m).symm).hom := by
  subst hΓ hN
  exact Twist.crossTwist_eq A γ f g m

variable {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x x' y y' : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x')}

/-- The commutation past two 1-morphisms, between the cells that split them. -/
abbrev splitTwist (f : x ⟶ x') (g : y ⟶ y') (m : (endMonad MB.toTensorAssociator μ η).Alg) :=
  whiskerRightIso (splitNat (algModule MB μ η) f g m)
      (Twist.twistApp (algModule MB μ η) β x' y' m) ≪≫
    Twist.twistNat (algModule MB μ η) β f g (𝟙 m) ≪≫
    whiskerLeftIso (Twist.twistApp (algModule MB μ η) β x y m)
      (splitNat (algModule MB μ η) g f m).symm

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cross square of a passing reads as the commutation past both.** -/
theorem reads_crossSquare_alpha (hx : IsPassing H k hlin x h) (hx' : IsPassing H k hlin x' h')
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hx n) (f : x ⟶ x') (g : y ⟶ y')
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) H k hlin
    Reads (cellApp k A (crossSquare n (alphaCell hx hx' f) (α.map g)).hom m)
      (readComp (Iso.refl (((OppEnd.tensorAssociator k A).tensorHom (α.map f)
        (α.map g)).hom.trans.app m)) (hx'.appIso (α.obj y') m))
      (readComp (hx.appIso (α.obj y) m) (Iso.refl (((OppEnd.tensorAssociator k A).tensorHom
        (α.map g) (α.map f)).hom.trans.app m)))
      (splitTwist f g m).hom := by
  intro A α
  refine (OppEnd.reads_crossSquare k A n (alphaCell hx hx' f) (α.map g) m
    (hx.appIso (α.obj y) m) (hx.appIso (α.obj y') m) (hx'.appIso (α.obj y') m)
    (reads_alphaCell hx hx' f (α.obj y') m) (hn (α.map g) m)).of_eq rfl ?_
  exact crossTwist_of_eq A β f g m (congrArg Iso.hom (passNat_algActFunctor H y' f m))
    (congrArg Iso.inv (algActComparison_eq H g x m))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The comparison with the braiding is natural** when its components commute two actions and
join them. -/
theorem uNatural_commuteJoin (hx : IsPassing H k hlin x h) (hx' : IsPassing H k hlin x' h')
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hx n)
    {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
        (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
      MB.tensor.comp (alphaPseudo H k hlin)}
    (hχ : JoinSquares H k hlin χ)
    {U : h ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ≫ χ.app (y, x) ≅
      χ.app (x, y) ≫ (alphaPseudo (μ := μ) (η := η) H k hlin).map (β.bApp x y)}
    (hU : ∀ m, cellApp k (algModule MB μ η) U.hom m ≍
      (commuteJoin (algModule MB μ η) β x y m).hom)
    {U' : h' ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y') ≫ χ.app (y', x') ≅
      χ.app (x', y') ≫ (alphaPseudo (μ := μ) (η := η) H k hlin).map (β.bApp x' y')}
    (hU' : ∀ m, cellApp k (algModule MB μ η) U'.hom m ≍
      (commuteJoin (algModule MB μ η) β x' y' m).hom)
    (f : x ⟶ x') (g : y ⟶ y') :
    let α := alphaPseudo (μ := μ) (η := η) H k hlin
    let S' := (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    S'.tensorHom (α.map f) (α.map g) ◁ U'.hom ≫
        (pasteNat (tensorComparisonNat (S := MB.toTensorAssociator) (S' := S') χ f g)
          (α.mapSquare (β.bNat f g))).hom =
      (pasteNat (crossSquare n (alphaCell hx hx' f) (α.map g))
          (tensorComparisonNat (S := MB.toTensorAssociator) (S' := S') χ g f)).hom ≫
        U.hom ▷ α.map (MB.tensorHom g f) := by
  intro α S'
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  let A := algModule MB μ η
  let T := OppEnd.tensorAssociator k A
  have a₀ : SquareComm (cellIso k A (crossSquare n (alphaCell hx hx' f) (α.map g)) m)
      (splitTwist f g m) (hx.appIso (α.obj y) m).hom (hx'.appIso (α.obj y') m).hom :=
    squareComm_of_reads
      (n := cellIso k A (crossSquare n (alphaCell hx hx' f) (α.map g)) m)
      (reads_crossSquare_alpha hx hx' hn f g m)
  have a₄ : SquareComm (cellIso k A (α.mapSquare (β.bNat f g)) m)
      (A.actNat (β.bNat f g) (idNat (𝟙 m))) (𝟙 _) (𝟙 _) := by
    rw [← A.free_mapSquare]
    exact SquareComm.refl _
  have a₁ := squareComm_readPaste a₀ (hχ.squareComm g f m)
  have a₂ := squareComm_readPaste (hχ.squareComm f g m) (i := Iso.refl _) (i' := Iso.refl _) a₄
  exact squareComm_conj a₁ a₂
    (core_reads_heqComp (congrArg (fun t => t.app m) (hx.trans_eq (α.obj y)))
      (congrArg (fun t => t.app m) (hχ.trans_eq y x))
      (congrArg (fun t => t.app m) (hχ.trans_eq x y)) (hU m))
    (core_reads_heqComp (congrArg (fun t => t.app m) (hx'.trans_eq (α.obj y')))
      (congrArg (fun t => t.app m) (hχ.trans_eq y' x'))
      (congrArg (fun t => t.app m) (hχ.trans_eq x' y')) (hU' m))
    (core_squareComm_changeLegs _ _ (braidCancel_squareComm A β f g (𝟙 m)))

end FarTopology.Fusion

end

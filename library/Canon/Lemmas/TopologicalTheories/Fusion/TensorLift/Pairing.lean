/-
The cells of alpha induction over the joins of two actions.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.AlphaCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftModification
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.TidyAssociator

/-!
# The cell over the join of two actions

Given families that pass `x`, `y` and `x ⊗ y` and a join of alpha induction at `x` and `y`, the
lift cell gives a cell over the join between the composite family and that of `x ⊗ y`.

* `FarTopology.Fusion.IsPairing`: a join of alpha induction at two objects.
* `FarTopology.Fusion.pairCell`: the cell.
* `FarTopology.Fusion.cellSquare_pairCell`: it reads as the lift cell.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {D : Type*} [Bicategory D]

/-- An inverse of a trivialised 1-morphism is trivialised. -/
theorem core_invApp {o : D} {q : o ⟶ o} (w : 𝟙 o ≅ 𝟙 o ≫ q) :
    ((λ_ q).symm ≪≫ whiskerRightIso (λ_ (𝟙 o)).symm q ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 o) w.symm ≪≫ ρ_ (𝟙 o)).hom =
      ((λ_ q).symm ≪≫ whiskerRightIso (Iso.refl (𝟙 o)).symm q ≪≫ w.symm).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_inv]
  bicategory

/-- A cell between equal ends with units inserted, read without them. -/
theorem core_readInserted {a b c d e : D} {n n₀ : a ⟶ e} {t t₀ : e ⟶ d} {f f₀ : a ⟶ b}
    {g g₀ : b ⟶ c} {h h₀ : c ⟶ d} {Γ : n ≫ t ≅ 𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c ≫ h}
    {κ : n₀ ≫ t₀ ≅ (f₀ ≫ g₀) ≫ h₀} (en : n = n₀) (et : t = t₀) (ef : f = f₀) (eg : g = g₀)
    (eh : h = h₀) (hΓ : Γ.hom ≍ (κ ≪≫ insertUnits f₀ g₀ h₀).hom) :
    (Γ ≪≫ (insertUnits f g h).symm).hom ≍ κ.hom := by
  subst en et ef eg eh
  simp [eq_of_heq hΓ]

/-- A composite with units, reassociated. -/
abbrev unitsComposite {a b c d : D} {p f : a ⟶ b} {j : b ⟶ b} {q g : b ⟶ c} {r h : c ⟶ d}
    (eL : p ≅ f) (eJ : j ≅ 𝟙 b) (eR : q ≅ g) (eM : r ≅ h) :
    (𝟙 a ≫ p ≫ j ≫ q ≫ 𝟙 c) ≫ r ≅ 𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c ≫ h :=
  readComp (readComp (Iso.refl (𝟙 a))
      (readComp eL (readComp eJ (readComp eR (Iso.refl (𝟙 c)))))) eM ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _)))

/-- A cell with inserted units, between read ends, reads as the cell. -/
theorem core_readUnitsAux {a b c d e : D} {N n : a ⟶ e} {t : e ⟶ d} {f : a ⟶ b} {g : b ⟶ c}
    {P : a ⟶ c} {r h : c ⟶ d} (eN : N ≅ n) (Γ : n ≫ t ≅ 𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c ≫ h)
    (E : P ≅ 𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c) (eM : r ≅ h) :
    (whiskerRightIso eN.symm t ≪≫ (whiskerRightIso eN t ≪≫ Γ ≪≫
        (readComp E eM ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
          whiskerLeftIso _ (α_ _ _ _)))).symm) ≪≫ whiskerLeftIso _ eM) ≪≫
      whiskerRightIso (E ≪≫ λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)) h =
      Γ ≪≫ (insertUnits f g h).symm := by
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [whisker_exchange_assoc]
  simp only [whiskerRightIso_inv, whiskerLeftIso_inv, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc]
  congr 1
  simp only [insertUnits, Iso.symm_inv, whiskerLeftIso_inv, Iso.trans_inv]
  bicategory

/-- A cell with inserted units reads as the cell. -/
theorem core_readUnits {a b c d e : D} {N n : a ⟶ e} {t : e ⟶ d} {p f : a ⟶ b} {j : b ⟶ b}
    {q g : b ⟶ c} {r h : c ⟶ d} (eN : N ≅ n) (Γ : n ≫ t ≅ 𝟙 a ≫ f ≫ 𝟙 b ≫ g ≫ 𝟙 c ≫ h) (eL : p ≅ f)
    (eJ : j ≅ 𝟙 b) (eR : q ≅ g) (eM : r ≅ h) :
    (whiskerRightIso eN.symm t ≪≫ (whiskerRightIso eN t ≪≫ Γ ≪≫
        (unitsComposite eL eJ eR eM).symm) ≪≫ whiskerLeftIso _ eM) ≪≫
      whiskerRightIso (readComp (Iso.refl (𝟙 a))
          (readComp eL (readComp eJ (readComp eR (Iso.refl (𝟙 c))))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)) h = Γ ≪≫ (insertUnits f g h).symm := by
  exact core_readUnitsAux eN Γ
    (readComp (Iso.refl (𝟙 a)) (readComp eL (readComp eJ (readComp eR (Iso.refl (𝟙 c)))))) eM

end Plain

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Tidy

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  {A : ModuleTwoCategory MC M}

/-- An inverse of the inverse associativity is the associativity. -/
def assocIsoOfUnit (E F G : ModuleTwoFunctor A A)
    (u : (E.comp F).comp G ⟶ E.comp (F.comp G))
    (w : 𝟙 (E.comp (F.comp G)) ≅
      (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) ≫ u) :
    u ≅ (assocTransformation E F G : (E.comp F).comp G ⟶ _) :=
  (λ_ u).symm ≪≫ whiskerRightIso (assocUnitIso E F G) u ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ w.symm ≪≫ ρ_ _

variable (X Lx Ly Lp : ModuleTwoFunctor A A) (θx : X.comp Lx ⟶ Lx.comp X)
  (θy : X.comp Ly ⟶ Ly.comp X) (θp : X.comp Lp ⟶ Lp.comp X) (χ : Ly.comp Lx ⟶ Lp)
  {J : (Ly.comp X).comp Lx ⟶ Ly.comp (X.comp Lx)}
  (eJ : J ≅ (assocTransformation Ly X Lx : (Ly.comp X).comp Lx ⟶ _))

/-- The cell of a join from the modification, with the whiskerings of the opposite tensor. -/
def tidyIso
    (Γ : preTransformation X χ ≫ θp ≅
      (assocTransformationInv X Ly Lx : X.comp (Ly.comp Lx) ⟶ _) ≫ postTransformation θy Lx ≫
        (assocTransformation Ly X Lx : (Ly.comp X).comp Lx ⟶ _) ≫ preTransformation Ly θx ≫
          (assocTransformationInv Ly Lx X : Ly.comp (Lx.comp X) ⟶ _) ≫ postTransformation χ X) :
    (postTransformation (𝟙 X) (Ly.comp Lx) ≫ preTransformation X χ) ≫ θp ≅
      ((assocTransformationInv X Ly Lx : X.comp (Ly.comp Lx) ⟶ _) ≫
          (postTransformation θy Lx ≫ preTransformation (Ly.comp X) (𝟙 Lx)) ≫ J ≫
            (postTransformation (𝟙 Ly) (X.comp Lx) ≫ preTransformation Ly θx) ≫
              (assocTransformationInv Ly Lx X : Ly.comp (Lx.comp X) ⟶ _)) ≫
        (postTransformation χ X ≫ preTransformation Lp (𝟙 X)) :=
  whiskerRightIso (whiskerRightIso (postWhiskerIdIso X _) _ ≪≫ λ_ _) θp ≪≫ Γ ≪≫
    (readComp (readComp (Iso.refl _)
        (readComp (whiskerLeftIso _ (preWhiskerIdIso _ Lx) ≪≫ ρ_ _)
          (readComp eJ (readComp (whiskerRightIso (postWhiskerIdIso Ly _) _ ≪≫ λ_ _)
            (Iso.refl _))))) (whiskerLeftIso _ (preWhiskerIdIso Lp X) ≪≫ ρ_ _) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _)))).symm

/-- An inverse of an inverse associativity read at an object. -/
theorem componentIso_assocIsoOfUnit (E F G : ModuleTwoFunctor A A)
    (u : (E.comp F).comp G ⟶ E.comp (F.comp G))
    (w : 𝟙 (E.comp (F.comp G)) ≅
      (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) ≫ u) (m : M) :
    componentIso (assocIsoOfUnit E F G u w) m =
      (λ_ (u.trans.app m)).symm ≪≫ whiskerRightIso (Iso.refl (𝟙 _)).symm (u.trans.app m) ≪≫
        (componentIso w m).symm :=
  Iso.ext (core_invApp (componentIso w m))

/-- The cell of a join, read at an object, is the modification without its units. -/
theorem componentIso_tidyIso
    (Γ : preTransformation X χ ≫ θp ≅
      (assocTransformationInv X Ly Lx : X.comp (Ly.comp Lx) ⟶ _) ≫ postTransformation θy Lx ≫
        (assocTransformation Ly X Lx : (Ly.comp X).comp Lx ⟶ _) ≫ preTransformation Ly θx ≫
          (assocTransformationInv Ly Lx X : Ly.comp (Lx.comp X) ⟶ _) ≫ postTransformation χ X)
    (m : M) :
    (whiskerRightIso (whiskerRightIso ((Ly.comp Lx).toPseudofunctor.mapId (X.obj m)) _ ≪≫
          λ_ (χ.trans.app (X.obj m))).symm _ ≪≫
        componentIso (tidyIso X Lx Ly Lp θx θy θp χ eJ Γ) m ≪≫
          whiskerLeftIso _ (ρ_ (X.map (χ.trans.app m)))) ≪≫
      whiskerRightIso (readComp (Iso.refl (𝟙 _))
          (readComp (ρ_ (Lx.map (θy.trans.app m))) (readComp (componentIso eJ m)
            (readComp (whiskerRightIso ((X.comp Lx).toPseudofunctor.mapId (Ly.obj m)) _ ≪≫
                λ_ (θx.trans.app (Ly.obj m))) (Iso.refl (𝟙 _))))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)) _ =
      componentIso Γ m ≪≫ (insertUnits (Lx.map (θy.trans.app m)) (θx.trans.app (Ly.obj m))
        (X.map (χ.trans.app m))).symm := by
  have hρ {o o' : M} (z : o ⟶ o') : whiskerLeftIso z (Iso.refl (𝟙 o')) ≪≫ ρ_ z = ρ_ z := by
    ext
    simp
  refine Eq.trans ?_ (core_readUnits
    (whiskerRightIso ((Ly.comp Lx).toPseudofunctor.mapId (X.obj m)) _ ≪≫
      λ_ (χ.trans.app (X.obj m)))
    (componentIso Γ m) (ρ_ (Lx.map (θy.trans.app m))) (componentIso eJ m)
    (whiskerRightIso ((X.comp Lx).toPseudofunctor.mapId (Ly.obj m)) _ ≪≫
      λ_ (θx.trans.app (Ly.obj m)))
    (ρ_ (X.map (χ.trans.app m))))
  have ht : componentIso (tidyIso X Lx Ly Lp θx θy θp χ eJ Γ) m =
      whiskerRightIso (whiskerRightIso ((Ly.comp Lx).toPseudofunctor.mapId (X.obj m)) _ ≪≫
          λ_ (χ.trans.app (X.obj m))) _ ≪≫ componentIso Γ m ≪≫
        (unitsComposite (whiskerLeftIso _ (Iso.refl _) ≪≫ ρ_ (Lx.map (θy.trans.app m)))
          (componentIso eJ m)
          (whiskerRightIso ((X.comp Lx).toPseudofunctor.mapId (Ly.obj m)) _ ≪≫
            λ_ (θx.trans.app (Ly.obj m)))
          (whiskerLeftIso _ (Iso.refl _) ≪≫ ρ_ (X.map (χ.trans.app m)))).symm :=
    Iso.ext rfl
  erw [hρ, hρ] at ht
  rw [ht]
  rfl

end Tidy

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  (hlin : MB.IsLinear k)

/-- A join of alpha induction at `x` and `y`: its components are the inverse associativities,
its comparisons those of two successive passings. -/
structure IsPairing (x y : B)
    (χ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
        (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y)) : Prop where
  trans_eq : χ.hom.trans = pairTrans (algModule MB μ η) x y
  comparison_eq (c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (χ.hom.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c x y m).hom

variable {H k hlin} {x y : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h₂ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)}
  {h₃ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y))}
  {χ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y)}

/-- The component of a join, identified with the inverse associativity. -/
def IsPairing.appIso
    (hχ : IsPairing H k hlin x y χ) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    χ.hom.trans.app m ≅ actInvApp (algModule MB μ η) x y m :=
  eqToIso (congrArg (fun t => t.app m) hχ.trans_eq)

/-- The underlying isomorphism of an invertible 2-morphism. -/
abbrev underlyingIso {D : Type*} {C : Type*} [Bicategory C] {G : D → C}
    {p q : InducedBicategory C G} {f g : p ⟶ q} (φ : f ≅ g) : f.hom ≅ g.hom :=
  ⟨φ.hom.hom, φ.inv.hom, congrArg InducedBicategory.Hom₂.hom φ.hom_inv_id,
    congrArg InducedBicategory.Hom₂.hom φ.inv_hom_id⟩

/-- **The cell over a join.** -/
def pairCell (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h₂)
    (hp : IsPassing H k hlin (MB.tensorObj x y) h₃) (hχ : IsPairing H k hlin x y χ) :
    CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      (tensorFamily h h₂) h₃ χ := fun X =>
  InducedBicategory.isoMk
    (tidyIso X.1 (algActFunctor H x) (algActFunctor H y) (algActFunctor H (MB.tensorObj x y))
      (h X).hom (h₂ X).hom (h₃ X).hom χ.hom
      (assocIsoOfUnit (algActFunctor H y) X.1 (algActFunctor H x)
        ((OppEnd.monoidal k (algModule MB μ η)).assocInvApp
          ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) X
          ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)).hom
        (underlyingIso ((OppEnd.monoidal k (algModule MB μ η)).assocUnitIso
          ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) X
          ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)) :))
      (liftModIso H X.1 (h X).hom (h₂ X).hom (h₃ X).hom χ.hom (hx.trans_eq X) (hy.trans_eq X)
        (hp.trans_eq X) hχ.trans_eq (hx.comparison_eq X) (hy.comparison_eq X)
        (hp.comparison_eq X) hχ.comparison_eq))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
open OppEnd in
/-- **The square of the cell over a join is the lift cell.** -/
theorem cellSquare_pairCell (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h₂)
    (hp : IsPassing H k hlin (MB.tensorObj x y) h₃) (hχ : IsPairing H k hlin x y χ)
    (X : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (cellSquare k (algModule MB μ η) (pairCell hx hy hp hχ) X m ≪≫ whiskerRightIso
      (readTensorFamily k (algModule MB μ η) h h₂ X m) _).hom ≍ (liftCell X.1 x y m).hom := by
  let A := algModule MB μ η
  let ax := (alphaPseudo (μ := μ) (η := η) H k hlin).obj x
  let ay := (alphaPseudo (μ := μ) (η := η) H k hlin).obj y
  let Γ := liftModIso H X.1 (h X).hom (h₂ X).hom (h₃ X).hom χ.hom (hx.trans_eq X) (hy.trans_eq X)
    (hp.trans_eq X) hχ.trans_eq (hx.comparison_eq X) (hy.comparison_eq X) (hp.comparison_eq X)
    hχ.comparison_eq
  let w := (underlyingIso ((OppEnd.monoidal k A).assocUnitIso ax X ay) :)
  have hJ := componentIso_assocIsoOfUnit (algActFunctor (μ := μ) (η := η) H y) X.1
    (algActFunctor (μ := μ) (η := η) H x) _ w m
  have e := componentIso_tidyIso X.1 (algActFunctor H x) (algActFunctor H y)
    (algActFunctor H (MB.tensorObj x y)) (h X).hom (h₂ X).hom (h₃ X).hom χ.hom
    (assocIsoOfUnit (algActFunctor H y) X.1 (algActFunctor H x) _ w) Γ m
  rw [hJ] at e
  refine HEq.trans (heq_of_eq (congrArg Iso.hom e)) ?_
  exact core_readInserted (congrArg (fun t => t.app (X.1.obj m)) hχ.trans_eq)
    (congrArg (fun t => t.app m) (hp.trans_eq X))
    (congrArg (fun t => A.actHom (𝟙 x) t) (congrArg (fun t => t.app m) (hy.trans_eq X)))
    (congrArg (fun t => t.app (A.actObj y m)) (hx.trans_eq X))
    (congrArg X.1.map (congrArg (fun t => t.app m) hχ.trans_eq))
    (liftModIso_app H X.1 (h X).hom (h₂ X).hom (h₃ X).hom χ.hom (hx.trans_eq X) (hy.trans_eq X)
      (hp.trans_eq X) hχ.trans_eq (hx.comparison_eq X) (hy.comparison_eq X) (hp.comparison_eq X)
      hχ.comparison_eq m)

end FarTopology.Fusion

end

/-
The cell of the braiding of two passings, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellMonoidal
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.BraidPasting
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OmegaStar

/-!
# The cell of the braiding of two passings

When the monoidality cells of a passing of `x` read as unitors and its squares as inverse
comparisons, the cell of its braiding with a passing of `y` reads as passing `x` through alpha
induction at `y`.

* `FarTopology.Fusion.IsPassing.familyIso`: the composite of two passings at an object.
* `FarTopology.Fusion.reads_braidingCell`: the reading of the component.
* `FarTopology.Fusion.cellSquare_braidingCell`: the square of the cell.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- Replacing equal 1-morphisms in a 2-morphism reads as the 2-morphism it equals. -/
theorem core_reads_heq {D : Type*} [Bicategory D] {p q r p' : D} {E : p ⟶ q} {θ θ₀ : q ⟶ r}
    {t t₀ : p ⟶ p'} {G : p' ⟶ r} (e : θ = θ₀) (e' : t = t₀) {K : E ≫ θ ⟶ t ≫ G}
    {K₀ : E ≫ θ₀ ⟶ t₀ ≫ G} (h : K ≍ K₀) :
    Reads K (readComp (Iso.refl E) (eqToIso e)) (readComp (eqToIso e') (Iso.refl G)) K₀ := by
  subst e e'
  rw [eq_of_heq h]
  simp [Reads, readComp]

/-- The reading of a composite along two equalities, the first under a pseudofunctor, is an
equality. -/
theorem readComp_map₂Iso_eqToIso {C D : Type*} [Bicategory C] [Bicategory D] (F : C ⥤ᵖ D)
    {x y : C} {d : D} {f g : x ⟶ y} (e : f = g) {q q' : F.obj y ⟶ d} (e' : q = q') :
    readComp (F.map₂Iso (eqToIso e)) (eqToIso e') =
      eqToIso (congrArg₂ (fun u v => F.map u ≫ v) e e') := by
  subst e e'
  rw [PrelaxFunctor.map₂Iso_eqToIso]
  ext
  simp [readComp]

/-- Readings of the first factor of a source and of the second factor of a target compose. -/
theorem core_readsTrans {D : Type*} [Bicategory D] {p q r q' : D} {u u₁ u₂ : p ⟶ q}
    {v v₁ : q ⟶ r} {x x₁ : p ⟶ q'} {y y₁ y₂ : q' ⟶ r} {η : u ≫ v ⟶ x ≫ y}
    {η₁ : u₁ ≫ v₁ ⟶ x₁ ≫ y₁} {η₂ : u₂ ≫ v₁ ⟶ x₁ ≫ y₂} {l : u ≅ u₁} {n : v ≅ v₁} {m : x ≅ x₁}
    {o : y ≅ y₁} {l₂ : u₁ ≅ u₂} {o₂ : y₁ ≅ y₂}
    (h : Reads η (readComp l n) (readComp m o) η₁)
    (h' : Reads η₁ (readComp l₂ (Iso.refl v₁)) (readComp (Iso.refl x₁) o₂) η₂) :
    Reads η (readComp (l ≪≫ l₂) n) (readComp m (o ≪≫ o₂)) η₂ := by
  simpa only [Iso.trans_refl] using h.transComp h'

/-- A reading along isomorphisms that are equalities, between readings of the ends, gives an
equality. -/
theorem core_heq_of_reads {D : Type*} [Bicategory D] {o p q r : D} {U u u₀ : o ⟶ p}
    {E' t' t₀' : p ⟶ r} {E t t₀ : o ⟶ q} {G g g₀ : q ⟶ r} (R : U ≅ u) (T' : E' ≅ t') (T : E ≅ t)
    (L : G ≅ g) (eu : u = u₀) (et' : t' = t₀') (et : t = t₀) (eg : g = g₀) {iu : u ≅ u₀}
    {it' : t' ≅ t₀'} {it : t ≅ t₀} {ig : g ≅ g₀} (hu : iu = eqToIso eu) (ht' : it' = eqToIso et')
    (ht : it = eqToIso et) (hg : ig = eqToIso eg) (γ : U ≫ E' ≅ E ≫ G)
    {P : u₀ ≫ t₀' ⟶ t₀ ≫ g₀}
    (h : Reads γ.hom (readComp (R ≪≫ iu) (T' ≪≫ it')) (readComp (T ≪≫ it) (L ≪≫ ig)) P) :
    (whiskerLeftIso u T'.symm ≪≫ (whiskerRightIso R.symm E' ≪≫ γ ≪≫ whiskerLeftIso E L) ≪≫
      whiskerRightIso T g).hom ≍ P := by
  subst eu et' et eg hu ht' ht hg
  refine heq_of_eq ?_
  simp only [Reads, readComp, eqToIso_refl, Iso.trans_refl, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at h ⊢
  rw [whisker_exchange T.hom L.hom, h]
  simp

/-- Associators around a cell cancel. -/
theorem core_assocCancel {D : Type*} [Bicategory D] {o₀ o₁ o₂ o₃ o₄ o₅ : D} {f : o₀ ⟶ o₁}
    {g : o₁ ⟶ o₂} {i : o₂ ⟶ o₃} {f' : o₀ ⟶ o₄} {g' : o₄ ⟶ o₅} {i' : o₅ ⟶ o₃}
    (S : f ≫ g ≫ i ⟶ (f' ≫ g') ≫ i') :
    (α_ f g i).inv ≫ ((α_ f g i).hom ≫ S ≫ (α_ f' g' i').hom) ≫ (α_ f' g' i').inv = S := by
  simp

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x y : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)}

/-- A component tensored with an identity on the right, at an object. -/
def IsPassing.rightIso (hh : IsPassing H k hlin x h)
    (Y Z : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom (h Y) (𝟙 Z)).hom.trans.app m ≅
      Y.1.χApp x (Z.1.obj m) :=
  OppEnd.readRight k (algModule MB μ η) (h Y) Z m ≪≫ hh.appIso Y (Z.1.obj m)

/-- A component tensored with an identity on the left, at an object. -/
def IsPassing.leftIso (hh : IsPassing H k hlin x h)
    (Z Y : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom (𝟙 Z) (h Y)).hom.trans.app m ≅
      Z.1.map (Y.1.χApp x m) :=
  OppEnd.readLeft k (algModule MB μ η) Z (h Y) m ≪≫ Z.1.map₂Iso (hh.appIso Y m)

/-- **The composite of two passings** at an object: first `y` and then `x` passes. -/
def IsPassing.familyIso (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin y h')
    (X : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (tensorFamily h h' X).hom.trans.app m ≅
      (algModule MB μ η).actHom (𝟙 x) (X.1.χApp y m) ≫
        X.1.χApp x ((algModule MB μ η).actObj y m) :=
  OppEnd.readTensorFamily k (algModule MB μ η) h h' X m ≪≫
    readComp (((algModule MB μ η).actBy x).map₂Iso (hh'.appIso X m))
      (hh.appIso X ((algModule MB μ η).actObj y m))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The composite of two passings reads componentwise. -/
theorem IsPassing.familyIso_eq (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin y h')
    (X : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) H k hlin
    hh.familyIso hh' X m = readComp (OppEnd.readAssoc k A (α.obj x) (α.obj y) X m)
      (readComp (hh'.leftIso (α.obj x) X m)
        (readComp (OppEnd.readAssocInv k A (α.obj x) X (α.obj y) m)
          (readComp (hh.rightIso X (α.obj y) m)
            (OppEnd.readAssoc k A X (α.obj x) (α.obj y) m)))) ≪≫ readDrop _ _ :=
  (core_readDrop
    (OppEnd.readAssoc k (algModule MB μ η) ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) X m)
    (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) (h' X) m)
    (((algModule MB μ η).actBy x).map₂Iso (hh'.appIso X m))
    (OppEnd.readAssocInv k (algModule MB μ η) ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) X
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) m)
    (OppEnd.readRight k (algModule MB μ η) (h X)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) m)
    (hh.appIso X ((algModule MB μ η).actObj y m))
    (OppEnd.readAssoc k (algModule MB μ η) X ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) m)).symm

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The comparison of a passing reads as the comparison of passing. -/
theorem IsPassing.reads_comparison (hh : IsPassing H k hlin x h)
    (X : LinearModuleEnd k (algModule MB μ η)) (c : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let f : A.actObj c (A.actObj x (X.1.obj m)) ⟶ _ := moduleActApp A β x c (X.1.obj m)
    Reads ((h X).hom.comparison c m).hom
      (readComp (Iso.refl (f ≫ A.actHom (𝟙 x) (X.1.χApp c m))) (hh.appIso X (A.actObj c m)))
      (readComp ((A.actBy c).map₂Iso (hh.appIso X m)) (Iso.refl _))
      (passComparison X.1 β x c m).hom := by
  intro A f
  rw [show (A.actBy c).map₂Iso (hh.appIso X m) = eqToIso _ from
    PrelaxFunctor.map₂Iso_eqToIso _ _ _ _]
  exact core_reads_heq _ _ (hh.comparison_eq X c m)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cell of the braiding reads as passing.** -/
theorem reads_braidingCell (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin y h')
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hh n)
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y}
    (hR : HasPassingMonoidality hh R) (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let c := (alphaPseudo (μ := μ) (η := η) H k hlin).obj y
    Reads (cellApp k A (braidingCell n R h' X).hom m)
      (readComp (hh.rightIso c X m) (hh'.familyIso hh X m))
      (readComp (hh.familyIso hh' X m) (hh.leftIso X c m))
      (passSquare X.1 β y x m).hom := by
  intro A c
  rw [hh'.familyIso_eq hh X m, hh.familyIso_eq hh' X m]
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  refine Reads.of_eq (core_braidPasting
    (OppEnd.readAssoc k A (α.obj x) c X m)
    (hh.appIso ((OppEnd.tensorAssociator k A).tensorObj c X) m)
    (OppEnd.readAssoc k A c X (α.obj x) m) (OppEnd.readAssocInv k A c X (α.obj x) m)
    (hh.rightIso c X m) (OppEnd.readAssoc k A c (α.obj x) X m) (hh.leftIso c X m)
    (hh'.rightIso X (α.obj x) m) (OppEnd.readAssoc k A X c (α.obj x) m)
    (hh'.leftIso (α.obj x) X m) (OppEnd.readAssocInv k A (α.obj x) X c m)
    (OppEnd.readAssoc k A (α.obj x) X c m)
    (hh.appIso ((OppEnd.tensorAssociator k A).tensorObj X c) m)
    (hh.rightIso X c m) (OppEnd.readAssoc k A X (α.obj x) c m) (hh.leftIso X c m)
    (cellIso k A (R c X) m) (cellIso k A ((OppEnd.tensorAssociator k A).assocUnitIso c X _) m)
    (cellIso k A (n (h' X)) m)
    (cellIso k A ((OppEnd.tensorAssociator k A).assocCounitIso (α.obj x) X c) m)
    (cellIso k A (R X c) m) (passComparison X.1 β y x m) (hR c X m)
    (OppEnd.reads_assocUnitIso k A c X _ m) ?_
    (OppEnd.reads_assocCounitIso k A (α.obj x) X c m) (hR X c m)) ?_ ?_
  · exact core_readsTrans (hn (h' X) m)
      (Reads.inv (η := (h' X).hom.comparison x m) (η' := passComparison X.1 β y x m)
        (hh'.reads_comparison X x m))
  · rfl
  · exact core_assocCancel (passSquare X.1 β y x m).hom

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The square of the cell of the braiding** is passing. -/
theorem cellSquare_braidingCell (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin y h')
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    (hn : HasPassingSquares hh n)
    {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h X Y}
    (hR : HasPassingMonoidality hh R) (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    (whiskerLeftIso _ (OppEnd.readTensorFamily k A h' h X m).symm ≪≫
      OppEnd.cellSquare k A (braidingCell n R h') X m ≪≫
      whiskerRightIso (OppEnd.readTensorFamily k A h h' X m) _).hom ≍
        (passSquare X.1 β y x m).hom := by
  intro A
  let c := (alphaPseudo (μ := μ) (η := η) H k hlin).obj y
  have h₀ : Reads (cellApp k A (braidingCell n R h' X).hom m)
      (readComp (OppEnd.readRight k A (h c) X m ≪≫ hh.appIso c (X.1.obj m))
        (OppEnd.readTensorFamily k A h' h X m ≪≫
          readComp ((A.actBy y).map₂Iso (hh.appIso X m)) (hh'.appIso X (A.actObj x m))))
      (readComp (OppEnd.readTensorFamily k A h h' X m ≪≫
          readComp ((A.actBy x).map₂Iso (hh'.appIso X m)) (hh.appIso X (A.actObj y m)))
        (OppEnd.readLeft k A X (h c) m ≪≫ X.1.map₂Iso (hh.appIso c m)))
      (passSquare X.1 β y x m).hom :=
    reads_braidingCell hh hh' hn hR X m
  exact core_heq_of_reads (OppEnd.readRight k A (h c) X m)
    (OppEnd.readTensorFamily k A h' h X m) (OppEnd.readTensorFamily k A h h' X m)
    (OppEnd.readLeft k A X (h c) m)
    (congrArg (fun t => t.app (X.1.obj m)) (hh.trans_eq c))
    (congrArg₂ (fun u v => A.actHom (𝟙 y) u ≫ v) (congrArg (fun t => t.app m) (hh.trans_eq X))
      (congrArg (fun t => t.app (A.actObj x m)) (hh'.trans_eq X)))
    (congrArg₂ (fun u v => A.actHom (𝟙 x) u ≫ v) (congrArg (fun t => t.app m) (hh'.trans_eq X))
      (congrArg (fun t => t.app (A.actObj y m)) (hh.trans_eq X)))
    (congrArg X.1.map (congrArg (fun t => t.app m) (hh.trans_eq c)))
    rfl
    (readComp_map₂Iso_eqToIso (A.actBy y) (congrArg (fun t => t.app m) (hh.trans_eq X))
      (congrArg (fun t => t.app (A.actObj x m)) (hh'.trans_eq X)))
    (readComp_map₂Iso_eqToIso (A.actBy x) (congrArg (fun t => t.app m) (hh'.trans_eq X))
      (congrArg (fun t => t.app (A.actObj y m)) (hh.trans_eq X)))
    (PrelaxFunctor.map₂Iso_eqToIso _ _ _ (congrArg (fun t => t.app m) (hh.trans_eq c)))
    (cellIso k A (braidingCell n R h' X) m) h₀

end FarTopology.Fusion

end

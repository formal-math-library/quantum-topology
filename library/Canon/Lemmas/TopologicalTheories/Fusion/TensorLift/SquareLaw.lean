/-
The naturality cells of the tensor comparison of alpha induction against the cells over it.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.AlphaCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.JoinNatural
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.SplitSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.AssocNaturality

/-!
# Naturality of the tensor comparison of alpha induction

The cell over `α f ⊗ α g` reads as the passing of `g` inside followed by the passing of `f`
outside. Hence, for cells over tensor comparisons that read as lift cells, a 2-morphism with the
components of `joinNat` is compatible with the cells.

* `FarTopology.Fusion.tensorPass`: passing `g` inside and then `f` outside.
* `FarTopology.Fusion.tensorLift_square`: the naturality cells are compatible with the cells.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

section Plain

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  {A : ModuleTwoCategory MC M} (F : ModuleTwoFunctor A A) {x x' y y' : C}

/-- Passing `g` inside and then `f` outside. -/
def tensorPass (f : x ⟶ x') (g : y ⟶ y') (m : M) :
    (A.actHom (𝟙 x) (A.actHom g (𝟙 (F.obj m))) ≫
        A.actHom f (𝟙 (A.actObj y' (F.obj m)))) ≫ actEnd F x' (F.χApp y' m) ≅
      actEnd F x (F.χApp y m) ≫
        F.map (A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ≫ A.actHom f (𝟙 (A.actObj y' m))) :=
  F.toPseudofunctor.compOver (actSquare F (𝟙 x) (passNat F g m))
    (actSquare F f (F.toPseudofunctor.idOver (F.χApp y' m)))

/-- Transformations equal to passing give squares equal to passing twice. -/
theorem tensorPass_heq (f : x ⟶ x') (g : y ⟶ y') (m : M)
    {σ : F.toPseudofunctor.comp (A.actBy x) ⟶ (A.actBy x).comp F.toPseudofunctor}
    (hσ : σ = passTrans F x)
    {r : A.actObj y (F.obj m) ⟶ F.obj (A.actObj y m)} (hr : r = F.χApp y m)
    {r' : A.actObj y' (F.obj m) ⟶ F.obj (A.actObj y' m)} (hr' : r' = F.χApp y' m)
    {q' : A.actObj x' (F.obj (A.actObj y' m)) ⟶ F.obj (A.actObj x' (A.actObj y' m))}
    (hq' : q' = F.χApp x' (A.actObj y' m))
    {P : A.actHom g (𝟙 (F.obj m)) ≫ r' ≅ r ≫ F.map (A.actHom g (𝟙 m))}
    (hP : P.hom ≍ (passNat F g m).hom)
    {Q : A.actHom f (𝟙 (F.obj (A.actObj y' m))) ≫ q' ≅
      σ.app (A.actObj y' m) ≫ F.map (A.actHom f (𝟙 (A.actObj y' m)))}
    (hQ : Q.hom ≍ (passNat F f (A.actObj y' m)).hom) :
    (Bicategory.pasteNat
      (sqVPaste ((A.actBy x).mapSquare P) ((actTrans A f).naturality r').symm)
      (sqVPaste (σ.naturality (A.actHom g (𝟙 m))) Q) ≪≫
        whiskerLeftIso _ (F.mapComp _ _).symm).hom ≍ (tensorPass F f g m).hom := by
  subst hσ hr hr' hq'
  obtain rfl : P = passNat F g m := Iso.ext (eq_of_heq hP)
  obtain rfl : Q = passNat F f (A.actObj y' m) := Iso.ext (eq_of_heq hQ)
  have h₁ : (A.actBy x).mapSquare (passNat F g m) = A.actNat (idNat (𝟙 x)) (passNat F g m) :=
    mapSquare_actLeft x _
  have h₂ : pasteNat ((actTrans A f).naturality (F.χApp y' m)).symm
      (passNat F f (A.actObj y' m)) = actSquare F f (F.toPseudofunctor.idOver (F.χApp y' m)) :=
    (congrArg (Bicategory.pasteNat · _) ((congrArg Iso.symm (actTrans_naturality A f _)).trans
      (actNat_symm (A := A) _ _).symm)).trans (actSquare_idOver F (F.χApp y' m) f).symm
  refine heq_of_eq (congrArg Iso.hom (congrArg (· ≪≫ whiskerLeftIso _ (F.mapComp _ _).symm) ?_))
  exact (Bicategory.pasteNat_sqVPaste _ _ _ _).trans (congrArg₂ Bicategory.sqVPaste
    (congrArg (Bicategory.pasteNat · _) h₁) h₂)

/-- A cell between readings, with its ends replaced, is the cell it reads as. -/
theorem core_cancelRead {D : Type*} [Bicategory D] {a b c d : D} {F₁ af : a ⟶ b} {p t : a ⟶ c}
    {p' t' : b ⟶ d} {F₂ Tf : c ⟶ d} (et : t = p) (et' : t' = p') (R : F₁ ≅ af) (L : F₂ ≅ Tf)
    (γ : F₁ ≫ t' ≅ t ≫ F₂) (P : af ≫ p' ≅ p ≫ Tf)
    (hγ : γ.hom ≍ R.hom ▷ p' ≫ P.hom ≫ p ◁ L.inv) :
    (whiskerRightIso R.symm t' ≪≫ γ ≪≫ whiskerLeftIso t L).hom ≍ P.hom := by
  subst et et'
  refine heq_of_eq ?_
  simp [eq_of_heq hγ]

/-- Squares between equal ends lie over one another when equal ones do. -/
theorem core_overCell_congr {A₀ D : Type*} [Bicategory A₀] [Bicategory D] {G : A₀ ⥤ᵖ D}
    {z w : D} {X Y : A₀} {e e₀ : z ⟶ G.obj X} {e' e₀' : w ⟶ G.obj Y} {u u' u₀ u₀' : z ⟶ w}
    {p p' p₀ p₀' : X ⟶ Y} {n : u ≫ e' ≅ e ≫ G.map p} {n' : u' ≫ e' ≅ e ≫ G.map p'}
    {n₀ : u₀ ≫ e₀' ≅ e₀ ≫ G.map p₀} {n₀' : u₀' ≫ e₀' ≅ e₀ ≫ G.map p₀'} {t : u ⟶ u'}
    {s : p ⟶ p'} {t₀ : u₀ ⟶ u₀'} {s₀ : p₀ ⟶ p₀'} (he : e = e₀) (he' : e' = e₀') (hu : u = u₀)
    (hu' : u' = u₀') (hp : p = p₀) (hp' : p' = p₀') (hn : n.hom ≍ n₀.hom)
    (hn' : n'.hom ≍ n₀'.hom) (ht : t ≍ t₀) (hs : s ≍ s₀) (h : G.OverCell n₀ n₀' t₀ s₀) :
    G.OverCell n n' t s := by
  subst he he' hu hu' hp hp'
  obtain rfl : n = n₀ := Iso.ext (eq_of_heq hn)
  obtain rfl : n' = n₀' := Iso.ext (eq_of_heq hn')
  rw [eq_of_heq ht, eq_of_heq hs]
  exact h

/-- Composites of equal squares are equal. -/
theorem core_compOver_heq {A₀ D : Type*} [Bicategory A₀] [Bicategory D] {G : A₀ ⥤ᵖ D}
    {z w x : D} {X Y Z : A₀} {e e₀ : z ⟶ G.obj X} {e' e₀' : w ⟶ G.obj Y}
    {e'' e₀'' : x ⟶ G.obj Z} {u u₀ : z ⟶ w} {v v₀ : w ⟶ x} {p p₀ : X ⟶ Y} {q q₀ : Y ⟶ Z}
    {n : u ≫ e' ≅ e ≫ G.map p} {m : v ≫ e'' ≅ e' ≫ G.map q}
    {n₀ : u₀ ≫ e₀' ≅ e₀ ≫ G.map p₀} {m₀ : v₀ ≫ e₀'' ≅ e₀' ≫ G.map q₀} (he : e = e₀)
    (he' : e' = e₀') (he'' : e'' = e₀'') (hu : u = u₀) (hv : v = v₀) (hp : p = p₀) (hq : q = q₀)
    (hn : n.hom ≍ n₀.hom) (hm : m.hom ≍ m₀.hom) :
    (G.compOver n m).hom ≍ (G.compOver n₀ m₀).hom := by
  subst he he' he'' hu hv hp hq
  obtain rfl : n = n₀ := Iso.ext (eq_of_heq hn)
  obtain rfl : m = m₀ := Iso.ext (eq_of_heq hm)
  rfl

/-- Squares between read ends lie over one another if they do between the ends they read as. -/
theorem core_overCell_reread {A₀ D : Type*} [Bicategory A₀] [Bicategory D] {G : A₀ ⥤ᵖ D}
    {a b c d : D} {X Y W Z : A₀} {e₀ ē₀ : a ⟶ G.obj X} {e₁ ē₁ : b ⟶ G.obj Y} {r : a ⟶ c}
    {r' : c ⟶ d} {e₂ : d ⟶ G.obj Z} {e₃ : c ⟶ G.obj W} {u : a ⟶ b} {v : b ⟶ d} {p : X ⟶ Y}
    {q : Y ⟶ Z} {p₀ : X ⟶ W} {p₁ : W ⟶ Z} (R₀ : e₀ ≅ ē₀) (R₁ : e₁ ≅ ē₁)
    (S : u ≫ ē₁ ≅ ē₀ ≫ G.map p) (T₁ : v ≫ e₂ ≅ e₁ ≫ G.map q)
    (T₀ : r ≫ e₃ ≅ e₀ ≫ G.map p₀) (P : r' ≫ e₂ ≅ e₃ ≫ G.map p₁)
    {t : u ≫ v ⟶ r ≫ r'} {s : p ≫ q ⟶ p₀ ≫ p₁}
    (h : G.OverCell (G.compOver S (T₁ ≪≫ whiskerRightIso R₁ _))
      (G.compOver (T₀ ≪≫ whiskerRightIso R₀ _) P) t s) :
    G.OverCell
      (G.compOver (whiskerLeftIso u R₁ ≪≫ S ≪≫ whiskerRightIso R₀.symm _) T₁)
      (G.compOver T₀ P) t s := by
  have hl : (G.compOver (whiskerLeftIso u R₁ ≪≫ S ≪≫ whiskerRightIso R₀.symm _) T₁).hom =
      (G.compOver S (T₁ ≪≫ whiskerRightIso R₁ _)).hom ≫ R₀.inv ▷ G.map (p ≫ q) := by
    simp only [Pseudofunctor.compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
    rw [whisker_exchange]
    simp
  have hr : (G.compOver (T₀ ≪≫ whiskerRightIso R₀ _) P).hom =
      (G.compOver T₀ P).hom ≫ R₀.hom ▷ G.map (p₀ ≫ p₁) := by
    simp only [Pseudofunctor.compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
    rw [whisker_exchange]
    simp
  unfold Pseudofunctor.OverCell LegsComm at h ⊢
  rw [hr] at h
  rw [hl, Category.assoc, ← whisker_exchange, ← reassoc_of% h, hom_inv_whiskerRight,
    Category.comp_id]

end Plain

open OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x x' y y' : B}
  {h₁ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h₁' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x')}
  {h₂ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y)}
  {h₂' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y')}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The square of the cell of alpha induction is passing. -/
theorem cellSquare_alphaCell (hh : IsPassing H k hlin x h₁) (hh' : IsPassing H k hlin x' h₁')
    (f : x ⟶ x') (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (cellSquare k (algModule MB μ η) (alphaCell hh hh' f) X m).hom ≍
      (passNat X.1 f m).hom := by
  have et : (h₁ X).hom.trans.app m = X.1.χApp x m :=
    congrArg (fun t => t.app m) (hh.trans_eq X)
  have et' : (h₁' X).hom.trans.app m = X.1.χApp x' m :=
    congrArg (fun t => t.app m) (hh'.trans_eq X)
  refine core_cancelRead et et'
    (readRight k (algModule MB μ η) ((alphaPseudo (μ := μ) (η := η) H k hlin).map f) X m)
    (readLeft k (algModule MB μ η) X ((alphaPseudo (μ := μ) (η := η) H k hlin).map f) m)
    (cellIso k (algModule MB μ η) (alphaCell hh hh' f X) m) (passNat X.1 f m)
    ((alphaCell_app hh hh' f X m).trans (heq_of_eq (congrArg (_ ≫ _ ≫ _ ◁ ·)
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)))))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The square of the tensor of two cells of alpha induction passes one after the other. -/
theorem tensorSquare_alphaCell (hx : IsPassing H k hlin x h₁) (hx' : IsPassing H k hlin x' h₁')
    (hy : IsPassing H k hlin y h₂) (hy' : IsPassing H k hlin y' h₂') (f : x ⟶ x') (g : y ⟶ y')
    (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (tensorSquare k (algModule MB μ η) (alphaCell hx hx' f) (alphaCell hy hy' g) X m).hom ≍
      (tensorPass X.1 f g m).hom :=
  tensorPass_heq X.1 f g m (hx.trans_eq X) (congrArg (fun t => t.app m) (hy.trans_eq X))
    (congrArg (fun t => t.app m) (hy'.trans_eq X))
    (congrArg (fun t => t.app ((algModule MB μ η).actObj y' m)) (hx'.trans_eq X))
    (cellSquare_alphaCell hy hy' g X m) (cellSquare_alphaCell hx hx' f X _)

variable {h₃ : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y))}
  {h₃' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x' y'))}
  {χ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y)}
  {χ' : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x')
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y') ⟶
      (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x' y')}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The naturality cells of the tensor comparison are compatible with the cells**, when the
cells over the comparisons read as lift cells and the naturality cell as joining. -/
theorem tensorLift_square (hx : IsPassing H k hlin x h₁) (hx' : IsPassing H k hlin x' h₁')
    (hy : IsPassing H k hlin y h₂) (hy' : IsPassing H k hlin y' h₂')
    (h : IsPassing H k hlin (MB.tensorObj x y) h₃)
    (h' : IsPassing H k hlin (MB.tensorObj x' y') h₃')
    (hχ : χ.hom.trans = pairTrans (algModule MB μ η) x y)
    (hχ' : χ'.hom.trans = pairTrans (algModule MB μ η) x' y')
    {T : CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      (tensorFamily h₁ h₂) h₃ χ}
    {T' : CellOver (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
      (tensorFamily h₁' h₂') h₃' χ'}
    (hT : ∀ X m, (cellSquare k (algModule MB μ η) T X m ≪≫ whiskerRightIso
      (readTensorFamily k (algModule MB μ η) h₁ h₂ X m) _).hom ≍ (liftCell X.1 x y m).hom)
    (hT' : ∀ X m, (cellSquare k (algModule MB μ η) T' X m ≪≫ whiskerRightIso
      (readTensorFamily k (algModule MB μ η) h₁' h₂' X m) _).hom ≍ (liftCell X.1 x' y' m).hom)
    {f : x ⟶ x'} {g : y ⟶ y'}
    {N : (OppEnd.monoidal k (algModule MB μ η)).tensorHom
        ((alphaPseudo (μ := μ) (η := η) H k hlin).map f)
        ((alphaPseudo (μ := μ) (η := η) H k hlin).map g) ≫ χ' ≅
      χ ≫ (alphaPseudo (μ := μ) (η := η) H k hlin).map (MB.tensorHom f g)}
    (hN : ∀ n, cellApp k (algModule MB μ η) N.hom n ≍ (joinNat (algModule MB μ η) f g n).hom) :
    CellCompatible (compCell (tensorCell (alphaCell hx hx' f) (alphaCell hy hy' g)) T')
      (compCell T (alphaCell h h' (MB.tensorHom f g))) N.hom := by
  let A := algModule MB μ η
  refine cellCompatible_of_overCell k A fun X m => ?_
  rw [cellSquare_compCell, cellSquare_compCell, cellSquare_tensorCell]
  refine core_overCell_reread (G := X.1.toPseudofunctor) (X := A.actObj x (A.actObj y m))
    (Y := A.actObj x' (A.actObj y' m)) (readTensorFamily k A h₁ h₂ X m)
    (readTensorFamily k A h₁' h₂' X m) _ _ _ _ ?_
  have e₁ := congrArg (fun t => t.app m) (hy.trans_eq X)
  have e₁' := congrArg (fun t => t.app m) (hy'.trans_eq X)
  have e₂ := congrArg (fun t => t.app (A.actObj y m)) (hx.trans_eq X)
  have e₂' := congrArg (fun t => t.app (A.actObj y' m)) (hx'.trans_eq X)
  have e₃ := congrArg (fun t => t.app m) (h.trans_eq X)
  have e₃' := congrArg (fun t => t.app m) (h'.trans_eq X)
  have c₀ := congrArg₂ (fun r q => A.actHom (𝟙 x) r ≫ q) e₁ e₂
  have c₁ := congrArg₂ (fun r q => A.actHom (𝟙 x') r ≫ q) e₁' e₂'
  have u₀ := congrArg (fun t => t.app (X.1.obj m)) hχ
  have u₁ := congrArg (fun t => t.app (X.1.obj m)) hχ'
  have p₀ := congrArg (fun t => t.app m) hχ
  have p₁ := congrArg (fun t => t.app m) hχ'
  exact core_overCell_congr c₀ e₃' (congrArg _ u₁) (congrArg (· ≫ _) u₀) (congrArg _ p₁)
    (congrArg (· ≫ _) p₀)
    (core_compOver_heq c₀ c₁ e₃' rfl u₁ rfl p₁ (tensorSquare_alphaCell hx hx' hy hy' f g X m)
      (hT' X m))
    (core_compOver_heq c₀ e₃ e₃' u₀ rfl p₀ rfl (hT X m)
      (cellSquare_alphaCell h h' (MB.tensorHom f g) X m))
    (hN (X.1.obj m)) (hN m) (overCell_joinNat X.1 f g m)

end FarTopology.Fusion

end

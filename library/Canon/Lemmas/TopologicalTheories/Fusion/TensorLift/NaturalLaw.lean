/-
The cells over joins are natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellNatural
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.FamilySquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Pairing
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Transformations

/-!
# The cells over joins are natural

* `FarTopology.Fusion.reads_pairCell`: the cell over a join reads as the lift cell.
* `FarTopology.Fusion.pairCell_natural`: it is natural along squares of passings.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {D : Type*} [Bicategory D] {D' : Type*} [Bicategory D']

/-- Pseudofunctors send the trivial equality isomorphism to the identity. -/
theorem map₂Iso_eqToIso_refl (F : D ⥤ᵖ D') {m m' : D} (f : m ⟶ m') :
    F.map₂Iso (eqToIso (rfl : f = f)) = Iso.refl (F.map f) :=
  Iso.ext (F.map₂_id f)

/-- Readings of composites compose with readings whose outer legs are trivial. -/
theorem Reads.trans_readComp_outer {a b c a' : D} {f f₁ : a ⟶ b} {g g₁ g₂ : b ⟶ c}
    {h h₁ h₂ : a ⟶ a'} {l l₁ : a' ⟶ c} {e : f ≅ f₁} {d : g ≅ g₁} {d₂ : g₁ ≅ g₂} {p : h ≅ h₁}
    {p₂ : h₁ ≅ h₂} {q : l ≅ l₁} {η : f ≫ g ⟶ h ≫ l} {η₁ : f₁ ≫ g₁ ⟶ h₁ ≫ l₁}
    {η₂ : f₁ ≫ g₂ ⟶ h₂ ≫ l₁} (H : Reads η (readComp e d) (readComp p q) η₁)
    (H₂ : Reads η₁ (readComp (Iso.refl f₁) d₂) (readComp p₂ (Iso.refl l₁)) η₂) :
    Reads η (readComp e (d ≪≫ d₂)) (readComp (p ≪≫ p₂) q) η₂ := by
  simpa using Reads.trans_readComp H H₂

/-- Equal transformations have the same squares. -/
theorem reads_naturality_of_eq {F G : D ⥤ᵖ D'} {t t' : F ⟶ G} (h : t = t') {m m' : D}
    (g : m ⟶ m') :
    Reads (t.naturality g).hom
      (readComp (Iso.refl (F.map g)) (eqToIso (congrArg (fun z => z.app m') h)))
      (readComp (eqToIso (congrArg (fun z => z.app m) h)) (Iso.refl (G.map g)))
      (t'.naturality g).hom := by
  subst h
  simp [Reads, readComp]

/-- The inverse squares at equal 1-morphisms are equal. -/
theorem reads_naturality_inv_of_eq {F G : D ⥤ᵖ D'} (t : F ⟶ G) {m m' : D} {f f' : m ⟶ m'}
    (h : f = f') :
    Reads (t.naturality f).inv
      (readComp (Iso.refl (t.app m)) (G.map₂Iso (eqToIso h)))
      (readComp (F.map₂Iso (eqToIso h)) (Iso.refl (t.app m')))
      (t.naturality f').inv := by
  subst h
  simp [Reads, readComp, map₂Iso_eqToIso_refl, -eqToIso_refl]

/-- A cell whose square reads as a given one reads as it. -/
theorem core_reads_square {P : Type*} [Bicategory P] (G : P ⥤ᵖ D) (G' : D' ⥤ᵖ D) {a b : P}
    {c c' : D'} {e : D} {R : G.obj a ⟶ e} {n n₀ : G.obj a ⟶ e} {t t₀ : e ⟶ G'.obj c'}
    {F : G.obj a ⟶ G'.obj c} {p p₀ : a ⟶ b} {q q₀ : G.obj b ⟶ G'.obj c}
    {L : G'.obj c ⟶ G'.obj c'} {z z₀ : c ⟶ c'} (γ : R ≫ t ≅ F ≫ L) (rR : R ≅ n)
    (lL : L ≅ G'.map z) (RT : F ≅ G.map p ≫ q) (κ : n₀ ≫ t₀ ≅ (G.map p₀ ≫ q₀) ≫ G'.map z₀)
    (hn : n = n₀) (ht : t = t₀) (hp : p = p₀) (hq : q = q₀) (hz : z = z₀)
    (h : ((whiskerRightIso rR.symm t ≪≫ γ ≪≫ whiskerLeftIso F lL) ≪≫
      whiskerRightIso RT (G'.map z)).hom ≍ κ.hom) :
    Reads γ.hom (readComp (rR ≪≫ eqToIso hn) (eqToIso ht))
      (readComp (RT ≪≫ readComp (G.map₂Iso (eqToIso hp)) (eqToIso hq))
        (lL ≪≫ G'.map₂Iso (eqToIso hz))) κ.hom := by
  subst hn ht hp hq hz
  rw [← eq_of_heq h, map₂Iso_eqToIso_refl, map₂Iso_eqToIso_refl]
  simp [Reads, readComp, whisker_exchange]

end Plain

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x y : B}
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

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cell over a join reads as the lift cell.** -/
theorem reads_pairCell (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h₂)
    (hp : IsPassing H k hlin (MB.tensorObj x y) h₃) (hχ : IsPairing H k hlin x y χ)
    (X : LinearModuleEnd k (algModule MB μ η)) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Reads (cellApp k (algModule MB μ η) (pairCell hx hy hp hχ X).hom m)
      (readComp (OppEnd.readRight k (algModule MB μ η) χ X m ≪≫ hχ.appIso (X.1.obj m))
        (hp.appIso X m))
      (readComp (OppEnd.readTensorFamily k (algModule MB μ η) h h₂ X m ≪≫
          readComp ((algActFunctor (μ := μ) (η := η) H x).toPseudofunctor.map₂Iso (hy.appIso X m))
            (hx.appIso X ((algModule MB μ η).actObj y m)))
        (OppEnd.readLeft k (algModule MB μ η) X χ m ≪≫
          X.1.toPseudofunctor.map₂Iso (hχ.appIso m)))
      (liftCell X.1 x y m).hom :=
  core_reads_square (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor X.1.toPseudofunctor
    (cellIso k (algModule MB μ η) (pairCell hx hy hp hχ X) m)
    (OppEnd.readRight k (algModule MB μ η) χ X m) (OppEnd.readLeft k (algModule MB μ η) X χ m)
    (OppEnd.readTensorFamily k (algModule MB μ η) h h₂ X m) (liftCell X.1 x y m) _ _ _ _ _
    (cellSquare_pairCell hx hy hp hχ X m)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cells over joins are natural.** -/
theorem pairCell_natural (hx : IsPassing H k hlin x h) (hy : IsPassing H k hlin y h₂)
    (hp : IsPassing H k hlin (MB.tensorObj x y) h₃) (hχ : IsPairing H k hlin x y χ)
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    {n₂ : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h₂}
    {n₃ : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h₃}
    (hn : HasPassingSquares hx n) (hn₂ : HasPassingSquares hy n₂)
    (hn₃ : HasPassingSquares hp n₃) :
    CellNatural (tensorFamilySquares n n₂) n₃ (pairCell hx hy hp hχ) := by
  intro X X' θ
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  let αx := (algActFunctor (μ := μ) (η := η) H x).toPseudofunctor
  let t := θ.hom.trans.app m
  have hf := OppEnd.reads_tensorFamilySquares k A n n₂ θ m (hy.appIso X m) (hy.appIso X' m)
    (hx.appIso X (A.actObj y m)) (hx.appIso X' (A.actObj y m))
    (Sy := (θ.hom.comparison y m).symm) (hn₂ θ m)
    (Sx := (θ.hom.comparison x (A.actObj y m)).symm) (hn θ (A.actObj y m))
  have i₁ : Reads _ _ _ _ := Reads.trans_readComp_outer
    (OppEnd.reads_tensorInterchange k A θ χ m)
    (reads_naturality_inv_of_eq θ.hom.trans (congrArg (fun z => z.app m) hχ.trans_eq))
  have i₂ : Reads _ _ _ _ := Reads.trans_readComp_outer
    (Reads.inv (η := cellIso k A
        ((OppEnd.tensorAssociator k A).tensorInterchange χ θ) m)
      (η' := (χ.hom.trans.naturality t).symm) (OppEnd.reads_tensorInterchange k A χ θ m))
    (reads_naturality_of_eq hχ.trans_eq t)
  have l₁ : Reads _ _ _ _ := Reads.associator_inv.comp
    ((hf.whiskerRight (ep := OppEnd.readLeft k A X' χ m ≪≫
        X'.1.toPseudofunctor.map₂Iso (hχ.appIso m))).comp
      (Reads.associator.comp ((i₁.whiskerLeft
        (ep := OppEnd.readTensorFamily k A h h₂ X m ≪≫
          readComp (αx.map₂Iso (hy.appIso X m)) (hx.appIso X (A.actObj y m)))).comp
        Reads.associator_inv)))
  have l₂ : Reads _ _ _ _ := ((reads_pairCell hx hy hp hχ X' m).whiskerLeft
    (ep := OppEnd.readLeft k A ((OppEnd.monoidal k A).tensorObj (α.obj x) (α.obj y)) θ m)).comp l₁
  have r₁ : Reads _ _ _ _ := Reads.associator_inv.comp
    ((i₂.whiskerRight (ep := hp.appIso X' m)).comp
      (Reads.associator.comp ((Reads.whiskerLeft
        (ep := OppEnd.readRight k A χ X m ≪≫ hχ.appIso (X.1.obj m)) (hn₃ θ m)).comp
          Reads.associator_inv)))
  have r₂ : Reads _ _ _ _ := r₁.comp ((reads_pairCell hx hy hp hχ X m).whiskerRight
    (ep := OppEnd.readRight k A θ (α.obj (MB.tensorObj x y)) m))
  have hlift := liftCell_transformation θ.hom x y m
  have e : αx.mapSquare (θ.hom.comparison y m).symm =
      A.actNat (Iso.refl (𝟙 x ≫ 𝟙 x)).symm (cmpSq θ.hom y m) :=
    (mapSquare_actLeft x _).trans (congrArg (fun z => A.actNat z _)
      ((idNat_id_eq_refl x).trans (Iso.ext rfl)))
  unfold SquareComm at hlift
  simp only [cmpSq₂] at hlift
  rw [← e] at hlift
  exact Reads.eq l₂ r₂ hlift

end FarTopology.Fusion

end

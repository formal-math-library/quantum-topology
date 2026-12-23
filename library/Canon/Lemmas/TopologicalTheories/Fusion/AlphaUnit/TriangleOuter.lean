/-
The squares of the two unit cells in the open triangle, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleEnds

/-!
# The outer squares of the open triangle

At an object the squares of `1 ⊗ γ` and of `δ ⊗ 1` read as the squares of the two cancellations
that are the values of `γ` and of `δ`.

* `FarTopology.Fusion.JoinSquares.leftCancelAt`, `FarTopology.Fusion.JoinSquares.rightCancelAt`:
  the values.
* `FarTopology.Fusion.JoinSquares.reads_unitLast`, `FarTopology.Fusion.JoinSquares.reads_unitRight`:
  the squares.
-/

universe w₀ w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u} [Bicategory.{w, v} Q] {o p q : Q}

/-- A leg with a constraint behind reads along it. -/
theorem core_legBehind {x : o ⟶ p} {f' : p ⟶ p} {φ : x ⟶ x} (hφ : φ = 𝟙 x) {i : 𝟙 p ⟶ f'}
    {i' : f' ≅ 𝟙 p} (hi : i = i'.inv) :
    Reads (φ ▷ 𝟙 p ≫ x ◁ i) (ρ_ x ≪≫ Iso.refl x) (Iso.refl (x ≫ f'))
      ((ρ_ x).symm ≪≫ whiskerLeftIso x i'.symm).hom := by
  subst hφ hi
  simp [Reads]

/-- A reading along an equal isomorphism of the first target factor. -/
theorem Reads.congr_source {f g : o ⟶ q} {x x' : o ⟶ p} {y y' : p ⟶ q} {θ : f ⟶ x ≫ y}
    {ef : f ≅ g} {ex ex₂ : x ≅ x'} {ey : y ≅ y'} {τ : g ⟶ x' ≫ y'}
    (h : Reads θ ef (readComp ex ey) τ) (he : ex = ex₂) : Reads θ ef (readComp ex₂ ey) τ :=
  he ▸ h

/-- The end of two identities reads as a unitor along any equal reading of the identities. -/
theorem core_readUnitEndVia {x : o ⟶ o} {z z' : o ⟶ p} {τ τ' : x ≅ 𝟙 o} (h : τ' = τ)
    (e : z ≅ z') :
    Reads (whiskerRightIso τ z ≪≫ λ_ z).hom (readComp τ' e) e (λ_ z').hom :=
  h ▸ core_readUnitEnd τ e

/-- A reading of two identities is a unitor after the constraint. -/
theorem core_readIdentities {g : o ⟶ o} (u : g ≅ 𝟙 o) (τ : g ≫ 𝟙 o ≅ 𝟙 o)
    (h : τ.hom = (ρ_ g).hom ≫ u.hom) :
    (whiskerRightIso u (𝟙 o) ≪≫ λ_ (𝟙 o)) ≪≫ Iso.refl (𝟙 o) = τ :=
  Iso.ext (Eq.trans (by simp [unitors_equal]) h.symm)

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] (G : P ⥤ᵖ Q) {n : P}

/-- An image with a constraint in front reads along it. -/
theorem core_legFront {y : n ⟶ n} {j : 𝟙 n ⟶ y} {j' : 𝟙 n ≅ y} (hj : j = j'.hom)
    {r : G.obj n ⟶ q} {ψ : r ⟶ r} (hψ : ψ = 𝟙 r) :
    Reads (G.map₂ j ▷ r ≫ G.map y ◁ ψ)
      ((whiskerRightIso (G.mapId n) r ≪≫ λ_ r) ≪≫ Iso.refl r) (Iso.refl (G.map y ≫ r))
      ((λ_ r).symm ≪≫ whiskerRightIso ((G.mapId n).symm ≪≫ G.map₂Iso j') r).hom := by
  subst hψ hj
  simp [Reads]

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  {hlin : MB.IsLinear k}
  {χe : Bicategory.Equivalence
    (((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor)
    (MB.tensor.comp (alphaPseudo H k hlin))}
  (hχ : JoinSquares H k hlin χe.hom)
  {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
    (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χe.hom x y z}
  (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
    (hχ.readSource x y z m) (hχ.readTarget x y z m) (joinCell (algModule MB μ η) x y z m).hom)
  {J : (endMonad MB.toTensorAssociator μ η).Alg}
  (hJ : ∀ (X Y : LinearModuleEnd k (algModule MB μ η)) (t t' : X ⟶ Y),
    Function.Bijective ((endEval X Y J).map : (t ⟶ t') → _))
  (a c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg)

namespace JoinSquares

/-- The image under `a` of the value of `γ` at an object. -/
def leftCancelAt : LeftCancel (algModule MB μ η) a c m :=
  (((algModule MB μ η).actBy a).mapComp₃ _ _ _).symm ≪≫
    ((algModule MB μ η).actBy a).map₂Iso ((hχ.readUnitLeft c m).symm ≪≫
      (cellIso k (algModule MB μ η) (hχ.leftUnitCellAt hJ c) m).symm ≪≫
      readLeftUnitor ((alphaPseudo H k hlin).obj c) m) ≪≫
    ((algModule MB μ η).actBy a).mapId _

/-- The value of `δ` at an object. -/
def rightCancelAt (z : (endMonad MB.toTensorAssociator μ η).Alg) :
    RightCancel (algModule MB μ η) a z :=
  (hχ.readUnitRight a z).symm ≪≫ cellIso k (algModule MB μ η) (hχ.rightUnitCellAt hJ a) z ≪≫
    readRightUnitor ((alphaPseudo H k hlin).obj a) z

/-- The left leg of the square of `1 ⊗ γ`, read at an object. -/
def readLastLeg :
    ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom
        (𝟙 ((alphaPseudo (μ := μ) (η := η) H k hlin).obj a))
        ((OppEnd.tensorUnit k (algModule MB μ η)).lApp
          ((alphaPseudo H k hlin).obj c))).hom.trans.app m ≅
      𝟙 ((algModule MB μ η).actObj a ((algModule MB μ η).actObj c m)) :=
  OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo H k hlin).obj a) _ m ≪≫
    ((alphaPseudo H k hlin).obj a).1.map₂Iso
      (readLeftUnitor ((alphaPseudo H k hlin).obj c) m) ≪≫
    ((alphaPseudo H k hlin).obj a).1.mapId _

/-- The left leg of the square of `δ ⊗ 1`, read at an object. -/
def readRightLeg :
    ((OppEnd.tensorAssociator k (algModule MB μ η)).tensorHom
        ((OppEnd.tensorUnit k (algModule MB μ η)).rApp
          ((alphaPseudo (μ := μ) (η := η) H k hlin).obj a))
        (𝟙 ((alphaPseudo H k hlin).obj c))).hom.trans.app m ≅
      𝟙 ((algModule MB μ η).actObj a ((algModule MB μ η).actObj c m)) :=
  OppEnd.readRight k (algModule MB μ η) _ ((alphaPseudo H k hlin).obj c) m ≪≫
    readRightUnitor ((alphaPseudo H k hlin).obj a) ((algModule MB μ η).actObj c m)

/-- **The square of `1 ⊗ γ` reads as the square of the value of `γ`.** -/
theorem reads_unitLast :
    Reads (cellIso k (algModule MB μ η) ((hχ.unitData hω hJ).unitLast a c) m).hom
      (readComp (readLastLeg a c m) (hχ.appIso a c m))
      (readComp (hχ.readEndRight hω hJ a c m) (Iso.refl
        ((algModule MB μ η).actHom (MB.tensorHom (𝟙 a) (MB.tensorUnit.lApp c)) (𝟙 m))))
      (unitLeftSquare (algModule MB μ η) a c m (hχ.leftCancelAt hJ a c m)).hom := by
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  let D := hχ.unitData hω hJ
  let l := MB.tensorUnit.lApp c
  let Γ := cellIso k A (hχ.leftUnitCellAt hJ c) m
  let w := A.actHom (𝟙 a) (A.actHom l (𝟙 m))
  let T : w ≅ w ≫ A.actHom (𝟙 a) (𝟙 (A.actObj c m)) :=
    (ρ_ w).symm ≪≫ whiskerLeftIso w (A.actIdIso a (A.actObj c m)).symm
  have h₀ := (OppEnd.reads_tensorNat_left k A (α.obj a) (D.γSquare c) m).transComp
    (core_readLeftCell (A.actBy a) Γ (readLeftUnitor (α.obj c) m)
      (OppEnd.readRight k A hχ.unitHom (α.obj c) m) (hχ.appIso MB.tensorUnit.unit c m))
  have ht : Reads (cellIso k A ((OppEnd.tensorAssociator k A).tensorHomIso (α.mapId a).symm
      (Iso.refl (α.map l))) m).hom (OppEnd.readLeft k A (α.obj a) (α.map l) m ≪≫ Iso.refl w)
      (Iso.refl _) T.hom := by
    refine core_legBehind ((A.actBy a).map₂_id _) ?_
    exact congrArg Iso.inv (Iso.ext (curryPseudo_mapId_app (μ := μ) (η := η) a (A.actObj c m)) :
      cellIso k A (α.mapId a) (A.actObj c m) = A.actIdIso a (A.actObj c m))
  have hs := (Reads.changeRight (T := T)
      (n := cellIso k A ((OppEnd.tensorAssociator k A).tensorNat
        (Iso.refl (𝟙 (α.obj a) ≫ 𝟙 (α.obj a))) (D.γSquare c)) m) h₀ ht).of_eq
    (θ := (cellIso k A ((OppEnd.tensorAssociator k A).tensorNat (D.idSquare a) (D.γSquare c))
      m).hom) (congrArg (fun n => (cellIso k A n m).hom)
        (D.tensorNat_idSquare_left a (D.γSquare c))) rfl
  have hp := hs.pasteNat (reads_of_squareComm (hχ.squareComm (𝟙 a) l m))
  have hx : OppEnd.readLeft k A (α.obj a) (𝟙 (α.obj c)) m ≪≫ (α.obj a).1.mapId _ =
      cellIso k A ((OppEnd.tensorAssociator k A).tensorIdIso (α.obj a) (α.obj c)) m :=
    Iso.ext (OppEnd.cellApp_tensorIdIso k A (α.obj a) (α.obj c) m).symm
  have he' : Reads (cellIso k A (D.unitEnd a c) m).hom
      (readComp (OppEnd.readLeft k A (α.obj a) (𝟙 (α.obj c)) m ≪≫ (α.obj a).1.mapId _)
        (hχ.appIso a c m)) (hχ.appIso a c m) (λ_ (actInvApp A a c m)).hom := by
    exact core_readUnitEndVia hx (hχ.appIso a c m)
  refine ((hp.conjSquare (e := Iso.refl _) (E := Iso.refl _) Reads.id he').of_eq ?_ ?_).congr_source
    (congrArg (fun x => readComp x (hχ.appIso a (MB.tensorObj MB.tensorUnit.unit c) m))
      (Iso.trans_assoc _ _ _).symm)
  · rfl
  · exact congrArg Iso.hom
      (core_readCancelSquare (hχ.leftCancelAt hJ a c m) T (joinNat A (𝟙 a) l m)
        (joinNat_midLeg A a _ l m))

/-- **The square of `δ ⊗ 1` reads as the square of the value of `δ`.** -/
theorem reads_unitRight :
    Reads (cellIso k (algModule MB μ η) ((hχ.unitData hω hJ).unitRight a c) m).hom
      (readComp (readRightLeg a c m) (hχ.appIso a c m))
      (readComp (hχ.readEndLeft hω hJ a c m) (Iso.refl
        ((algModule MB μ η).actHom (MB.tensorHom (MB.tensorUnit.rApp a) (𝟙 c)) (𝟙 m))))
      (unitRightSquare (algModule MB μ η) a c m
        (hχ.rightCancelAt hJ a ((algModule MB μ η).actObj c m))).hom := by
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  let D := hχ.unitData hω hJ
  let z := A.actObj c m
  let r := MB.tensorUnit.rApp a
  let w := A.actHom r (𝟙 z)
  let aI := MB.tensorObj a MB.tensorUnit.unit
  let T : w ≅ (A.actBy aI).map (A.actHom (𝟙 c) (𝟙 m)) ≫ w :=
    (λ_ w).symm ≪≫ whiskerRightIso (((A.actBy aI).mapId z).symm ≪≫
      (A.actBy aI).map₂Iso (A.actIdIso c m).symm) w
  have h₀ := (OppEnd.reads_tensorNat_right k A (D.δEndSquare a) (α.obj c) m).transComp
    (core_readRightCell (cellIso k A (hχ.rightUnitCellAt hJ a) z)
      (readRightUnitor (α.obj a) z) (OppEnd.readLeft k A (α.obj a) hχ.unitHom z)
      (hχ.appIso a MB.tensorUnit.unit z))
  have ht : Reads (cellIso k A ((OppEnd.tensorAssociator k A).tensorHomIso (Iso.refl (α.map r))
      (α.mapId c).symm) m).hom (OppEnd.readRight k A (α.map r) (α.obj c) m ≪≫ Iso.refl w)
      (Iso.refl _) T.hom := by
    refine core_legFront (A.actBy aI) (y := A.actHom (𝟙 c) (𝟙 m))
      (j := cellApp k A (α.mapId c).inv m) (j' := (A.actIdIso c m).symm) (r := w)
      (ψ := cellApp k A (Iso.refl (α.map r)).hom z) ?_ rfl
    exact congrArg Iso.inv (Iso.ext (curryPseudo_mapId_app (μ := μ) (η := η) c m) :
      cellIso k A (α.mapId c) m = A.actIdIso c m)
  have hs := (Reads.changeRight (T := T)
      (n := cellIso k A ((OppEnd.tensorAssociator k A).tensorNat (D.δEndSquare a)
        (Iso.refl (𝟙 (α.obj c) ≫ 𝟙 (α.obj c)))) m) h₀ ht).of_eq
    (θ := (cellIso k A ((OppEnd.tensorAssociator k A).tensorNat (D.δEndSquare a) (D.idSquare c))
      m).hom) (congrArg (fun n => (cellIso k A n m).hom)
        (D.tensorNat_idSquare_right (D.δEndSquare a) c)) rfl
  have hp := hs.pasteNat (reads_of_squareComm (hχ.squareComm r (𝟙 c) m))
  have hx : OppEnd.readRight k A (𝟙 (α.obj a)) (α.obj c) m ≪≫ Iso.refl _ =
      cellIso k A ((OppEnd.tensorAssociator k A).tensorIdIso (α.obj a) (α.obj c)) m :=
    core_readIdentities ((α.obj a).1.mapId z) _
      (OppEnd.cellApp_tensorIdIso k A (α.obj a) (α.obj c) m)
  have he' : Reads (cellIso k A (D.unitEnd a c) m).hom
      (readComp (OppEnd.readRight k A (𝟙 (α.obj a)) (α.obj c) m ≪≫ Iso.refl _)
        (hχ.appIso a c m)) (hχ.appIso a c m) (λ_ (actInvApp A a c m)).hom :=
    core_readUnitEndVia hx (hχ.appIso a c m)
  refine (hp.conjSquare (e := Iso.refl _) (E := Iso.refl _) Reads.id he').of_eq ?_ ?_
  · rfl
  · exact congrArg Iso.hom
      (core_readCancelSquare (hχ.rightCancelAt hJ a z) T (joinNat A r (𝟙 c) m)
        (joinNat_idLeg A aI c r m))

end JoinSquares

end FarTopology.Fusion

end

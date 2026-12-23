/-
The comparison of two successive actions of the regular module in forward associators.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairEquationCells
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.KeyCore

/-!
# The comparison of two successive actions at four objects

After three forward associators the comparison of two successive actions of the regular module is
the hexagonator tensored with the last object, between two pentagons.

* `FarTopology.Fusion.keyTwist`, `FarTopology.Fusion.keyPentagon`: the two cells.
* `FarTopology.Fusion.pairComparison_key`: the comparison relates them.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

section Plain

variable {B : Type u} [Bicategory.{w, v} B]

/-- An inverse square after a unit is the square inverted. -/
theorem core_squareInverted {T N K K₀ : B} {n₁ : T ⟶ N} {i₇ : N ⟶ T} {bx bx' : N ⟶ K₀}
    {g₁ : T ⟶ K} {k₁ : K ⟶ K₀} {i₆ : K₀ ⟶ K} (t₁ : 𝟙 T ≅ n₁ ≫ i₇) (t₆ : 𝟙 K ≅ k₁ ≫ i₆)
    (ε₆ : i₆ ≫ k₁ ≅ 𝟙 K₀) (ht : t₆.hom ▷ k₁ ⊗≫ k₁ ◁ ε₆.hom = (λ_ k₁).hom ≫ (ρ_ k₁).inv)
    (n : g₁ ≫ k₁ ≅ n₁ ≫ bx') (e : bx' ≅ bx) (Z : bx' ≫ i₆ ≅ i₇ ≫ g₁)
    (h : SquareComm (idNat g₁) (pasteNat n Z) t₁.hom t₆.hom) :
    𝟙 (n₁ ≫ bx) ⊗≫ (n₁ ≫ bx) ◁ ε₆.inv ⊗≫ n₁ ◁ (e.inv ▷ i₆ ≫ Z.hom) ▷ k₁ ⊗≫
        t₁.inv ▷ (g₁ ≫ k₁) ⊗≫ 𝟙 (g₁ ≫ k₁) =
      (n ≪≫ whiskerLeftIso n₁ e).inv := by
  have h' : 𝟙 (g₁ ≫ 𝟙 K) ⊗≫ g₁ ◁ t₆.hom ⊗≫ n.hom ▷ i₆ ⊗≫ n₁ ◁ Z.hom ⊗≫ t₁.inv ▷ g₁ ⊗≫ 𝟙 g₁ =
      (ρ_ g₁).hom := by
    simp only [SquareComm, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom] at h
    calc
      _ = 𝟙 _ ⊗≫ (g₁ ◁ t₆.hom ≫ (α_ g₁ k₁ i₆).inv ≫ n.hom ▷ i₆ ≫ (α_ n₁ bx' i₆).hom ≫
            n₁ ◁ Z.hom ≫ (α_ n₁ i₇ g₁).inv) ⊗≫ t₁.inv ▷ g₁ ⊗≫ 𝟙 g₁ := by bicategory
      _ = 𝟙 _ ⊗≫ (t₁.hom ≫ t₁.inv) ▷ g₁ ⊗≫ 𝟙 g₁ := by rw [h]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hs : k₁ ◁ ε₆.inv ⊗≫ t₆.inv ▷ k₁ = (ρ_ k₁).hom ≫ (λ_ k₁).inv := by
    calc
      _ = 𝟙 (k₁ ≫ 𝟙 K₀) ⊗≫ ((λ_ k₁).hom ≫ (ρ_ k₁).inv) ⊗≫ k₁ ◁ ε₆.inv ⊗≫ t₆.inv ▷ k₁ := by
        bicategory
      _ = 𝟙 _ ⊗≫ t₆.hom ▷ k₁ ⊗≫ k₁ ◁ (ε₆.hom ≫ ε₆.inv) ⊗≫ t₆.inv ▷ k₁ := by
        rw [← ht]; bicategory
      _ = 𝟙 _ ⊗≫ (t₆.hom ≫ t₆.inv) ▷ k₁ ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  let W : n₁ ≫ bx' ≫ i₆ ⟶ g₁ := 𝟙 _ ⊗≫ n₁ ◁ Z.hom ⊗≫ t₁.inv ▷ g₁ ⊗≫ 𝟙 g₁
  have hW : W = 𝟙 _ ⊗≫ n.inv ▷ i₆ ⊗≫ g₁ ◁ t₆.inv ⊗≫ 𝟙 g₁ := by
    calc
      _ = 𝟙 _ ⊗≫ n.inv ▷ i₆ ⊗≫ g₁ ◁ (t₆.inv ≫ t₆.hom) ⊗≫ n.hom ▷ i₆ ⊗≫ W := by
        rw [Iso.inv_hom_id]
        calc
          _ = 𝟙 _ ⊗≫ (n.inv ≫ n.hom) ▷ i₆ ⊗≫ W := by rw [Iso.inv_hom_id]; bicategory
          _ = _ := by bicategory
      _ = 𝟙 _ ⊗≫ n.inv ▷ i₆ ⊗≫ g₁ ◁ t₆.inv ⊗≫ (𝟙 (g₁ ≫ 𝟙 K) ⊗≫ g₁ ◁ t₆.hom ⊗≫
            n.hom ▷ i₆ ⊗≫ n₁ ◁ Z.hom ⊗≫ t₁.inv ▷ g₁ ⊗≫ 𝟙 g₁) ⊗≫ 𝟙 g₁ := by
        dsimp only [W]; bicategory
      _ = _ := by rw [h']; bicategory
  calc
    _ = 𝟙 _ ⊗≫ n₁ ◁ (bx ◁ ε₆.inv ≫ e.inv ▷ (i₆ ≫ k₁)) ⊗≫ W ▷ k₁ ⊗≫ 𝟙 _ := by
      dsimp only [W]; bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ e.inv ⊗≫ ((n₁ ≫ bx') ◁ ε₆.inv ≫ n.inv ▷ (i₆ ≫ k₁)) ⊗≫
          g₁ ◁ t₆.inv ▷ k₁ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hW]; bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ e.inv ⊗≫ n.inv ⊗≫ g₁ ◁ (k₁ ◁ ε₆.inv ⊗≫ t₆.inv ▷ k₁) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hs]; simp only [Iso.trans_inv, whiskerLeftIso_inv]; bicategory

/-- An equation over a split last factor, read over the factor. -/
theorem core_resplit {T S K L M : B} {q : T ⟶ S} {N : S ⟶ K} {Gy Q : K ⟶ L} {jc : L ⟶ M}
    {a₂ : M ⟶ L} {R : S ⟶ M} {W : T ⟶ K}
    (spl : Gy ≅ Q) (P : (N ≫ Gy) ≫ jc ⟶ R) (P' : (N ≫ Q) ≫ jc ⟶ R)
    (hP : P = 𝟙 _ ⊗≫ (N ◁ spl.hom) ▷ jc ⊗≫ P') (K' : jc ≫ a₂ ⟶ 𝟙 L)
    (Φ : q ≫ R ≫ a₂ ⟶ W ≫ Q) (Y : q ≫ N ⟶ W)
    (h : 𝟙 (q ≫ ((N ≫ Q) ≫ jc) ≫ a₂) ⊗≫ q ◁ P' ▷ a₂ ⊗≫ Φ =
      𝟙 (q ≫ ((N ≫ Q) ≫ jc) ≫ a₂) ⊗≫ ((q ≫ N) ≫ Q) ◁ K' ⊗≫ Y ▷ Q) :
    𝟙 (q ≫ ((N ≫ Gy) ≫ jc) ≫ a₂) ⊗≫ q ◁ P ▷ a₂ ⊗≫ Φ ⊗≫ W ◁ spl.inv =
      𝟙 (q ≫ ((N ≫ Gy) ≫ jc) ≫ a₂) ⊗≫ ((q ≫ N) ≫ Gy) ◁ K' ⊗≫ Y ▷ Gy := by
  subst hP
  calc
    _ = 𝟙 _ ⊗≫ (q ≫ N) ◁ spl.hom ▷ (jc ≫ a₂) ⊗≫
          (𝟙 (q ≫ ((N ≫ Q) ≫ jc) ≫ a₂) ⊗≫ q ◁ P' ▷ a₂ ⊗≫ Φ) ⊗≫ W ◁ spl.inv := by
      bicategory
    _ = 𝟙 _ ⊗≫ (((q ≫ N) ◁ spl.hom) ▷ (jc ≫ a₂) ≫ ((q ≫ N) ≫ Q) ◁ K') ⊗≫
          (Y ▷ Q ≫ W ◁ spl.inv) := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ ((q ≫ N) ≫ Gy) ◁ K' ⊗≫ (q ≫ N) ◁ (spl.hom ≫ spl.inv) ⊗≫ Y ▷ Gy := by
      rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The inverse of a triangle. -/
theorem core_triangle_inv {a b : B} {l : a ⟶ b} {r : b ⟶ a} (η : 𝟙 a ≅ l ≫ r)
    (ε : r ≫ l ≅ 𝟙 b) (h : η.hom ▷ l ⊗≫ l ◁ ε.hom = (λ_ l).hom ≫ (ρ_ l).inv) :
    l ◁ ε.inv ⊗≫ η.inv ▷ l = (ρ_ l).hom ≫ (λ_ l).inv := by
  calc
    _ = 𝟙 (l ≫ 𝟙 b) ⊗≫ ((λ_ l).hom ≫ (ρ_ l).inv) ⊗≫ l ◁ ε.inv ⊗≫ η.inv ▷ l := by bicategory
    _ = 𝟙 _ ⊗≫ η.hom ▷ l ⊗≫ l ◁ (ε.hom ≫ ε.inv) ⊗≫ η.inv ▷ l := by rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ (η.hom ≫ η.inv) ▷ l ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (c x y z : B)

/-- The four successive associators and braidings that both cells reach. -/
abbrev keyEnd (β : Braiding MB.toTensorAssociator) (c x y z : B) :=
  (MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 z) ≫
      MB.tensorHom (MB.assocApp x c y) (𝟙 z) ≫ MB.assocApp x (MB.tensorObj c y) z ≫
        MB.tensorHom (𝟙 x) (MB.assocApp c y z)) ≫
    MB.tensorHom (𝟙 x) (actApp β y c z)

/-- The hexagonator tensored with an object, between forward associators. -/
def keyTwist :
    (MB.tensorHom (MB.assocApp c x y) (𝟙 z) ≫ MB.assocApp c (MB.tensorObj x y) z) ≫
        actApp β (MB.tensorObj x y) c z ≫
          MB.assocApp x y (MB.tensorObj c z) ⟶
      keyEnd β c x y z :=
  let q₁ := MB.tensorHom (MB.assocApp c x y) (𝟙 z)
  let q₂ := MB.assocApp c (MB.tensorObj x y) z
  let ru := MB.assocInvApp c (MB.tensorObj x y) z
  let bG := MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 z)
  let aM := MB.assocApp (MB.tensorObj x y) c z
  let a₂ := MB.assocApp x y (MB.tensorObj c z)
  let aP := MB.tensorHom (MB.assocApp x y c) (𝟙 z)
  let g₁ := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 z)
  let q₃ := MB.tensorHom (MB.assocApp x c y) (𝟙 z)
  let F₅ := MB.tensorHom (MB.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 z)
  let q₄ := MB.assocApp x (MB.tensorObj c y) z
  let q₅ := MB.tensorHom (𝟙 x) (MB.assocApp c y z)
  let q₇ := MB.assocApp x (MB.tensorObj y c) z
  let Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y z)
  let g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 z))
  let ay := MB.tensorHom (𝟙 x) (MB.assocApp y c z)
  let Gy := MB.tensorHom (𝟙 x) (actApp β y c z)
  let hR : q₁ ≫ bG ≫ aP ⟶ g₁ ≫ q₃ ≫ F₅ :=
    (mapIso3 ((regular MB).freePseudofunctor z) (H.hexR c x y)).hom
  let spl : Qc ≫ g₅ ≫ ay ⟶ Gy := (actBySplit (regular MB) β x y c z).inv
  show (q₁ ≫ q₂) ≫ (ru ≫ bG ≫ aM) ≫ a₂ ⟶ (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Gy from
  𝟙 _ ⊗≫ q₁ ◁ (MB.assocUnitIso c (MB.tensorObj x y) z).inv ▷ (bG ≫ aM ≫ a₂) ⊗≫
    (q₁ ≫ bG) ◁ (MB.pentagonator.app x y c z).inv ⊗≫
    hR ▷ (q₇ ≫ ay) ⊗≫
    (g₁ ≫ q₃) ◁ (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 z)).hom ▷ ay ⊗≫
    (g₁ ≫ q₃ ≫ q₄) ◁ (MB.whiskerTensorLeft x (MB.assocUnitIso c y z)).hom ▷ (g₅ ≫ ay) ⊗≫
    (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ◁ spl ⊗≫ 𝟙 _

/-- Two pentagons with the square of the braiding between them. -/
def keyPentagon :
    ((MB.tensorHom (MB.assocApp c x y) (𝟙 z) ≫ MB.assocApp c (MB.tensorObj x y) z) ≫
        MB.tensorHom (𝟙 c) (MB.assocApp x y z)) ≫
      actApp β x c (MB.tensorObj y z) ≫
        MB.tensorHom (𝟙 x) (actApp β y c z) ≅
      keyEnd β c x y z :=
  let q₁ := MB.tensorHom (MB.assocApp c x y) (𝟙 z)
  let q₂ := MB.assocApp c (MB.tensorObj x y) z
  let ca := MB.tensorHom (𝟙 c) (MB.assocApp x y z)
  let n₁ := MB.assocApp (MB.tensorObj c x) y z
  let bx := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y z))
  let ic := MB.assocInvApp c x (MB.tensorObj y z)
  let ax := MB.assocApp x c (MB.tensorObj y z)
  let g₁ := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 z)
  let q₃ := MB.tensorHom (MB.assocApp x c y) (𝟙 z)
  let q₄ := MB.assocApp x (MB.tensorObj c y) z
  let q₅ := MB.tensorHom (𝟙 x) (MB.assocApp c y z)
  let Gy := MB.tensorHom (𝟙 x) (actApp β y c z)
  let n₂ := MB.assocApp c x (MB.tensorObj y z)
  let k₁ := MB.assocApp (MB.tensorObj x c) y z
  let π₁ : q₁ ≫ q₂ ≫ ca ≅ n₁ ≫ n₂ := MB.pentagonator.app c x y z
  let t₂ : n₂ ≫ ic ≅ 𝟙 _ := (MB.assocUnitIso c x (MB.tensorObj y z)).symm
  let nb : n₁ ≫ bx ≅ g₁ ≫ k₁ := (MB.assocNat (β.bApp c x) (𝟙 y) (𝟙 z) ≪≫ whiskerLeftIso n₁
    (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso y z))).symm
  let π₂ : k₁ ≫ ax ≅ q₃ ≫ q₄ ≫ q₅ := (MB.pentagonator.app x c y z).symm
  show ((q₁ ≫ q₂) ≫ ca) ≫ (ic ≫ bx ≫ ax) ≫ Gy ≅ (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Gy from
  Iso.refl _ ≪⊗≫ whiskerRightIso π₁ (ic ≫ bx ≫ ax ≫ Gy) ≪⊗≫
    whiskerRightIso (whiskerLeftIso n₁ t₂) (bx ≫ ax ≫ Gy) ≪⊗≫
    whiskerRightIso nb (ax ≫ Gy) ≪⊗≫
    whiskerLeftIso g₁ (whiskerRightIso π₂ Gy) ≪⊗≫ Iso.refl _

/-- The comparison of two successive actions after an equivalence, over a split factor. -/
theorem pairComparison_split :
    let ci := MB.tensorHom (𝟙 c) (MB.assocInvApp x y z)
    let jc := MB.assocInvApp x y (MB.tensorObj c z)
    let ic := MB.assocInvApp c x (MB.tensorObj y z)
    let bx := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y z))
    let ax := MB.assocApp x c (MB.tensorObj y z)
    let Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y z)
    let g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 z))
    let ay := MB.tensorHom (𝟙 x) (MB.assocApp y c z)
    let Gy := MB.tensorHom (𝟙 x) (actApp β y c z)
    let q₁ := MB.tensorHom (MB.assocApp c x y) (𝟙 z)
    let g₁ := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 z)
    let q₃ := MB.tensorHom (MB.assocApp x c y) (𝟙 z)
    let F₅ := MB.tensorHom (MB.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 z)
    let bG := MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 z)
    let aM := MB.assocApp (MB.tensorObj x y) c z
    let aP := MB.tensorHom (MB.assocApp x y c) (𝟙 z)
    let jP := MB.assocInvApp (MB.tensorObj x y) c z
    let r₈ := MB.assocInvApp x (MB.tensorObj c y) z
    let r₉ := MB.assocInvApp x (MB.tensorObj y c) z
    let Rx := MB.tensorHom (𝟙 x) (MB.assocInvApp y c z)
    let jx := MB.assocInvApp x c (MB.tensorObj y z)
    let i₆ := MB.assocInvApp (MB.tensorObj x c) y z
    let i₇ := MB.assocInvApp (MB.tensorObj c x) y z
    let ru := MB.assocInvApp c (MB.tensorObj x y) z
    let a₀ := MB.tensorHom (MB.assocInvApp c x y) (𝟙 z)
    let J₃ : jc ≫ jP ≫ aP ⟶ Rx ≫ r₉ := (joinCell (regular MB) x y c z).hom
    let uy : ay ≫ Rx ⟶ 𝟙 _ := (actByUnit (regular MB) x y c z).hom
    let Z : g₅ ≫ r₉ ⟶ r₈ ≫ F₅ := (actInvMidNat (regular MB) x (β.bApp c y) z).hom
    let Ji : Qc ≫ r₈ ⟶ jx ≫ i₆ ≫ q₃ := (joinCell (regular MB) x c y z).inv
    let εx : ax ≫ jx ⟶ 𝟙 _ := (actCancel (regular MB) x c (MB.tensorObj y z)).hom
    let N : bx ≫ i₆ ⟶ i₇ ≫ g₁ := (actInvIdNat (regular MB) (β.bApp c x) y z).hom
    let hR' : g₁ ≫ q₃ ≫ F₅ ⟶ q₁ ≫ bG ≫ aP := (actHexR (regular MB) H c x y z).inv
    let cj : ic ≫ i₇ ⟶ (ci ≫ ru) ≫ a₀ := (actConj (regular MB) c x y z).inv
    let κ₁ : a₀ ≫ q₁ ⟶ 𝟙 _ := (actCancelMapInv (regular MB) c x y z).hom
    let uM : 𝟙 _ ⟶ aM ≫ jP := (actCancel (regular MB) (MB.tensorObj x y) c z).inv
    let spl : Gy ≅ Qc ≫ g₅ ≫ ay := actBySplit (regular MB) β x y c z
    let cmp : ((ic ≫ bx ≫ ax) ≫ Gy) ≫ jc ⟶ ci ≫ ru ≫ bG ≫ aM :=
      (pairComparison (regular MB) H c x y z).hom
    let P' : (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc ⟶ ci ≫ ru ≫ bG ≫ aM :=
      𝟙 _ ⊗≫ ((ic ≫ bx ≫ ax) ◁ spl.inv) ▷ jc ⊗≫ cmp
    P' ▷ (jP ≫ aP) =
      𝟙 (((ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ≫ jP ≫ aP) ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₃ ⊗≫
        ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ uy) ▷ r₉ ⊗≫ (ic ≫ bx ≫ ax ≫ Qc) ◁ Z ⊗≫
        ((ic ≫ bx ≫ ax) ◁ Ji) ▷ F₅ ⊗≫ ((ic ≫ bx) ◁ εx) ▷ (i₆ ≫ q₃ ≫ F₅) ⊗≫
        (ic ◁ N) ▷ (q₃ ≫ F₅) ⊗≫ (ic ≫ i₇) ◁ hR' ⊗≫ cj ▷ (q₁ ≫ bG ≫ aP) ⊗≫
        ((ci ≫ ru) ◁ κ₁) ▷ (bG ≫ aP) ⊗≫ ((ci ≫ ru ≫ bG) ◁ uM) ▷ aP ⊗≫
        𝟙 ((ci ≫ ru ≫ bG ≫ aM) ≫ jP ≫ aP) := by
  intro ci jc ic bx ax Qc g₅ ay Gy q₁ g₁ q₃ F₅ bG aM aP jP
    r₈ r₉ Rx jx i₆ i₇ ru a₀ J₃ uy Z Ji εx N hR' cj κ₁ uM spl cmp P'
  have hc : cmp ▷ (jP ≫ aP) = _ := pairComparison_opened (regular MB) H c x y z
  calc
    _ = 𝟙 _ ⊗≫ ((ic ≫ bx ≫ ax) ◁ spl.inv) ▷ (jc ≫ jP ≫ aP) ⊗≫ cmp ▷ (jP ≫ aP) := by
      dsimp only [P', jP, aP]; bicategory
    _ = 𝟙 _ ⊗≫ ((ic ≫ bx ≫ ax) ◁ (spl.inv ≫ spl.hom)) ▷ (jc ≫ jP ≫ aP) ⊗≫
          (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₃ ⊗≫
          ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ uy) ▷ r₉ ⊗≫ (ic ≫ bx ≫ ax ≫ Qc) ◁ Z ⊗≫
          ((ic ≫ bx ≫ ax) ◁ Ji) ▷ F₅ ⊗≫ ((ic ≫ bx) ◁ εx) ▷ (i₆ ≫ q₃ ≫ F₅) ⊗≫
          (ic ◁ N) ▷ (q₃ ≫ F₅) ⊗≫ (ic ≫ i₇) ◁ hR' ⊗≫ cj ▷ (q₁ ≫ bG ≫ aP) ⊗≫
          ((ci ≫ ru) ◁ κ₁) ▷ (bG ≫ aP) ⊗≫ ((ci ≫ ru ≫ bG) ◁ uM) ▷ aP ⊗≫
          𝟙 ((ci ≫ ru ≫ bG ≫ aM) ≫ jP ≫ aP) := by
      rw [hc]
      dsimp only [spl, J₃, uy, Z, Ji, εx, N, hR', cj, κ₁, uM, ic, bx, ax, Qc, g₅, ay, jc, jP,
        aP, bG, aM, q₁, ru, ci]
      bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **The comparison after forward associators is the hexagonator between the pentagons.** -/
theorem pairComparison_key :
    let q := MB.tensorHom (MB.assocApp c x y) (𝟙 z) ≫ MB.assocApp c (MB.tensorObj x y) z
    let ca := MB.tensorHom (𝟙 c) (MB.assocApp x y z)
    let M := MB.assocInvApp c (MB.tensorObj x y) z ≫
      MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 z) ≫ MB.assocApp (MB.tensorObj x y) c z
    let a₂ := MB.assocApp x y (MB.tensorObj c z)
    let X₀ := (MB.assocInvApp c x (MB.tensorObj y z) ≫
        MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y z)) ≫
          MB.assocApp x c (MB.tensorObj y z)) ≫
      MB.tensorHom (𝟙 x) (actApp β y c z)
    let jc := MB.assocInvApp x y (MB.tensorObj c z)
    let ci := MB.tensorHom (𝟙 c) (MB.assocInvApp x y z)
    let P : X₀ ≫ jc ≅ ci ≫ M := pairComparison (regular MB) H c x y z
    let e : ca ≫ ci ⟶ 𝟙 _ := (MB.whiskerTensorLeft c (MB.assocUnitIso x y z)).inv
    let K : jc ≫ a₂ ⟶ 𝟙 _ := (MB.assocCounitIso x y (MB.tensorObj c z)).hom
    let Θ : q ≫ M ≫ a₂ ⟶ keyEnd β c x y z := keyTwist H c x y z
    let Λ : (q ≫ ca) ≫ X₀ ⟶ keyEnd β c x y z := (keyPentagon c x y z).hom
    𝟙 ((q ≫ ca) ≫ (X₀ ≫ jc) ≫ a₂) ⊗≫ (q ≫ ca) ◁ P.hom ▷ a₂ ⊗≫
        q ◁ e ▷ (M ≫ a₂) ⊗≫ Θ =
      𝟙 ((q ≫ ca) ≫ (X₀ ≫ jc) ≫ a₂) ⊗≫ ((q ≫ ca) ≫ X₀) ◁ K ⊗≫ Λ := by
  intro q ca M a₂ X₀ jc ci P e K Θ Λ
  let q₁ := MB.tensorHom (MB.assocApp c x y) (𝟙 z)
  let q₂ := MB.assocApp c (MB.tensorObj x y) z
  let ic := MB.assocInvApp c x (MB.tensorObj y z)
  let bx := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y z))
  let ax := MB.assocApp x c (MB.tensorObj y z)
  let Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y z)
  let g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 z))
  let ay := MB.tensorHom (𝟙 x) (MB.assocApp y c z)
  let Gy := MB.tensorHom (𝟙 x) (actApp β y c z)
  let spl : Gy ≅ Qc ≫ g₅ ≫ ay := actBySplit (regular MB) β x y c z
  let cmp : ((ic ≫ bx ≫ ax) ≫ Gy) ≫ jc ⟶
      ci ≫ MB.assocInvApp c (MB.tensorObj x y) z ≫
        MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 z) ≫
        MB.assocApp (MB.tensorObj x y) c z := P.hom
  let P' : (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ≫ jc ⟶
      ci ≫ MB.assocInvApp c (MB.tensorObj x y) z ≫
        MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 z) ≫
        MB.assocApp (MB.tensorObj x y) c z :=
    𝟙 _ ⊗≫ ((ic ≫ bx ≫ ax) ◁ spl.inv) ▷ jc ⊗≫ cmp
  let t₁ := MB.assocUnitIso (MB.tensorObj c x) y z
  let adjY := MB.tensorAdjunction (Bicategory.Adjunction.id x) (MB.assocAdjunction y c z)
  let adjR := MB.tensorAdjunction (MB.assocAdjunction c x y) (Bicategory.Adjunction.id z)
  have huy : adjY.unit = (MB.whiskerTensorLeft x (MB.assocUnitIso y c z)).hom :=
    tensorAdjunction_id_left_unit x _ _ rfl
  have hey : adjY.counit = (MB.whiskerTensorLeft x (MB.assocCounitIso y c z).symm).inv :=
    tensorAdjunction_id_left_counit x _ _ rfl
  have huR : adjR.unit = (MB.whiskerTensorRight (MB.assocUnitIso c x y) z).hom :=
    tensorAdjunction_id_right_unit z _ _ rfl
  have heR : adjR.counit = (MB.whiskerTensorRight (MB.assocCounitIso c x y).symm z).inv :=
    tensorAdjunction_id_right_counit z _ _ rfl
  have hty₀ := adjY.left_triangle
  have hR₀ := adjR.left_triangle
  simp only [Bicategory.leftZigzag, huy, hey] at hty₀
  simp only [Bicategory.leftZigzag, huR, heR] at hR₀
  let T₄ := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 z) ≫
    MB.tensorHom (MB.assocApp x c y) (𝟙 z) ≫ MB.assocApp x (MB.tensorObj c y) z ≫
      MB.tensorHom (𝟙 x) (MB.assocApp c y z)
  let g₁ := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 z)
  let q₃ := MB.tensorHom (MB.assocApp x c y) (𝟙 z)
  let q₄ := MB.assocApp x (MB.tensorObj c y) z
  let F₅ := MB.tensorHom (MB.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 z)
  let bG := MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 z)
  let aM := MB.assocApp (MB.tensorObj x y) c z
  let aP := MB.tensorHom (MB.assocApp x y c) (𝟙 z)
  let q₇ := MB.assocApp x (MB.tensorObj y c) z
  let e₂ : q₂ ≫ MB.assocInvApp c (MB.tensorObj x y) z ⟶ 𝟙 _ :=
    (MB.assocUnitIso c (MB.tensorObj x y) z).inv
  let π₃ : aM ≫ a₂ ⟶ aP ≫ q₇ ≫ ay := (MB.pentagonator.app x y c z).inv
  let hR : q₁ ≫ bG ≫ aP ⟶ g₁ ≫ q₃ ≫ F₅ :=
    (mapIso3 ((regular MB).freePseudofunctor z) (H.hexR c x y)).hom
  let u₅ : 𝟙 _ ⟶ MB.tensorHom (𝟙 x) (MB.assocApp c y z) ≫ Qc :=
    (MB.whiskerTensorLeft x (MB.assocUnitIso c y z)).hom
  let Φ : (q ≫ ca) ≫ (ci ≫ M) ≫ a₂ ⟶ T₄ ≫ Qc ≫ g₅ ≫ ay :=
    𝟙 _ ⊗≫ q ◁ e ▷ (M ≫ a₂) ⊗≫ q₁ ◁ e₂ ▷ (bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃ ⊗≫
      hR ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 z)).hom ▷ ay ⊗≫
      (g₁ ≫ q₃ ≫ q₄) ◁ u₅ ▷ (g₅ ≫ ay) ⊗≫ 𝟙 _
  let π₁ : q₁ ≫ q₂ ≫ ca ⟶ MB.assocApp (MB.tensorObj c x) y z ≫
      MB.assocApp c x (MB.tensorObj y z) := (MB.pentagonator.app c x y z).hom
  let k₁ := MB.assocApp (MB.tensorObj x c) y z
  obtain ⟨nb, hnb⟩ : ∃ t : MB.assocApp (MB.tensorObj c x) y z ≫ bx ⟶ g₁ ≫ k₁,
      t = (MB.assocNat (β.bApp c x) (𝟙 y) (𝟙 z) ≪≫ whiskerLeftIso _
        (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso y z))).inv := ⟨_, rfl⟩
  let π₂ : k₁ ≫ ax ⟶ q₃ ≫ q₄ ≫ MB.tensorHom (𝟙 x) (MB.assocApp c y z) :=
    (MB.pentagonator.app x c y z).inv
  let Y : (q ≫ ca) ≫ ic ≫ bx ≫ ax ⟶ T₄ :=
    𝟙 _ ⊗≫ π₁ ▷ (ic ≫ bx ≫ ax) ⊗≫ MB.assocApp (MB.tensorObj c x) y z ◁
        (MB.assocUnitIso c x (MB.tensorObj y z)).inv ▷ (bx ≫ ax) ⊗≫
      nb ▷ ax ⊗≫ g₁ ◁ π₂ ⊗≫ 𝟙 _
  have key : 𝟙 ((q ≫ ca) ≫ (((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ≫ a₂) ⊗≫
      (q ≫ ca) ◁ (𝟙 (((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ⊗≫ P') ▷ a₂ ⊗≫ Φ =
    𝟙 ((q ≫ ca) ≫ (((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ≫ a₂) ⊗≫
      (((q ≫ ca) ≫ ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ◁ K ⊗≫ Y ▷ (Qc ≫ g₅ ≫ ay) := by
    refine Eq.trans ?_ ((congrArg (fun k =>
      𝟙 ((q ≫ ca) ≫ (((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ≫ a₂) ⊗≫ k ⊗≫
        𝟙 (T₄ ≫ Qc ≫ g₅ ≫ ay)) (core_pairKey (MB.pentagonator.app c x y z)
      (MB.pentagonator.app x c y z)
      (MB.pentagonator.app x y c z)
      (MB.assocNat (β.bApp c x) (𝟙 y) (𝟙 z) ≪≫ whiskerLeftIso _
        (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso y z)))
      (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 z))
      (mapIso3 ((regular MB).freePseudofunctor z) (H.hexR c x y))
      (MB.assocUnitIso c (MB.tensorObj x y) z) (MB.whiskerTensorLeft c (MB.assocUnitIso x y z))
      (MB.whiskerTensorRight (MB.assocCounitIso c x y).symm z).inv t₁
      (MB.assocUnitIso c x (MB.tensorObj y z))
      (MB.assocCounitIso (MB.tensorObj x y) c z) (MB.assocUnitIso (MB.tensorObj x y) c z)
      (MB.assocAdjunction (MB.tensorObj x y) c z).left_triangle
      (MB.assocCounitIso x y (MB.tensorObj c z))
      (MB.whiskerTensorLeft x (MB.assocCounitIso y c z).symm).symm
      (MB.whiskerTensorLeft x (MB.assocUnitIso y c z))
      (core_triangle_inv (MB.whiskerTensorLeft x (MB.assocUnitIso y c z))
        (MB.whiskerTensorLeft x (MB.assocCounitIso y c z).symm).symm hty₀)
      (MB.assocCounitIso x (MB.tensorObj y c) z) (MB.assocUnitIso x (MB.tensorObj y c) z)
      (core_triangle_inv _ _ (MB.assocAdjunction x (MB.tensorObj y c) z).left_triangle)
      (MB.assocCounitIso (MB.tensorObj x c) y z) (MB.whiskerTensorLeft x (MB.assocUnitIso c y z))
      (actCancel (regular MB) x c (MB.tensorObj y z)).hom
      (joinCell (regular MB) x y c z) ?_ (actInvMidNat (regular MB) x (β.bApp c y) z).hom
      (joinCell (regular MB) x c y z).inv ?_
      (actInvIdNat (regular MB) (β.bApp c x) y z).hom ?_
      (actConj (regular MB) c x y z).inv ?_ P' ?_)).trans ?_)
    · dsimp only [Φ, e, e₂, π₃, hR, u₅, q, M]
      bicategory
    · refine (joinCell_inv (MB := MB) x y c z).trans ?_
      simp only [Pentagonator.rightMate]
      bicategory
    · refine (pairJoinSquare (β := β) c z x y).trans ?_
      simp only [Pentagonator.rightMate]
      bicategory
    · exact core_squareInverted t₁ (MB.assocUnitIso (MB.tensorObj x c) y z)
        (MB.assocCounitIso (MB.tensorObj x c) y z)
        (MB.assocAdjunction (MB.tensorObj x c) y z).left_triangle
        (MB.assocNat (β.bApp c x) (𝟙 y) (𝟙 z))
        (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso y z))
        ((regular MB).assoc.inv.naturality ((β.bApp c x ×ₘ 𝟙 y) ×ₘ 𝟙 z))
        (ModuleTwoCategory.isInverseSquare_assocNat (regular MB) (β.bApp c x) (𝟙 y) (𝟙 z))
    · exact core_cancelConj (MB.pentagonator.app c x y z)
        (MB.whiskerTensorRight (MB.assocUnitIso c x y) z) _ hR₀
        (MB.assocUnitIso c (MB.tensorObj x y) z) (MB.whiskerTensorLeft c (MB.assocUnitIso x y z))
        t₁ (MB.assocUnitIso c x (MB.tensorObj y z)) (MB.pentagonator.conjApp c x y z)
        (unit_conjApp c x y z)
    · rw [whiskerTensorLeft_eq x (MB.assocUnitIso y c z), whiskerTensorRight_eq]
      exact pairComparison_split H c x y z
    · dsimp only [K, Y, π₁, π₂, q]
      rw [hnb]
      simp only [Iso.trans_inv, whiskerLeftIso_inv]
      bicategory
  have h := core_resplit spl P.hom
    (𝟙 (((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ≫ jc) ⊗≫ P') ?_ K Φ Y
    (Eq.trans (by bicategory) (key.trans (by bicategory)))
  refine Eq.trans ?_ (h.trans ?_)
  · dsimp only [Θ, keyTwist, Φ, T₄, keyEnd, e₂, π₃, hR, u₅]
    bicategory
  · simp only [Λ, keyPentagon, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    dsimp only [Y, π₁, π₂, T₄, keyEnd]
    rw [hnb]
    simp only [Iso.trans_inv, whiskerLeftIso_inv]
    bicategory
  · calc
      _ = 𝟙 _ ⊗≫ (ic ≫ bx ≫ ax) ◁ (spl.hom ≫ spl.inv) ▷ jc ⊗≫ cmp := by
        rw [Iso.hom_inv_id]; dsimp only [cmp]; bicategory
      _ = _ := by dsimp only [P']; bicategory

end FarTopology.Fusion

end

/-
The module law of joining three below, from a shuffle of one past three.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.BaseAssembly
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.BaseCells
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.Key
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.Squares

/-!
# The module law of joining three below

The law holds in the acting bicategory as soon as the hexagonators satisfy the shuffle axiom of
one object past three.

* `FarTopology.Fusion.pairPass_solved`: the hexagonator solved, unsolved.
* `FarTopology.Fusion.legsComm_baseJoin`: the law.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

/-- The solved hexagonator is the hexagonator between a counit and a unit. -/
theorem pairPass_solved (c x y : B) :
    let ic := MB.assocInvApp c x y
    let a := MB.assocApp c x y
    let bx := MB.tensorHom (β.bApp c x) (𝟙 y)
    let ax := MB.assocApp x c y
    let g := MB.tensorHom (𝟙 x) (β.bApp c y)
    let a' := MB.assocApp x y c
    let i' := MB.assocInvApp x y c
    let Bx := β.bApp c (MB.tensorObj x y)
    let Hs : Bx ⟶ ((ic ≫ bx ≫ ax) ≫ g) ≫ i' := (λ_ _).inv ≫ (pairPassIso H c x y).hom
    let t : 𝟙 _ ≅ a ≫ ic := MB.assocUnitIso c x y
    let ε : i' ≫ a' ≅ 𝟙 _ := MB.assocCounitIso x y c
    let R : a ≫ Bx ≫ a' ≅ bx ≫ ax ≫ g := H.hexR c x y
    𝟙 (a ≫ Bx ≫ a') ⊗≫ a ◁ Hs ▷ a' ⊗≫ (a ≫ (ic ≫ bx ≫ ax) ≫ g) ◁ ε.hom ⊗≫
        𝟙 (a ≫ (ic ≫ bx ≫ ax) ≫ g) =
      𝟙 (a ≫ Bx ≫ a') ⊗≫ R.hom ⊗≫ t.hom ▷ (bx ≫ ax ≫ g) ⊗≫
        𝟙 (a ≫ (ic ≫ bx ≫ ax) ≫ g) := by
  intro ic a bx ax g a' i' Bx Hs t ε R
  refine core_solvedHexagon (MB.assocCounitIso c x y) t
    (MB.assocAdjunction c x y).left_triangle (MB.assocUnitIso x y c) ε
    (MB.assocAdjunction x y c).left_triangle R Hs ?_
  have hd : (pairBaseIso H c x y).inv =
      𝟙 (𝟙 _ ≫ Bx) ⊗≫ (MB.assocCounitIso c x y).inv ▷ Bx ⊗≫
        (ic ≫ a ≫ Bx) ◁ (MB.assocUnitIso x y c).hom ⊗≫
        ic ◁ R.hom ▷ i' ⊗≫ 𝟙 ((((ic ≫ bx) ≫ ax) ≫ g) ≫ i') := by
    simp only [pairBaseIso, Hexagonators.hexR₁, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv,
      Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom]
    dsimp only [ic, a, bx, ax, g, a', i', Bx, R]
    bicategory
  change (λ_ Bx).inv ≫ (pairBaseIso H c x y).inv ≫ (α_ ic bx ax).hom ▷ g ▷ i' = _
  rw [hd]
  dsimp only [ic, a, bx, ax, g, a', i', Bx, t, R]
  bicategory

/-- Joining three after a pentagon. -/
theorem joinCell_transport (x y z c : B) :
    let jz := MB.assocInvApp x y (MB.tensorObj z c)
    let i₃ := MB.assocInvApp (MB.tensorObj x y) z c
    let ac := MB.tensorHom (MB.assocApp x y z) (𝟙 c)
    let ax' := MB.assocApp x (MB.tensorObj y z) c
    let ix := MB.assocInvApp x (MB.tensorObj y z) c
    let q₆ := MB.tensorHom (𝟙 x) (MB.assocApp y z c)
    let Ri := MB.tensorHom (𝟙 x) (MB.assocInvApp y z c)
    let A₁ := MB.assocApp (MB.tensorObj x y) z c
    let A₂ := MB.assocApp x y (MB.tensorObj z c)
    let π : ac ≫ ax' ≫ q₆ ≅ A₁ ≫ A₂ := MB.pentagonator.app x y z c
    let J : jz ≫ i₃ ≫ ac ⟶ Ri ≫ ix := (joinCell (regular MB) x y z c).hom
    let e₁ : i₃ ≫ A₁ ⟶ 𝟙 _ := (MB.assocCounitIso (MB.tensorObj x y) z c).hom
    let εx : ix ≫ ax' ⟶ 𝟙 _ := (MB.assocCounitIso x (MB.tensorObj y z) c).hom
    let εR : Ri ≫ q₆ ⟶ 𝟙 _ :=
      (((regular MB).actBy x).mapUnitIso (MB.assocCounitIso y z c).symm).inv
    let e₄ : jz ≫ A₂ ⟶ 𝟙 _ := (MB.assocCounitIso x y (MB.tensorObj z c)).hom
    𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ (jz ≫ i₃) ◁ π.inv ⊗≫ J ▷ (ax' ≫ q₆) ⊗≫
        Ri ◁ εx ▷ q₆ ⊗≫ εR =
      𝟙 (jz ≫ i₃ ≫ A₁ ≫ A₂) ⊗≫ jz ◁ e₁ ▷ A₂ ⊗≫ e₄ := by
  intro jz i₃ ac ax' ix q₆ Ri A₁ A₂ π J e₁ εx εR e₄
  let adj := MB.tensorAdjunction (Bicategory.Adjunction.id x) (MB.assocAdjunction y z c)
  have hu : adj.unit = (MB.whiskerTensorLeft x (MB.assocUnitIso y z c)).hom :=
    tensorAdjunction_id_left_unit x _ _ rfl
  have he : adj.counit = (MB.whiskerTensorLeft x (MB.assocCounitIso y z c).symm).inv :=
    tensorAdjunction_id_left_counit x _ _ rfl
  have ht := adj.left_triangle
  simp only [Bicategory.leftZigzag, hu, he] at ht
  let εy : Ri ≫ q₆ ≅ 𝟙 _ := (MB.whiskerTensorLeft x (MB.assocCounitIso y z c).symm).symm
  let J' : jz ≫ i₃ ≫ ac ≅ Ri ≫ ix := joinCell (regular MB) x y z c
  have hR : εR = εy.hom := by
    dsimp only [εR, εy, Iso.symm_hom]
    rw [whiskerTensorLeft_eq]
  rw [hR]
  refine core_joinClosed π J' (MB.assocCounitIso x y (MB.tensorObj z c))
    (MB.assocCounitIso (MB.tensorObj x y) z c) (MB.assocCounitIso x (MB.tensorObj y z) c) εy
    (MB.whiskerTensorLeft x (MB.assocUnitIso y z c)) (core_triangle_inv _ _ ht)
    (MB.assocUnitIso x (MB.tensorObj y z) c)
    (core_triangle_inv _ _ (MB.assocAdjunction x (MB.tensorObj y z) c).left_triangle) ?_
  refine (joinCell_inv (MB := MB) x y z c).trans ?_
  simp only [Pentagonator.rightMate]
  dsimp only [π, jz, i₃, ac, ax', ix, q₆, Ri, A₁, A₂]
  bicategory

/-- The square of an inverse associativity followed by the associativity. -/
theorem joinNat_transport (x y : B) {p q : B} (g : p ⟶ q) :
    let jc := MB.assocInvApp x y p
    let jz := MB.assocInvApp x y q
    let a₂ := MB.assocApp x y p
    let A₂ := MB.assocApp x y q
    let gz := MB.tensorHom (𝟙 (MB.tensorObj x y)) g
    let gz' := MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 y) g)
    let n : jc ≫ gz ⟶ gz' ≫ jz := (assocInvIdNat (regular MB) x y g).inv
    let nz : gz ≫ A₂ ⟶ a₂ ≫ gz' := ((regular MB).assocIdNat x y g).hom
    let K : jc ≫ a₂ ⟶ 𝟙 _ := (MB.assocCounitIso x y p).hom
    let e₄ : jz ≫ A₂ ⟶ 𝟙 _ := (MB.assocCounitIso x y q).hom
    𝟙 (jc ≫ gz ≫ A₂) ⊗≫ n ▷ A₂ ⊗≫ gz' ◁ e₄ ⊗≫ 𝟙 gz' =
      𝟙 (jc ≫ gz ≫ A₂) ⊗≫ jc ◁ nz ⊗≫ K ▷ gz' ⊗≫ 𝟙 gz' := by
  intro jc jz a₂ A₂ gz gz' n nz K e₄
  let n' : gz' ≫ jz ≅ jc ≫ gz := assocInvIdNat (regular MB) x y g
  let nz' : gz ≫ A₂ ≅ a₂ ≫ gz' := (regular MB).assocIdNat x y g
  exact core_squareTransport (MB.assocUnitIso x y p) (MB.assocUnitIso x y q)
    (MB.assocCounitIso x y p) (MB.assocCounitIso x y q)
    (MB.assocAdjunction x y p).right_triangle
    (MB.assocAdjunction x y q).left_triangle nz' n'
    (isInverseSquare_assocInvIdNat (regular MB) x y g)

variable (c x y z : B)

/-- **The module law of joining three below.** -/
theorem legsComm_baseJoin (hsh : H.ShuffleOneThree MB.pentagonator) :
    LegsComm (baseSource H c x y z) (baseTarget H c x y z) (baseActJoin c x y z)
      (joinCell (regular MB) x y z c).hom := by
  let T := (regular MB).actBy x
  let q₁ := MB.tensorHom (MB.assocApp c x y) (𝟙 z)
  let q₂ := MB.assocApp c (MB.tensorObj x y) z
  let ru := MB.assocInvApp c (MB.tensorObj x y) z
  let ca := MB.tensorHom (𝟙 c) (MB.assocApp x y z)
  let Bx := β.bApp c (MB.tensorObj x (MB.tensorObj y z))
  let BV := β.bApp c (MB.tensorObj (MB.tensorObj x y) z)
  let ac := MB.tensorHom (MB.assocApp x y z) (𝟙 c)
  let A₁ := MB.assocApp (MB.tensorObj x y) z c
  let A₂ := MB.assocApp x y (MB.tensorObj z c)
  let n₁ := MB.assocApp (MB.tensorObj c x) y z
  let n₂ := MB.assocApp c x (MB.tensorObj y z)
  let ic := MB.assocInvApp c x (MB.tensorObj y z)
  let bx := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y z))
  let ax := MB.assocApp x c (MB.tensorObj y z)
  let g₂ := MB.tensorHom (𝟙 x) (β.bApp c (MB.tensorObj y z))
  let ax' := MB.assocApp x (MB.tensorObj y z) c
  let ix := MB.assocInvApp x (MB.tensorObj y z) c
  let q₆ := MB.tensorHom (𝟙 x) (MB.assocApp y z c)
  let Ri := MB.tensorHom (𝟙 x) (MB.assocInvApp y z c)
  let g₁ := MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 y)) (𝟙 z)
  let k₁ := MB.assocApp (MB.tensorObj x c) y z
  let q₃ := MB.tensorHom (MB.assocApp x c y) (𝟙 z)
  let F₅ := MB.tensorHom (MB.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 z)
  let q₄ := MB.assocApp x (MB.tensorObj c y) z
  let q₅ := MB.tensorHom (𝟙 x) (MB.assocApp c y z)
  let q₇ := MB.assocApp x (MB.tensorObj y c) z
  let g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 z))
  let ay := MB.tensorHom (𝟙 x) (MB.assocApp y c z)
  let Gy := MB.tensorHom (𝟙 x) (actApp β y c z)
  let gz' := MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 y) (β.bApp c z))
  let bG := MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 z)
  let aM := MB.assocApp (MB.tensorObj x y) c z
  let gz := MB.tensorHom (𝟙 (MB.tensorObj x y)) (β.bApp c z)
  let a₂ := MB.assocApp x y (MB.tensorObj c z)
  let i₃ := MB.assocInvApp (MB.tensorObj x y) z c
  let π : ac ≫ ax' ≫ q₆ ≅ A₁ ≫ A₂ := MB.pentagonator.app x y z c
  let s : ca ≫ Bx ≅ BV ≫ ac := β.bNat (𝟙 c) (MB.assocApp x y z)
  let π₁ : q₁ ≫ q₂ ≫ ca ⟶ n₁ ≫ n₂ := (MB.pentagonator.app c x y z).hom
  let R₁ : n₂ ≫ Bx ≫ ax' ⟶ bx ≫ ax ≫ g₂ := (H.hexR c x (MB.tensorObj y z)).hom
  let nb : n₁ ≫ bx ⟶ g₁ ≫ k₁ := (MB.assocNat (β.bApp c x) (𝟙 y) (𝟙 z) ≪≫
    whiskerLeftIso n₁ (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso y z))).inv
  let π₂ : k₁ ≫ ax ⟶ q₃ ≫ q₄ ≫ q₅ := (MB.pentagonator.app x c y z).inv
  let t₂ : 𝟙 _ ≅ n₂ ≫ ic := MB.assocUnitIso c x (MB.tensorObj y z)
  let εx : ix ≫ ax' ≅ 𝟙 _ := MB.assocCounitIso x (MB.tensorObj y z) c
  let H₁ : Bx ⟶ ((ic ≫ bx ≫ ax) ≫ g₂) ≫ ix :=
    (λ_ _).inv ≫ (pairPassIso H c x (MB.tensorObj y z)).hom
  let U : g₂ ⟶ (Gy ≫ gz') ≫ Ri :=
    T.map₂ ((λ_ _).inv ≫ (pairPassIso H c y z).hom) ≫ (T.mapComp _ _).hom ≫
      (T.mapComp _ _).hom ▷ _
  obtain ⟨εR, hεR⟩ : ∃ e : Ri ≫ q₆ ≅ 𝟙 _,
      e = (T.mapUnitIso (MB.assocCounitIso y z c).symm).symm := ⟨_, rfl⟩
  obtain ⟨εc, hεc⟩ : ∃ e : MB.tensorHom (𝟙 c) (MB.assocInvApp x y z) ≫ ca ≅ 𝟙 _,
      e = (MB.whiskerTensorLeft c (MB.assocCounitIso x y z).symm).symm := ⟨_, rfl⟩
  let H₂ : BV ⟶ ((ru ≫ bG ≫ aM) ≫ gz) ≫ i₃ :=
    (λ_ _).inv ≫ (pairPassIso H c (MB.tensorObj x y) z).hom
  let R₂ : q₂ ≫ BV ≫ A₁ ⟶ bG ≫ aM ≫ gz := (H.hexR c (MB.tensorObj x y) z).hom
  let e₁ : i₃ ≫ A₁ ≅ 𝟙 _ := MB.assocCounitIso (MB.tensorObj x y) z c
  let e₂ : 𝟙 _ ≅ q₂ ≫ ru := MB.assocUnitIso c (MB.tensorObj x y) z
  let nz : gz ≫ A₂ ⟶ a₂ ≫ gz' := ((regular MB).assocIdNat x y (β.bApp c z)).hom
  let aP := MB.tensorHom (MB.assocApp x y c) (𝟙 z)
  let π₃ : aM ≫ a₂ ⟶ aP ≫ q₇ ≫ ay := (MB.pentagonator.app x y c z).inv
  let hR : q₁ ≫ bG ≫ aP ⟶ g₁ ≫ q₃ ≫ F₅ :=
    (mapIso3 ((regular MB).freePseudofunctor z) (H.hexR c x y)).hom
  let nm : F₅ ≫ q₇ ⟶ q₄ ≫ g₅ := (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 z)).hom
  let R₃ : g₅ ≫ ay ≫ gz' ⟶ q₅ ≫ g₂ ≫ q₆ := (mapIso3 T (H.hexR c y z)).inv
  let Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y z)
  let spl : Qc ≫ g₅ ≫ ay ⟶ Gy := (actBySplit (regular MB) β x y c z).inv
  let u₅ : 𝟙 _ ⟶ q₅ ≫ Qc := (MB.whiskerTensorLeft x (MB.assocUnitIso c y z)).hom
  have hH₁ := pairPass_solved H c x (MB.tensorObj y z)
  have hH₂ := pairPass_solved H c (MB.tensorObj x y) z
  have hR₃ : 𝟙 ((g₅ ≫ ay) ≫ gz') ⊗≫ R₃ ⊗≫ q₅ ◁ U ▷ q₆ ⊗≫ (q₅ ≫ Gy ≫ gz') ◁ εR.hom ⊗≫
        𝟙 (q₅ ≫ Gy ≫ gz') =
      𝟙 ((g₅ ≫ ay) ≫ gz') ⊗≫ u₅ ▷ (g₅ ≫ ay ≫ gz') ⊗≫ q₅ ◁ spl ▷ gz' ⊗≫
        𝟙 (q₅ ≫ Gy ≫ gz') := by
    have h := core_mapSolved T (MB.assocUnitIso c y z) (MB.assocCounitIso y z c) (H.hexR c y z)
      ((λ_ _).inv ≫ (pairPassIso H c y z).hom) (pairPass_solved H c y z)
    rw [hεR]
    dsimp only [R₃, U, mapIso3, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
      Iso.symm_hom]
    refine Eq.trans (by bicategory) (h.trans ?_)
    dsimp only [u₅, spl, actBySplit]
    rw [whiskerTensorLeft_eq]
    bicategory
  have hshuffle : 𝟙 (q₁ ≫ q₂ ≫ BV ≫ A₁ ≫ A₂) ⊗≫ (q₁ ≫ q₂ ≫ BV) ◁ π.inv ⊗≫
        (q₁ ≫ q₂) ◁ s.inv ▷ (ax' ≫ q₆) ⊗≫ π₁ ▷ (Bx ≫ ax' ≫ q₆) ⊗≫
        n₁ ◁ R₁ ▷ q₆ ⊗≫ nb ▷ (ax ≫ g₂ ≫ q₆) ⊗≫ g₁ ◁ π₂ ▷ (g₂ ≫ q₆) ⊗≫
        𝟙 ((g₁ ≫ q₃ ≫ q₄) ≫ q₅ ≫ g₂ ≫ q₆) =
      𝟙 (q₁ ≫ q₂ ≫ BV ≫ A₁ ≫ A₂) ⊗≫ q₁ ◁ R₂ ▷ A₂ ⊗≫ (q₁ ≫ bG ≫ aM) ◁ nz ⊗≫
        (q₁ ≫ bG) ◁ π₃ ▷ gz' ⊗≫ hR ▷ (q₇ ≫ ay ≫ gz') ⊗≫
        (g₁ ≫ q₃) ◁ nm ▷ (ay ≫ gz') ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ R₃ ⊗≫
        𝟙 ((g₁ ≫ q₃ ≫ q₄) ≫ q₅ ≫ g₂ ≫ q₆) := by
    have h := hsh c x y z
    simp only [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB, tensorRightIso3_eq,
      tensorLeftIso3_eq] at h
    dsimp only [R₃, π₃, hR, nm, nb, π₂, π, s, π₁, R₁, R₂, nz, mapIso3, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv] at h ⊢
    simp only [whiskerLeftIso_inv] at h ⊢
    have hnz : ((regular MB).assocIdNat x y (β.bApp c z)).hom =
        (MB.tensorHomIso (MB.tensorIdIso x y).symm (Iso.refl (β.bApp c z))).hom ▷ A₂ ≫
          (MB.assocNat (𝟙 x) (𝟙 y) (β.bApp c z)).hom := rfl
    rw [hnz]
    simp only [whiskerRightIso_hom] at h
    refine Eq.trans ?_ ((congrArg (fun k => k ⊗≫ 𝟙 ((g₁ ≫ q₃ ≫ q₄) ≫ q₅ ≫ g₂ ≫ q₆)) h).trans ?_)
    · bicategory
    · simp only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.symm_hom]
      bicategory
  let ci := MB.tensorHom (𝟙 c) (MB.assocInvApp x y z)
  let jz := MB.assocInvApp x y (MB.tensorObj z c)
  let jc := MB.assocInvApp x y (MB.tensorObj c z)
  let P : ((ic ≫ bx ≫ ax) ≫ Gy) ≫ jc ≅ ci ≫ ru ≫ bG ≫ aM :=
    pairComparison (regular MB) H c x y z
  let e₃ : 𝟙 _ ≅ ca ≫ ci := MB.whiskerTensorLeft c (MB.assocUnitIso x y z)
  let n : jc ≫ gz ⟶ gz' ≫ jz := (assocInvIdNat (regular MB) x y (β.bApp c z)).inv
  let J : jz ≫ i₃ ≫ ac ⟶ Ri ≫ ix := (joinCell (regular MB) x y z c).hom
  let Θ : (q₁ ≫ q₂) ≫ (ru ≫ bG ≫ aM) ≫ a₂ ⟶ (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Gy :=
    keyTwist H c x y z
  let Λ : ((q₁ ≫ q₂) ≫ ca) ≫ (ic ≫ bx ≫ ax) ≫ Gy ≅ (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ≫ Gy :=
    keyPentagon c x y z
  have hΛ : Λ.hom = 𝟙 _ ⊗≫ π₁ ▷ (ic ≫ bx ≫ ax ≫ Gy) ⊗≫
      (n₁ ◁ t₂.inv) ▷ (bx ≫ ax ≫ Gy) ⊗≫ nb ▷ (ax ≫ Gy) ⊗≫ g₁ ◁ π₂ ▷ Gy ⊗≫ 𝟙 _ := by
    simp only [Λ, keyPentagon, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    dsimp only [π₁, t₂, nb, π₂]
    simp only [Iso.trans_inv, whiskerLeftIso_inv]
    bicategory
  have hΘ : Θ = 𝟙 _ ⊗≫ q₁ ◁ e₂.inv ▷ (bG ≫ aM ≫ a₂) ⊗≫ (q₁ ≫ bG) ◁ π₃ ⊗≫
      hR ▷ (q₇ ≫ ay) ⊗≫ (g₁ ≫ q₃) ◁ nm ▷ ay ⊗≫ (g₁ ≫ q₃ ≫ q₄) ◁ u₅ ▷ (g₅ ≫ ay) ⊗≫
      (g₁ ≫ q₃ ≫ q₄ ≫ q₅) ◁ spl ⊗≫ 𝟙 _ := by
    dsimp only [Θ, keyTwist, e₂, π₃, hR, nm, u₅, spl]
  have hadj := MB.tensorAdjunction (Bicategory.Adjunction.id c) (MB.assocAdjunction x y z)
    |>.right_triangle
  simp only [Bicategory.rightZigzag,
    tensorAdjunction_id_left_unit c (MB.assocAdjunction x y z) (MB.assocUnitIso x y z) rfl,
    tensorAdjunction_id_left_counit c (MB.assocAdjunction x y z)
      (MB.assocCounitIso x y z).symm rfl] at hadj
  let r₁ := MB.tensorHom (MB.assocInvApp c x y) (𝟙 z)
  let ε₁ : r₁ ≫ q₁ ≅ 𝟙 _ := (MB.whiskerTensorRight (MB.assocCounitIso c x y).symm z).symm
  let u₆ : 𝟙 _ ≅ q₆ ≫ Ri := MB.whiskerTensorLeft x (MB.assocUnitIso y z c)
  let iq : (ru ≫ r₁) ≫ q₁ ≫ q₂ ≅ 𝟙 _ :=
    α_ _ _ _ ≪≫ whiskerLeftIso ru ((α_ _ _ _).symm ≪≫ whiskerRightIso ε₁ q₂ ≪≫ λ_ _) ≪≫
      MB.assocCounitIso c (MB.tensorObj x y) z
  let iC : (ax' ≫ q₆) ≫ Ri ≫ ix ≅ 𝟙 _ :=
    α_ _ _ _ ≪≫ whiskerLeftIso ax' ((α_ _ _ _).symm ≪≫ whiskerRightIso u₆.symm ix ≪≫ λ_ _) ≪≫
      (MB.assocUnitIso x (MB.tensorObj y z) c).symm
  have hkey := pairComparison_key H c x y z
  have ht := joinCell_transport (MB := MB) x y z c
  have hn := joinNat_transport (MB := MB) x y (β.bApp c z)
  dsimp only at hkey ht hn
  have hcore := core_baseAssembly π s π₁ R₁ nb π₂ t₂ εx H₁ hH₁ U εR R₂ e₁.hom e₂ H₂ hH₂ nz π₃
    hR nm u₅ spl R₃ hR₃ hshuffle P e₃ εc (hεc ▸ hadj) n J
    (MB.assocCounitIso x y (MB.tensorObj z c))
    (hεR ▸ ht) (MB.assocCounitIso x y (MB.tensorObj c z)) hn Θ hΘ Λ hΛ hkey iq iC
  have hT : baseActJoin c x y z =
      ci ◁ (λ_ ca).hom ≫ εc.hom ≫ (λ_ (𝟙 _)).inv := by
    rw [hεc, Iso.symm_hom, whiskerTensorLeft_eq]
    exact core_mapCounit ((regular MB).actBy c) (MB.assocCounitIso x y z) _ _
      (actBy_mapId (regular MB) c _).symm (actBy_mapId (regular MB) c _).symm
  unfold LegsComm
  rw [hT]
  let e₀ : 𝟙 (MB.tensorObj c (MB.tensorObj x (MB.tensorObj y z))) ≫ Bx ≅
      (((ic ≫ bx ≫ ax) ≫ g₂) ≫ ix) := pairPassIso H c x (MB.tensorObj y z)
  let σ : 𝟙 _ ≫ β.bApp c (MB.tensorObj y z) ≅
      (actApp β y c z ≫ MB.tensorHom (𝟙 y) (β.bApp c z)) ≫ MB.assocInvApp y z c :=
    pairPassIso H c y z
  let mA : MB.tensorObj c (MB.tensorObj x (MB.tensorObj y z)) ⟶
      MB.tensorObj x (MB.tensorObj c (MB.tensorObj y z)) := ic ≫ bx ≫ ax
  let N : 𝟙 (MB.tensorObj c (MB.tensorObj x (MB.tensorObj y z))) ≫ mA ≫ g₂ ⟶
      (mA ≫ T.map (actApp β y c z ≫ MB.tensorHom (𝟙 y) (β.bApp c z))) ≫ Ri :=
    (pasteNat ((ρ_ mA ≪≫ (λ_ mA).symm).symm ≪≫
      whiskerLeftIso mA ((regular MB).actIdIso x (MB.tensorObj c (MB.tensorObj y z))).symm)
      (T.mapSquare σ)).hom
  have ht₀ : (baseTarget H c x y z).hom =
      ((α_ _ _ _).hom ≫ 𝟙 _ ◁ e₀.hom ≫ (α_ _ _ _).inv ≫ N ▷ ix ≫ (α_ _ _ _).hom) ≫
        (mA ◁ (T.mapComp (actApp β y c z) (MB.tensorHom (𝟙 y) (β.bApp c z))).hom ≫
          (α_ mA Gy gz').inv) ▷ (Ri ≫ ix) := rfl
  let e₅ : 𝟙 (MB.tensorObj c (MB.tensorObj (MB.tensorObj x y) z)) ≫ BV ≅
      (((ru ≫ bG ≫ aM) ≫ gz) ≫ i₃) := pairPassIso H c (MB.tensorObj x y) z
  have hs₀ : (baseSource H c x y z).hom =
      (α_ _ _ _).hom ≫ ci ◁ ((α_ _ _ _).hom ≫ 𝟙 _ ◁ s.hom ≫ (α_ _ _ _).inv ≫ e₅.hom ▷ ac ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ((α_ ci (ru ≫ bG ≫ aM) gz).inv ≫ P.inv ▷ gz ≫ (α_ _ _ _).hom ≫
          ((ic ≫ bx ≫ ax) ≫ Gy) ◁ n ≫ (α_ _ _ _).inv) ▷ (i₃ ≫ ac) ≫ (α_ _ _ _).hom := rfl
  have hN : N = _ := core_mapPassSquare T σ _ (actBy_mapId (regular MB) x _).symm
  rw [ht₀, hs₀, hN]
  let X := (ic ≫ bx ≫ ax) ≫ Gy
  change (ci ◁ (λ_ ca).hom ≫ εc.hom ≫ (λ_ (𝟙 _)).inv) ▷ Bx ≫
      ((α_ _ _ _).hom ≫ 𝟙 _ ◁ e₀.hom ≫ (α_ _ _ _).inv ≫
        ((λ_ ((ic ≫ bx ≫ ax) ≫ g₂)).hom ≫
          (ic ≫ bx ≫ ax) ◁ (T.map₂ ((λ_ _).inv ≫ σ.hom) ≫
            (T.mapComp (actApp β y c z ≫ MB.tensorHom (𝟙 y) (β.bApp c z))
              (MB.assocInvApp y z c)).hom) ≫
          (α_ _ _ _).inv) ▷ ix ≫
        (α_ _ _ _).hom) ≫
      ((ic ≫ bx ≫ ax) ◁ (T.mapComp (actApp β y c z) (MB.tensorHom (𝟙 y) (β.bApp c z))).hom ≫
        (α_ (ic ≫ bx ≫ ax) Gy gz').inv) ▷ (Ri ≫ ix) =
    ((α_ ci (𝟙 _ ≫ ca) Bx).hom ≫
      ci ◁ ((α_ _ _ _).hom ≫ 𝟙 _ ◁ s.hom ≫ (α_ _ _ _).inv ≫ e₅.hom ▷ ac ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫
      ((α_ ci (ru ≫ bG ≫ aM) gz).inv ≫ P.inv ▷ gz ≫ (α_ _ _ _).hom ≫
        X ◁ n ≫ (α_ _ _ _).inv) ▷ (i₃ ≫ ac) ≫ (α_ _ _ _).hom) ≫ (X ≫ gz') ◁ J
  dsimp only [X]
  dsimp only [H₁, H₂, U] at hcore
  refine Eq.trans ?_ ((congrArg (fun k : (ci ≫ ca ≫ Bx ⟶ _) =>
    𝟙 ((ci ≫ 𝟙 _ ≫ ca) ≫ Bx) ⊗≫ k ⊗≫
      𝟙 ((((ic ≫ bx ≫ ax) ≫ Gy) ≫ gz') ≫ Ri ≫ ix)) hcore).trans ?_)
  · dsimp only [e₀, σ]
    bicategory
  · dsimp only [e₅]
    bicategory

end FarTopology.Fusion

end

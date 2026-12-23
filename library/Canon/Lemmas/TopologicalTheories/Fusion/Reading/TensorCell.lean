/-
Cells over tensor products of 1-morphisms, read.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.CellSquare
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorNat
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorSquare

/-!
# Cells over tensor products as squares over endofunctors

The composite family of `a ⊗ b` at an endofunctor `X` and an object `m` reads as the image under
`a` of the family of `b` followed by the family of `a` at `b m`. The cell over `f ⊗ g` reads as
the pasting of the image of the square over `g` with the naturality of `f`, and of the naturality
of the family with the square over `f`.

* `FarTopology.Fusion.OppEnd.readTensorFamily`: the reading of the composite family.
* `FarTopology.Fusion.OppEnd.tensorSquare`: the read square.
* `FarTopology.Fusion.OppEnd.cellSquare_tensorCell`: the law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

/-- Pastings read as pastings. -/
theorem Reads.pasteNat {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c a' b' c' : Q} {u u₀ : a ⟶ a'}
    {v v₀ : b ⟶ b'} {z z₀ : c ⟶ c'} {x x₀ : a ⟶ b} {x' x₀' : a' ⟶ b'} {y y₀ : b ⟶ c}
    {y' y₀' : b' ⟶ c'} {eu : u ≅ u₀} {ev : v ≅ v₀} {ez : z ≅ z₀} {ex : x ≅ x₀} {ex' : x' ≅ x₀'}
    {ey : y ≅ y₀} {ey' : y' ≅ y₀'} {n : u ≫ x' ≅ x ≫ v} {m : v ≫ y' ≅ y ≫ z}
    {N : u₀ ≫ x₀' ≅ x₀ ≫ v₀} {N' : v₀ ≫ y₀' ≅ y₀ ≫ z₀}
    (hn : Reads n.hom (readComp eu ex') (readComp ex ev) N.hom)
    (hm : Reads m.hom (readComp ev ey') (readComp ey ez) N'.hom) :
    Reads (Bicategory.pasteNat n m).hom (readComp eu (readComp ex' ey'))
      (readComp (readComp ex ey) ez) (Bicategory.pasteNat N N').hom :=
  Reads.associator_inv.comp <| hn.whiskerRight.comp <| Reads.associator.comp <|
    hm.whiskerLeft.comp Reads.associator_inv

namespace OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p p' q q' r r' s : Q}

/-- Readings change along squares that commute with them. -/
theorem core_readsLegs {a b c d : Q} {u u₀ : a ⟶ b} {v v₀ : c ⟶ d} {x x₀ : a ⟶ c}
    {x' x₀' : b ⟶ d} {eu : u ≅ u₀} {ev : v ≅ v₀} {ex : x ≅ x₀} {ex' : x' ≅ x₀'}
    {n : u ≫ x' ⟶ x ≫ v} {N : u ≫ x₀' ≅ x₀ ≫ v} {N' : u₀ ≫ x₀' ≅ x₀ ≫ v₀}
    (h : Reads n (readComp (Iso.refl u) ex') (readComp ex (Iso.refl v)) N.hom)
    (hN : LegsComm N N' eu.hom ev.hom) :
    Reads n (readComp eu ex') (readComp ex ev) N'.hom := by
  unfold Reads at h ⊢
  unfold LegsComm at hN
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id] at h ⊢
  rw [Category.assoc, ← whisker_exchange_assoc, hN, ← reassoc_of% h]

/-- A square commutes with its conjugation. -/
theorem core_legsConj {F f : p ⟶ q} {G g : p' ⟶ q'} {h : q ⟶ q'} {h₀ : p ⟶ p'}
    (rf : F ≅ f) (rg : G ≅ g) (γ : F ≫ h ≅ h₀ ≫ G) :
    LegsComm γ (whiskerRightIso rf.symm h ≪≫ γ ≪≫ whiskerLeftIso h₀ rg) rf.hom rg.hom := by
  simp [LegsComm]

/-- A rebracketing through an identity inner factor reads as an identity. -/
theorem core_rebracketInner {ag gy : p ⟶ q} {I : p ⟶ p} {f : q ⟶ r} (i : I ≅ 𝟙 p)
    (c : gy ≅ I ≫ ag) {E : gy ⟶ ag}
    (hE : E = c.hom ≫ i.hom ▷ ag ≫ (λ_ ag).hom) :
    ((α_ I ag f).inv ≫ c.inv ▷ f) ≫ E ▷ f =
      i.hom ▷ (ag ≫ f) ≫ (λ_ (ag ≫ f)).hom := by
  subst hE
  simp

/-- A rebracketing through an identity middle factor reads as an identity. -/
theorem core_rebracketMiddle {G gy : p ⟶ q} {I : q ⟶ q} {f : q ⟶ r} (i : I ≅ 𝟙 q)
    (c : gy ≅ G ≫ I) {E : gy ⟶ G} (hE : E = c.hom ≫ G ◁ i.hom ≫ (ρ_ G).hom) :
    ((α_ G I f).inv ≫ c.inv ▷ f) ≫ E ▷ f = G ◁ (i.hom ▷ f ≫ (λ_ f).hom) := by
  subst hE
  simp

/-- A rebracketing through an identity outer factor reads as the inverse constraint. -/
theorem core_rebracketOuter {G : p ⟶ r} {XG : p ⟶ q} {Xf : q ⟶ r} (c : G ≅ XG ≫ Xf) :
    ((α_ XG Xf (𝟙 r)).inv ≫ c.inv ▷ 𝟙 r) ≫ (ρ_ G).hom = XG ◁ (ρ_ Xf).hom ≫ c.inv := by
  simp

/-- A square of plain identities carrying a rebracketing reads along it. -/
theorem core_unitSquareRefl {v v' w w' : p ⟶ q} (e : v ≅ w) (e' : v' ≅ w') (φ : v ≅ v')
    (μ : w ≅ w') (h : φ.hom ≫ e'.hom = e.hom ≫ μ.hom) {P : v ≫ 𝟙 q ⟶ 𝟙 p ≫ v'}
    (hP : P = (ρ_ v).hom ≫ φ.hom ≫ (λ_ v').inv) :
    Reads P (readComp e (Iso.refl _)) (readComp (Iso.refl _) e')
      (ρ_ w ≪≫ μ ≪≫ (λ_ w').symm).hom := by
  subst hP
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  rw [← leftUnitor_inv_naturality, reassoc_of% h, rightUnitor_naturality_assoc]

/-- A square of identities carrying a rebracketing reads along it. -/
theorem core_unitSquareReads {v v' w w' : p ⟶ q} {j : p ⟶ p} {j' : q ⟶ q} (ej : j ≅ 𝟙 p)
    (ej' : j' ≅ 𝟙 q) (e : v ≅ w) (e' : v' ≅ w') (φ : v ≅ v') (μ : w ≅ w')
    (h : φ.hom ≫ e'.hom = e.hom ≫ μ.hom) {P : v ≫ j' ⟶ j ≫ v'}
    (hP : P = v ◁ ej'.hom ≫ (ρ_ v).hom ≫ φ.hom ≫ (λ_ v').inv ≫ ej.inv ▷ v') :
    Reads P (readComp e ej') (readComp ej e') (ρ_ w ≪≫ μ ≪≫ (λ_ w').symm).hom := by
  subst hP
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← leftUnitor_inv_naturality, reassoc_of% h, ← whisker_exchange_assoc,
    rightUnitor_naturality_assoc, leftUnitor_inv_naturality]

/-- A pasting of read squares and unit squares, conjugated to a square. -/
theorem core_conjReads {p₀ q₀ : Q} {u u₀ : p ⟶ p'} {v v₀ : q₀ ⟶ p₀} {x : p ⟶ q₀}
    {x' : p' ⟶ p₀} {x₀ : p ⟶ q₀} {x₀' : p' ⟶ p₀} (eu : u ≅ u₀) (ev : v ≅ v₀) (ex : x ≅ x₀)
    (ex' : x' ≅ x₀') {n : u ≫ x' ⟶ x ≫ v} {N : u₀ ≫ x₀' ⟶ x₀ ≫ v₀}
    (h : Reads n (readComp eu ex') (readComp ex ev) N) :
    eu.inv ▷ x' ≫ n ≫ x ◁ ev.hom = u₀ ◁ ex'.hom ≫ N ≫ ex.inv ▷ v₀ := by
  unfold Reads at h
  have h' : n = (readComp eu ex').hom ≫ N ≫ (readComp ex ev).inv := by
    rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  rw [h']
  simp only [readComp, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← whisker_exchange, whiskerLeft_inv_hom_assoc]

/-- Unit squares between two squares drop out of a pasting. -/
theorem core_pasteUnits {w : p ⟶ p'} {z : q ⟶ q'} {y : r ⟶ r'} {y₁ : r ⟶ r'} {x : p ⟶ q}
    {x' : p' ⟶ q'} {k : q ⟶ r} {k' : q' ⟶ r'} (N : w ≫ x' ≅ x ≫ z) (N' : z ≫ k' ≅ k ≫ y)
    (μ : y ≅ y₁) :
    (Bicategory.pasteNat (ρ_ w ≪≫ Iso.refl w ≪≫ (λ_ w).symm)
      (Bicategory.pasteNat N (Bicategory.pasteNat (ρ_ z ≪≫ Iso.refl z ≪≫ (λ_ z).symm)
        (Bicategory.pasteNat N' (ρ_ y ≪≫ μ ≪≫ (λ_ y₁).symm))))).hom =
      w ◁ (λ_ _ ≪≫ whiskerLeftIso x' (λ_ _ ≪≫ ρ_ k')).hom ≫
        (Bicategory.pasteNat N N' ≪≫ whiskerLeftIso (x ≫ k) μ).hom ≫
          (λ_ _ ≪≫ whiskerLeftIso x (λ_ _ ≪≫ ρ_ k)).inv ▷ y₁ := by
  simp only [Bicategory.pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv]
  bicategory

/-- The same between read ends. -/
theorem core_pasteUnitsRead {w : p ⟶ p'} {z : q ⟶ q'} {y : r ⟶ r'} {y₁ : r ⟶ r'} {x : p ⟶ q}
    {x' : p' ⟶ q'} {k : q ⟶ r} {k' : q' ⟶ r'} {F : p ⟶ r} {F' : p' ⟶ r'}
    (R : F ≅ 𝟙 p ≫ x ≫ 𝟙 q ≫ k ≫ 𝟙 r) (R' : F' ≅ 𝟙 p' ≫ x' ≫ 𝟙 q' ≫ k' ≫ 𝟙 r')
    (N : w ≫ x' ≅ x ≫ z) (N' : z ≫ k' ≅ k ≫ y) (μ : y ≅ y₁) :
    w ◁ R'.hom ≫ (Bicategory.pasteNat (ρ_ w ≪≫ Iso.refl w ≪≫ (λ_ w).symm)
      (Bicategory.pasteNat N (Bicategory.pasteNat (ρ_ z ≪≫ Iso.refl z ≪≫ (λ_ z).symm)
        (Bicategory.pasteNat N' (ρ_ y ≪≫ μ ≪≫ (λ_ y₁).symm))))).hom ≫ R.inv ▷ y₁ =
      (whiskerLeftIso w (R' ≪≫ λ_ _ ≪≫ whiskerLeftIso x' (λ_ _ ≪≫ ρ_ k')) ≪≫
        (Bicategory.pasteNat N N' ≪≫ whiskerLeftIso (x ≫ k) μ) ≪≫
          whiskerRightIso (R ≪≫ λ_ _ ≪≫ whiskerLeftIso x (λ_ _ ≪≫ ρ_ k)).symm y₁).hom := by
  rw [core_pasteUnits]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- An inverse rebracketing reads as an identity when the rebracketing does. -/
theorem core_invReading {v v' w : p ⟶ q} (φ : v ≅ v') (e' : v' ≅ w) (e : v ≅ w)
    (h : φ.hom ≫ e'.hom = e.hom ≫ (Iso.refl w).hom) :
    φ.symm.hom ≫ e.hom = e'.hom ≫ (Iso.refl w).hom := by
  simp only [Iso.refl_hom, Category.comp_id] at h ⊢
  rw [Iso.symm_hom, ← h, Iso.inv_hom_id_assoc]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a a' b b' : LinearModuleEnd k A}

/-- The composite family of a tensor product at an endofunctor and an object. -/
def readTensorFamily (h : BraidFamily (monoidal k A).toTensorAssociator a)
    (h₂ : BraidFamily (monoidal k A).toTensorAssociator b) (X : LinearModuleEnd k A) (m : M) :
    (tensorFamily h h₂ X).hom.trans.app m ≅
      a.1.map ((h₂ X).hom.trans.app m) ≫ (h X).hom.trans.app (b.1.obj m) :=
  readComp (readAssoc k A a b X m) (readComp (readLeft k A a (h₂ X) m)
      (readComp (readAssocInv k A a X b m)
        (readComp (readRight k A (h X) b m) (readAssoc k A X a b m)))) ≪≫
    λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _)

variable {h : BraidFamily (monoidal k A).toTensorAssociator a}
  {h' : BraidFamily (monoidal k A).toTensorAssociator a'}
  {h₂ : BraidFamily (monoidal k A).toTensorAssociator b}
  {h₂' : BraidFamily (monoidal k A).toTensorAssociator b'} {f : a ⟶ a'} {g : b ⟶ b'}

/-- The square over `f ⊗ g` between the read composite families. -/
def tensorSquare (γ : CellOver (monoidal k A).toTensorAssociator h h' f)
    (δ : CellOver (monoidal k A).toTensorAssociator h₂ h₂' g) (X : LinearModuleEnd k A) (m : M) :
    (a.1.map (g.hom.trans.app (X.1.obj m)) ≫ f.hom.trans.app (b'.1.obj (X.1.obj m))) ≫
        a'.1.map ((h₂' X).hom.trans.app m) ≫ (h' X).hom.trans.app (b'.1.obj m) ≅
      (a.1.map ((h₂ X).hom.trans.app m) ≫ (h X).hom.trans.app (b.1.obj m)) ≫
        X.1.map (a.1.map (g.hom.trans.app m) ≫ f.hom.trans.app (b'.1.obj m)) :=
  Bicategory.pasteNat
      (sqVPaste (a.1.toPseudofunctor.mapSquare (cellSquare k A δ X m))
        (f.hom.trans.naturality ((h₂' X).hom.trans.app m)).symm)
      (sqVPaste ((h X).hom.trans.naturality (g.hom.trans.app m))
        (cellSquare k A γ X (b'.1.obj m))) ≪≫
    whiskerLeftIso _ (X.1.mapComp _ _).symm

/-- The square of a cell commutes with the readings. -/
theorem legsComm_cellSquare (γ : CellOver (monoidal k A).toTensorAssociator h h' f)
    (X : LinearModuleEnd k A) (m : M) :
    LegsComm (cellIso k A (γ X) m) (cellSquare k A γ X m) (readRight k A f X m).hom
      (readLeft k A X f m).hom :=
  core_legsConj _ _ _

/-- The tensor of the square over `g` with `f` reads as its image pasted with the naturality. -/
theorem reads_tensorNat_inner (δ : CellOver (monoidal k A).toTensorAssociator h₂ h₂' g)
    (f : a ⟶ a') (X : LinearModuleEnd k A) (m : M) :
    Reads (cellIso k A ((tensorAssociator k A).tensorNat (idNat f) (δ X)) m).hom
      (readComp (whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readRight k A g X m)) _)
        (readLeft k A a' (h₂' X) m))
      (readComp (readLeft k A a (h₂ X) m)
        (whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readLeft k A X g m)) _))
      (sqVPaste (a.1.toPseudofunctor.mapSquare (cellSquare k A δ X m))
        (f.hom.trans.naturality ((h₂' X).hom.trans.app m)).symm).hom :=
  core_readsLegs (reads_tensorNat_idLeft k A f (δ X) m)
    (LegsComm.of_eq ((a.1.toPseudofunctor.mapSquare_legsComm (legsComm_cellSquare k A δ X m)
      ).sqVPaste (LegsComm.refl (f.hom.trans.naturality ((h₂' X).hom.trans.app m)).symm))
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)))

/-- The tensor of the square over `f` with `g` reads as the naturality pasted with the square. -/
theorem reads_tensorNat_outer (γ : CellOver (monoidal k A).toTensorAssociator h h' f)
    (g : b ⟶ b') (X : LinearModuleEnd k A) (m : M) :
    Reads (cellIso k A ((tensorAssociator k A).tensorNat (γ X) (idNat g)) m).hom
      (readComp (whiskerLeftIso _ (readRight k A f X (b'.1.obj m)))
        (readRight k A (h' X) b' m))
      (readComp (readRight k A (h X) b m)
        (whiskerLeftIso _ (readLeft k A X f (b'.1.obj m))))
      (sqVPaste ((h X).hom.trans.naturality (g.hom.trans.app m))
        (cellSquare k A γ X (b'.1.obj m))).hom :=
  core_readsLegs (reads_tensorNat_idRight k A (γ X) g m)
    (LegsComm.of_eq ((LegsComm.refl ((h X).hom.trans.naturality (g.hom.trans.app m))).sqVPaste
      (legsComm_cellSquare k A γ X (b'.1.obj m)))
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)))

/-- Rebracketing with an identity inside reads as an identity. -/
theorem assocRebracket_inner (f : a ⟶ a') (g : b ⟶ b') (X : LinearModuleEnd k A) (m : M) :
    (assocRebracket k A f g (𝟙 X) m).hom ≫
        (whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readRight k A g X m)) _).hom =
      (readRight k A ((tensorAssociator k A).tensorHom f g) X m).hom ≫ (Iso.refl _).hom := by
  have h : a.1.map₂ (readRight k A g X m).hom =
      (a.1.mapComp _ _).hom ≫ ((b.1.toPseudofunctor.comp a.1.toPseudofunctor).mapId
        (X.1.obj m)).hom ▷ a.1.map (g.hom.trans.app (X.1.obj m)) ≫
          (λ_ _).hom := by
    change a.1.map₂ ((b.1.mapId (X.1.obj m)).hom ▷ g.hom.trans.app (X.1.obj m) ≫ (λ_ _).hom) =
      (a.1.mapComp _ _).hom ≫ (a.1.map₂ (b.1.mapId (X.1.obj m)).hom ≫ (a.1.mapId _).hom) ▷
        a.1.map (g.hom.trans.app (X.1.obj m)) ≫ (λ_ _).hom
    simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor]
  exact (core_rebracketInner _ (a.1.mapComp _ _) h).trans (Category.comp_id _).symm

/-- Rebracketing with an identity in the middle reads as an identity. -/
theorem assocRebracket_middle (f : a ⟶ a') (g : b ⟶ b') (X : LinearModuleEnd k A) (m : M) :
    (assocRebracket k A f (𝟙 X) g m).hom ≫
        (whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readLeft k A X g m)) _).hom =
      (whiskerLeftIso _ (readRight k A f X (b'.1.obj m))).hom ≫ (Iso.refl _).hom := by
  have h : a.1.map₂ (readLeft k A X g m).hom = (a.1.mapComp _ _).hom ≫
      a.1.map (X.1.map (g.hom.trans.app m)) ◁ (a.1.mapId _).hom ≫ (ρ_ _).hom :=
    a.1.toPseudofunctor.map₂_right_unitor _
  exact (core_rebracketMiddle _ (a.1.mapComp _ _) h).trans (Category.comp_id _).symm

/-- Rebracketing with an identity outside reads as the composition constraint. -/
theorem assocRebracket_outer (f : a ⟶ a') (g : b ⟶ b') (X : LinearModuleEnd k A) (m : M) :
    (assocRebracket k A (𝟙 X) f g m).hom ≫
        (readLeft k A X ((tensorAssociator k A).tensorHom f g) m).hom =
      (whiskerLeftIso _ (readLeft k A X f (b'.1.obj m))).hom ≫
        (X.1.mapComp (a.1.map (g.hom.trans.app m)) (f.hom.trans.app (b'.1.obj m))).symm.hom := by
  exact core_rebracketOuter (X.1.mapComp _ _)

/-- **A cell over a tensor product reads as the pasting of the two squares.** -/
theorem cellSquare_tensorCell (γ : CellOver (monoidal k A).toTensorAssociator h h' f)
    (δ : CellOver (monoidal k A).toTensorAssociator h₂ h₂' g) (X : LinearModuleEnd k A) (m : M) :
    cellSquare k A (tensorCell γ δ) X m =
      whiskerLeftIso _ (readTensorFamily k A h' h₂' X m) ≪≫ tensorSquare k A γ δ X m ≪≫
        whiskerRightIso (readTensorFamily k A h h₂ X m).symm _ := by
  let W₀ := readRight k A ((tensorAssociator k A).tensorHom f g) X m
  let E₁ := whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readRight k A g X m))
    (f.hom.trans.app (b'.1.obj (X.1.obj m)))
  let E₂ := whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readLeft k A X g m))
    (f.hom.trans.app (X.1.obj (b'.1.obj m)))
  let E₃ := whiskerLeftIso (a.1.map (X.1.map (g.hom.trans.app m)))
    (readRight k A f X (b'.1.obj m))
  let E₄ := whiskerLeftIso (X.1.map (a.1.map (g.hom.trans.app m)))
    (readLeft k A X f (b'.1.obj m))
  let E₅ := readLeft k A X ((tensorAssociator k A).tensorHom f g) m
  have h₁ : Reads (cellIso k A ((tensorAssociator k A).assocNat f g (𝟙 X)) m).hom
      (readComp W₀ (readAssoc k A a' b' X m)) (readComp (readAssoc k A a b X m) E₁) _ :=
    core_unitSquareRefl W₀ E₁ (assocRebracket k A f g (𝟙 X) m) (Iso.refl _)
      (assocRebracket_inner k A f g X m) (cellApp_assocNat_eq k A f g (𝟙 X) m)
  have h₃ : Reads (cellIso k A ((tensorAssociator k A).assocInvNat f (𝟙 X) g) m).hom
      (readComp E₂ (readAssocInv k A a' X b' m)) (readComp (readAssocInv k A a X b m) E₃) _ :=
    core_unitSquareReads _ _ E₂ E₃ (assocRebracket k A f (𝟙 X) g m).symm (Iso.refl _)
      (core_invReading _ E₂ E₃ (assocRebracket_middle k A f g X m))
      (cellApp_assocInvNat_eq k A f (𝟙 X) g m)
  have h₅ : Reads (cellIso k A ((tensorAssociator k A).assocNat (𝟙 X) f g) m).hom
      (readComp E₄ (readAssoc k A X a' b' m)) (readComp (readAssoc k A X a b m) E₅) _ :=
    core_unitSquareRefl E₄ E₅ (assocRebracket k A (𝟙 X) f g m)
      (X.1.mapComp _ _).symm (assocRebracket_outer k A f g X m)
      (cellApp_assocNat_eq k A (𝟙 X) f g m)
  have htotal := h₁.pasteNat ((reads_tensorNat_inner k A δ f X m).pasteNat
    (h₃.pasteNat ((reads_tensorNat_outer k A γ g X m).pasteNat h₅)))
  refine Iso.ext ((core_conjReads _ _ _ _ htotal).trans ?_)
  exact core_pasteUnitsRead _ _ _ _ _

end OppEnd

end FarTopology.Fusion

end

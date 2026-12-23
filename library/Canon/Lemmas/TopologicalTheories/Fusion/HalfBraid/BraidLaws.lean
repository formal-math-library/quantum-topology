/-
The laws of a pseudonatural transformation, from readings.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.OppositeEnd.Coherence
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd

/-!
# The laws of a braid from readings

Cells that read along isomorphisms of their ends obey the laws of a pseudonatural transformation
as soon as the cells that they read as do.

* `FarTopology.Fusion.core_braid_natural`, `FarTopology.Fusion.core_braid_id`,
  `FarTopology.Fusion.core_braid_comp`: the laws at a 2-morphism, an identity and a composite.
* `FarTopology.Fusion.algTensorIdCell`, `FarTopology.Fusion.algTensorIdCell'`: the unit constraints
  of the tensors with an endofunctor, at an object.
-/

universe w₀ w v u w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o o' o'' p p' p'' : Q}

/-- A cell conjugated by two isomorphisms reads as the cell along them. -/
theorem core_reads_conj {r r₀ : o ⟶ o'} {l l₀ : p ⟶ p'} {h : o ⟶ p} {h' : o' ⟶ p'}
    (ei : r₀ ≅ r) (ej : l₀ ≅ l) (P : r ≫ h' ⟶ h ≫ l) {Z : l ⟶ l₀} (hZ : Z ≫ ej.hom = 𝟙 l) :
    Reads (ei.hom ▷ h' ≫ P ≫ h ◁ Z) (readComp ei (Iso.refl h')) (readComp (Iso.refl h) ej) P := by
  simp [Reads, readComp, ← Bicategory.whiskerLeft_comp, hZ]

/-- The law at a 2-morphism, from readings. -/
theorem core_braid_natural {Fl Fl' : o ⟶ o'} {Gr Gr' : p ⟶ p'} {h : o ⟶ p} {h' : o' ⟶ p'}
    {al al' : o ⟶ o'} {ar ar' : p ⟶ p'} {rl : Fl ≅ al} {rl' : Fl' ≅ al'} {rr : Gr ≅ ar}
    {rr' : Gr' ≅ ar'} {n : Fl ≫ h' ⟶ h ≫ Gr} {m : Fl' ≫ h' ⟶ h ≫ Gr'}
    {n' : al ≫ h' ⟶ h ≫ ar} {m' : al' ≫ h' ⟶ h ≫ ar'}
    (hn : Reads n (readComp rl (Iso.refl h')) (readComp (Iso.refl h) rr) n')
    (hm : Reads m (readComp rl' (Iso.refl h')) (readComp (Iso.refl h) rr') m')
    {φ : Fl ⟶ Fl'} {φ' : al ⟶ al'} (hφ : Reads φ rl rl' φ')
    {ψ : Gr ⟶ Gr'} {ψ' : ar ⟶ ar'} (hψ : Reads ψ rr rr' ψ')
    (e : φ' ▷ h' ≫ m' = n' ≫ h ◁ ψ') : φ ▷ h' ≫ m = n ≫ h ◁ ψ :=
  Reads.eq (hφ.whiskerRight.comp hm) (hn.comp hψ.whiskerLeft) e

/-- The law at an identity, from readings. -/
theorem core_braid_id {Fl al : o ⟶ o} {Gr ar : p ⟶ p} {h : o ⟶ p} {rl : Fl ≅ al} {rr : Gr ≅ ar}
    {n : Fl ≫ h ⟶ h ≫ Gr} {n' : al ≫ h ⟶ h ≫ ar}
    (hn : Reads n (readComp rl (Iso.refl h)) (readComp (Iso.refl h) rr) n')
    {il : Fl ⟶ 𝟙 o} {i : al ⟶ 𝟙 o} (hl : il = rl.hom ≫ i)
    {ir : Gr ⟶ 𝟙 p} {j : ar ⟶ 𝟙 p} (hr : ir = rr.hom ≫ j)
    (e : n' ≫ h ◁ j = i ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv) :
    n ≫ h ◁ ir = il ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
  subst hl hr
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id,
    Category.id_comp] at hn
  rw [Bicategory.whiskerLeft_comp, ← Category.assoc, hn, Category.assoc, e, comp_whiskerRight,
    Category.assoc]

/-- The law at a composite, from readings. -/
theorem core_braid_comp {Fl al : o ⟶ o'} {Fl' al' : o' ⟶ o''} {Fc ac : o ⟶ o''}
    {Gr ar : p ⟶ p'} {Gr' ar' : p' ⟶ p''} {Gc ac' : p ⟶ p''}
    {h : o ⟶ p} {h' : o' ⟶ p'} {h'' : o'' ⟶ p''} {rl : Fl ≅ al} {rl' : Fl' ≅ al'}
    {rc : Fc ≅ ac} {rr : Gr ≅ ar} {rr' : Gr' ≅ ar'} {rc' : Gc ≅ ac'}
    {n : Fl ≫ h' ⟶ h ≫ Gr} {n' : al ≫ h' ⟶ h ≫ ar}
    {m : Fl' ≫ h'' ⟶ h' ≫ Gr'} {m' : al' ≫ h'' ⟶ h' ≫ ar'}
    {c : Fc ≫ h'' ⟶ h ≫ Gc} {c' : ac ≫ h'' ⟶ h ≫ ac'}
    (hn : Reads n (readComp rl (Iso.refl h')) (readComp (Iso.refl h) rr) n')
    (hm : Reads m (readComp rl' (Iso.refl h'')) (readComp (Iso.refl h') rr') m')
    (hc : Reads c (readComp rc (Iso.refl h'')) (readComp (Iso.refl h) rc') c')
    {il : Fc ⟶ Fl ≫ Fl'} {i : ac ⟶ al ≫ al'} (hl : Reads il rc (readComp rl rl') i)
    {ir : Gc ⟶ Gr ≫ Gr'} {j : ac' ⟶ ar ≫ ar'} (hr : Reads ir rc' (readComp rr rr') j)
    (e : c' ≫ h ◁ j = i ▷ h'' ≫ (α_ _ _ _).hom ≫ al ◁ m' ≫ (α_ _ _ _).inv ≫ n' ▷ ar' ≫
      (α_ _ _ _).hom) :
    c ≫ h ◁ ir = il ▷ h'' ≫ (α_ _ _ _).hom ≫ Fl ◁ m ≫ (α_ _ _ _).inv ≫ n ▷ Gr' ≫
      (α_ _ _ _).hom :=
  Reads.eq (hc.comp hr.whiskerLeft)
    (hl.whiskerRight.comp (Reads.associator.comp (hm.whiskerLeft.comp
      (Reads.associator_inv.comp (hn.whiskerRight.comp Reads.associator))))) e

/-- A law of two isomorphisms, for their inverses. -/
theorem core_inv_law {D : Type u₂} [Category.{v₂} D] {P P' R R' : D} {n : P ≅ R} {n' : P' ≅ R'}
    {a : P ⟶ P'} {b : R ⟶ R'} (h : a ≫ n'.hom = n.hom ≫ b) : b ≫ n'.inv = n.inv ≫ a := by
  rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]

/-- A trivialisation read through the two unitors. -/
theorem core_unitors {z : o ⟶ o} (i : z ⟶ 𝟙 o) :
    (ρ_ z).hom ≫ i = i ▷ 𝟙 o ≫ (λ_ (𝟙 o)).hom := by
  simp [unitors_equal]

/-- The inverse comparisons of an identity, as the law at an identity. -/
theorem core_braid_idComparison {h : o ⟶ p} {al : o ⟶ o} (i : al ≅ 𝟙 o) :
    (ρ_ h ≪≫ (λ_ h).symm ≪≫ whiskerRightIso i.symm h).inv ≫ h ◁ 𝟙 (𝟙 p) =
      i.hom ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
  simp

/-- The inverse comparisons of a composite, as the law at a composite. -/
theorem core_braid_compComparison {al : o ⟶ o'} {al' : o' ⟶ o''} {ac : o ⟶ o''} {ar : p ⟶ p'}
    {ar' : p' ⟶ p''} {h : o ⟶ p} {h' : o' ⟶ p'} {h'' : o'' ⟶ p''} (mg : al ≫ al' ≅ ac)
    (n : h ≫ ar ≅ al ≫ h') (m : h' ≫ ar' ≅ al' ≫ h'') {κ : h ≫ ar ≫ ar' ≅ ac ≫ h''}
    (hκ : κ.hom = (pasteNat n m).hom ≫ mg.hom ▷ h'') :
    κ.inv ≫ h ◁ 𝟙 (ar ≫ ar') = mg.inv ▷ h'' ≫ (α_ _ _ _).hom ≫ al ◁ m.inv ≫ (α_ _ _ _).inv ≫
      n.inv ▷ ar' ≫ (α_ _ _ _).hom := by
  have hκ' : κ = pasteNat n m ≪≫ whiskerRightIso mg h'' := Iso.ext (by simp [hκ])
  simp [hκ', pasteNat]

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type u} [Bicategory.{w, v} M]
  (k : Type w₀) [Field k] [∀ p q : M, Preadditive (p ⟶ q)] [∀ p q : M, Linear k (p ⟶ q)]
  (A : ModuleTwoCategory MC M) (P X : LinearModuleEnd k A) (m : M)

/-- The unit constraint of the left tensor with `P`, at an object. -/
theorem algTensorIdCell :
    cellApp k A ((tensorLeftBy (OppEnd.monoidal k A).toTensorAssociator P).mapId X).hom m =
      (OppEnd.readLeft k A P (𝟙 X) m).hom ≫ (P.1.mapId (X.1.obj m)).hom := by
  change (P.1.map₂ (𝟙 _) ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ cellApp k A
    ((OppEnd.tensorAssociator k A).tensorIdIso P X).hom m = _
  erw [P.1.map₂_id, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.id_comp, OppEnd.cellApp_tensorIdIso]
  rfl

/-- The unit constraint of the right tensor with `P`, at an object. -/
theorem algTensorIdCell' :
    cellApp k A ((tensorRightBy (OppEnd.monoidal k A).toTensorAssociator P).mapId X).hom m =
      (OppEnd.readRight k A (𝟙 X) P m).hom := by
  change (X.1.map₂ (𝟙 _) ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ cellApp k A
    ((OppEnd.tensorAssociator k A).tensorIdIso X P).hom m = _
  erw [X.1.map₂_id, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.id_comp, OppEnd.cellApp_tensorIdIso]
  exact core_unitors (X.1.mapId (P.1.obj m)).hom

end FarTopology.Fusion

end

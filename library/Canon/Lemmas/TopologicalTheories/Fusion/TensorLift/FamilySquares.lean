/-
The squares of a composite family, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Structure
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell

/-!
# The squares of a composite family at an object

The naturality squares of a composite family read at an object as the image of those of the inner
family pasted with those of the outer one.

* `FarTopology.Fusion.OppEnd.reads_tensorFamilySquares`: the reading.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c a' b' c' : Q}

/-- Readings of composites compose. -/
theorem Reads.trans_readComp {f f₁ f₂ : a ⟶ b} {g g₁ g₂ : b ⟶ c} {h h₁ h₂ : a ⟶ a'}
    {l l₁ l₂ : a' ⟶ c} {e : f ≅ f₁} {e₂ : f₁ ≅ f₂} {d : g ≅ g₁} {d₂ : g₁ ≅ g₂} {p : h ≅ h₁}
    {p₂ : h₁ ≅ h₂} {q : l ≅ l₁} {q₂ : l₁ ≅ l₂} {η : f ≫ g ⟶ h ≫ l} {η₁ : f₁ ≫ g₁ ⟶ h₁ ≫ l₁}
    {η₂ : f₂ ≫ g₂ ⟶ h₂ ≫ l₂} (H : Reads η (readComp e d) (readComp p q) η₁)
    (H₂ : Reads η₁ (readComp e₂ d₂) (readComp p₂ q₂) η₂) :
    Reads η (readComp (e ≪≫ e₂) (d ≪≫ d₂)) (readComp (p ≪≫ p₂) (q ≪≫ q₂)) η₂ := by
  have hr {i j : Q} {o : Q} {s s₁ s₂ : i ⟶ o} {t t₁ t₂ : o ⟶ j} (u : s ≅ s₁) (u₂ : s₁ ≅ s₂)
      (v : t ≅ t₁) (v₂ : t₁ ≅ t₂) :
      readComp (u ≪≫ u₂) (v ≪≫ v₂) = readComp u v ≪≫ readComp u₂ v₂ := by
    ext
    simp [readComp, whisker_exchange_assoc]
  unfold Reads at *
  rw [hr, hr]
  change _ ≫ ((readComp p q).hom ≫ (readComp p₂ q₂).hom) =
    ((readComp e d).hom ≫ (readComp e₂ d₂).hom) ≫ η₂
  rw [← Category.assoc η, H, Category.assoc, H₂, Category.assoc]

/-- A square between conjugated legs reads as between their readings. -/
theorem core_conjLegs {U u u₁ : a ⟶ a'} {v v₀ v₁ : b ⟶ b'} {x x₀ : a ⟶ b}
    {x' x₀' : a' ⟶ b'} (cu : u₁ ≅ U) (ru : U ≅ u) (cv : v ≅ v₁) (rv : v₁ ≅ v₀) (ex : x ≅ x₀)
    (ex' : x' ≅ x₀') {n : u₁ ≫ x' ≅ x ≫ v} {N : u ≫ x₀' ≅ x₀ ≫ v₀}
    (h : Reads n.hom (readComp (cu ≪≫ ru) ex') (readComp ex (cv ≪≫ rv)) N.hom) :
    Reads (whiskerRightIso cu.symm x' ≪≫ n ≪≫ whiskerLeftIso x cv).hom (readComp ru ex')
      (readComp ex rv) N.hom := by
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h ⊢
  rw [whisker_exchange_assoc, h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  simp

/-- A pasting through units reads as the pasting. -/
theorem core_readPasteUnits {w : a ⟶ a'} {z : b ⟶ b'} {y : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'}
    {k : b ⟶ c} {k' : b' ⟶ c'} {W : a ⟶ a'} {Y : c ⟶ c'} {F : a ⟶ c} {F' : a' ⟶ c'}
    (ew : W ≅ w) (ey : Y ≅ y) (R : F ≅ 𝟙 a ≫ x ≫ 𝟙 b ≫ k ≫ 𝟙 c)
    (R' : F' ≅ 𝟙 a' ≫ x' ≫ 𝟙 b' ≫ k' ≫ 𝟙 c')
    (N : w ≫ x' ≅ x ≫ z) (N' : z ≫ k' ≅ k ≫ y) {n : W ≫ F' ⟶ F ≫ Y}
    (h : Reads n (readComp ew R') (readComp R ey)
      (Bicategory.pasteNat (ρ_ w ≪≫ (λ_ w).symm) (Bicategory.pasteNat N
        (Bicategory.pasteNat (ρ_ z ≪≫ (λ_ z).symm)
          (Bicategory.pasteNat N' (ρ_ y ≪≫ (λ_ y).symm))))).hom) :
    Reads n
      (readComp ew (R' ≪≫ λ_ _ ≪≫ whiskerLeftIso x' (λ_ _ ≪≫ ρ_ k')))
      (readComp (R ≪≫ λ_ _ ≪≫ whiskerLeftIso x (λ_ _ ≪≫ ρ_ k)) ey)
      (Bicategory.pasteNat N N').hom := by
  have e := OppEnd.core_pasteUnits N N' (Iso.refl y)
  rw [show whiskerLeftIso (x ≫ k) (Iso.refl y) = Iso.refl _ from
    Iso.ext (Bicategory.whiskerLeft_id _ _)] at e
  simp only [Iso.refl_trans, Iso.trans_refl] at e
  rw [e] at h
  have hR {Z : a ⟶ c} (E : (𝟙 a ≫ x ≫ 𝟙 b ≫ k ≫ 𝟙 c) ≅ Z) :
      (readComp (R ≪≫ E) ey).hom = (readComp R ey).hom ≫ E.hom ▷ y := by
    simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      comp_whiskerRight, Category.assoc]
    rw [whisker_exchange]
  have hR' {Z : a' ⟶ c'} (E : (𝟙 a' ≫ x' ≫ 𝟙 b' ≫ k' ≫ 𝟙 c') ≅ Z) :
      (readComp ew (R' ≪≫ E)).hom = (readComp ew R').hom ≫ w ◁ E.hom := by
    simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Bicategory.whiskerLeft_comp, Category.assoc]
  unfold Reads at h ⊢
  rw [hR, hR', reassoc_of% h, inv_hom_whiskerRight, Category.comp_id, Category.assoc]

/-- Replacing the factors of a composite with units. -/
theorem core_unitsReplace {p p' : a ⟶ b} {q q' : b ⟶ c} {r : a ⟶ b} {j : b ⟶ b} {s : b ⟶ c}
    {i : a ⟶ a} {o : c ⟶ c} (ei : i ≅ 𝟙 a) (er : r ≅ p) (f : p ≅ p') (ej : j ≅ 𝟙 b)
    (es : s ≅ q) (g : q ≅ q') (eo : o ≅ 𝟙 c) :
    readComp ei (readComp (er ≪≫ f) (readComp ej (readComp (es ≪≫ g) eo))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso p' (λ_ _ ≪≫ ρ_ q') =
      (readComp ei (readComp er (readComp ej (readComp es eo))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso p (λ_ _ ≪≫ ρ_ q)) ≪≫ readComp f g := by
  ext
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ei.hom ▷ (r ≫ j ≫ s ≫ o) ⊗≫ er.hom ▷ (j ≫ s ≫ o) ⊗≫
          (f.hom ▷ (j ≫ s ≫ o) ≫ p' ◁ (ej.hom ▷ (s ≫ o) ≫ 𝟙 b ◁ (es.hom ▷ o ≫ q ◁ eo.hom))) ⊗≫
          p' ◁ g.hom ⊗≫ 𝟙 _ := by
      have hg : g.hom ▷ o ≫ q' ◁ eo.hom = q ◁ eo.hom ≫ g.hom ▷ 𝟙 c := (whisker_exchange _ _).symm
      rw [comp_whiskerRight, comp_whiskerRight, Category.assoc (es.hom ▷ o), hg]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- The same with the factors replaced. -/
theorem core_readPasteUnitsReplace {w : a ⟶ a'} {z : b ⟶ b'} {y : c ⟶ c'} {x x₁ r : a ⟶ b}
    {x' x₁' r' : a' ⟶ b'} {k k₁ s : b ⟶ c} {k' k₁' s' : b' ⟶ c'} {W : a ⟶ a'} {Y : c ⟶ c'}
    {i : a ⟶ a} {j : b ⟶ b} {o : c ⟶ c} {i' : a' ⟶ a'} {j' : b' ⟶ b'} {o' : c' ⟶ c'}
    (ew : W ≅ w) (ey : Y ≅ y) {ei : i ≅ 𝟙 a} {er : r ≅ x₁} {f : x₁ ≅ x} {ej : j ≅ 𝟙 b}
    {es : s ≅ k₁} {g : k₁ ≅ k} {eo : o ≅ 𝟙 c} {ei' : i' ≅ 𝟙 a'} {er' : r' ≅ x₁'}
    {f' : x₁' ≅ x'} {ej' : j' ≅ 𝟙 b'} {es' : s' ≅ k₁'} {g' : k₁' ≅ k'} {eo' : o' ≅ 𝟙 c'}
    (N : w ≫ x' ≅ x ≫ z) (N' : z ≫ k' ≅ k ≫ y)
    {n : W ≫ i' ≫ r' ≫ j' ≫ s' ≫ o' ⟶ (i ≫ r ≫ j ≫ s ≫ o) ≫ Y}
    (h : Reads n
      (readComp ew (readComp ei' (readComp (er' ≪≫ f') (readComp ej'
        (readComp (es' ≪≫ g') eo')))))
      (readComp (readComp ei (readComp (er ≪≫ f) (readComp ej (readComp (es ≪≫ g) eo)))) ey)
      (Bicategory.pasteNat (ρ_ w ≪≫ (λ_ w).symm) (Bicategory.pasteNat N
        (Bicategory.pasteNat (ρ_ z ≪≫ (λ_ z).symm)
          (Bicategory.pasteNat N' (ρ_ y ≪≫ (λ_ y).symm))))).hom) :
    Reads n
      (readComp ew ((readComp ei' (readComp er' (readComp ej' (readComp es' eo'))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso x₁' (λ_ _ ≪≫ ρ_ k₁')) ≪≫ readComp f' g'))
      (readComp ((readComp ei (readComp er (readComp ej (readComp es eo))) ≪≫
        λ_ _ ≪≫ whiskerLeftIso x₁ (λ_ _ ≪≫ ρ_ k₁)) ≪≫ readComp f g) ey)
      (Bicategory.pasteNat N N').hom := by
  have h' := core_readPasteUnits _ _ _ _ _ _ h
  rwa [core_unitsReplace, core_unitsReplace] at h'

end Plain

namespace OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b X X' : LinearModuleEnd k A} {h : BraidFamily (monoidal k A).toTensorAssociator a}
  {h₂ : BraidFamily (monoidal k A).toTensorAssociator b}

/-- **The squares of a composite family read as pastings of the squares of the factors.** -/
theorem reads_tensorFamilySquares (n : FamilySquares (monoidal k A).toTensorAssociator h)
    (n₂ : FamilySquares (monoidal k A).toTensorAssociator h₂) (θ : X ⟶ X') (m : M)
    {p : b.1.obj (X.1.obj m) ⟶ X.1.obj (b.1.obj m)}
    {p' : b.1.obj (X'.1.obj m) ⟶ X'.1.obj (b.1.obj m)}
    {q : a.1.obj (X.1.obj (b.1.obj m)) ⟶ X.1.obj (a.1.obj (b.1.obj m))}
    {q' : a.1.obj (X'.1.obj (b.1.obj m)) ⟶ X'.1.obj (a.1.obj (b.1.obj m))}
    (ep : (h₂ X).hom.trans.app m ≅ p) (ep' : (h₂ X').hom.trans.app m ≅ p')
    (eq : (h X).hom.trans.app (b.1.obj m) ≅ q) (eq' : (h X').hom.trans.app (b.1.obj m) ≅ q')
    {Sy : b.1.map (θ.hom.trans.app m) ≫ p' ≅ p ≫ θ.hom.trans.app (b.1.obj m)}
    (hy : Reads (cellApp k A (n₂ θ).hom m) (readComp (readLeft k A b θ m) ep')
      (readComp ep (readRight k A θ b m)) Sy.hom)
    {Sx : a.1.map (θ.hom.trans.app (b.1.obj m)) ≫ q' ≅
      q ≫ θ.hom.trans.app (a.1.obj (b.1.obj m))}
    (hx : Reads (cellApp k A (n θ).hom (b.1.obj m)) (readComp (readLeft k A a θ (b.1.obj m)) eq')
      (readComp eq (readRight k A θ a (b.1.obj m))) Sx.hom) :
    Reads (cellApp k A (tensorFamilySquares n n₂ θ).hom m)
      (readComp (readLeft k A ((monoidal k A).tensorObj a b) θ m)
        (readTensorFamily k A h h₂ X' m ≪≫ readComp (a.1.toPseudofunctor.map₂Iso ep') eq'))
      (readComp (readTensorFamily k A h h₂ X m ≪≫ readComp (a.1.toPseudofunctor.map₂Iso ep) eq)
        (readRight k A θ ((monoidal k A).tensorObj a b) m))
      (Bicategory.pasteNat (a.1.toPseudofunctor.mapSquare Sy) Sx).hom := by
  let S := (monoidal k A).toTensorAssociator
  have hy' : Reads (cellIso k A (S.tensorNat (idNat (𝟙 a)) (n₂ θ)) m).hom _ _ _ :=
    Reads.trans_readComp
      ((idNat_id_eq_refl a).symm ▸ reads_tensorNat_left k A a (n₂ θ) m)
      (Reads.mapSquare a.1.toPseudofunctor (n := cellIso k A (n₂ θ) m) hy)
  have hx' : Reads (cellIso k A (S.tensorNat (n θ) (idNat (𝟙 b))) m).hom _ _ _ :=
    Reads.trans_readComp
      ((idNat_id_eq_refl b).symm ▸ reads_tensorNat_right k A (n θ) b m) hx
  have h₁ : Reads (cellIso k A (S.assocNat (𝟙 a) (𝟙 b) θ) m).hom _ _
      (ρ_ (a.1.map (b.1.map (θ.hom.trans.app m))) ≪≫ (λ_ _).symm).hom :=
    reads_assocNat_left k A a b θ m
  have h₃ : Reads (cellIso k A (S.assocInvNat (𝟙 a) θ (𝟙 b)) m).hom _ _
      (ρ_ (a.1.map (θ.hom.trans.app (b.1.obj m))) ≪≫ (λ_ _).symm).hom :=
    reads_assocInvNat_middle k A a θ b m
  have h₅ : Reads (cellIso k A (S.assocNat θ (𝟙 a) (𝟙 b)) m).hom _ _
      (ρ_ (θ.hom.trans.app (a.1.obj (b.1.obj m))) ≪≫ (λ_ _).symm).hom :=
    reads_assocNat_right k A θ a b m
  have hmid := h₁.pasteNat (hy'.pasteNat (h₃.pasteNat (hx'.pasteNat h₅)))
  have hn := core_conjLegs
    (cellIso k A (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl θ)) m) _
    (cellIso k A (S.tensorHomIso (Iso.refl θ) (S.tensorIdIso a b)) m) _ _ _ hmid
  exact core_readPasteUnitsReplace _ _ _ _ hn

end OppEnd

end FarTopology.Fusion

end

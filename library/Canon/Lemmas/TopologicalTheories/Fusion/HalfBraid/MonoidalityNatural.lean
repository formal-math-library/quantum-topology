/-
The monoidality cells of passing are natural.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Composites
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Structure
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionLeft

/-!
# Monoidality cells of passing are natural

The comparison of a horizontal composite of module transformations is pasted from the comparisons
of its factors, so squares that read as inverse comparisons and monoidality cells that read as
unitors satisfy the modification law.

* `FarTopology.Fusion.OppEnd.monoidalityNatural_at`: the law from readings at one object.
-/

universe w₀ w₃ v₃ u₃ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The comparison of a composite of two transformations and the squares of its factors. -/
theorem core_monoidalityNatural {s₁ s₂ s₃ a a' a'' b b' b'' : Q} {t₁ : s₁ ⟶ s₂} {t₂ : s₂ ⟶ s₃}
    {W : s₁ ⟶ s₃} {p : s₁ ⟶ a} {q : a ⟶ b} {p' : s₂ ⟶ a'} {q' : a' ⟶ b'} {p'' : s₃ ⟶ a''}
    {q'' : a'' ⟶ b''} {a₁ : a ⟶ a'} {a₂ : a' ⟶ a''} {b₁ : b ⟶ b'} {b₂ : b' ⟶ b''}
    (μ : t₁ ≫ t₂ ≅ W) (N : t₁ ≫ p' ≅ p ≫ a₁) (c : p' ≫ a₂ ≅ t₂ ≫ p'')
    (S : q ≫ b₁ ≅ a₁ ≫ q') (G : q' ≫ b₂ ≅ a₂ ≫ q'')
    (K : (p ≫ q) ≫ b₁ ≅ t₁ ≫ p' ≫ q')
    (hK : K.hom = (α_ _ _ _).hom ≫ p ◁ S.hom ≫ (α_ _ _ _).inv ≫ N.inv ▷ q' ≫ (α_ _ _ _).hom)
    (L : (p' ≫ q') ≫ b₂ ≅ t₂ ≫ p'' ≫ q'')
    (hL : L.hom = (α_ _ _ _).hom ≫ p' ◁ G.hom ≫ (α_ _ _ _).inv ≫ c.hom ▷ q'' ≫ (α_ _ _ _).hom)
    (C : (p ≫ q) ≫ b₁ ≫ b₂ ≅ W ≫ p'' ≫ q'')
    (hC : C.hom = (pasteNat K L).hom ≫ μ.hom ▷ (p'' ≫ q'')) :
    (t₁ ≫ t₂) ◁ passTensorCell p'' q'' ≫
        (pasteNat (sqVPaste N c.symm)
          (pasteNat (idNat (a₁ ≫ a₂)) (sqVPaste S.symm G.symm))).hom =
      (pasteNat (ρ_ (t₁ ≫ t₂) ≪≫ μ ≪≫ (λ_ W).symm)
          (pasteNat C.symm (idNat (b₁ ≫ b₂)))).hom ≫
        passTensorCell p q ▷ (b₁ ≫ b₂) := by
  have eK : K = α_ _ _ _ ≪≫ whiskerLeftIso p S ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso N.symm q' ≪≫ α_ _ _ _ := Iso.ext hK
  have eL : L = α_ _ _ _ ≪≫ whiskerLeftIso p' G ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso c q'' ≪≫ α_ _ _ _ := Iso.ext hL
  have eC : C = pasteNat K L ≪≫ whiskerRightIso μ (p'' ≫ q'') := Iso.ext hC
  rw [eC, eK, eL]
  simp only [pasteNat, sqVPaste, idNat, passTensorCell, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (μ.hom ≫ μ.inv) ▷ (p'' ≫ q'') ⊗≫ t₁ ◁ c.inv ▷ q'' ⊗≫
          ((t₁ ≫ p') ◁ G.inv ≫ N.hom ▷ (q' ≫ b₂)) ⊗≫ p ◁ S.inv ▷ b₂ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange, Iso.hom_inv_id]; bicategory

/-- Readings of squares one above another. -/
theorem Reads.sqVPaste {a a' b b' c c' : Q} {u u₀ : a ⟶ b} {u' u₀' : a' ⟶ b'} {v v₀ : b ⟶ c}
    {v' v₀' : b' ⟶ c'} {x x₀ : a ⟶ a'} {y y₀ : b ⟶ b'} {z z₀ : c ⟶ c'} {eu : u ≅ u₀}
    {eu' : u' ≅ u₀'} {ev : v ≅ v₀} {ev' : v' ≅ v₀'} {ex : x ≅ x₀} {ey : y ≅ y₀} {ez : z ≅ z₀}
    {σ : u ≫ y ≅ x ≫ u'} {τ : v ≫ z ≅ y ≫ v'} {σ₀ : u₀ ≫ y₀ ≅ x₀ ≫ u₀'}
    {τ₀ : v₀ ≫ z₀ ≅ y₀ ≫ v₀'} (hσ : Reads σ.hom (readComp eu ey) (readComp ex eu') σ₀.hom)
    (hτ : Reads τ.hom (readComp ev ez) (readComp ey ev') τ₀.hom) :
    Reads (Bicategory.sqVPaste σ τ).hom (readComp (readComp eu ev) ez)
      (readComp ex (readComp eu' ev')) (Bicategory.sqVPaste σ₀ τ₀).hom := by
  simp only [Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  exact Reads.associator.comp (hτ.whiskerLeft.comp (Reads.associator_inv.comp
    (hσ.whiskerRight.comp Reads.associator)))

/-- A reading followed by one that keeps the outer legs. -/
theorem Reads.transInner {o p q r : Q} {f₁ f₁' : o ⟶ p} {f₂ f₂' f₂'' : p ⟶ r}
    {g₁ g₁' g₁'' : o ⟶ q} {g₂ g₂' : q ⟶ r} {η : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    {e₁ : f₁ ≅ f₁'} {e₂ : f₂ ≅ f₂'} {d₁ : g₁ ≅ g₁'} {d₂ : g₂ ≅ g₂'}
    {η' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} {e₂' : f₂' ≅ f₂''} {d₁' : g₁' ≅ g₁''}
    {η'' : f₁' ≫ f₂'' ⟶ g₁'' ≫ g₂'} {r₁ : f₁' ≅ f₁'} {r₂ : g₂' ≅ g₂'}
    (h : Reads η (readComp e₁ e₂) (readComp d₁ d₂) η')
    (h' : Reads η' (readComp r₁ e₂') (readComp d₁' r₂) η'') (hr₁ : r₁ = Iso.refl f₁')
    (hr₂ : r₂ = Iso.refl g₂') :
    Reads η (readComp e₁ (e₂ ≪≫ e₂')) (readComp (d₁ ≪≫ d₁') d₂) η'' := by
  subst hr₁ hr₂
  simpa only [Iso.trans_refl] using h.transComp h'

/-- A conjugated square reads as what the square reads as. -/
theorem Reads.conj {o p q r : Q} {f₁ f₁' : o ⟶ p} {f₂ f₂' : p ⟶ r} {g₁ g₁' : o ⟶ q}
    {g₂ g₂' : q ⟶ r} {n : f₁ ≫ f₂ ≅ g₁ ≫ g₂} {e₁ : f₁ ≅ f₁'} {e₂ : f₂ ≅ f₂'} {d₁ : g₁ ≅ g₁'}
    {d₂ : g₂ ≅ g₂'} {η' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    (h : Reads n.hom (readComp e₁ e₂) (readComp d₁ d₂) η') :
    Reads (whiskerRightIso e₁.symm f₂ ≪≫ n ≪≫ whiskerLeftIso g₁ d₂).hom
      (readComp (Iso.refl f₁') e₂) (readComp d₁ (Iso.refl g₂')) η' := by
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, Bicategory.whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id,
    Category.assoc] at h ⊢
  rw [whisker_exchange, h, inv_hom_whiskerRight_assoc]

/-- The two identity readings of a composite are the identity reading. -/
theorem readComp_refl {a b c : Q} (f : a ⟶ b) (g : b ⟶ c) :
    readComp (Iso.refl f) (Iso.refl g) = Iso.refl (f ≫ g) :=
  Iso.ext (by simp [readComp])

variable {R : Type u₃} [Bicategory.{w₃, v₃} R] {F G : R ⥤ᵖ Q}

/-- The two identity readings of a composite with an image are the identity reading. -/
theorem readComp_map₂_refl (F : R ⥤ᵖ Q) {a b : R} (f : a ⟶ b) {c : Q} (g : F.obj b ⟶ c) :
    readComp (F.map₂Iso (Iso.refl f)) (Iso.refl g) = Iso.refl (F.map f ≫ g) :=
  (congrArg (fun i => readComp i (Iso.refl g))
    (Iso.ext (F.map₂_id f) : F.map₂Iso (Iso.refl f) = Iso.refl (F.map f))).trans (readComp_refl _ _)

/-- The naturality of equal transformations reads as one another. -/
theorem reads_naturality_eq {θ θ' : F ⟶ G} (e : θ = θ') {a b : R} (f : a ⟶ b) :
    Reads (θ.naturality f).hom
      (readComp (Iso.refl _) (eqToIso (congrArg (fun t => t.app b) e)))
      (readComp (eqToIso (congrArg (fun t => t.app a) e)) (Iso.refl _))
      (θ'.naturality f).hom := by
  subst e
  simp [Reads, readComp]

/-- The inverse naturality at isomorphic 1-morphisms. -/
theorem reads_naturality_iso (θ : F ⟶ G) {a b : R} {f f' : a ⟶ b} (e : f ≅ f') :
    Reads (θ.naturality f).inv (readComp (Iso.refl (θ.app a)) (G.map₂Iso e))
      (readComp (F.map₂Iso e) (Iso.refl (θ.app b))) (θ.naturality f').inv := by
  have h : Reads (θ.naturality f).hom (readComp (F.map₂Iso e) (Iso.refl (θ.app b)))
      (readComp (Iso.refl (θ.app a)) (G.map₂Iso e)) (θ.naturality f').hom := by
    simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.refl_hom, PrelaxFunctor.map₂Iso_hom, Bicategory.whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id]
    exact (θ.naturality_naturality e.hom).symm
  exact Reads.inv h

end Plain

namespace OppEnd

/-- A square of plain identities carrying a trivial rebracketing reads as an identity square. -/
theorem core_idSquareRefl {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {p q : Q} {v v' w' : p ⟶ q}
    (e : v ≅ w') (e' : v' ≅ w') (φ : v ≅ v')
    (h : φ.hom ≫ e'.hom = e.hom ≫ (Iso.refl w').hom) {P : v ≫ 𝟙 q ⟶ 𝟙 p ≫ v'}
    (hP : P = (ρ_ v).hom ≫ φ.hom ≫ (λ_ v').inv) :
    Reads P (readComp e (Iso.refl _)) (readComp (Iso.refl _) e') (idNat w').hom := by
  simpa [idNat] using core_unitSquareRefl e e' φ (Iso.refl w') h hP

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] (k : Type w₀) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- Squares that read as comparisons and monoidality cells that read as unitors satisfy the
modification law when the square at a tensor is pasted from the two. -/
theorem monoidalityNatural_at {P : LinearModuleEnd k A}
    {h : BraidFamily (tensorAssociator k A) P} (n : FamilySquares (tensorAssociator k A) h)
    {R : ∀ X Y, MonoidalityCell (tensorAssociator k A) h X Y} {X X' Y Y' : LinearModuleEnd k A}
    (g : X ⟶ X') (g' : Y ⟶ Y') (m : M)
    {a₁ : P.1.obj (X.1.obj (Y.1.obj m)) ⟶ X.1.obj (P.1.obj (Y.1.obj m))}
    {a₁' : P.1.obj (X.1.obj (Y'.1.obj m)) ⟶ X.1.obj (P.1.obj (Y'.1.obj m))}
    {a₁'' : P.1.obj (X'.1.obj (Y'.1.obj m)) ⟶ X'.1.obj (P.1.obj (Y'.1.obj m))}
    {a₂ : P.1.obj (Y.1.obj m) ⟶ Y.1.obj (P.1.obj m)}
    {a₂' : P.1.obj (Y'.1.obj m) ⟶ Y'.1.obj (P.1.obj m)}
    (e₁ : (h X).hom.trans.app (Y.1.obj m) ≅ a₁) (e₁' : (h X).hom.trans.app (Y'.1.obj m) ≅ a₁')
    (e₁'' : (h X').hom.trans.app (Y'.1.obj m) ≅ a₁'') (e₂ : (h Y).hom.trans.app m ≅ a₂)
    (e₂' : (h Y').hom.trans.app m ≅ a₂')
    (e : (h ((tensorAssociator k A).tensorObj X Y)).hom.trans.app m ≅ a₁ ≫ X.1.map a₂)
    (e' : (h ((tensorAssociator k A).tensorObj X' Y')).hom.trans.app m ≅ a₁'' ≫ X'.1.map a₂')
    {N : P.1.map (X.1.map (g'.hom.trans.app m)) ≫ a₁' ≅
      a₁ ≫ X.1.map (P.1.map (g'.hom.trans.app m))}
    (hN : Reads ((h X).hom.trans.naturality (g'.hom.trans.app m)).hom
      (readComp (Iso.refl _) e₁') (readComp e₁ (Iso.refl _)) N.hom)
    {c : a₁' ≫ g.hom.trans.app (P.1.obj (Y'.1.obj m)) ≅
      P.1.map (g.hom.trans.app (Y'.1.obj m)) ≫ a₁''}
    (hc : Reads (cellApp k A (n g).hom (Y'.1.obj m))
      (readComp (readLeft k A P g (Y'.1.obj m)) e₁'')
      (readComp e₁' (readRight k A g P (Y'.1.obj m))) c.inv)
    {c' : a₂ ≫ g'.hom.trans.app (P.1.obj m) ≅ P.1.map (g'.hom.trans.app m) ≫ a₂'}
    (hc' : Reads (cellIso k A (n g') m).hom (readComp (readLeft k A P g' m) e₂')
      (readComp e₂ (readRight k A g' P m)) c'.inv)
    {C₀ : (a₁ ≫ X.1.map a₂) ≫
        (X.1.map (g'.hom.trans.app (P.1.obj m)) ≫ g.hom.trans.app (Y'.1.obj (P.1.obj m))) ≅
      P.1.map (X.1.map (g'.hom.trans.app m) ≫ g.hom.trans.app (Y'.1.obj m)) ≫
        a₁'' ≫ X'.1.map a₂'}
    (hC₀ : Reads (cellApp k A (n ((tensorAssociator k A).tensorHom g g')).hom m)
      (readComp (readLeft k A P ((tensorAssociator k A).tensorHom g g') m) e')
      (readComp e (readRight k A ((tensorAssociator k A).tensorHom g g') P m)) C₀.inv)
    (hR : Reads (cellApp k A (R X Y).hom m)
      (readComp (readAssoc k A P X Y m) (readComp e (readAssoc k A X Y P m)))
      (readComp (readRight k A (h X) Y m ≪≫ e₁)
        (readComp (readAssoc k A X P Y m)
          (readLeft k A X (h Y) m ≪≫ X.1.toPseudofunctor.map₂Iso e₂)))
      (passTensorCell a₁ (X.1.map a₂)))
    (hR' : Reads (cellApp k A (R X' Y').hom m)
      (readComp (readAssoc k A P X' Y' m) (readComp e' (readAssoc k A X' Y' P m)))
      (readComp (readRight k A (h X') Y' m ≪≫ e₁'')
        (readComp (readAssoc k A X' P Y' m)
          (readLeft k A X' (h Y') m ≪≫ X'.1.toPseudofunctor.map₂Iso e₂')))
      (passTensorCell a₁'' (X'.1.map a₂')))
    (K : (a₁ ≫ X.1.map a₂) ≫ X.1.map (g'.hom.trans.app (P.1.obj m)) ≅
      P.1.map (X.1.map (g'.hom.trans.app m)) ≫ a₁' ≫ X.1.map a₂')
    (hK : K.hom = (α_ _ _ _).hom ≫ a₁ ◁ (X.1.toPseudofunctor.mapSquare c').hom ≫
      (α_ _ _ _).inv ≫ N.inv ▷ X.1.map a₂' ≫ (α_ _ _ _).hom)
    (L : (a₁' ≫ X.1.map a₂') ≫ g.hom.trans.app (Y'.1.obj (P.1.obj m)) ≅
      P.1.map (g.hom.trans.app (Y'.1.obj m)) ≫ a₁'' ≫ X'.1.map a₂')
    (hL : L.hom = (α_ _ _ _).hom ≫ a₁' ◁ (g.hom.trans.naturality a₂').hom ≫
      (α_ _ _ _).inv ≫ c.hom ▷ X'.1.map a₂' ≫ (α_ _ _ _).hom)
    (hC : C₀.hom = (CategoryTheory.Bicategory.pasteNat K L).hom ≫
      (P.1.mapComp (X.1.map (g'.hom.trans.app m)) (g.hom.trans.app (Y'.1.obj m))).inv ▷
        (a₁'' ≫ X'.1.map a₂')) :
    let S := tensorAssociator k A
    cellApp k A (S.tensorHom (S.tensorHom (𝟙 P) g) g' ◁ (R X' Y').hom ≫
        (CategoryTheory.Bicategory.pasteNat (S.tensorNat (n g) (idNat g'))
          (CategoryTheory.Bicategory.pasteNat (S.assocNat g (𝟙 P) g')
            (S.tensorNat (idNat g) (n g')))).hom) m =
      cellApp k A ((CategoryTheory.Bicategory.pasteNat (S.assocNat (𝟙 P) g g')
          (CategoryTheory.Bicategory.pasteNat (n (S.tensorHom g g'))
            (S.assocNat g g' (𝟙 P)))).hom ≫
        (R X Y).hom ▷ S.tensorHom g (S.tensorHom g' (𝟙 P))) m := by
  intro S
  let t := g'.hom.trans.app m
  let eIn := whiskerLeftIso (P.1.map (X.1.map t)) (readLeft k A P g (Y'.1.obj m))
  let eMid := whiskerLeftIso (X.1.map (P.1.map t)) (readRight k A g P (Y'.1.obj m))
  let eMid' := whiskerRightIso (X.1.toPseudofunctor.map₂Iso (readLeft k A P g' m))
    (g.hom.trans.app (P.1.obj (Y'.1.obj m)))
  let eOut := whiskerRightIso (X.1.toPseudofunctor.map₂Iso (readRight k A g' P m))
    (g.hom.trans.app (Y'.1.obj (P.1.obj m)))
  have l₁ : Reads (cellIso k A (S.tensorNat (n g) (idNat g')) m).hom
      (readComp eIn (readRight k A (h X') Y' m ≪≫ e₁''))
      (readComp (readRight k A (h X) Y m ≪≫ e₁) eMid) (sqVPaste N c.symm).hom := by
    have hl := (LegsComm.refl ((h X).hom.trans.naturality t)).sqVPaste
      (core_legsConj (readLeft k A P g (Y'.1.obj m)) (readRight k A g P (Y'.1.obj m))
        (cellIso k A (n g) (Y'.1.obj m)))
    have h₀ := core_readsLegs (eu := eIn) (ev := eMid) (reads_tensorNat_idRight k A (n g) g' m)
      (hl.of_eq ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))
        ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)))
    have hs := Reads.sqVPaste (σ := (h X).hom.trans.naturality t) (τ₀ := c.symm) hN
      (Reads.conj (n := cellIso k A (n g) (Y'.1.obj m)) hc)
    exact Reads.transInner h₀ hs (readComp_refl _ _) (readComp_refl _ _)
  have l₃ : Reads (cellIso k A (S.tensorNat (idNat g) (n g')) m).hom
      (readComp eMid' (readLeft k A X' (h Y') m ≪≫ X'.1.toPseudofunctor.map₂Iso e₂'))
      (readComp (readLeft k A X (h Y) m ≪≫ X.1.toPseudofunctor.map₂Iso e₂) eOut)
      (sqVPaste (X.1.toPseudofunctor.mapSquare c').symm
        (g.hom.trans.naturality a₂').symm).hom := by
    have hl := (X.1.toPseudofunctor.mapSquare_legsComm (core_legsConj (readLeft k A P g' m)
      (readRight k A g' P m) (cellIso k A (n g') m))).sqVPaste
        (LegsComm.refl (g.hom.trans.naturality ((h Y').hom.trans.app m)).symm)
    have h₀ := core_readsLegs (eu := eMid') (ev := eOut) (reads_tensorNat_idLeft k A g (n g') m)
      (hl.of_eq ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _))
        ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)))
    have hm := (Reads.conj (η' := c'.symm.hom) hc').mapSquare X.1.toPseudofunctor
    have hs := Reads.sqVPaste (τ := (g.hom.trans.naturality ((h Y').hom.trans.app m)).symm)
      (τ₀ := (g.hom.trans.naturality a₂').symm) hm (reads_naturality_iso g.hom.trans e₂')
    rw [Pseudofunctor.mapSquare_symm] at hs
    exact Reads.transInner h₀ hs (readComp_map₂_refl _ _ _) (readComp_map₂_refl _ _ _)
  have l₂ : Reads (cellIso k A (S.assocNat g (𝟙 P) g') m).hom
      (readComp eMid (readAssoc k A X' P Y' m)) (readComp (readAssoc k A X P Y m) eMid')
      (idNat _).hom :=
    core_idSquareRefl eMid eMid' (assocRebracket k A g (𝟙 P) g' m)
      (assocRebracket_middle k A g g' P m) (cellApp_assocNat_eq k A g (𝟙 P) g' m)
  have r₁ : Reads (cellIso k A (S.assocNat (𝟙 P) g g') m).hom
      (readComp eIn (readAssoc k A P X' Y' m))
      (readComp (readAssoc k A P X Y m) (readLeft k A P (S.tensorHom g g') m))
      (ρ_ _ ≪≫ (P.1.mapComp (X.1.map t) (g.hom.trans.app (Y'.1.obj m))).symm ≪≫ (λ_ _).symm).hom :=
    core_unitSquareRefl eIn _ (assocRebracket k A (𝟙 P) g g' m)
      (P.1.mapComp (X.1.map t) (g.hom.trans.app (Y'.1.obj m))).symm
      (assocRebracket_outer k A g g' P m) (cellApp_assocNat_eq k A (𝟙 P) g g' m)
  have r₃ : Reads (cellIso k A (S.assocNat g g' (𝟙 P)) m).hom
      (readComp (readRight k A (S.tensorHom g g') P m) (readAssoc k A X' Y' P m))
      (readComp (readAssoc k A X Y P m) eOut)
      (idNat _).hom :=
    core_idSquareRefl _ eOut (assocRebracket k A g g' (𝟙 P) m)
      (assocRebracket_inner k A g g' P m) (cellApp_assocNat_eq k A g g' (𝟙 P) m)
  have l : Reads _ _ _ _ := (Reads.whiskerLeft (ep := eIn) hR').comp
    (Reads.pasteNat l₁ (Reads.pasteNat (N := idNat _) l₂ l₃))
  have r : Reads _ _ _ _ := (Reads.pasteNat r₁
      (Reads.pasteNat (n := cellIso k A (n (S.tensorHom g g')) m) (N := C₀.symm) (N' := idNat _)
        hC₀ r₃)).comp (Reads.whiskerRight (ep := eOut) hR)
  exact Reads.eq l r (core_monoidalityNatural
    (P.1.mapComp (X.1.map t) (g.hom.trans.app (Y'.1.obj m))).symm N c
    (X.1.toPseudofunctor.mapSquare c') (g.hom.trans.naturality a₂') K hK L hL C₀ hC)

end OppEnd

end FarTopology.Fusion

end

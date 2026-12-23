/-
The squares at an end, split into naturality and cells at the point.
-/
import Canon.Lemmas.Bicategory.PentagonSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.PairOver
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Transformations

/-!
# Squares at an end

The square over the inverse associativity at an end is the naturality of the inverse associativity
pasted with the lift cell, and passing at an end is the naturality of the commutation pasted with
passing at the point.

* `FarTopology.Fusion.assocInvIdNat_symm_eq_mateSquare`: naturality as a mate.
* `FarTopology.Fusion.liftAt_eq`, `FarTopology.Fusion.passAt_eq`: the splittings.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Squares

variable {D : Type u} [Bicategory.{w, v} D] {a a' b b' c c' : D}

/-- A square that commutes with a second one is its conjugate. -/
theorem eq_conjSquare_of_squareComm {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {e : x ≅ y} {e' : x' ≅ y'}
    (h : SquareComm n m e.hom e'.hom) : m = conjSquare n e e' := by
  unfold SquareComm at h
  ext
  rw [← cancel_epi (u ◁ e'.hom), h]
  simp [conjSquare]

/-- Conjugations of a shared end cancel in a pasting. -/
theorem sqVPaste_conjSquare_middle {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'}
    {x x₂ : a ⟶ a'} {y y₂ : b ⟶ b'} {z z₂ : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u')
    (τ : v ≫ z ≅ y ≫ v') (ex : x ≅ x₂) (ey : y ≅ y₂) (ez : z ≅ z₂) :
    sqVPaste (conjSquare σ ex ey) (conjSquare τ ey ez) = conjSquare (sqVPaste σ τ) ex ez := by
  ext
  simp only [sqVPaste, conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ u ◁ v ◁ ez.inv ⊗≫ u ◁ τ.hom ⊗≫ u ◁ (ey.hom ≫ ey.inv) ▷ v' ⊗≫
          σ.hom ▷ v' ⊗≫ ex.hom ▷ (u' ≫ v') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The naturality square of a counit determines the square of an inverse as a mate. -/
theorem symm_eq_mateSquare {r : a ⟶ b} {l : b ⟶ a} {r' : a' ⟶ b'} {l' : b' ⟶ a'} {X : a ⟶ a'}
    {W : b ⟶ b'} {ε : r ≫ l ≅ 𝟙 a} {ε' : r' ≫ l' ≅ 𝟙 a'} {η' : 𝟙 b' ≅ l' ≫ r'}
    (hz : rightZigzag η'.hom ε'.hom = (ρ_ r').hom ≫ (λ_ r').inv)
    {Z : X ≫ r' ≅ r ≫ W} {N : W ≫ l' ≅ l ≫ X}
    (h : SquareComm (pasteNat Z N) (idNat X) ε.hom ε'.hom) :
    Z.symm = mateSquare η' ε N.symm := by
  unfold SquareComm at h
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h
  ext
  simp only [mateSquare, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ r ◁ W ◁ η'.hom ⊗≫
          ((Z.inv ≫ Z.hom) ▷ (l' ≫ r')) ⊗≫ r ◁ N.hom ▷ r' ⊗≫ ε.hom ▷ (X ≫ r') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((r ≫ W) ◁ η'.hom ≫ Z.inv ▷ (l' ≫ r')) ⊗≫
          ((α_ X r' l').inv ≫ Z.hom ▷ l' ≫ (α_ r W l').hom ≫ r ◁ N.hom ≫ (α_ r l X).inv ≫
            ε.hom ▷ X) ▷ r' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((r ≫ W) ◁ η'.hom ≫ Z.inv ▷ (l' ≫ r')) ⊗≫
          (X ◁ ε'.hom ≫ (ρ_ X).hom ≫ (λ_ X).inv) ▷ r' ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ Z.inv ⊗≫ X ◁ rightZigzag η'.hom ε'.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = Z.inv := by rw [hz]; bicategory

/-- A pasting of three squares with the two middle legs changed, read backwards. -/
theorem pasteNat₃_eq_symm_sqVPaste {e e' : D} {u : a ⟶ a'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'}
    {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {x₃ : c ⟶ e} {x₃' : c' ⟶ e'} {v v₂ : b ⟶ b'} {w w₂ : c ⟶ c'}
    {t : e ⟶ e'} (n : u ≫ x₁' ≅ x₁ ≫ v) (i : v ≅ v₂) (σ : x₂ ≫ w₂ ≅ v₂ ≫ x₂') (j : w ≅ w₂)
    (m : w ≫ x₃' ≅ x₃ ≫ t) :
    pasteNat n (pasteNat (whiskerRightIso i x₂' ≪≫ σ.symm ≪≫ whiskerLeftIso x₂ j.symm) m) =
      (sqVPaste (n ≪≫ whiskerLeftIso x₁ i).symm
        (sqVPaste σ (whiskerRightIso j.symm x₃' ≪≫ m).symm)).symm := by
  ext
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end Squares

/-- A square is its conjugate by identities. -/
theorem conjSquare_refl {D : Type u} [Bicategory.{w, v} D] {a a' b b' : D} {u : a ⟶ a'}
    {v : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) :
    conjSquare n (Iso.refl x) (Iso.refl x') = n := by
  ext
  simp [conjSquare]

section Over

variable {A₀ : Type u₁} [Bicategory.{w₁, v₁} A₀] {D : Type u} [Bicategory.{w, v} D]
  {F : A₀ ⥤ᵖ D} {z w₀ t : D} {X Y Z : A₀} {p : X ⟶ Y} {q : Y ⟶ Z}

/-- Conjugations of a shared end cancel in a composite over a composite. -/
theorem compOver_conjSquare {u : z ⟶ w₀} {v : w₀ ⟶ t} {e e₂ : z ⟶ F.obj X}
    {e' e₂' : w₀ ⟶ F.obj Y} {e'' e₂'' : t ⟶ F.obj Z} (n : u ≫ e' ≅ e ≫ F.map p)
    (m : v ≫ e'' ≅ e' ≫ F.map q) (ex : e ≅ e₂) (ey : e' ≅ e₂') (ez : e'' ≅ e₂'') :
    F.compOver (conjSquare n ex ey) (conjSquare m ey ez) = conjSquare (F.compOver n m) ex ez := by
  unfold Pseudofunctor.compOver
  rw [sqVPaste_conjSquare_middle]
  ext
  simp [conjSquare, whisker_exchange]

/-- A composite of squares split at a point splits at the point. -/
theorem compOver_pasteNat {z₀ w₁' t₀ : D} {u : z ⟶ w₀} {v : w₀ ⟶ t} {u₀ : z₀ ⟶ w₁'}
    {v₀ : w₁' ⟶ t₀} {e : z ⟶ z₀} {e' : w₀ ⟶ w₁'} {e'' : t ⟶ t₀} {E : z₀ ⟶ F.obj X}
    {E' : w₁' ⟶ F.obj Y} {E'' : t₀ ⟶ F.obj Z} (n : u ≫ e' ≅ e ≫ u₀) (m : v ≫ e'' ≅ e' ≫ v₀)
    (n₀ : u₀ ≫ E' ≅ E ≫ F.map p) (m₀ : v₀ ≫ E'' ≅ E' ≫ F.map q) :
    F.compOver (pasteNat n n₀) (pasteNat m m₀) =
      pasteNat (sqVPaste n m) (F.compOver n₀ m₀) := by
  ext
  simp only [Pseudofunctor.compOver, pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ u ◁ m.hom ▷ E'' ⊗≫ ((u ≫ e') ◁ m₀.hom ≫ n.hom ▷ (E' ≫ F.map q)) ⊗≫
          e ◁ n₀.hom ▷ F.map q ⊗≫ (e ≫ E) ◁ (F.mapComp p q).inv ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Over

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

variable (B) in
/-- The naturality of the inverse associativity as a mate. -/
theorem assocInvIdNat_symm_eq_mateSquare (a b : C) {m m' : N} (x : m ⟶ m') :
    (assocInvIdNat B a b x).symm =
      mateSquare (modAppIso B.assoc.unit ((a, b), m')) (actCounit B a b m)
        (B.assocIdNat a b x).symm :=
  symm_eq_mateSquare (B.assoc.appAdjunction ((a, b), m')).right_triangle
    (assocCounitId_squareComm a b x)

variable (F : ModuleTwoFunctor A B) (a b : C) {z : N} {X : M} (e : z ⟶ F.obj X)

/-- The two ends `a ▷ (b ▷ e) ≫ (a ▷ χ ≫ χ)` and `a ▷ (b ▷ e ≫ χ) ≫ χ`. -/
abbrev endSplit :
    B.actHom (𝟙 a) (B.actHom (𝟙 b) e) ≫ B.actHom (𝟙 a) (F.χApp b X) ≫ F.χApp a (A.actObj b X) ≅
      actEnd F a (actEnd F b e) :=
  (whiskerRightIso ((actLeft B a).mapComp (B.actHom (𝟙 b) e) (F.χApp b X))
    (F.χApp a (A.actObj b X)) ≪≫ α_ _ _ _).symm

/-- **The square over the inverse associativity at an end**, split. -/
theorem liftAt_eq :
    liftAt F a b e =
      conjSquare (pasteNat (assocInvIdNat B a b e).symm (liftCell F a b X))
        (endSplit F a b e) (Iso.refl _) := by
  refine (eq_conjSquare_of_squareComm (SquareComm.mateSquare _ _ (Bicategory.conjSquare_squareComm
    (pasteNat (B.assocIdNat a b e).symm (F.ω a b X).symm) (Iso.refl _) (endSplit F a b e)))).trans
    (congrArg (fun n => Bicategory.conjSquare n (endSplit F a b e) (Iso.refl _)) ?_)
  refine (pasteNat_mateSquare (modAppIso B.assoc.unit ((a, b), F.obj X))
    (modAppIso B.assoc.counit ((a, b), F.obj X))
    (B.assoc.appAdjunction ((a, b), F.obj X)).left_triangle _ (actCounit B a b z)
    (B.assocIdNat a b e).symm (F.ω a b X).symm).symm.trans ?_
  rw [assocInvIdNat_symm_eq_mateSquare]
  rfl

/-- A square acted on at an end splits at the point. -/
theorem actSquare_idOver {c c' : C} (f : c ⟶ c') :
    actSquare F f (F.toPseudofunctor.idOver e) =
      pasteNat (B.actNat (idNat f) (idNat e).symm) (passNat F f X) := by
  have h := ActionData.actNat_lastLeg (A := B.toActionData) (Iso.refl f)
    (F.toPseudofunctor.mapId X).symm (idNat f) (idNat e).symm
  have e₁ : idNat f ≪≫ whiskerLeftIso (𝟙 c) (Iso.refl f) = idNat f := by ext; simp
  have e₂ : (idNat e).symm ≪≫ whiskerLeftIso e (F.toPseudofunctor.mapId X).symm =
      F.toPseudofunctor.idOver e := by
    ext
    simp [idNat, Pseudofunctor.idOver]
  rw [e₁, e₂] at h
  unfold actSquare
  rw [← h]
  ext
  simp [passNat, pasteNat, ActionData.actHomIso]

section Twist

variable (β : Braiding MC.toTensorAssociator)

variable (B) in
/-- The square of a braiding at identities. -/
theorem legsComm_actNat_bNat_id (c x : C) {m m' : N} (g : m ⟶ m') :
    LegsComm (B.actNat (β.bNat (𝟙 c) (𝟙 x)) (idNat g))
      (B.actNat (idNat (β.bApp c x)).symm (idNat g))
      (B.actHomIso (MC.tensorIdIso c x) (Iso.refl g)).hom
      (B.actHomIso (MC.tensorIdIso x c) (Iso.refl g)).hom := by
  have hβ : LegsComm (β.bNat (𝟙 c) (𝟙 x)) (idNat (β.bApp c x)).symm
      (MC.tensorIdIso c x).hom (MC.tensorIdIso x c).hom := by
    have h := β.hom.naturality_id (c, x)
    have e₁ : (((Bicategory.Prod.swap C C).toPseudofunctor.comp MC.tensor).mapId (c, x)).hom =
        (MC.tensorIdIso x c).hom := by
      change MC.tensor.map₂ (𝟙 _) ≫ (MC.tensor.mapId (x, c)).hom = _
      erw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [e₁] at h
    unfold LegsComm
    simp only [idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
    exact h.symm
  let u₁ : (MC.tensorObj c x, m) ⟶ (MC.tensorObj c x, m') := MC.tensorHom (𝟙 c) (𝟙 x) ×ₘ g
  let u₂ : (MC.tensorObj c x, m) ⟶ (MC.tensorObj c x, m') := 𝟙 _ ×ₘ g
  let w₁ : (MC.tensorObj x c, m) ⟶ (MC.tensorObj x c, m') := MC.tensorHom (𝟙 x) (𝟙 c) ×ₘ g
  let w₂ : (MC.tensorObj x c, m) ⟶ (MC.tensorObj x c, m') := 𝟙 _ ×ₘ g
  let x₀ : (MC.tensorObj c x, m) ⟶ (MC.tensorObj x c, m) := β.bApp c x ×ₘ 𝟙 m
  let x₁ : (MC.tensorObj c x, m') ⟶ (MC.tensorObj x c, m') := β.bApp c x ×ₘ 𝟙 m'
  let n' : u₁ ≫ x₁ ≅ x₀ ≫ w₁ := Iso.prod (β.bNat (𝟙 c) (𝟙 x)) (idNat g)
  let n₂' : u₂ ≫ x₁ ≅ x₀ ≫ w₂ := Iso.prod (idNat (β.bApp c x)).symm (idNat g)
  let s₀ : u₁ ⟶ u₂ := (MC.tensorIdIso c x).hom ×ₘ 𝟙 g
  let t₀ : w₁ ⟶ w₂ := (MC.tensorIdIso x c).hom ×ₘ 𝟙 g
  have hp : LegsComm n' n₂' s₀ t₀ := Prod.ext hβ (LegsComm.refl (idNat g))
  exact B.act.mapSquare_legsComm hp

variable (B) in
/-- The square of a braiding at identities, solved. -/
theorem actNat_bNat_id (c x : C) {m m' : N} (g : m ⟶ m') :
    B.actNat (β.bNat (𝟙 c) (𝟙 x)) (idNat g) =
      whiskerRightIso (B.actHomIso (MC.tensorIdIso c x) (Iso.refl g)) _ ≪≫
        (B.actNat (idNat (β.bApp c x)) (idNat g).symm).symm ≪≫
        whiskerLeftIso _ (B.actHomIso (MC.tensorIdIso x c) (Iso.refl g)).symm := by
  have h := legsComm_actNat_bNat_id B β c x g
  unfold LegsComm at h
  rw [ActionData.actNat_symm, Iso.symm_symm_eq]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [reassoc_of% h]
  simp

variable (B) in
/-- **The naturality of the commutation**, split into those of its factors. -/
theorem moduleActNat_symm_eq (c x : C) {m m' : N} (g : m ⟶ m') :
    (moduleActNat B β x (𝟙 c) g).symm =
      sqVPaste (assocInvIdNat B c x g).symm
        (sqVPaste (B.actNat (idNat (β.bApp c x)) (idNat g).symm) (B.assocIdNat x c g).symm) := by
  refine Eq.trans (congrArg Iso.symm ?_) (Iso.symm_symm_eq _)
  refine (congrArg (fun n => pasteNat (actInvNat B (𝟙 c) (𝟙 x) g)
    (pasteNat n (B.assocNat (𝟙 x) (𝟙 c) g))) (actNat_bNat_id B β c x g)).trans ?_
  exact pasteNat₃_eq_symm_sqVPaste _ _ _ (B.actHomIso (MC.tensorIdIso x c) (Iso.refl g)) _

/-- **Passing at an end**, split. -/
theorem passAt_eq (x c : C) :
    passAt F β x c e =
      conjSquare (pasteNat (moduleActNat B β x (𝟙 c) e).symm (passSquare F β x c X))
        (endSplit F c x e) (endSplit F x c e) := by
  unfold passAt
  rw [actSquare_idOver, liftAt_eq]
  refine (congrArg (F.toPseudofunctor.compOver _)
    ((congrArg (fun n => F.toPseudofunctor.compOver n (assocAt F x c e))
      (conjSquare_refl _).symm).trans
      ((compOver_conjSquare _ _ _ _ _).trans (congrArg (fun n => Bicategory.conjSquare n
        (Iso.refl _) (endSplit F x c e)) (compOver_pasteNat _ _ _ _))))).trans ?_
  refine (compOver_conjSquare _ _ _ _ _).trans (congrArg (fun n => Bicategory.conjSquare n
    (endSplit F c x e) (endSplit F x c e)) ?_)
  refine (compOver_pasteNat _ _ _ _).trans ?_
  rw [moduleActNat_symm_eq]
  rfl

end Twist

end FarTopology.Fusion

end

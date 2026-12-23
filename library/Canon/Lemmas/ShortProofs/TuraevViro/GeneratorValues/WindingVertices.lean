/-
The vertices of a strand on the tube with two edges, and their contractions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Winding
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingBases
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingWords

/-!
# The vertices on the tube with two edges

With the first edge coloured `K` and the second `L`, a morphism `gK : K ⟶ A ⊗ L` gives a vertex
of the first 2-cell and `b' : L ⟶ K ⊗ B` one of the second, both read from the first edge.
Contracted along either edge they give a vertex of the tube.

## Main definitions

* `windVertexLeft`, `windVertexRight`: the two vertices.
* `windVertexLeftTurned`, `windVertexRightTurned`: the same, read from the second edge.
* `tubeVertexTurned`: a vertex of the tube, read from its edge, backwards.

## Main results

* `discEraseVertex_windVertex_first`: the contraction along the first edge.
* `discEraseVertex_windVertex_second`: the contraction along the second edge.
* `turnWalk_tubeVertex`, `turnWalk_windVertexLeft`, `turnWalk_windVertexRight`: the turns.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open TuraevViro.Excision (discEraseVertex)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)
  (o : StringNet.Orientation M) (X : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → C)

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A transport and its inverse on the left, two transports on the right. -/
theorem eqToHom_cancel_both {A A' B B' B'' : C} (e₀ : A = A') (e₀' : A' = A) (t : A ⟶ B)
    (e₂ : B = B') (e₁ : B' = B'') :
    eqToHom e₀ ≫ (eqToHom e₀' ≫ t ≫ eqToHom e₂) ≫ eqToHom e₁ = t ≫ eqToHom (e₂.trans e₁) := by
  subst e₀ e₂ e₁
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The word of a tube along an equal list. -/
theorem tubeListIso_congr {J : Type t} (P : J → C) {L L' L₁ L₂ : List J} {i₁ i₂ : J}
    (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂])) (hl' : L' = L₁ ++ i₁ :: (L₂ ++ [i₂])) (hL : L' = L) :
    (tubeListIso P hl).hom = (tubeListIso P hl').hom ≫ eqToHom (congrArg (listObj P) hL) := by
  subst hL
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A vertex bent at its first letter through transports of its word. -/
theorem windVertexTransport {Kd K A B W W₀ Z : C} {A' : C} (e₀ : A ⊗ (K ⊗ B) = A')
    {U U₀ : C} (e₂ : U = U₀) (e₄ : Kd ⊗ U₀ = W₀) (e₁ : W₀ = Z) (t : A ⊗ (K ⊗ B) ⟶ U)
    (η : 𝟙_ C ⟶ Kd ⊗ W) (g : W ⟶ A ⊗ (K ⊗ B))
    {u : (Kd ⊗ A) ⊗ (K ⊗ B) ⟶ Kd ⊗ U} (hu : u = (α_ _ _ _).hom ≫ Kd ◁ t)
    {b : (Kd ⊗ A) ⊗ (K ⊗ B) ⟶ (Kd ⊗ A) ⊗ (K ⊗ B)} {g' : A ⊗ (K ⊗ B) ⟶ A ⊗ (K ⊗ B)}
    (hb : b = (α_ _ _ _).hom ≫ Kd ◁ g' ≫ (α_ _ _ _).inv) :
    ((((η ≫ Kd ◁ g) ≫ (α_ _ _ _).inv) ≫ b) ≫ u) ≫
        eqToHom (((congrArg (Kd ⊗ ·) e₂).trans e₄).trans e₁) =
      ((η ≫ Kd ◁ (((g ≫ g') ≫ eqToHom e₀) ≫ eqToHom e₀.symm ≫ t ≫ eqToHom e₂)) ≫
        eqToHom e₄) ≫ eqToHom e₁ := by
  subst e₀ e₂ e₄ e₁ hu hb
  simp

/-- The word of the sides of an old 2-cell, read in the tube with two edges. -/
abbrev windWord (c : F) : C :=
  listObj (leg (windMap M base h) (windOrientation base h o) X)
    ((walk M (base.1 c)).map (Sum.inl ∘ Sum.inl))

omit [PivotalCategoryB C] in
/-- The word of the sides of an old 2-cell does not change. -/
theorem boundaryWord_eq_windWord (c : F) :
    boundaryWord M o base.1 (fun e => X (Sum.inl (Sum.inl e))) c = windWord base h o X c :=
  listObj_eq_of_map (P' := leg M o fun e => X (Sum.inl (Sum.inl e)))
    (P := leg (windMap M base h) (windOrientation base h o) X)
    (ι := Sum.inl ∘ Sum.inl) (fun _ => rfl) rfl

/-- The vertex of the first 2-cell, read from the first edge. -/
def windVertexLeft (gK : X (Sum.inl (Sum.inr PUnit.unit)) ⟶
      windWord base h o X f ⊗ X (Sum.inr PUnit.unit)) :
    𝟙_ C ⟶ listObj (leg (windMap M base h) (windOrientation base h o) X)
      (walk (windMap M base h) (Sum.inl (Sum.inr true))) :=
  (pivotalCoevaluation (X (Sum.inl (Sum.inr PUnit.unit))) ≫
      ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁
        (gK ≫ windWord base h o X f ◁ (ρ_ (X (Sum.inr PUnit.unit))).inv ≫
          (appIso (leg (windMap M base h) (windOrientation base h o) X)
            ((walk M (base.1 f)).map (Sum.inl ∘ Sum.inl)) [Sum.inr false]).inv)) ≫
    eqToHom (congrArg (listObj (leg (windMap M base h) (windOrientation base h o) X))
      (walk_windBase₂_left M base h).symm)

/-- The vertex of the second 2-cell, read from the first edge. -/
def windVertexRight (b' : X (Sum.inr PUnit.unit) ⟶
      X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g) :
    𝟙_ C ⟶ listObj (leg (windMap M base h) (windOrientation base h o) X)
      (walk (windMap M base h) (Sum.inl (Sum.inr false))) :=
  ((η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
        b' ▷ ((X (Sum.inr PUnit.unit))ᘁ : C) ≫ (α_ _ _ _).hom) ≫
      X (Sum.inl (Sum.inr PUnit.unit)) ◁
        (windWord base h o X g ◁ (ρ_ ((X (Sum.inr PUnit.unit))ᘁ : C)).inv ≫
          (appIso (leg (windMap M base h) (windOrientation base h o) X)
            ((walk M (base.1 g)).map (Sum.inl ∘ Sum.inl)) [Sum.inr true]).inv)) ≫
    eqToHom (congrArg (listObj (leg (windMap M base h) (windOrientation base h o) X))
      (walk_windBase₂_right M base h).symm)

/-- The pairing along the first edge. -/
theorem legPairing_windMap_first :
    legPairing (windOrientation base h o) X (Sum.inl (Sum.inr true)) =
      pivotalEvaluation (X (Sum.inl (Sum.inr PUnit.unit))) :=
  Category.id_comp _

/-- The pairing along the second edge. -/
theorem legPairing_windMap_second :
    legPairing (windOrientation base h o) X (Sum.inr false) =
      ε_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) :=
  Category.id_comp _

variable [Preadditive C] (hv : M.vert (base.1 f) ≠ M.vert (base.1 g))
  (Y : F → Option (Center C))

/-- **The contraction along the first edge.** -/
theorem discEraseVertex_windVertex_first
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord
      (tubeColours f g Y ((windMap_isEdgeErasure_inclusion M base h hv).faceMap a))
      (boundaryWord (windMap M base h) (windOrientation base h o) (windBase₂ M base h).1 X a))
    (gK : X (Sum.inl (Sum.inr PUnit.unit)) ⟶ windWord base h o X f ⊗ X (Sum.inr PUnit.unit))
    (b' : X (Sum.inr PUnit.unit) ⟶ X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g)
    (eF : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inl (Sum.inr true))) =
      discWord (tubeColours f g Y ((windMap_isEdgeErasure_inclusion M base h hv).faceMap f))
        (boundaryWord (windMap M base h) (windOrientation base h o) (windBase₂ M base h).1 X f))
    (hF : ψ f = windVertexLeft base h o X gK ≫ eqToHom eF)
    (eG : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inl (Sum.inr false))) =
      discWord (tubeColours f g Y ((windMap_isEdgeErasure_inclusion M base h hv).faceMap g))
        (boundaryWord (windMap M base h) (windOrientation base h o) (windBase₂ M base h).1 X g))
    (hG : ψ g = windVertexRight base h o X b' ≫ eqToHom eG)
    (e₀ : windWord base h o X f ⊗ (X (Sum.inr PUnit.unit) ⊗
        (windWord base h o X g ⊗ ((X (Sum.inr PUnit.unit))ᘁ : C))) =
      listObj (leg (tubeMap M base h) (tubeOrientation base o h)
          (fun e => X (Sum.map Sum.inl id e))) ((walk M (base.1 f)).map Sum.inl) ⊗
        (X (Sum.inr PUnit.unit) ⊗ (listObj (leg (tubeMap M base h) (tubeOrientation base o h)
            (fun e => X (Sum.map Sum.inl id e))) ((walk M (base.1 g)).map Sum.inl) ⊗
          ((X (Sum.inr PUnit.unit))ᘁ : C))))
    (e₁ : listObj (leg (tubeMap M base h) (tubeOrientation base o h)
          (fun e => X (Sum.map Sum.inl id e))) (walk (tubeMap M base h) (Sum.inl (base.1 f))) =
      discWord (tubeColours f g Y ⟨f, h⟩) (listObj (fun x => signed ((tubeOrientation base o h).1 x)
          (X ((windMap_isEdgeErasure_inclusion M base h hv).edgeMap
            ((tubeMap M base h).edge x))))
        (walk (tubeMap M base h) ((tubeBase M base h).1 ⟨f, h⟩)))) :
    discEraseVertex (eraseCompatible_windMap_inclusion base h o hv)
        (tubeColours_faceMap_inclusion_face base h hv Y) (fun b e => signed b (X e))
        (legPairing (windOrientation base h o) X (Sum.inl (Sum.inr true))) ψ ⟨f, h⟩ =
      (η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
          (b' ≫ gK ▷ windWord base h o X g ≫ (α_ _ _ _).hom) ▷
            ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
          (α_ _ _ _).hom ≫ windWord base h o X f ◁ (α_ _ _ _).hom) ≫
        eqToHom e₀ ≫ (tubeListIso (leg (tubeMap M base h) (tubeOrientation base o h)
          (fun e => X (Sum.map Sum.inl id e))) (walk_tubeMap M base h)).hom ≫ eqToHom e₁ := by
  classical
  set P := leg (windMap M base h) (windOrientation base h o) X with hP
  set A := (walk M (base.1 f)).map (Sum.inl ∘ Sum.inl : D → (D ⊕ Bool) ⊕ Bool) with hA
  set B := (walk M (base.1 g)).map (Sum.inl ∘ Sum.inl : D → (D ⊕ Bool) ⊕ Bool) with hB
  have hl : (A ++ [Sum.inr false]) ++ (B ++ [Sum.inr true]) =
      A ++ Sum.inr false :: (B ++ [Sum.inr true]) := List.append_assoc _ _ _
  have hmap : (walk (tubeMap M base h) (Sum.inl (base.1 f))).map windInclusion =
      (A ++ [Sum.inr false]) ++ (B ++ [Sum.inr true]) := by
    rw [walk_tubeMap M base h, hl]
    simp [windInclusion, hA, hB, Function.comp_def]
  have hobj : ∀ x, leg (tubeMap M base h) (tubeOrientation base o h)
      (fun e => X (Sum.map Sum.inl id e)) x = P (windInclusion x) := by
    rintro (a | (_ | _)) <;> rfl
  have e₂ : listObj P ((A ++ [Sum.inr false]) ++ (B ++ [Sum.inr true])) =
      listObj (leg (tubeMap M base h) (tubeOrientation base o h)
          (fun e => X (Sum.map Sum.inl id e))) (walk (tubeMap M base h) (Sum.inl (base.1 f))) :=
    ((listObj_eq_listObj_map windInclusion hobj _).trans (congrArg (listObj P) hmap)).symm
  have hx : windInclusion ((tubeBase M base h).1 ⟨f, h⟩) =
      ((windMap M base h).rot⁻¹ * (windMap M base h).flip) (Sum.inl (Sum.inr true)) := by
    rw [windMap_step, windStep_inl_inr_true]
    rfl
  rw [discEraseVertex_of_new (eraseCompatible_windMap_inclusion base h o hv)
    (tubeColours_faceMap_inclusion_face base h hv Y) (fun b e => signed b (X e))
    (legPairing (windOrientation base h o) X (Sum.inl (Sum.inr true))) ψ hx
    (walk_windBase₂_left M base h) (walk_windBase₂_right M base h)
    (dd := f) (df := g) rfl rfl
    (pivotalCoevaluation (X (Sum.inl (Sum.inr PUnit.unit))) ≫
      ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁
        (gK ≫ windWord base h o X f ◁ (ρ_ (X (Sum.inr PUnit.unit))).inv ≫
          (appIso P A [Sum.inr false]).inv))
    ((η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
        b' ▷ ((X (Sum.inr PUnit.unit))ᘁ : C) ≫ (α_ _ _ _).hom) ≫
      X (Sum.inl (Sum.inr PUnit.unit)) ◁
        (windWord base h o X g ◁ (ρ_ ((X (Sum.inr PUnit.unit))ᘁ : C)).inv ≫
          (appIso P B [Sum.inr true]).inv))
    ((congrArg (listObj P) (walk_windBase₂_left M base h).symm).trans eF)
    ((congrArg (listObj P) (walk_windBase₂_right M base h).symm).trans eG)
    (hF.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
    (hG.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
    (e₂.trans e₁), legPairing_windMap_first]
  have key := tubeListIso_hom_of_map windInclusion hobj (walk_tubeMap M base h)
    (M₁ := A) (M₂ := B) (i₁ := Sum.inr false) (i₂ := Sum.inr true)
    (by simp [hA, windInclusion, Function.comp_def])
    (by simp [hB, windInclusion, Function.comp_def]) hl e₀.symm e₂
  have hright : eqToHom e₀ ≫ (tubeListIso (leg (tubeMap M base h) (tubeOrientation base o h)
      (fun e => X (Sum.map Sum.inl id e))) (walk_tubeMap M base h)).hom ≫ eqToHom e₁ =
      (tubeListIso P hl).hom ≫ eqToHom (e₂.trans e₁) := by
    refine (congrArg (fun t => eqToHom e₀ ≫ t ≫ eqToHom e₁) key).trans ?_
    exact eqToHom_cancel_both e₀ _ _ e₂ e₁
  have hmid := (contract_bend_eq_tubeListIso P A B (Sum.inr false) (Sum.inr true) gK
    (η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
      b' ▷ ((X (Sum.inr PUnit.unit))ᘁ : C) ≫ (α_ _ _ _).hom) hl)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hright.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ eqToHom (e₂.trans e₁)) ?_
  refine (congrArg (fun t => _ ≫ t ▷ listObj P (B ++ [Sum.inr true]) ≫
    (appIso P (A ++ [Sum.inr false]) (B ++ [Sum.inr true])).inv)
    (contractLeg_pivotalEvaluation_bend _)).trans ?_
  refine hmid.trans (congrArg (· ≫ (tubeListIso P hl).hom) ?_)
  simp only [Category.assoc, comp_whiskerRight]
  monoidal

omit [Preadditive C] in
/-- A vertex of a list with a last letter, turned. -/
theorem turnList_snocVertex_eqToHom {J : Type t} (P : J → C) {K K' : List J} (L : List J) (q : J)
    (e₁ : K = L ++ [q]) (e₂ : K' = [q] ++ L) (Z : 𝟙_ C ⟶ listObj P L ⊗ P q)
    (e : listObj P (L ++ [q]) = listObj P K) :
    turnList P L [q] e₁ e₂ (snocVertex P L q Z ≫ eqToHom e) =
      turnEquiv (listObj P L) (P q) Z ≫ eqToHom (congrArg (listObj P) e₂.symm) := by
  subst e₁ e₂
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id]
  exact turnList_snocVertex P L q Z

/-- The vertex of the tube read from the edge, backwards. -/
def tubeVertexTurned (T : E ⊕ PUnit.{t + 1} → C)
    (s : T (Sum.inr PUnit.unit) ⟶
      listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
          ((walk M (base.1 f)).map Sum.inl) ⊗
        (T (Sum.inr PUnit.unit) ⊗ listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
          ((walk M (base.1 g)).map Sum.inl))) :
    𝟙_ C ⟶ listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
      (walk (tubeMap M base h) (Sum.inr true)) :=
  (pivotalCoevaluation (T (Sum.inr PUnit.unit)) ≫ ((T (Sum.inr PUnit.unit))ᘁ : C) ◁
      (s ≫ (appIso (leg (tubeMap M base h) (tubeOrientation base o h) T)
        ((walk M (base.1 f)).map Sum.inl)
        (Sum.inr false :: (walk M (base.1 g)).map Sum.inl)).inv)) ≫
    eqToHom (congrArg (listObj (leg (tubeMap M base h) (tubeOrientation base o h) T))
      (walk_tubeBase' M base h).symm)

omit [Preadditive C] in
/-- **The vertex of the tube, turned to start at the edge, backwards.** -/
theorem turnWalk_tubeVertex (T : E ⊕ PUnit.{t + 1} → C)
    (s : T (Sum.inr PUnit.unit) ⟶
      listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
          ((walk M (base.1 f)).map Sum.inl) ⊗
        (T (Sum.inr PUnit.unit) ⊗ listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
          ((walk M (base.1 g)).map Sum.inl)))
    (hf : (tubeMap M base h).face (Sum.inl (base.1 f)) =
      (tubeMap M base h).face (Sum.inr true)) :
    turnWalk (tubeMap M base h) (leg (tubeMap M base h) (tubeOrientation base o h) T) hf
        ((η_ (T (Sum.inr PUnit.unit)) ((T (Sum.inr PUnit.unit))ᘁ : C) ≫
            s ▷ ((T (Sum.inr PUnit.unit))ᘁ : C) ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) ≫
          (tubeListIso (leg (tubeMap M base h) (tubeOrientation base o h) T)
            (walk_tubeMap M base h)).hom) =
      tubeVertexTurned base h o T s := by
  let P := leg (tubeMap M base h) (tubeOrientation base o h) T
  let A := (walk M (base.1 f)).map (Sum.inl : D → D ⊕ Bool)
  let B := (walk M (base.1 g)).map (Sum.inl : D → D ⊕ Bool)
  have hw : walk (tubeMap M base h) (Sum.inl (base.1 f)) =
      (A ++ Sum.inr false :: B) ++ [Sum.inr true] :=
    (walk_tubeMap M base h).trans (List.append_assoc A (Sum.inr false :: B) [Sum.inr true]).symm
  have hkey : (η_ (T (Sum.inr PUnit.unit)) ((T (Sum.inr PUnit.unit))ᘁ : C) ≫
        s ▷ ((T (Sum.inr PUnit.unit))ᘁ : C) ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) ≫
          (tubeListIso P (walk_tubeMap M base h)).hom =
      snocVertex P (A ++ Sum.inr false :: B) (Sum.inr true)
          (η_ (T (Sum.inr PUnit.unit)) ((T (Sum.inr PUnit.unit))ᘁ : C) ≫
            (s ≫ (appIso P A (Sum.inr false :: B)).inv) ▷ ((T (Sum.inr PUnit.unit))ᘁ : C)) ≫
        eqToHom (congrArg (listObj P) hw.symm) := by
    have h1 := snocVertex_bend_eq_tubeListIso P A B (Sum.inr false) (Sum.inr true)
      (η_ (T (Sum.inr PUnit.unit)) ((T (Sum.inr PUnit.unit))ᘁ : C)) s
      (List.append_assoc A (Sum.inr false :: B) [Sum.inr true])
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom (congrArg (listObj P) hw.symm)) h1.symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    exact tubeListIso_congr P (walk_tubeMap M base h) _ hw.symm
  rw [turnWalk_eq_turnList P hf (L₂ := []) hw]
  refine (congrArg _ hkey).trans ((turnList_snocVertex_eqToHom P _ _ _ _ _ _).trans ?_)
  exact congrArg (· ≫ eqToHom _) (turnEquiv_coevaluation_comp_whiskerRight _)

/-- The vertex of the first 2-cell, read from the second edge. -/
def windVertexLeftTurned (gK : X (Sum.inl (Sum.inr PUnit.unit)) ⟶
      windWord base h o X f ⊗ X (Sum.inr PUnit.unit)) :
    𝟙_ C ⟶ listObj (leg (windMap M base h) (windOrientation base h o) X)
      (walk (windMap M base h) (Sum.inr false)) :=
  turnEquiv (((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ⊗ windWord base h o X f)
      (X (Sum.inr PUnit.unit))
      ((pivotalCoevaluation (X (Sum.inl (Sum.inr PUnit.unit))) ≫
        ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁ gK) ≫ (α_ _ _ _).inv) ≫
    eqToHom (congrArg (listObj (leg (windMap M base h) (windOrientation base h o) X))
      (walk_windBase₁_left M base h).symm)

/-- The vertex of the second 2-cell, read from the second edge. -/
def windVertexRightTurned (b' : X (Sum.inr PUnit.unit) ⟶
      X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g) :
    𝟙_ C ⟶ listObj (leg (windMap M base h) (windOrientation base h o) X)
      (walk (windMap M base h) (Sum.inr true)) :=
  turnEquiv (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g)
      ((X (Sum.inr PUnit.unit))ᘁ : C)
      (η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
        b' ▷ ((X (Sum.inr PUnit.unit))ᘁ : C)) ≫
    eqToHom (congrArg (listObj (leg (windMap M base h) (windOrientation base h o) X))
      (walk_windBase₁_right M base h).symm)

omit [Preadditive C] in
/-- The vertex of the first 2-cell, turned. -/
theorem turnWalk_windVertexLeft
    (hf : (windMap M base h).face (Sum.inl (Sum.inr true)) =
      (windMap M base h).face (Sum.inr false))
    (gK : X (Sum.inl (Sum.inr PUnit.unit)) ⟶ windWord base h o X f ⊗ X (Sum.inr PUnit.unit)) :
    turnWalk (windMap M base h) (leg (windMap M base h) (windOrientation base h o) X) hf
        (windVertexLeft base h o X gK) =
      windVertexLeftTurned base h o X gK := by
  let P := leg (windMap M base h) (windOrientation base h o) X
  let A := (walk M (base.1 f)).map (Sum.inl ∘ Sum.inl : D → (D ⊕ Bool) ⊕ Bool)
  have hw : walk (windMap M base h) (Sum.inl (Sum.inr true)) =
      (Sum.inl (Sum.inr true) :: A) ++ [Sum.inr false] := walk_windBase₂_left M base h
  rw [turnWalk_eq_turnList P hf (L₂ := []) hw]
  refine (congrArg _ (congrArg (· ≫ eqToHom _)
    ((congrArg (pivotalCoevaluation _ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        (snocVertex_cons P (Sum.inl (Sum.inr true)) A (Sum.inr false) _).symm)))).trans ?_
  exact turnList_snocVertex_eqToHom P _ _ _ _ _ _

omit [Preadditive C] in
/-- The vertex of the second 2-cell, turned. -/
theorem turnWalk_windVertexRight
    (hg : (windMap M base h).face (Sum.inl (Sum.inr false)) =
      (windMap M base h).face (Sum.inr true))
    (b' : X (Sum.inr PUnit.unit) ⟶ X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g) :
    turnWalk (windMap M base h) (leg (windMap M base h) (windOrientation base h o) X) hg
        (windVertexRight base h o X b') =
      windVertexRightTurned base h o X b' := by
  let P := leg (windMap M base h) (windOrientation base h o) X
  let B := (walk M (base.1 g)).map (Sum.inl ∘ Sum.inl : D → (D ⊕ Bool) ⊕ Bool)
  have hw : walk (windMap M base h) (Sum.inl (Sum.inr false)) =
      (Sum.inl (Sum.inr false) :: B) ++ [Sum.inr true] := walk_windBase₂_right M base h
  rw [turnWalk_eq_turnList P hg (L₂ := []) hw]
  refine (congrArg _ (congrArg (· ≫ eqToHom _)
    (snocVertex_cons P (Sum.inl (Sum.inr false)) B (Sum.inr true) _).symm)).trans ?_
  refine (turnList_snocVertex_eqToHom P _ _ _ _ _ _).trans ?_
  refine congrArg (· ≫ eqToHom _) (congrArg (turnEquiv _ _) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (η_ _ _ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

/-- **The contraction along the second edge.** -/
theorem discEraseVertex_windVertex_second
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord
      (tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a))
      (boundaryWord (windMap M base h) (windOrientation base h o) (windBase₁ M base h).1 X a))
    (s : X (Sum.inl (Sum.inr PUnit.unit)) ⟶
      windWord base h o X f ⊗ (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g))
    (b : X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g ⟶ X (Sum.inr PUnit.unit))
    (b' : X (Sum.inr PUnit.unit) ⟶ X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g)
    (eF : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inr false)) =
      discWord (tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap f))
        (boundaryWord (windMap M base h) (windOrientation base h o) (windBase₁ M base h).1 X f))
    (hF : ψ f = windVertexLeftTurned base h o X (s ≫ windWord base h o X f ◁ b) ≫ eqToHom eF)
    (eG : listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inr true)) =
      discWord (tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap g))
        (boundaryWord (windMap M base h) (windOrientation base h o) (windBase₁ M base h).1 X g))
    (hG : ψ g = windVertexRightTurned base h o X b' ≫ eqToHom eG)
    (e₀ : windWord base h o X f ⊗
        (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g) =
      listObj (leg (tubeMap M base h) (tubeOrientation base o h) (fun e => X (Sum.inl e)))
          ((walk M (base.1 f)).map Sum.inl) ⊗
        (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ listObj (leg (tubeMap M base h)
          (tubeOrientation base o h) (fun e => X (Sum.inl e))) ((walk M (base.1 g)).map Sum.inl)))
    (e₁ : listObj (leg (tubeMap M base h) (tubeOrientation base o h) (fun e => X (Sum.inl e)))
        (walk (tubeMap M base h) (Sum.inr true)) =
      discWord (tubeColours f g Y ⟨f, h⟩) (listObj (fun x => signed ((tubeOrientation base o h).1 x)
          (X ((windMap_isEdgeErasure M base h hv).edgeMap ((tubeMap M base h).edge x))))
        (walk (tubeMap M base h) ((tubeBase' M base h).1 ⟨f, h⟩)))) :
    discEraseVertex (eraseCompatible_windMap base h o hv)
        (tubeColours_faceMap_face base h hv Y) (fun b e => signed b (X e))
        (legPairing (windOrientation base h o) X (Sum.inr false)) ψ ⟨f, h⟩ =
      tubeVertexTurned base h o (fun e => X (Sum.inl e))
          ((s ≫ windWord base h o X f ◁ (b ≫ b')) ≫ eqToHom e₀) ≫ eqToHom e₁ := by
  classical
  let P := leg (windMap M base h) (windOrientation base h o) X
  let T := leg (tubeMap M base h) (tubeOrientation base o h) (fun e => X (Sum.inl e))
  let A := (walk M (base.1 f)).map (Sum.inl ∘ Sum.inl : D → (D ⊕ Bool) ⊕ Bool)
  let B := (walk M (base.1 g)).map (Sum.inl ∘ Sum.inl : D → (D ⊕ Bool) ⊕ Bool)
  let A₀ := (walk M (base.1 f)).map (Sum.inl : D → D ⊕ Bool)
  let B₀ := (walk M (base.1 g)).map (Sum.inl : D → D ⊕ Bool)
  have hbase : (tubeBase' M base h).1 ⟨f, h⟩ = Sum.inr true := if_pos rfl
  have hx : (Sum.inl ((tubeBase' M base h).1 ⟨f, h⟩) : (D ⊕ Bool) ⊕ Bool) =
      ((windMap M base h).rot⁻¹ * (windMap M base h).flip) (Sum.inr false) := by
    rw [windMap_step, windStep_inr_false, hbase]
  have hobj : ∀ x, T x = P (Sum.inl x) := fun _ => rfl
  have hA : A₀.map (Sum.inl : D ⊕ Bool → (D ⊕ Bool) ⊕ Bool) = A := List.map_map
  have hB : (Sum.inr false :: B₀).map (Sum.inl : D ⊕ Bool → (D ⊕ Bool) ⊕ Bool) =
      Sum.inl (Sum.inr false) :: B := congrArg (List.cons _) List.map_map
  have e₂ : listObj P (A ++ Sum.inl (Sum.inr false) :: B) =
      listObj T (A₀ ++ Sum.inr false :: B₀) := by
    rw [listObj_eq_listObj_map Sum.inl hobj (A₀ ++ Sum.inr false :: B₀), List.map_append, hA, hB]
  have e₃ : listObj P ((Sum.inl (Sum.inr true) :: A) ++ Sum.inl (Sum.inr false) :: B) =
      listObj T (walk (tubeMap M base h) (Sum.inr true)) :=
    (congrArg (((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ⊗ ·) e₂).trans
      (congrArg (listObj T) (walk_tubeBase' M base h).symm)
  rw [discEraseVertex_of_new (eraseCompatible_windMap base h o hv)
    (tubeColours_faceMap_face base h hv Y) (fun b e => signed b (X e))
    (legPairing (windOrientation base h o) X (Sum.inr false)) ψ hx
    (walk_windBase₁_left M base h) (walk_windBase₁_right M base h)
    (dd := f) (df := g) rfl rfl
    (turnEquiv (((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ⊗ windWord base h o X f)
      (X (Sum.inr PUnit.unit))
      ((pivotalCoevaluation (X (Sum.inl (Sum.inr PUnit.unit))) ≫
        ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁ (s ≫ windWord base h o X f ◁ b)) ≫
          (α_ _ _ _).inv))
    (turnEquiv (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ windWord base h o X g)
      ((X (Sum.inr PUnit.unit))ᘁ : C)
      (η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
        b' ▷ ((X (Sum.inr PUnit.unit))ᘁ : C)))
    ((congrArg (listObj P) (walk_windBase₁_left M base h).symm).trans eF)
    ((congrArg (listObj P) (walk_windBase₁_right M base h).symm).trans eG)
    (hF.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
    (hG.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
    (e₃.trans e₁), legPairing_windMap_second]
  have hW : ((pivotalCoevaluation (X (Sum.inl (Sum.inr PUnit.unit))) ≫
        ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁ (s ≫ windWord base h o X f ◁ b)) ≫
          (α_ _ _ _).inv) =
      ((pivotalCoevaluation (X (Sum.inl (Sum.inr PUnit.unit))) ≫
        ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁ s) ≫ (α_ _ _ _).inv) ≫
          (((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ⊗ windWord base h o X f) ◁ b := by
    monoidal
  have hc := coevaluation_comp_contractLeg_turn ((pivotalCoevaluation
      (X (Sum.inl (Sum.inr PUnit.unit))) ≫
        ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁ s) ≫ (α_ _ _ _).inv) b b'
  rw [← hW] at hc
  have happ := appIso_inv_eq_of_map (Sum.inl : D ⊕ Bool → (D ⊕ Bool) ⊕ Bool) hobj
    (l := A₀) (l' := Sum.inr false :: B₀) hA hB e₀.symm e₂
  refine Eq.trans ?_ (congrArg (fun t => t ≫ eqToHom e₁) (congrArg (fun t =>
    (pivotalCoevaluation (X (Sum.inl (Sum.inr PUnit.unit))) ≫
      ((X (Sum.inl (Sum.inr PUnit.unit)))ᘁ : C) ◁
        (((s ≫ windWord base h o X f ◁ (b ≫ b')) ≫ eqToHom e₀) ≫ t)) ≫
      eqToHom (congrArg (listObj T) (walk_tubeBase' M base h).symm)) happ).symm)
  refine Eq.trans (congrArg (· ≫ eqToHom (e₃.trans e₁)) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (appIso P (Sum.inl (Sum.inr true) :: A)
      (Sum.inl (Sum.inr false) :: B)).inv) hc))) ?_
  exact windVertexTransport e₀ e₂ (congrArg (listObj T) (walk_tubeBase' M base h).symm) e₁ _ _ _
    (appIso_cons_inv P (Sum.inl (Sum.inr true)) A (Sum.inl (Sum.inr false) :: B))
    (g' := windWord base h o X f ◁ (b ≫ b')) (by monoidal)

end ShortProofs.TuraevViroExtended

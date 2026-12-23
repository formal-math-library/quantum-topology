/-
Trading of 2-cells and the tube between two discs that are kept.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.SwapMerge
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeInsertion

/-!
# Trading 2-cells commutes with attaching a tube to two kept discs

When two embedded discs are common to two cell decompositions, with the same legs and colours,
the insertion of the tube between them commutes with the maps that keep the common 2-cells and
trade the others: the tube is then common to the two decompositions with the tube.

## Main results

* `TuraevViro.Excision.tubeVertex_congr`: the vertex of the tube depends only on the legs.
* `TuraevViro.Excision.tubeInsertion_tprod`: the tube on the vertices of one labelling.
* `TuraevViro.Excision.tubeInsertion_comp_sum_faceSwap`: the square commutes.
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The comparison of products along two lists depends only on the objects. -/
theorem tubeListIso_hom_map {ι : Type t} (B : ι → C) {L L₁ L₂ : List ι} {i₁ i₂ : ι}
    (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂])) :
    ∃ e₁ e₂, (tubeListIso B hl).hom =
      eqToHom e₁ ≫ (tubeListIso (id : C → C) (L := L.map B) (L₁ := L₁.map B) (L₂ := L₂.map B)
        (i₁ := B i₁) (i₂ := B i₂) (by simp [hl])).hom ≫ eqToHom e₂ := by
  subst hl
  have hm : ∀ l : List ι, listObj B l = listObj (id : C → C) (l.map B) :=
    fun l => listObj_eq_listObj_map (B₁ := B) (B₂ := (id : C → C)) B (fun _ => rfl) l
  refine ⟨by rw [hm L₁, hm L₂]; rfl, (hm _).symm, ?_⟩
  have key : ∀ {A A' I I' M M' R R' W W' X X' : C} (hA : A' = A) (hI : I' = I) (hM : M' = M)
      (hR : R' = R) (hW : W' = W) (hX : X' = X) (J : M ⊗ (R ⊗ 𝟙_ C) ⟶ W)
      (J' : M' ⊗ (R' ⊗ 𝟙_ C) ⟶ W') (H : A ⊗ (I ⊗ W) ⟶ X) (H' : A' ⊗ (I' ⊗ W') ⟶ X')
      (_ : J' = eqToHom (by rw [hM, hR]) ≫ J ≫ eqToHom hW.symm)
      (_ : H' = eqToHom (by rw [hA, hI, hW]) ≫ H ≫ eqToHom hX.symm)
      (e₁ : A' ⊗ (I' ⊗ (M' ⊗ R')) = A ⊗ (I ⊗ (M ⊗ R))) (e₂ : X = X'),
      A' ◁ I' ◁ (M' ◁ (ρ_ R').inv ≫ J') ≫ H' =
        eqToHom e₁ ≫ (A ◁ I ◁ (M ◁ (ρ_ R).inv ≫ J) ≫ H) ≫ eqToHom e₂ := by
    intro A A' I I' M M' R R' W W' X X' hA hI hM hR hW hX J J' H H' hJ hH e₁ e₂
    subst hA hI hM hR hW hX
    simp [hJ, hH]
  simp only [tubeListIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, castIso_refl,
    Iso.refl_inv, Category.comp_id]
  refine Eq.trans (key (hm L₁) rfl (hm L₂) rfl
      (hW := (hm _).trans (congrArg (listObj id) List.map_append))
      (X := listObj (id : C → C) (L₁.map B ++ B i₁ :: (L₂.map B ++ [B i₂])))
      (hX := (hm _).trans (congrArg (listObj id) (by simp)))
      (appIso (id : C → C) (L₂.map B) [B i₂]).inv _
      (appIso (id : C → C) (L₁.map B) (B i₁ :: (L₂.map B ++ [B i₂]))).inv _
      (appIso_inv_eq_of_map (B₁ := B) (B₂ := (id : C → C)) B (fun _ => rfl) rfl rfl _ _)
      (appIso_inv_eq_of_map (B₁ := B) (B₂ := (id : C → C)) B (fun _ => rfl) rfl
        (List.map_cons.trans (congrArg (B i₁ :: ·) List.map_append)) _ _) ?_ ?_) ?_
  · exact by rw [hm L₁, hm L₂]
  · exact (congrArg (listObj (id : C → C)) (by simp)).trans (hm _).symm
  · simp [castIso]

variable [RightRigidCategory C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}
  {M' : CombinatorialMapB D' V' E' F'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {f' g' : F'} (o : Orientation M) (h : f ≠ g) (o' : Orientation M') (h' : f' ≠ g')

/-- The word of the tube depends only on the legs of the two discs and of the new edge. -/
theorem tubeWord_congr (X : E ⊕ PUnit.{t + 1} → C) (X' : E' ⊕ PUnit.{t + 1} → C)
    (hlf : (walk M (base.1 f)).map (leg M o fun e => X (Sum.inl e)) =
      (walk M' (base'.1 f')).map (leg M' o' fun e => X' (Sum.inl e)))
    (hlg : (walk M (base.1 g)).map (leg M o fun e => X (Sum.inl e)) =
      (walk M' (base'.1 g')).map (leg M' o' fun e => X' (Sum.inl e)))
    (hX : X (Sum.inr PUnit.unit) = X' (Sum.inr PUnit.unit)) :
    boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X ⟨f, h⟩ =
      boundaryWord (tubeMap M' base' h') (tubeOrientation base' o' h') (tubeBase M' base' h').1 X'
        ⟨f', h'⟩ := by
  refine (listObj_eq_listObj_map (B₂ := (id : C → C)) _ (fun _ => rfl) _).trans (Eq.trans ?_
    (listObj_eq_listObj_map (B₂ := (id : C → C)) _ (fun _ => rfl) _).symm)
  refine congrArg (listObj (id : C → C)) ?_
  change (walk (tubeMap M base h) (Sum.inl (base.1 f))).map _ =
    (walk (tubeMap M' base' h') (Sum.inl (base'.1 f'))).map _
  rw [walk_tubeMap, walk_tubeMap]
  simp only [List.map_append, List.map_cons, List.map_map, List.map_nil]
  exact congrArg₂ (· ++ ·) hlf (congrArg₂ List.cons
    (congrArg (fun Z : C => signed true Z) hX) (congrArg₂ (· ++ ·) hlg
      (congrArg (fun Z : C => [signed false Z]) hX)))

/-- The vertex of the tube depends only on the legs of the two discs and of the new edge. -/
theorem tubeVertex_congr (Y : F → Option (Center C)) (Y' : F' → Option (Center C))
    (X : E ⊕ PUnit.{t + 1} → C) (X' : E' ⊕ PUnit.{t + 1} → C)
    (hlf : (walk M (base.1 f)).map (leg M o fun e => X (Sum.inl e)) =
      (walk M' (base'.1 f')).map (leg M' o' fun e => X' (Sum.inl e)))
    (hlg : (walk M (base.1 g)).map (leg M o fun e => X (Sum.inl e)) =
      (walk M' (base'.1 g')).map (leg M' o' fun e => X' (Sum.inl e)))
    (hX : X (Sum.inr PUnit.unit) = X' (Sum.inr PUnit.unit))
    {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f' = some z₁)
    (hg' : Y' g' = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
    (u : 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) f))
    (v : 𝟙_ C ⟶ discWord (Y g) (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g))
    (u' : 𝟙_ C ⟶ discWord (Y' f') (boundaryWord M' o' base'.1 (fun e => X' (Sum.inl e)) f'))
    (v' : 𝟙_ C ⟶ discWord (Y' g') (boundaryWord M' o' base'.1 (fun e => X' (Sum.inl e)) g'))
    (hu : ∃ e, u' = u ≫ eqToHom e) (hv : ∃ e, v' = v ≫ eqToHom e) :
    ∃ e, tubeVertex o' h' Y' X' hf' hg' π u' v' =
      tubeVertex o h Y X hf hg π u v ≫ eqToHom e := by
  have key : ∀ {K K' A A' B B' T T' : C} (hK : K = K') (hA : A = A') (hB : B = B') (hT : T = T')
      (x : 𝟙_ C ⟶ z₁.1 ⊗ A) (x' : 𝟙_ C ⟶ z₁.1 ⊗ A') (y : 𝟙_ C ⟶ z₂.1 ⊗ B)
      (y' : 𝟙_ C ⟶ z₂.1 ⊗ B') (i : A ⊗ (K ⊗ (B ⊗ (Kᘁ : C))) ⟶ T)
      (i' : A' ⊗ (K' ⊗ (B' ⊗ (K'ᘁ : C))) ⟶ T') (_ : x' = x ≫ eqToHom (by rw [hA]))
      (_ : y' = y ≫ eqToHom (by rw [hB]))
      (_ : i' = eqToHom (by rw [hK, hA, hB]) ≫ i ≫ eqToHom hT),
      circleVertex z₂ (contractLeg (A := z₁.1) (B := z₂.1) π.f x') y' K' ≫ i' =
        (circleVertex z₂ (contractLeg (A := z₁.1) (B := z₂.1) π.f x) y K ≫ i) ≫ eqToHom hT := by
    intro K K' A A' B B' T T' hK hA hB hT x x' y y' i i' hx hy hi
    subst hK hA hB hT
    simp [hx, hy, hi]
  have hwd : ∀ {α β : Type t} {a : List α} {b : List β} {P : α → C} {P' : β → C},
      a.map P = b.map P' → listObj P a = listObj P' b := fun e =>
    (listObj_eq_listObj_map (B₂ := (id : C → C)) _ (fun _ => rfl) _).trans
      ((congrArg (listObj (id : C → C)) e).trans
        (listObj_eq_listObj_map (B₂ := (id : C → C)) _ (fun _ => rfl) _).symm)
  have hT := tubeWord_congr o h o' h' X X' hlf hlg hX
  obtain ⟨eu, rfl⟩ := hu
  obtain ⟨ev, rfl⟩ := hv
  have hiso : ∀ {B : D ⊕ Bool → C} {B' : D' ⊕ Bool → C}
      (_ : (walk M (base.1 f)).map (fun d => B (Sum.inl d)) =
        (walk M' (base'.1 f')).map fun d => B' (Sum.inl d))
      (_ : (walk M (base.1 g)).map (fun d => B (Sum.inl d)) =
        (walk M' (base'.1 g')).map fun d => B' (Sum.inl d))
      (_ : B (Sum.inr false) = B' (Sum.inr false)) (_ : B (Sum.inr true) = B' (Sum.inr true)),
      ∃ e₁ e₂, (tubeMapWordIso (M := M') (base := base') h' B').hom =
        eqToHom e₁ ≫ (tubeMapWordIso (M := M) (base := base) h B).hom ≫ eqToHom e₂ := by
    intro B B' hBf hBg h₁ h₂
    obtain ⟨a, b, hab⟩ := tubeListIso_hom_map B (walk_tubeMap M base h)
    obtain ⟨a', b', hab'⟩ := tubeListIso_hom_map B' (walk_tubeMap M' base' h')
    have hcongr : ∀ {L L' L₁ L₁' L₂ L₂' : List C} {i₁ i₁' i₂ i₂' : C} (_ : L₁ = L₁') (_ : L₂ = L₂')
        (_ : i₁ = i₁') (_ : i₂ = i₂') (hl : L = L₁ ++ i₁ :: (L₂ ++ [i₂]))
        (hl' : L' = L₁' ++ i₁' :: (L₂' ++ [i₂'])),
        ∃ e₁ e₂, (tubeListIso id hl').hom =
          eqToHom e₁ ≫ (tubeListIso id hl).hom ≫ eqToHom e₂ := by
      intro L L' L₁ L₁' L₂ L₂' i₁ i₁' i₂ i₂' e₁ e₂ e₃ e₄ hl hl'
      subst e₁ e₂ e₃ e₄
      obtain rfl : L = L' := hl.trans hl'.symm
      exact ⟨rfl, rfl, by simp⟩
    obtain ⟨p, q, hpq⟩ := hcongr (L₁ := ((walk M (base.1 f)).map Sum.inl).map B)
      (L₁' := ((walk M' (base'.1 f')).map Sum.inl).map B')
      (L₂ := ((walk M (base.1 g)).map Sum.inl).map B)
      (L₂' := ((walk M' (base'.1 g')).map Sum.inl).map B')
      (by simpa [List.map_map, Function.comp_def] using hBf)
      (by simpa [List.map_map, Function.comp_def] using hBg) h₁ h₂
      (L := (walk (tubeMap M base h) (Sum.inl (base.1 f))).map B)
      (L' := (walk (tubeMap M' base' h') (Sum.inl (base'.1 f'))).map B')
      (by simp [walk_tubeMap, Function.comp_def]) (by simp [walk_tubeMap, Function.comp_def])
    have hback : (tubeListIso (id : C → C) (L := (walk (tubeMap M base h)
        (Sum.inl (base.1 f))).map B) (by simp [walk_tubeMap, Function.comp_def])).hom =
          eqToHom a.symm ≫
          (tubeListIso B (walk_tubeMap M base h)).hom ≫ eqToHom b.symm := by
      rw [hab]
      simp
    refine ⟨by rw [hwd hBf, hwd hBg, h₁, h₂], (b.symm.trans q).trans b', ?_⟩
    have hsimp : ∀ {A A' I M M' R : C} (p : A = A') (q : M = M'),
        (eqToHom p ⊗ₘ (I ◁ (eqToHom q ▷ R))) = eqToHom (by rw [p, q]) := by
      intro A A' I M M' R p q
      subst p q
      simp
    simp only [tubeMapWordIso, Iso.trans_hom, tensorIso_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, eqToIso.hom, hsimp, hab', hpq, hback, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc]
  obtain ⟨p, q, hpq⟩ := hiso (B := leg (tubeMap M base h) (tubeOrientation base o h) X)
    (B' := leg (tubeMap M' base' h') (tubeOrientation base' o' h') X') hlf hlg
    (congrArg (fun Z : C => signed true Z) hX) (congrArg (fun Z : C => signed false Z) hX)
  refine ⟨?_, ?_⟩
  · rw [discWord_tubeColours h Y, discWord_tubeColours h' Y', hT]
  have hcast : ∀ {A A₁ A₂ A₃ : C} (x : 𝟙_ C ⟶ A) (a : A = A₁) (b : A₁ = A₃) (c : A = A₂)
      (d : A₂ = A₃), (x ≫ eqToHom a) ≫ eqToHom b = (x ≫ eqToHom c) ≫ eqToHom d := by
    intro A A₁ A₂ A₃ x a b c d
    subst a b c
    rfl
  unfold tubeVertex
  rw [← Category.assoc _ (tubeWordIso o' h' X').hom]
  refine (congrArg (· ≫ eqToHom _) (key hX (hwd hlf) (hwd hlg) hT
    (u ≫ eqToHom (congrArg (discWord · _) hf)) _ (v ≫ eqToHom (congrArg (discWord · _) hg)) _
    (tubeWordIso o h X).hom _ (hcast _ _ _ _ _) (hcast _ _ _ _ _) hpq)).trans (by simp)

end Words

section Linear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}
  {M' : CombinatorialMapB D' V' E' F'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {f' g' : F'} (o : Orientation M) (h : f ≠ g) (o' : Orientation M') (h' : f' ≠ g')
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)} {z₁ z₂ : Center C}
  (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f' = some z₁) (hg' : Y' g' = some z₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) (r : SimpleClass C → k)

omit [IsAlgClosed k] [IsFusion k C] in
open Classical in
/-- The tube on the vertices of one labelling. -/
theorem tubeInsertion_tprod [Fintype (SimpleClass C)] (l : E → SimpleClass C)
    (ψ : ∀ a, 𝟙_ C ⟶ cellWord M o base Y l a) :
    tubeInsertion k o h Y hf hg π r
        (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      ∑ κ, r κ • discLabelIncl k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) (Sum.elim l fun _ => κ) (PiTensorProduct.tprod k
          (Function.update (fun a : {a : F // a ≠ g} => ψ a.1 ≫
              oldWord o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) a) ⟨f, h⟩
            (tubeVertex o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) hf hg π (ψ f) (ψ g)))) :=
    by
  rw [tubeInsertion, discLabelIncl]
  refine (DirectSum.toModule_lof k (M := fun l : E → SimpleClass C =>
    ⨂[k] a, (𝟙_ C ⟶ cellWord M o base Y l a)) l _).trans ?_
  refine (LinearMap.congr_fun (finsum_eq_sum_of_fintype _) _).trans
    ((LinearMap.sum_apply _ _ _).trans ?_)
  refine Finset.sum_congr rfl fun κ _ => ?_
  refine congrArg (fun y : extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase M base h) (tubeColours f g Y) => r κ • y) (congrArg
      (discLabelIncl k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) (Sum.elim l fun _ => κ)) ?_)
  exact tubeTensor_tprod k (base := base) o h Y
    (fun e => (Sum.elim l (fun _ => κ) e).out) hf hg π ψ

variable {G G₁ A A' : Type t} [Fintype A] {eG : G → F} {eA : A → F} {eG' : G → F'} {eA' : A' → F'}
  {eG₁ : G₁ → {a : F // a ≠ g}} {eA₁ : A → {a : F // a ≠ g}}
  {eG₁' : G₁ → {a : F' // a ≠ g'}} {eA₁' : A' → {a : F' // a ≠ g'}}

omit [IsAlgClosed k] [IsFusion k C] in
open Classical in
/-- **Trading 2-cells commutes with the tube between two kept discs.** -/
theorem tubeInsertion_comp_sum_faceSwap [Fintype (SimpleClass C)] {Λ : Type*} [Fintype Λ]
    (hb : Function.Bijective (Sum.elim eG eA)) (hb' : Function.Bijective (Sum.elim eG' eA'))
    (hb₁ : Function.Bijective (Sum.elim eG₁ eA₁))
    (hb₁' : Function.Bijective (Sum.elim eG₁' eA₁'))
    (hkf : ∃ c, eG c = f ∧ eG' c = f') (hkg : ∃ c, eG c = g ∧ eG' c = g')
    (hk₁ : ∀ c₁, ∃ c, eG c = (eG₁ c₁).1 ∧ eG' c = (eG₁' c₁).1)
    (hA : ∀ i, (eA₁ i).1 = eA i) (hA' : ∀ i, (eA₁' i).1 = eA' i)
    (l : Λ → E → SimpleClass C) (l' : Λ → E' → SimpleClass C) (hinj : Function.Injective l)
    (hlf : ∀ a, (walk M (base.1 f)).map (leg M o fun e => (l a e).out) =
      (walk M' (base'.1 f')).map (leg M' o' fun e => (l' a e).out))
    (hlg : ∀ a, (walk M (base.1 g)).map (leg M o fun e => (l a e).out) =
      (walk M' (base'.1 g')).map (leg M' o' fun e => (l' a e).out))
    (hw : ∀ a c, cellWord M o base Y (l a) (eG c) = cellWord M' o' base' Y' (l' a) (eG' c))
    (hw₁ : ∀ (p : Λ × SimpleClass C) c₁,
      cellWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
          (tubeColours f g Y) (Sum.elim (l p.1) fun _ => p.2) (eG₁ c₁) =
        cellWord (tubeMap M' base' h') (tubeOrientation base' o' h') (tubeBase M' base' h')
          (tubeColours f' g' Y') (Sum.elim (l' p.1) fun _ => p.2) (eG₁' c₁))
    (pair : ∀ a i, (𝟙_ C ⟶ cellWord M o base Y (l a) (eA i)) →ₗ[k] k)
    (vec : ∀ a i, 𝟙_ C ⟶ cellWord M' o' base' Y' (l' a) (eA' i))
    (pair₁ : ∀ (p : Λ × SimpleClass C) i,
      (𝟙_ C ⟶ cellWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) (Sum.elim (l p.1) fun _ => p.2) (eA₁ i)) →ₗ[k] k)
    (vec₁ : ∀ (p : Λ × SimpleClass C) i,
      𝟙_ C ⟶ cellWord (tubeMap M' base' h') (tubeOrientation base' o' h') (tubeBase M' base' h')
        (tubeColours f' g' Y') (Sum.elim (l' p.1) fun _ => p.2) (eA₁' i))
    (hpair : ∀ p i e χ, pair₁ p i (χ ≫ eqToHom e) = pair p.1 i χ)
    (hvec : ∀ p i e, vec p.1 i ≫ eqToHom e = vec₁ p i) :
    tubeInsertion k o' h' Y' hf' hg' π r ∘ₗ
        ∑ a, faceSwap k M o base M' o' base' hb hb' Y Y' (l a) (l' a) (hw a) (pair a) (vec a) =
      (∑ p, faceSwap k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
          (tubeMap M' base' h') (tubeOrientation base' o' h') (tubeBase M' base' h') hb₁ hb₁'
          (tubeColours f g Y) (tubeColours f' g' Y') (Sum.elim (l p.1) fun _ => p.2)
          (Sum.elim (l' p.1) fun _ => p.2) (hw₁ p) (pair₁ p) (vec₁ p)) ∘ₗ
        tubeInsertion k o h Y hf hg π r := by
  refine discLabelIncl_hom_ext k M o base _ fun m y => ?_
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul_tprod s ψ =>
  simp only [map_smul]
  refine congrArg (s • ·) ?_
  simp only [LinearMap.comp_apply, tubeInsertion_tprod, map_sum, map_smul]
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.sum_apply]
  by_cases hm : ∃ a, l a = m
  swap
  · push Not at hm
    rw [Finset.sum_eq_zero fun a _ => by
      rw [faceSwap_tprod_of_ne _ _ _ _ _ _ _ hb hb' _ _ _ _ _ _ _ (fun he => hm a he.symm),
        map_zero]]
    refine (Finset.sum_eq_zero fun κ _ => ?_).symm
    rw [Finset.sum_eq_zero fun p _ => faceSwap_tprod_of_ne _ _ _ _ _ _ _ hb₁ hb₁' _ _ _ _ _ _ _
      (fun he => hm p.1 (funext fun e => (congrFun he (Sum.inl e)).symm)) _, smul_zero]
  obtain ⟨a, rfl⟩ := hm
  rw [Finset.sum_eq_single a
    (fun b _ hne => by
      rw [faceSwap_tprod_of_ne _ _ _ _ _ _ _ hb hb' _ _ _ _ _ _ _ (fun he => hne (hinj he).symm),
        map_zero])
    (fun he => absurd (Finset.mem_univ a) he)]
  obtain ⟨ψ', hψG, hψA⟩ := exists_swap_family hb'
    (N := fun c => (𝟙_ C ⟶ cellWord M o base Y (l a) c))
    (N' := fun c => (𝟙_ C ⟶ cellWord M' o' base' Y' (l' a) c))
    (fun c => Linear.rightComp k (𝟙_ C) (eqToHom (hw a c))) (vec a) ψ
  rw [faceSwap_tprod _ _ _ _ _ _ _ hb hb' _ _ _ _ _ _ _ ψ ψ' hψG hψA, map_smul,
    tubeInsertion_tprod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.sum_eq_single (a, κ)
    (fun p _ hne => faceSwap_tprod_of_ne _ _ _ _ _ _ _ hb₁ hb₁' _ _ _ _ _ _ _
      (fun he => hne (Prod.ext (hinj (funext fun e => congrFun he (Sum.inl e))).symm
        (congrFun he (Sum.inr PUnit.unit)).symm)) _)
    (fun he => absurd (Finset.mem_univ _) he)]
  obtain ⟨cf, hcf, hcf'⟩ := hkf
  obtain ⟨cg, hcg, hcg'⟩ := hkg
  obtain ⟨ef, huf⟩ := eq_comp_eqToHom_congr ψ ψ' hcf hcf' (hw a cf) (hψG cf)
  obtain ⟨eg, hug⟩ := eq_comp_eqToHom_congr ψ ψ' hcg hcg' (hw a cg) (hψG cg)
  obtain ⟨et, ht⟩ := tubeVertex_congr o h o' h' Y Y'
    (fun e => (Sum.elim (l a) (fun _ => κ) e).out) (fun e => (Sum.elim (l' a) (fun _ => κ) e).out)
    (hlf a) (hlg a) rfl hf hg hf' hg' π (ψ f) (ψ g) (ψ' f') (ψ' g') ⟨ef, huf⟩ ⟨eg, hug⟩
  have hne : ∀ i, (eA₁ i).1 ≠ f := fun i he => by
    have := hb.1 (a₁ := Sum.inr i) (a₂ := Sum.inl cf) ((hA i).symm.trans (he.trans hcf.symm))
    exact Sum.inr_ne_inl this
  have hne' : ∀ i, (eA₁' i).1 ≠ f' := fun i he => by
    have := hb'.1 (a₁ := Sum.inr i) (a₂ := Sum.inl cf) ((hA' i).symm.trans (he.trans hcf'.symm))
    exact Sum.inr_ne_inl this
  rw [faceSwap_tprod _ _ _ _ _ _ _ hb₁ hb₁' _ _ _ _ _ _ _ _
    (Function.update (fun c : {c : F' // c ≠ g'} => ψ' c.1 ≫
        oldWord o' h' Y' (fun e => (Sum.elim (l' a) (fun _ => κ) e).out) c) ⟨f', h'⟩
      (tubeVertex o' h' Y' (fun e => (Sum.elim (l' a) (fun _ => κ) e).out) hf' hg' π
        (ψ' f') (ψ' g'))) (fun c₁ => ?_) (fun i => ?_), smul_smul, smul_smul, mul_comm _ (r κ)]
  · refine congrArg (· • _) (congrArg (r κ * ·) (Finset.prod_congr rfl fun i _ => ?_))
    rw [Function.update_of_ne fun he => hne i (congrArg Subtype.val he), oldWord,
      dif_neg (hne i)]
    obtain ⟨_, he⟩ := eqToHom_comp_congr ψ (hA i) (discWord_tubeMap_of_ne o h Y
      (fun e => (Sum.elim (l a) (fun _ => κ) e).out) (eA₁ i) (hne i))
    exact Eq.trans (hpair (a, κ) i _ _).symm (congrArg (pair₁ (a, κ) i) he).symm
  · obtain ⟨c, hc, hc'⟩ := hk₁ c₁
    by_cases hcf₁ : (eG₁ c₁).1 = f
    · have hcc : c = cf := Sum.inl_injective
        (hb.1 (a₁ := Sum.inl c) (a₂ := Sum.inl cf) (hc.trans (hcf₁.trans hcf.symm)))
      have h₁ : eG₁ c₁ = ⟨f, h⟩ := Subtype.ext hcf₁
      have h₁' : eG₁' c₁ = ⟨f', h'⟩ := Subtype.ext (hc'.symm.trans ((congrArg eG' hcc).trans hcf'))
      obtain ⟨_, he⟩ := eqToHom_comp_congr (Function.update (fun c : {c : F // c ≠ g} => ψ c.1 ≫
        oldWord o h Y (fun e => (Sum.elim (l a) (fun _ => κ) e).out) c) ⟨f, h⟩
          (tubeVertex o h Y (fun e => (Sum.elim (l a) (fun _ => κ) e).out) hf hg π (ψ f) (ψ g)))
        h₁ (hw₁ (a, κ) c₁)
      rw [he, Function.update_self]
      obtain ⟨_, he'⟩ := eqToHom_comp_congr (Function.update (fun c : {c : F' // c ≠ g'} =>
        ψ' c.1 ≫ oldWord o' h' Y' (fun e => (Sum.elim (l' a) (fun _ => κ) e).out) c) ⟨f', h'⟩
          (tubeVertex o' h' Y' (fun e => (Sum.elim (l' a) (fun _ => κ) e).out) hf' hg' π
            (ψ' f') (ψ' g')))
        h₁' (Eq.refl _)
      rw [eqToHom_refl, Category.comp_id] at he'
      rw [he', Function.update_self, ht]
      simp
    · have hcf₁' : (eG₁' c₁).1 ≠ f' := fun he => hcf₁ (hc.symm.trans ((congrArg eG
        (Sum.inl_injective (hb'.1 (a₁ := Sum.inl c) (a₂ := Sum.inl cf)
          (hc'.trans (he.trans hcf'.symm))))).trans hcf))
      rw [Function.update_of_ne fun he => hcf₁' (congrArg Subtype.val he), oldWord, dif_neg hcf₁',
        Function.update_of_ne fun he => hcf₁ (congrArg Subtype.val he), oldWord, dif_neg hcf₁]
      obtain ⟨_, he⟩ := eq_comp_eqToHom_congr ψ ψ' hc hc' (hw a c) (hψG c)
      rw [he]
      exact (Category.assoc _ _ _).trans ((congrArg (ψ (eG₁ c₁).1 ≫ ·)
        ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm)).trans (Category.assoc _ _ _).symm)
  · rw [Function.update_of_ne fun he => hne' i (congrArg Subtype.val he), oldWord,
      dif_neg (hne' i)]
    obtain ⟨_, he⟩ := eqToHom_comp_congr ψ' (hA' i) (discWord_tubeMap_of_ne o' h' Y'
      (fun e => (Sum.elim (l' a) (fun _ => κ) e).out) (eA₁' i) (hne' i))
    exact he.trans ((congrArg (· ≫ eqToHom _) (hψA i)).trans (hvec (a, κ) i _))

end Linear

end TuraevViro.Excision

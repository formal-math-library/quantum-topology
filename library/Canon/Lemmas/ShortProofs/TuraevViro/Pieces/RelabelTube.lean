/-
The tube between two discs and a relabelling of the cells.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.SwapTube
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelVertex

/-!
# Tubes of relabelled decompositions

A relabelling that keeps the first sides of two discs extends to the decompositions with the tube
between them; it commutes with the insertion of the tube when it also keeps the orientations
along the two discs.

## Main definitions

* `TuraevViro.Excision.CellRelabel.tube`: the relabelling of the decompositions with the tube.

## Main results

* `TuraevViro.Excision.CellRelabel.state_comp_tubeInsertion`: **relabelling commutes with the
  insertion of the tube.**
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended

variable {D V E F D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₂]
  {M : CombinatorialMapB D V E F} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}

namespace CellRelabel

variable (R : CellRelabel M M₂) {f g : F} {f₂ g₂ : F₂}

/-- The 2-cell of a first side that is kept. -/
theorem face_eq_of_dart (hbf : R.dart (base.1 f) = base₂.1 f₂) : R.face f = f₂ := by
  rw [← base.2 f, R.map_face, hbf, base₂.2]

/-- The sides of a 2-cell with its first side kept. -/
theorem map_walk_dart (o₂ : Orientation M₂) (hbf : R.dart (base.1 f) = base₂.1 f₂) :
    (walk M (base.1 f)).map R.dart = walk M₂ (base₂.1 f₂) := by
  have hside : base.1 f = (R.pullBase base₂).1 f :=
    (R.dart.symm_apply_eq.2 (hbf.trans (congrArg base₂.1 (R.face_eq_of_dart hbf).symm)).symm).symm
  rw [hside, ← R.face_eq_of_dart hbf]
  exact (R.embedding o₂ base₂).walk_map f

/-- The relabelling of the decompositions with the tube between two discs. -/
def tube (h : f ≠ g) (h₂ : f₂ ≠ g₂) (hbf : R.dart (base.1 f) = base₂.1 f₂)
    (hbg : R.dart (base.1 g) = base₂.1 g₂) :
    CellRelabel (tubeMap M base h) (tubeMap M₂ base₂ h₂) where
  dart := Equiv.sumCongr R.dart (Equiv.refl Bool)
  vert := R.vert
  edge := Equiv.sumCongr R.edge (Equiv.refl PUnit)
  face := R.face.subtypeEquiv fun a => by
    rw [← R.face_eq_of_dart hbg]
    exact R.face.injective.ne_iff.symm
  map_rot z := by
    classical
    let φ := Equiv.sumCongr R.dart (Equiv.refl Bool)
    show φ (chordRot M (base.1 f) (base.1 g) z) = chordRot M₂ (base₂.1 f₂) (base₂.1 g₂) (φ z)
    have hrot : ∀ x, φ (Equiv.Perm.sumCongr M.rot 1 x) =
        Equiv.Perm.sumCongr M₂.rot 1 (φ x) := by
      rintro (a | b)
      · exact congrArg Sum.inl (R.map_rot a)
      · rfl
    have hswap : ∀ p q x, φ (Equiv.swap p q x) = Equiv.swap (φ p) (φ q) (φ x) := fun p q x =>
      (φ.injective.swap_apply p q x).symm
    simp only [chordRot, Equiv.Perm.mul_apply, hrot, hswap]
    simp [φ, hbf, hbg]
  map_flip := by rintro (a | b) <;> simp [tubeMap, R.map_flip]
  map_vert := by
    rintro (a | (_ | _)) <;> simp [tubeMap, tubeVert, R.map_vert, hbf, hbg]
  map_edge := by rintro (a | b) <;> simp [tubeMap, R.map_edge]
  map_face z := by
    classical
    refine Subtype.ext ?_
    show R.face (tubeFace M h z).1 = (tubeFace M₂ h₂ (Sum.map R.dart id z)).1
    rw [coe_tubeFace, coe_tubeFace, apply_ite R.face]
    rcases z with a | b
    · simp [← R.map_face, ← R.face_eq_of_dart hbf, ← R.face_eq_of_dart hbg]
      congr
    · simp [← R.face_eq_of_dart hbf, ← R.face_eq_of_dart hbg, h]

/-- The tube goes to the tube. -/
theorem tube_face_left (h : f ≠ g) (h₂ : f₂ ≠ g₂) (hbf : R.dart (base.1 f) = base₂.1 f₂)
    (hbg : R.dart (base.1 g) = base₂.1 g₂) :
    (R.tube h h₂ hbf hbg).face ⟨f, h⟩ = ⟨f₂, h₂⟩ :=
  Subtype.ext (R.face_eq_of_dart hbf)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : Orientation M} {o₂ : Orientation M₂} (h : f ≠ g) (h₂ : f₂ ≠ g₂)
  (hbf : R.dart (base.1 f) = base₂.1 f₂) (hbg : R.dart (base.1 g) = base₂.1 g₂)
  {Y : F → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  (hY : ∀ a, Y a = Y₂ (R.face a)) (hb : ∀ a, Y a ≠ none → R.dart (base.1 a) = base₂.1 (R.face a))

include hbf hY in
omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [IsSpherical C] in
/-- The colours of the 2-cells with the tube correspond. -/
theorem tube_colours (a : {a : F // a ≠ g}) :
    tubeColours f g Y a = tubeColours f₂ g₂ Y₂ ((R.tube h h₂ hbf hbg).face a) := by
  classical
  show _ = tubeColours f₂ g₂ Y₂ ⟨R.face a.1, _⟩
  simp only [tubeColours, ← R.face_eq_of_dart hbf, R.face.injective.eq_iff, hY]

include hb in
omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [IsSpherical C] in
/-- The first sides of the discs away from the tube correspond. -/
theorem tube_base (a : {a : F // a ≠ g}) (ha : tubeColours f g Y a ≠ none) :
    (R.tube h h₂ hbf hbg).dart ((tubeBase M base h).1 a) =
      (tubeBase M₂ base₂ h₂).1 ((R.tube h h₂ hbf hbg).face a) := by
  classical
  have hne : Y a.1 ≠ none := fun he => ha (by simp [tubeColours, he])
  exact congrArg Sum.inl (hb a.1 hne)

variable {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂) (hf₂ : Y₂ f₂ = some z₁)
  (hg₂ : Y₂ g₂ = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
  (hor : ∀ d, M.face d = f ∨ M.face d = g → o.1 d = o₂.1 (R.dart d))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

open Classical in
include hor in
omit [IsSpherical C] in
/-- **Relabelling commutes with the insertion of a tube.** -/
theorem state_comp_tubeInsertion (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) :
    ((R.tube h h₂ hbf hbg).state k (o := tubeOrientation base o h)
        (o' := tubeOrientation base₂ o₂ h₂) (R.tube_colours h h₂ hbf hbg hY)
        (R.tube_base h h₂ hbf hbg hb) r).toLinearMap ∘ₗ tubeInsertion k o h Y hf hg π r.1 =
      tubeInsertion k o₂ h₂ Y₂ hf₂ hg₂ π r.1 ∘ₗ (R.state k hY hb r).toLinearMap := by
  obtain rfl := R.face_eq_of_dart hbf
  obtain rfl := R.face_eq_of_dart hbg
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  induction y using PiTensorProduct.induction_on with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | smul_tprod c ψ =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    obtain ⟨m, hm⟩ : ∃ m : E₂ → SimpleClass C,
        ∀ e, reverseLabel k M o (R.pullOrientation o₂) l e = m (R.edge e) :=
      ⟨fun e => reverseLabel k M o (R.pullOrientation o₂) l (R.edge.symm e),
        fun e => congrArg _ (R.edge.symm_apply_apply e).symm⟩
    let g₀ := outIso k o (R.pullOrientation o₂) l
    let x := Equiv.piCongrLeft
      (fun a => 𝟙_ C ⟶ discWord (Y₂ a) (boundaryWord M₂ o₂ base₂.1 (fun e => (m e).out) a))
      R.face fun a => R.vertexImage k hY hb hm g₀ a (ψ a)
    have hx : ∀ a, x (R.face a) = R.vertexImage k hY hb hm g₀ a (ψ a) := fun a =>
      Equiv.piCongrLeft_apply_apply _ _ _ a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [tubeInsertion_tprod, R.state_tprod k hY hb r hr hm g₀ ψ x hx, tubeInsertion_tprod, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_smul]
    refine congrArg (r.1 κ • ·) ?_
    let R' := R.tube h h₂ hbf hbg
    let l' : E ⊕ PUnit.{t + 1} → SimpleClass C := Sum.elim l fun _ => κ
    have hnew : agree (tubeMap M base h) (tubeOrientation base o h)
        (R'.pullOrientation (tubeOrientation base₂ o₂ h₂)) (Sum.inr PUnit.unit) = true := by
      show agree _ _ _ ((tubeMap M base h).edge (Sum.inr false)) = true
      rw [← beq_eq_agree]
      rfl
    have hd : ∀ z, R'.dart (Sum.inl z) = Sum.inl (R.dart z) := fun _ => rfl
    have hC := reverseColour_map (R := R') (R₁ := R) (o := tubeOrientation base o h)
      (o' := tubeOrientation base₂ o₂ h₂) (o₁ := o) (o₁' := o₂) (κ := Sum.inl) (em := Sum.inl) hd
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (l := l') (l₁ := l) (fun _ => rfl)
    have hR := reverseLabel_map (R := R') (R₁ := R) (o := tubeOrientation base o h)
      (o' := tubeOrientation base₂ o₂ h₂) (o₁ := o) (o₁' := o₂) (κ := Sum.inl) (em := Sum.inl) hd
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k (l := l') (l₁ := l) (fun _ => rfl)
    have hm' : ∀ e, reverseLabel k (tubeMap M base h) (tubeOrientation base o h)
        (R'.pullOrientation (tubeOrientation base₂ o₂ h₂)) l' e =
          Sum.elim m (fun _ => κ) (R'.edge e) := by
      rintro (e | ⟨⟩)
      · exact (hR e).symm.trans (hm e)
      · exact reverseLabel_of_agree k _ _ _ l' hnew
    obtain ⟨g', hgl⟩ : ∃ g' : ∀ e, reverseColour (tubeMap M base h) (tubeOrientation base o h)
        (R'.pullOrientation (tubeOrientation base₂ o₂ h₂)) (fun e => (l' e).out) e ≅
          (reverseLabel k (tubeMap M base h) (tubeOrientation base o h)
            (R'.pullOrientation (tubeOrientation base₂ o₂ h₂)) l' e).out,
        (∀ e, HEq (g' (Sum.inl e)) (g₀ e)) ∧ ∀ H, g' (Sum.inr PUnit.unit) = eqToIso H := by
      choose G hG using fun e : E => exists_iso_heq (hC e).symm
        (congrArg (fun i : SimpleClass C => i.out) (hR e)) (g₀ e)
      exact ⟨fun e => match e with
        | .inl e => G e
        | .inr _ => outIso k _ _ l' (Sum.inr PUnit.unit), fun e => (hG e).symm,
        fun H => outIso_of_agree k _ _ l' hnew H⟩
    have hag : ∀ d, M.face d = f ∨ M.face d = g →
        agree M o (R.pullOrientation o₂) (M.edge d) = true := fun d hd => by
      rw [← beq_eq_agree]
      exact beq_iff_eq.2 (hor d hd)
    have hside : ∀ {a : F} {d : D}, d ∈ walk M (base.1 a) → M.face d = a := fun hd =>
      ((mem_walk_iff M _ _).1 hd).trans (base.2 _)
    have hlegs : ∀ a, (a = f ∨ a = g) → R.dart (base.1 a) = base₂.1 (R.face a) →
        (walk M (base.1 a)).map (leg M o fun e => (l e).out) =
          (walk M₂ (base₂.1 (R.face a))).map (leg M₂ o₂ fun e => (m e).out) := fun a ha hba => by
      rw [← R.map_walk_dart o₂ hba, List.map_map]
      refine List.map_congr_left fun d hd => ?_
      have hd' : M.face d = f ∨ M.face d = g := by rwa [hside hd]
      simp only [Function.comp_apply, leg, ← R.map_edge, ← hm,
        reverseLabel_of_agree k M _ _ l (hag d hd'), hor d hd']
    have hkept : ∀ a, (a = f ∨ a = g) → R.dart (base.1 a) = base₂.1 (R.face a) →
        ∃ H, x (R.face a) = ψ a ≫ eqToHom H := fun a ha hba => by
      refine ⟨congrArg₂ discWord (hY a) ((listObj_eq_listObj_map (B₂ := (id : C → C)) _
        (fun _ => rfl) _).trans ((congrArg (listObj id) (hlegs a ha hba)).trans
          (listObj_eq_listObj_map (B₂ := (id : C → C)) _ (fun _ => rfl) _).symm)), (hx a).trans ?_⟩
      refine R.vertexImage_of_agree k hY hb hm g₀ hba (fun d hd => ?_) (fun d hd H => ?_) _ _
      · exact hor d (by rwa [hside hd])
      · exact outIso_of_agree k o _ l (hag d (by rwa [hside hd])) H
    refine R'.state_tprod k _ _ r hr hm' g' _ _ fun a => ?_
    obtain ⟨a, hag'⟩ := a
    by_cases ha : a = f
    · subst ha
      show Function.update _ (⟨R.face a, h₂⟩ : {a : F₂ // a ≠ R.face g}) _ ⟨R.face a, _⟩ = _
      rw [Function.update_self, Function.update_self]
      have hlf := hlegs a (Or.inl rfl) hbf
      have hlg := hlegs g (Or.inr rfl) hbg
      obtain ⟨e, he⟩ := tubeVertex_congr o h o₂ h₂ Y Y₂ (fun e => (l' e).out)
        (fun e => ((Sum.elim m fun _ => κ : E₂ ⊕ PUnit.{t + 1} → SimpleClass C) e).out) hlf hlg rfl
        hf hg hf₂ hg₂ π (ψ a) (ψ g) (x (R.face a)) (x (R.face g)) (hkept a (Or.inl rfl) hbf)
        (hkept g (Or.inr rfl) hbg)
      have hmem : ∀ d, Sum.inl d ∈ walk (tubeMap M base h) ((tubeBase M base h).1 ⟨a, h⟩) →
          M.face d = a ∨ M.face d = g := fun d hd => by
        have := congrArg Subtype.val ((mem_walk_iff (tubeMap M base h) _ _).1 hd)
        simp only [tubeBase, tubeMap, coe_tubeFace, Sum.elim_inl, base.2, h, if_false] at this
        by_cases hg' : M.face d = g
        · exact Or.inr hg'
        · exact Or.inl ((if_neg hg').symm.trans this)
      refine he.trans (R'.vertexImage_of_agree k (base := tubeBase M base h)
        (base' := tubeBase M₂ base₂ h₂) _ _ hm' g' (congrArg Sum.inl hbf)
        (fun d hd => ?_) (fun d hd H => ?_) e _).symm
      · rcases d with d | b
        · exact hor d (hmem d hd)
        · rfl
      · rcases d with d | b
        · exact eq_eqToIso_of_heq (hC _).symm (congrArg (fun i : SimpleClass C => i.out) (hR _))
            (hgl.1 (M.edge d)).symm (outIso_of_agree k o _ l (hag d (hmem d hd)) ((hC _).symm.trans
              (H.trans (congrArg (fun i : SimpleClass C => i.out) (hR _).symm)))) H
        · exact hgl.2 H
    · have ha' : (⟨a, hag'⟩ : {a : F // a ≠ g}) ≠ ⟨f, h⟩ := fun he => ha (congrArg Subtype.val he)
      have ha₂ : R.face a ≠ R.face f := fun he => ha (R.face.injective he)
      show Function.update _ (⟨R.face f, h₂⟩ : {a : F₂ // a ≠ R.face g}) _ ⟨R.face a, _⟩ = _
      rw [Function.update_of_ne ha', Function.update_of_ne fun he => ha₂ (congrArg Subtype.val he)]
      simp only [oldWord, dif_neg ha, dif_neg ha₂, hx]
      exact (vertexImage_map (R := R') (R₁ := R) (ι := Sum.inl) (κ := Sum.inl) (em := Sum.inl) hd
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k (l₁ := l) (l := l') (fun _ => rfl) _ _
        hY hb (base := tubeBase M base h) (base' := tubeBase M₂ base₂ h₂) hm' hm hgl.1 (f₁ := a) (f := ⟨a, hag'⟩) (if_neg ha).symm (walk_tubeMap_of_ne M base h ha hag').symm
        (walk_tubeMap_of_ne M₂ base₂ h₂ ha₂ fun he => hag' (R.face.injective he)).symm _ _ (ψ a)).symm

end CellRelabel

end TuraevViro.Excision

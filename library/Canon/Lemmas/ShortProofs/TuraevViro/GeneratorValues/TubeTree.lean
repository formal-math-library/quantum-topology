/-
The evaluation of a tube between two tree spheres of a union, on classes of graphs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeStep
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNet
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeAverage
import Canon.Lemmas.StringNet.ExtendedRebase
import Canon.Lemmas.StringNet.Weights

/-!
# Two tree spheres joined by a tube

The tube is inserted between two classes of graphs on tree spheres and the two loops are merged.
When the mate of the first tree at the tube is a morphism of the centre, the evaluation is the
dimension of the category times the evaluation on the second tree with that morphism at the leaf
of the tube.

## Main results

* `evalTree_tube`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F D' V' E' F' D'' V'' E'' F'' : Type t}
  [Finite D₁] [Finite D₂] [Finite D] [Finite D'] [Finite D'']
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {b₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}} {Y₁ : F₁ → Option (Center C)}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂}
  {b₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {bT : F₂ → D₂}
  {Y₂ : F₂ → Option (Center C)}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {ι₁ : CellEmbedding M₁ o₁ b₁.1 M o base.1} {ι₂ : CellEmbedding M₂ o₂ b₂.1 M o base.1}
  {f g : F} {h : f ≠ g} {z₁ z₂ : DrinfeldCenter C}
  {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
  {base' baseB : F' → D'} {Y' : F' → Option (Center C)}
  {M'' : CombinatorialMapB D'' V'' E'' F''} {o'' : Orientation M''}
  {base'' baseR : F'' → D''} {Y'' : F'' → Option (Center C)}
  {ι : D' → D ⊕ Bool} {ι' : D'' → D'} {em : E' → E ⊕ PUnit.{t + 1}}
  {em' : E'' → E'} {g₁ : F'} {g₂ : F''} {d' : D'} {H₁ H₂ : List D'} {TP TQ : TreeShape}
  {a₂ : D₂} {f₁ : F₁} {f₂ : F₂}

variable [IsAlgClosed k] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

open Classical in
/-- **A tube between two tree spheres, evaluated.** -/
theorem evalTree_tube
    (hS₁ : IsTreeSphere M₁ b₁.1 (leftDualColours Y₁) f₁ (TreeShape.leaf TP))
    (hS₂ : IsTreeSphere M₂ bT (leftDualColours Y₂) f₂ TQ)
    (hl₂ : a₂ ∈ TQ.leaves (⇑(M₂.rot⁻¹ * M₂.flip)) (bT f₂)) (hb₂ : b₂.1 f₂ = a₂)
    (hbT : ∀ c, M₂.face (b₂.1 c) = M₂.face (bT c))
    (hbTY : ∀ c, leftDualColours Y₂ c ≠ none → b₂.1 c = bT c)
    (hU : CellEmbedding.IsUnion ι₁ ι₂) (hY₁ : ∀ c, Y₁ c = Y (ι₁.face c))
    (hY₂ : ∀ c, Y₂ c = Y (ι₂.face c))
    (hf₁ : ι₁.face (M₁.face (M₁.flip (b₁.1 f₁))) = f)
    (hg₂ : ι₂.face (M₂.face (M₂.flip a₂)) = g)
    (hf : Y f = some z₁) (hg : Y g = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
    (hM : HasMergedCell (tubeMap M base h) M' ι (tubeOrientation base o h) o'
      (tubeBase M base h).1 base' em g₁
      ((List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (TP.len 0)).map
          (fun x => Sum.inl (ι₁.dart x)) ++
        [Sum.inr false, Sum.inl (ι₂.dart (M₂.flip a₂)), Sum.inr true]))
    (hg₁ : leftDualColours Y' g₁ = none)
    (hY' : ∀ c, c ≠ g₁ → leftDualColours (tubeColours f g Y)
      ((tubeMap M base h).face (ι (base' c))) = leftDualColours Y' c)
    (hB : ∀ c, M'.face (base' c) = M'.face (baseB c))
    (hBY : ∀ c, leftDualColours Y' c ≠ none → base' c = baseB c)
    (hM' : HasMergedCell M' M'' ι' o' o'' baseB base'' em' g₂ (H₁ ++ H₂))
    (hg₂' : leftDualColours Y'' g₂ = none)
    (hY'' : ∀ c, c ≠ g₂ → leftDualColours Y' (M'.face (ι' (base'' c))) = leftDualColours Y'' c)
    (hd : ι d' = Sum.inl (ι₂.dart (M₂.flip a₂)))
    (hd' : baseB (M'.face d') = d') (hf' : baseB (M'.face (M'.flip d')) = M'.flip d')
    (hoff : baseB (M'.face (M'.flip d')) = base' (M'.face (M'.flip d')))
    (hwd' : walk M' d' = d' :: H₁) (hwf' : walk M' (M'.flip d') = M'.flip d' :: H₂)
    (hold' : ∀ c, c ≠ g₂ → M'.face (ι' (base'' c)) ≠ M'.face d')
    (hrange : M'.flip d' ∉ Set.range ι')
    (hbR : ∀ c, M''.face (base'' c) = M''.face (baseR c))
    (hbY : ∀ c, leftDualColours Y'' c ≠ none → base'' c = baseR c)
    (hR : ι (ι' (baseR g₂)) =
      if bT f₂ = a₂ then Sum.inr true else Sum.inl (ι₂.dart (bT f₂)))
    (hS : IsTreeSphere M'' baseR (leftDualColours Y'') g₂
      (TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂)))
    {z' : D₂ → Center C}
    (hz₀ : z' a₂ = TP.block (⇑(M₁.rot⁻¹ * M₁.flip))
      (fun i => treeColour (leftDualColours Y₁ (M₁.face (M₁.flip i))))
      ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)))
    (hz : ∀ y, y ≠ a₂ → z' y = treeColour (leftDualColours Y₂ (M₂.face (M₂.flip y))))
    (L₁ : extendedSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
        (leftDualColours (tubeColours f g Y)) →ₗ[k]
      extendedSpace k C M' o' base' (leftDualColours Y'))
    (hL₁ :
      let dt : D ⊕ Bool := Sum.inl (ι₁.dart (b₁.1 f₁))
      let WP : List (D ⊕ Bool) :=
        (List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (TP.len 0)).map
          fun x => Sum.inl (ι₁.dart x)
      let K₂ : List (D ⊕ Bool) :=
        [Sum.inr false, Sum.inl (ι₂.dart (M₂.flip a₂)), Sum.inr true]
      ∀ (X : E ⊕ PUnit.{t + 1} → C)
        (ψ : ∀ c, discSource (leftDualColours (tubeColours f g Y) c) ⟶
          boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X c)
        (p₁ : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
            ((tubeMap M base h).face dt) =
          listObj (leg (tubeMap M base h) (tubeOrientation base o h) X) (dt :: WP))
        (p₂ : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
            ((tubeMap M base h).face ((tubeMap M base h).flip dt)) =
          listObj (leg (tubeMap M base h) (tubeOrientation base o h) X)
            ((tubeMap M base h).flip dt :: K₂)),
        L₁ (extendedMk k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
            (leftDualColours (tubeColours f g Y)) X ψ) =
          extendedMk k M' o' base' (leftDualColours Y') (fun e => X (em e))
            (hM.vertices hg₁ hY' X
              ((hollowVertex (leftDualColours (tubeColours f g Y)) ψ
                  ((tubeMap M base h).face ((tubeMap M base h).flip dt)) ≫ eqToHom p₂) ≫
                contractLeg (legPairing (tubeOrientation base o h) X dt)
                    (hollowVertex (leftDualColours (tubeColours f g Y)) ψ
                      ((tubeMap M base h).face dt) ≫ eqToHom p₁) ▷
                  listObj (leg (tubeMap M base h) (tubeOrientation base o h) X) K₂ ≫
                (appIso (leg (tubeMap M base h) (tubeOrientation base o h) X) WP K₂).inv) ψ))
    (L₂ : extendedSpace k C M' o' baseB (leftDualColours Y') →ₗ[k]
      extendedSpace k C M'' o'' base'' (leftDualColours Y''))
    (hL₂ : ∀ (X : E' → C)
      (ψ : ∀ c, discSource (leftDualColours Y' c) ⟶ boundaryWord M' o' baseB X c)
      (pT : boundaryWord M' o' baseB X (M'.face d') = listObj (leg M' o' X) (d' :: H₁))
      (pQ : boundaryWord M' o' baseB X (M'.face (M'.flip d')) =
        listObj (leg M' o' X) (M'.flip d' :: H₂)),
      L₂ (extendedMk k M' o' baseB (leftDualColours Y') X ψ) =
        extendedMk k M'' o'' base'' (leftDualColours Y'') (fun e => X (em' e))
          (hM'.vertices hg₂' hY'' X
            ((hollowVertex (leftDualColours Y') ψ (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
              contractLeg (legPairing o' X d')
                  (hollowVertex (leftDualColours Y') ψ (M'.face d') ≫ eqToHom pT) ▷
                listObj (leg M' o' X) H₂ ≫
              (appIso (leg M' o' X) H₁ H₂).inv) ψ)) :
    ∃ hb : TQ.block (⇑(M₂.rot⁻¹ * M₂.flip)) z' (bT f₂) =
        treeBlock M'' baseR (leftDualColours Y'') g₂
          (TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂)),
      ∀ (x₁ : extendedSpace k C M₁ o₁ b₁.1 (leftDualColours Y₁))
        (x₂ : extendedSpace k C M₂ o₂ b₂.1 (leftDualColours Y₂))
        (m : (z₂ : Center C) ⟶ TP.block (⇑(M₁.rot⁻¹ * M₁.flip))
          (fun i => treeColour (leftDualColours Y₁ (M₁.face (M₁.flip i))))
          ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)))
        (_ : m.f = contractLeg π.f (evalTree k o₁ hS₁ x₁ ≫
          (eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
              ((hY₁ _).trans ((congrArg Y hf₁).trans hf)))) ≫
            (DrinfeldCenter.forget C).map (leafColourIso z₁).hom) ▷ _))
        (η : ∀ y, treeColour (leftDualColours Y₂ (M₂.face (M₂.flip y))) ⟶ z' y)
        (_ : (η a₂).f = eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₂
              ((hY₂ _).trans ((congrArg Y hg₂).trans hg)))) ≫
            (DrinfeldCenter.forget C).map (leafColourIso z₂).hom ≫ m.f ≫
              eqToHom (congrArg (·.1) hz₀.symm))
        (_ : ∀ y (hy : y ≠ a₂), (η y).f = eqToHom (congrArg (·.1) (hz y hy).symm)),
        evalTree k o'' hS (extendedRebase k o'' hbR hbY (L₂ (extendedRebase k o' hB hBY
            (L₁ (tubeNet o h Y k hf hg π r (netUnion hU (leftDualColours_part hY₁)
              (leftDualColours_part hY₂) k x₁ x₂)))))) =
          PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) •
            (evalTree k o₂ hS₂ (extendedRebase k o₂ hbT hbTY x₂) ≫
              (TreeShape.blockMap (⇑(M₂.rot⁻¹ * M₂.flip)) η TQ (bT f₂)).f ≫
              eqToHom (congrArg (·.1) hb)) := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  let j : (treeColour (leftDualColours Y₁ (M₁.face (M₁.flip (b₁.1 f₁))))).1 ⟶ z₁.1 :=
    eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
        ((hY₁ _).trans ((congrArg Y hf₁).trans hf)))) ≫
      (DrinfeldCenter.forget C).map (leafColourIso z₁).hom
  -- the mates on the second tree
  let vT : ∀ (X₂ : E₂ → C)
      (_ : ∀ c, discSource (leftDualColours Y₂ c) ⟶ boundaryWord M₂ o₂ b₂.1 X₂ c) y,
      leg M₂ o₂ X₂ y ⟶ (treeColour (leftDualColours Y₂ (M₂.face (M₂.flip y)))).1 :=
    fun X₂ ψ₂ y => leafMate M₂ o₂ bT (leftDualColours Y₂) X₂
      (fun c => discTurn M₂ (leg M₂ o₂ X₂) (hbT c) (leftDualColours Y₂ c) (hbTY c) (ψ₂ c)) y
  let vA : ∀ (X₂ : E₂ → C)
      (_ : ∀ c, discSource (leftDualColours Y₂ c) ⟶ boundaryWord M₂ o₂ b₂.1 X₂ c)
      (_ : C) (_ : 𝟙_ C ⟶ (treeBlock M₁ b₁.1 (leftDualColours Y₁) f₁ (TreeShape.leaf TP)).1) y,
      leg M₂ o₂ X₂ y ⟶ (z' y).1 :=
    fun X₂ ψ₂ κ e y => if hy : y = a₂ then eqToHom (congrArg (leg M₂ o₂ X₂) hy) ≫
        tubeMate κ (pairTo o₂ X₂ a₂ (M₂.flip a₂))
          (sideVertex k o₂ Y₂ X₂ ((hY₂ _).trans ((congrArg Y hg₂).trans hg)) (M₂.flip a₂)
            (ψ₂ (M₂.face (M₂.flip a₂))))
          (contractLeg π.f (e ≫ j ▷ _)) ≫
        eqToHom (congrArg (·.1) ((congrArg z' hy).trans hz₀).symm)
      else vT X₂ ψ₂ y ≫ eqToHom (congrArg (·.1) (hz y hy).symm)
  have hvA₀ : ∀ X₂ ψ₂ κ e, vA X₂ ψ₂ κ e a₂ = tubeMate κ (pairTo o₂ X₂ a₂ (M₂.flip a₂))
          (sideVertex k o₂ Y₂ X₂ ((hY₂ _).trans ((congrArg Y hg₂).trans hg)) (M₂.flip a₂)
            (ψ₂ (M₂.face (M₂.flip a₂))))
          (contractLeg π.f (e ≫ j ▷ _)) ≫
        eqToHom (congrArg (·.1) hz₀.symm) := fun X₂ ψ₂ κ e =>
    (dif_pos rfl).trans (Category.id_comp _)
  have hvA : ∀ X₂ ψ₂ κ e y (hy : y ≠ a₂),
      vA X₂ ψ₂ κ e y = vT X₂ ψ₂ y ≫ eqToHom (congrArg (·.1) (hz y hy).symm) :=
    fun X₂ ψ₂ κ e y hy => dif_neg hy
  have hstep := fun (X₁ : E₁ → C) ψ₁ (X₂ : E₂ → C) ψ₂ (κ : C) =>
    evalGraph_tubeParts k hS₁ hS₂ hl₂ hb₂ hbT hbTY hU hY₁ hY₂ hf₁ hg₂ hf hg π hM hg₁ hY' hB hBY
      hM' hg₂' hY'' hd hd' hf' hoff hwd' hwf' hold' hrange hbR hbY hR hS X₁ ψ₁ X₂ ψ₂ κ hz₀ hz
      (vA X₂ ψ₂ κ (evalGraph o₁ hS₁ X₁ ψ₁)) (fun y _ hy => hvA X₂ ψ₂ κ _ y hy)
      (hvA₀ X₂ ψ₂ κ _)
  obtain ⟨-, -, -, -, hb, -⟩ := hstep (fun _ => 𝟙_ C) (fun _ => 0) (fun _ => 𝟙_ C) (fun _ => 0)
    (𝟙_ C)
  refine ⟨hb, fun x₁ x₂ m hm η hη₀ hη => ?_⟩
  -- the value of one colour of the tube
  let G : ∀ (X₂ : E₂ → C)
      (_ : ∀ c, discSource (leftDualColours Y₂ c) ⟶ boundaryWord M₂ o₂ b₂.1 X₂ c)
      (_ : C) (_ : 𝟙_ C ⟶ (treeBlock M₁ b₁.1 (leftDualColours Y₁) f₁ (TreeShape.leaf TP)).1),
      𝟙_ C ⟶ (treeBlock M'' baseR (leftDualColours Y'') g₂
        (TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂))).1 :=
    fun X₂ ψ₂ κ e => eqToHom (congrArg discSource hS₂.ordinary).symm ≫
      discTurn M₂ (leg M₂ o₂ X₂) (hbT f₂) (leftDualColours Y₂ f₂) (hbTY f₂) (ψ₂ f₂) ≫
        eqToHom (congrArg (listObj (leg M₂ o₂ X₂)) hS₂.word_eq) ≫
          (TQ.value (⇑(M₂.rot⁻¹ * M₂.flip)) z' (vA X₂ ψ₂ κ e) (pairTo o₂ X₂) 0 (bT f₂)
            (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫ eqToHom (congrArg (·.1) hb)
  have hGlin : ∀ X₂ ψ₂ κ (a b : k) e e',
      G X₂ ψ₂ κ (a • e + b • e') = a • G X₂ ψ₂ κ e + b • G X₂ ψ₂ κ e' := by
    intro X₂ ψ₂ κ a b e e'
    have h₀ : vA X₂ ψ₂ κ (a • e + b • e') a₂ = a • vA X₂ ψ₂ κ e a₂ + b • vA X₂ ψ₂ κ e' a₂ := by
      have hq : (a • e + b • e') ≫ j ▷ _ = a • (e ≫ j ▷ _) + b • (e' ≫ j ▷ _) :=
        (Preadditive.add_comp _ _ _ _ _ _).trans
          (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
      simp only [hvA₀]
      refine ((congrArg (fun q => tubeMate κ _ _ q ≫ _) ((congrArg (contractLeg π.f) hq).trans
        ((contractLeg_add π.f _ _).trans (congrArg₂ (· + ·) (contractLeg_smul π.f a _)
          (contractLeg_smul π.f b _))))).trans
        (congrArg (· ≫ _) (tubeMate_linear _ _ _ a b _ _))).trans ?_
      exact (Preadditive.add_comp _ _ _ _ _ _).trans
        (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
    simp only [G]
    rw [TreeShape.value_linear (⇑(M₂.rot⁻¹ * M₂.flip)) z' (pairTo o₂ X₂) a b a₂
      (fun y hy => (hvA X₂ ψ₂ κ e y hy).trans (hvA X₂ ψ₂ κ _ y hy).symm)
      (fun y hy => (hvA X₂ ψ₂ κ e' y hy).trans (hvA X₂ ψ₂ κ _ y hy).symm) h₀ TQ 0 (bT f₂)
      hS₂.nodup_leaves hl₂ (G := 𝟙_ C) (𝟙 _)]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]
  -- the map on the second space
  suffices hext : evalTree k o'' hS ∘ₗ (extendedRebase k o'' hbR hbY).toLinearMap ∘ₗ L₂ ∘ₗ
      (extendedRebase k o' hB hBY).toLinearMap ∘ₗ L₁ ∘ₗ tubeNet o h Y k hf hg π r ∘ₗ
        netUnion hU (leftDualColours_part hY₁) (leftDualColours_part hY₂) k x₁ =
      PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) •
        (Linear.rightComp k (𝟙_ C)
          ((TreeShape.blockMap (⇑(M₂.rot⁻¹ * M₂.flip)) η TQ (bT f₂)).f ≫
            eqToHom (congrArg (·.1) hb)) ∘ₗ evalTree k o₂ hS₂ ∘ₗ
          (extendedRebase k o₂ hbT hbTY).toLinearMap) from LinearMap.congr_fun hext x₂
  refine extendedHom_ext fun X₂ ψ₂ => ?_
  -- linearity in the first space
  let Φ := evalTree k o'' hS ∘ₗ (extendedRebase k o'' hbR hbY).toLinearMap ∘ₗ L₂ ∘ₗ
    (extendedRebase k o' hB hBY).toLinearMap ∘ₗ L₁ ∘ₗ tubeNet o h Y k hf hg π r ∘ₗ
      (netUnion hU (leftDualColours_part hY₁) (leftDualColours_part hY₂) k).flip
        (extendedMk k M₂ o₂ b₂.1 (leftDualColours Y₂) X₂ ψ₂)
  let T : (𝟙_ C ⟶ (treeBlock M₁ b₁.1 (leftDualColours Y₁) f₁ (TreeShape.leaf TP)).1) →ₗ[k]
      (𝟙_ C ⟶ (treeBlock M'' baseR (leftDualColours Y'') g₂
        (TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂))).1) :=
    { toFun := fun e => ∑ κ : SimpleClass C, r.1 κ ^ 2 • G X₂ ψ₂ κ.out e
      map_add' := fun e e' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [← smul_add]
        have hadd := hGlin X₂ ψ₂ κ.out 1 1 e e'
        simp only [one_smul] at hadd
        exact congrArg (r.1 κ ^ 2 • ·) hadd
      map_smul' := fun a e => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [smul_comm]
        have hsmul := hGlin X₂ ψ₂ κ.out a 0 e e
        exact congrArg (r.1 κ ^ 2 • ·) ((congrArg (fun q => G X₂ ψ₂ κ.out q)
          ((congrArg (a • e + ·) (zero_smul k e)).trans (add_zero _))).symm.trans
          (hsmul.trans ((congrArg (_ + ·) (zero_smul k _)).trans (add_zero _)))) }
  have hΦ : Φ = T ∘ₗ evalTree k o₁ hS₁ := by
    refine extendedHom_ext fun X₁ ψ₁ => ?_
    simp only [Φ, T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    refine (congrArg (fun x => evalTree k o'' hS (extendedRebase k o'' hbR hbY
      (L₂ (extendedRebase k o' hB hBY (L₁ x)))))
        ((congrArg (tubeNet o h Y k hf hg π r) (netUnion_mk hU (leftDualColours_part hY₁)
          (leftDualColours_part hY₂) k X₁ X₂ ψ₁ ψ₂)).trans
          (tubeNet_mk o h Y k hf hg π r _ _))).trans ?_
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun κ _ => congrArg (r.1 κ ^ 2 • ·) ?_
    obtain ⟨p₁, p₂, pT, pQ, hb', hev⟩ := hstep X₁ ψ₁ X₂ ψ₂ κ.out
    refine (congrArg (fun x => evalTree k o'' hS (extendedRebase k o'' hbR hbY
      (L₂ (extendedRebase k o' hB hBY x)))) (hL₁ _ _ p₁ p₂)).trans ?_
    refine (congrArg (fun x => evalTree k o'' hS (extendedRebase k o'' hbR hbY (L₂ x)))
      (extendedRebase_mk k o' hB hBY _ _)).trans ?_
    refine (congrArg (fun x => evalTree k o'' hS (extendedRebase k o'' hbR hbY x))
      (hL₂ _ _ pT pQ)).trans ?_
    refine ((congrArg (evalTree k o'' hS) (extendedRebase_mk k o'' hbR hbY _ _)).trans
      (evalTree_mk k o'' hS _ _)).trans (hev.trans ?_)
    exact congrArg (G X₂ ψ₂ κ.out) (evalTree_mk k o₁ hS₁ X₁ ψ₁).symm
  refine (LinearMap.congr_fun hΦ x₁).trans ?_
  -- the mate of the first tree is a morphism of the centre
  have hGm : ∀ κ : C, G X₂ ψ₂ κ (evalTree k o₁ hS₁ x₁) = PivotalCategoryB.scalarDim k κ •
      (evalTree k o₂ hS₂ (extendedRebase k o₂ hbT hbTY
          (extendedMk k M₂ o₂ b₂.1 (leftDualColours Y₂) X₂ ψ₂)) ≫
        (TreeShape.blockMap (⇑(M₂.rot⁻¹ * M₂.flip)) η TQ (bT f₂)).f ≫
          eqToHom (congrArg (·.1) hb)) := by
    intro κ
    have hd₂ : b₂.1 (M₂.face (M₂.flip a₂)) = bT (M₂.face (M₂.flip a₂)) := hbTY _ (by
      simp [leftDualColours, (hY₂ _).trans ((congrArg Y hg₂).trans hg)])
    have hmate : vA X₂ ψ₂ κ (evalTree k o₁ hS₁ x₁) a₂ =
        PivotalCategoryB.scalarDim k κ • (vT X₂ ψ₂ a₂ ≫ (η a₂).f) := by
      rw [hvA₀, show contractLeg π.f (evalTree k o₁ hS₁ x₁ ≫ j ▷ _) = m.f from hm.symm]
      erw [tubeMate_hom]
      rw [pivotalCoevaluation_comp_evaluation (IsFusion.unit_end (k := k) (C := C)),
        Linear.smul_comp, Category.id_comp, contractLeg_smul, Linear.smul_comp, Linear.smul_comp,
        contractLeg_sideVertex k o₂ Y₂ X₂ ((hY₂ _).trans ((congrArg Y hg₂).trans hg)) ψ₂, hη₀]
      refine congrArg (PivotalCategoryB.scalarDim k κ • ·) ?_
      refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg₂ (· ≫ ·) ?_ (Category.assoc _ _ _)))
      exact (leafMate_congr_side (ψ := ψ₂) (ψ₂ := fun c => discTurn M₂ (leg M₂ o₂ X₂) (hbT c)
        (leftDualColours Y₂ c) (hbTY c) (ψ₂ c)) a₂ hd₂
        (discTurn_of_side_eq (leg M₂ o₂ X₂) hd₂ (hbT _) _ (hbTY _) (ψ₂ _))).symm
    have hval : TQ.value (⇑(M₂.rot⁻¹ * M₂.flip)) z' (vA X₂ ψ₂ κ (evalTree k o₁ hS₁ x₁))
          (pairTo o₂ X₂) 0 (bT f₂) (G := 𝟙_ C) (𝟙 _) =
        PivotalCategoryB.scalarDim k κ •
          (TQ.value (⇑(M₂.rot⁻¹ * M₂.flip)) _ (vT X₂ ψ₂) (pairTo o₂ X₂) 0 (bT f₂)
              (G := 𝟙_ C) (𝟙 _) ≫
            (TreeShape.blockMap (⇑(M₂.rot⁻¹ * M₂.flip)) η TQ (bT f₂)).f ▷ 𝟙_ C) := by
      rw [← TreeShape.value_comp_leaves (s' := ⇑(M₂.rot⁻¹ * M₂.flip)) (z' := z')
        (e' := pairTo o₂ X₂) (vT X₂ ψ₂) η TQ 0 (bT f₂)
        (v' := fun y => vT X₂ ψ₂ y ≫ (η y).f) (fun _ _ => rfl) (G := 𝟙_ C) (𝟙 _)]
      refine (TreeShape.value_linear (⇑(M₂.rot⁻¹ * M₂.flip)) z' (pairTo o₂ X₂)
        (v₁ := fun y => vT X₂ ψ₂ y ≫ (η y).f) (v₂ := fun y => vT X₂ ψ₂ y ≫ (η y).f)
        (PivotalCategoryB.scalarDim k κ) 0 a₂
        (fun y hy => by rw [hvA _ _ _ _ y hy, hη y hy])
        (fun y hy => by rw [hvA _ _ _ _ y hy, hη y hy])
        (by rw [hmate]; simp) TQ 0 (bT f₂) hS₂.nodup_leaves hl₂ (G := 𝟙_ C) (𝟙 _)).trans ?_
      exact (congrArg (_ + ·) (zero_smul k _)).trans (add_zero _)
    simp only [G]
    rw [hval, (congrArg (evalTree k o₂ hS₂) (extendedRebase_mk k o₂ hbT hbTY X₂ ψ₂)).trans
      (evalTree_mk k o₂ hS₂ X₂ _)]
    simp only [evalGraph, wordValue, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      MonoidalCategory.rightUnitor_naturality, vT]
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe, Linear.rightComp_apply]
  simp only [hGm, smul_smul, ← Finset.sum_smul]
  refine congrArg (· • _) ?_
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun κ _ => by
    rw [sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 κ), sq]

end ShortProofs.TuraevViroExtended

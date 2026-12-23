/-
A tube between two tree spheres, evaluated in the centre.
-/
import Canon.Lemmas.DrinfeldCenter.Forget
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedAlgebra
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTree

/-!
# The bent value at the leaf of a tube

When the pairing of the tube is the evaluation of a colour moved along two morphisms, the
evaluation of two tree spheres joined by a tube is, in the centre, the dimension of the category
times the second value followed at the leaf of the tube by the mate of the first value under that
evaluation.

## Main results

* `exists_evalTree_tube_bent`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)
open TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- Morphisms before and inside a contraction under a pairing. -/
theorem comp_contractLeg_tensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A A' B B' W Z : C} (a : Z ⟶ A) (p : A ⟶ A') (b : B ⟶ B') (q : B' ⟶ W)
    (e : A' ⊗ W ⟶ 𝟙_ C) {P : C} (φ : 𝟙_ C ⟶ B ⊗ P) :
    a ≫ contractLeg ((p ⊗ₘ q) ≫ e) (φ ≫ b ▷ P) =
      contractLeg (((a ≫ p) ⊗ₘ (b ≫ q)) ≫ e) φ := by
  rw [contractLeg_comp_whiskerRight, comp_contractLeg]
  refine congrArg (contractLeg · φ) ?_
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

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
/-- **A tube between two tree spheres, evaluated in the centre.** -/
theorem exists_evalTree_tube_bent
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
              (appIso (leg M' o' X) H₁ H₂).inv) ψ))
    {x : DrinfeldCenter C} (i₂ : z₂ ⟶ (xᘁ : DrinfeldCenter C)) (i₁ : z₁ ⟶ x)
    (hπ : π = (i₂ ⊗ₘ i₁) ≫ ε_ x (xᘁ : DrinfeldCenter C)) :
    let w : D₂ → DrinfeldCenter C := fun y =>
      treeColour (leftDualColours Y₂ (M₂.face (M₂.flip y)))
    let B₁ : DrinfeldCenter C := TP.block (⇑(M₁.rot⁻¹ * M₁.flip))
      (fun i => treeColour (leftDualColours Y₁ (M₁.face (M₁.flip i))))
      ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁))
    let c₁ : DrinfeldCenter C :=
      treeColour (leftDualColours Y₁ (M₁.face (M₁.flip (b₁.1 f₁))))
    let z' : D₂ → DrinfeldCenter C := Function.update w a₂ B₁
    let BG : DrinfeldCenter C := treeBlock M'' baseR (leftDualColours Y'') g₂
      (TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂))
    ∃ hb : (TQ.block (⇑(M₂.rot⁻¹ * M₂.flip)) z' (bT f₂) : DrinfeldCenter C) =
        BG,
      ∀ (x₁ : extendedSpace k C M₁ o₁ b₁.1 (leftDualColours Y₁))
        (x₂ : extendedSpace k C M₂ o₂ b₂.1 (leftDualColours Y₂))
        (φ : 𝟙_ (DrinfeldCenter C) ⟶ c₁ ⊗ B₁),
        (DrinfeldCenter.forget C).map φ = evalTree k o₁ hS₁ x₁ →
        ∀ (f' : 𝟙_ (DrinfeldCenter C) ⟶ TQ.block (⇑(M₂.rot⁻¹ * M₂.flip)) w (bT f₂)),
        (DrinfeldCenter.forget C).map f' =
          evalTree k o₂ hS₂ (extendedRebase k o₂ hbT hbTY x₂) →
        ∃ η : ∀ y, w y ⟶ z' y,
          η a₂ = contractLeg (((eqToHom (treeColour_leftDualColours Y₂
                ((hY₂ _).trans ((congrArg Y hg₂).trans hg))) ≫ (leafColourIso z₂).hom ≫ i₂) ⊗ₘ
              (eqToHom (treeColour_leftDualColours Y₁
                ((hY₁ _).trans ((congrArg Y hf₁).trans hf))) ≫ (leafColourIso z₁).hom ≫ i₁)) ≫
            ε_ x (xᘁ : DrinfeldCenter C)) φ ≫ eqToHom (Function.update_self a₂ B₁ w).symm ∧
          (∀ y (hy : y ≠ a₂), η y = eqToHom (Function.update_of_ne hy B₁ w).symm) ∧
          evalTree k o'' hS (extendedRebase k o'' hbR hbY (L₂ (extendedRebase k o' hB hBY
              (L₁ (tubeNet o h Y k hf hg π r (netUnion hU (leftDualColours_part hY₁)
                (leftDualColours_part hY₂) k x₁ x₂)))))) =
            (DrinfeldCenter.forget C).map
              (PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) •
                (f' ≫ TreeShape.blockMap (⇑(M₂.rot⁻¹ * M₂.flip)) η TQ (bT f₂) ≫ eqToHom hb :
                  𝟙_ (DrinfeldCenter C) ⟶ BG)) := by
  intro w B₁ c₁ z' BG
  have hz₀ : z' a₂ = B₁ := Function.update_self ..
  have hz : ∀ y, y ≠ a₂ → z' y = w y := fun y hy => Function.update_of_ne hy ..
  obtain ⟨hb, hev⟩ := evalTree_tube k r hS₁ hS₂ hl₂ hb₂ hbT hbTY hU hY₁ hY₂ hf₁ hg₂ hf hg π hM
    hg₁ hY' hB hBY hM' hg₂' hY'' hd hd' hf' hoff hwd' hwf' hold' hrange hbR hbY hR hS (z' := z')
    hz₀ hz L₁ hL₁ L₂ hL₂
  refine ⟨hb, fun x₁ x₂ φ hφ f' hf'' => ?_⟩
  let b : c₁ ⟶ z₁ := eqToHom (treeColour_leftDualColours Y₁
    ((hY₁ _).trans ((congrArg Y hf₁).trans hf))) ≫ (leafColourIso z₁).hom
  let a : w a₂ ⟶ z₂ := eqToHom (treeColour_leftDualColours Y₂
    ((hY₂ _).trans ((congrArg Y hg₂).trans hg))) ≫ (leafColourIso z₂).hom
  let m : (z₂ : DrinfeldCenter C) ⟶ B₁ := contractLeg π (φ ≫ b ▷ B₁)
  let η : ∀ y, w y ⟶ z' y := fun y => if hy : y = a₂ then
      eqToHom (congrArg w hy) ≫ (a ≫ m) ≫ eqToHom ((congrArg z' hy).trans hz₀).symm
    else eqToHom (hz y hy).symm
  have hη₀ : η a₂ = (a ≫ m) ≫ eqToHom hz₀.symm := (dif_pos rfl).trans (Category.id_comp _)
  have hη : ∀ y (hy : y ≠ a₂), η y = eqToHom (hz y hy).symm := fun y hy => dif_neg hy
  refine ⟨η, ?_, hη, ?_⟩
  · rw [hη₀]
    refine congrArg (fun q => q ≫ eqToHom hz₀.symm) ?_
    simp only [m, hπ]
    refine (comp_contractLeg_tensorHom a i₂ b i₁ _ φ).trans (congrArg (contractLeg · φ) ?_)
    exact congrArg₂ (fun p q => (p ⊗ₘ q) ≫ _) (Category.assoc _ _ _) (Category.assoc _ _ _)
  · have hm : m.f = contractLeg π.f (evalTree k o₁ hS₁ x₁ ≫
        (eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
            ((hY₁ _).trans ((congrArg Y hf₁).trans hf)))) ≫
          (DrinfeldCenter.forget C).map (leafColourIso z₁).hom) ▷ _) := by
      rw [← hφ]
      refine (forget_map_contractLeg π (φ ≫ b ▷ B₁)).trans (congrArg (contractLeg π.f) ?_)
      rw [Functor.map_comp, DrinfeldCenter.forget_map_whiskerRight]
      refine congrArg (fun q => _ ≫ q ▷ _) ?_
      exact (Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (eqToHom_map _ _))
    refine (hev x₁ x₂ m hm η ?_ fun y hy => ?_).trans ?_
    · rw [hη₀]
      show (DrinfeldCenter.forget C).map ((a ≫ m) ≫ eqToHom hz₀.symm) = _
      let F := DrinfeldCenter.forget C
      refine (F.map_comp _ _).trans ((congrArg₂ (· ≫ ·) ((F.map_comp a m).trans
        (congrArg (· ≫ F.map m) ((F.map_comp _ _).trans (congrArg (· ≫ _) (eqToHom_map F _)))))
        (eqToHom_map F _)).trans ?_)
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
    · rw [hη y hy]
      exact eqToHom_map (DrinfeldCenter.forget C) _
    · show _ = PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) •
        (DrinfeldCenter.forget C).map f' ≫
          (TreeShape.blockMap (⇑(M₂.rot⁻¹ * M₂.flip)) η TQ (bT f₂)).f ≫
            (DrinfeldCenter.forget C).map (eqToHom hb)
      rw [hf'']
      exact congrArg (_ • ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (eqToHom_map (DrinfeldCenter.forget C) hb).symm))

end ShortProofs.TuraevViroExtended

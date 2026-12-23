/-
The evaluation of a coloured graph with a tube between two tree spheres of a union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeGraph
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeSides
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeSteps

/-!
# A coloured graph of a union with a tube

A coloured graph on each of two tree spheres and a colour of the new edge give a graph on the
decomposition with the tube.  After the two loops are merged its evaluation is the value of the
second tree with the mate at the tube of the evaluation of the first one at the leaf.

## Main results

* `evalGraph_tubeParts`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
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

open Classical in
/-- **A coloured graph of a union with a tube, evaluated.** -/
theorem evalGraph_tubeParts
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
    (X₁ : E₁ → C) (ψ₁ : ∀ c, discSource (leftDualColours Y₁ c) ⟶ boundaryWord M₁ o₁ b₁.1 X₁ c)
    (X₂ : E₂ → C) (ψ₂ : ∀ c, discSource (leftDualColours Y₂ c) ⟶ boundaryWord M₂ o₂ b₂.1 X₂ c)
    (κ : C) {z' : D₂ → Center C}
    (hz₀ : z' a₂ = TP.block (⇑(M₁.rot⁻¹ * M₁.flip))
      (fun i => treeColour (leftDualColours Y₁ (M₁.face (M₁.flip i))))
      ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)))
    (hz : ∀ y, y ≠ a₂ → z' y = treeColour (leftDualColours Y₂ (M₂.face (M₂.flip y))))
    (v' : ∀ y, leg M₂ o₂ X₂ y ⟶ (z' y).1)
    (hv : ∀ y ∈ TQ.leaves (⇑(M₂.rot⁻¹ * M₂.flip)) (bT f₂), ∀ hy : y ≠ a₂,
      v' y = leafMate M₂ o₂ bT (leftDualColours Y₂) X₂
        (fun c => discTurn M₂ (leg M₂ o₂ X₂) (hbT c) (leftDualColours Y₂ c) (hbTY c) (ψ₂ c)) y ≫
          eqToHom (congrArg (·.1) (hz y hy).symm))
    (hva : v' a₂ = tubeMate κ (pairTo o₂ X₂ a₂ (M₂.flip a₂))
        (sideVertex k o₂ Y₂ X₂ ((hY₂ _).trans ((congrArg Y hg₂).trans hg)) (M₂.flip a₂)
          (ψ₂ (M₂.face (M₂.flip a₂))))
        (contractLeg π.f (evalGraph o₁ hS₁ X₁ ψ₁ ≫
          (eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
              ((hY₁ _).trans ((congrArg Y hf₁).trans hf)))) ≫
            (DrinfeldCenter.forget C).map (leafColourIso z₁).hom) ▷ _)) ≫
      eqToHom (congrArg (·.1) hz₀.symm)) :
    let Xt : E ⊕ PUnit.{t + 1} → C := Sum.elim (unionColour hU X₁ X₂) fun _ => κ
    let φ : ∀ c, discSource (leftDualColours Y c) ⟶
        boundaryWord M o base.1 (fun e => Xt (Sum.inl e)) c :=
      unionVertices hU (A := leg M o (unionColour hU X₁ X₂))
        (ι₁.leg_eq (unionColour_left hU X₁ X₂)) (ι₂.leg_eq (unionColour_right hU X₁ X₂))
        (leftDualColours_part hY₁) (leftDualColours_part hY₂) ψ₁ ψ₂
    let ψt := tubeVertices o h Y k hf hg π Xt φ
    let dt : D ⊕ Bool := Sum.inl (ι₁.dart (b₁.1 f₁))
    let WP : List (D ⊕ Bool) :=
      (List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (TP.len 0)).map
        fun x => Sum.inl (ι₁.dart x)
    let K₂ : List (D ⊕ Bool) :=
      [Sum.inr false, Sum.inl (ι₂.dart (M₂.flip a₂)), Sum.inr true]
    ∃ (p₁ : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
          ((tubeMap M base h).face dt) =
        listObj (leg (tubeMap M base h) (tubeOrientation base o h) Xt) (dt :: WP))
      (p₂ : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
          ((tubeMap M base h).face ((tubeMap M base h).flip dt)) =
        listObj (leg (tubeMap M base h) (tubeOrientation base o h) Xt)
          ((tubeMap M base h).flip dt :: K₂))
      (pT : boundaryWord M' o' baseB (fun e => Xt (em e)) (M'.face d') =
          listObj (leg M' o' fun e => Xt (em e)) (d' :: H₁))
      (pQ : boundaryWord M' o' baseB (fun e => Xt (em e)) (M'.face (M'.flip d')) =
          listObj (leg M' o' fun e => Xt (em e)) (M'.flip d' :: H₂))
      (hb : TQ.block (⇑(M₂.rot⁻¹ * M₂.flip)) z' (bT f₂) =
        treeBlock M'' baseR (leftDualColours Y'') g₂
          (TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂))),
      evalGraph o'' hS (fun e => Xt (em (em' e)))
          (fun c => discTurn M'' (leg M'' o'' fun e => Xt (em (em' e))) (hbR c)
            (leftDualColours Y'' c) (hbY c)
            (hM'.vertices hg₂' hY'' (fun e => Xt (em e))
              ((hollowVertex (leftDualColours Y') (fun c => discTurn M'
                  (leg M' o' fun e => Xt (em e)) (hB c) (leftDualColours Y' c) (hBY c)
                  (hM.vertices hg₁ hY' Xt
                    ((hollowVertex (leftDualColours (tubeColours f g Y)) ψt
                        ((tubeMap M base h).face ((tubeMap M base h).flip dt)) ≫ eqToHom p₂) ≫
                      contractLeg (legPairing (tubeOrientation base o h) Xt dt)
                          (hollowVertex (leftDualColours (tubeColours f g Y)) ψt
                            ((tubeMap M base h).face dt) ≫ eqToHom p₁) ▷
                        listObj (leg (tubeMap M base h) (tubeOrientation base o h) Xt) K₂ ≫
                      (appIso (leg (tubeMap M base h) (tubeOrientation base o h) Xt) WP K₂).inv)
                    ψt c)) (M'.face (M'.flip d')) ≫ eqToHom pQ) ≫
                contractLeg (legPairing o' (fun e => Xt (em e)) d')
                    (hollowVertex (leftDualColours Y') (fun c => discTurn M'
                      (leg M' o' fun e => Xt (em e)) (hB c) (leftDualColours Y' c) (hBY c)
                      (hM.vertices hg₁ hY' Xt
                        ((hollowVertex (leftDualColours (tubeColours f g Y)) ψt
                            ((tubeMap M base h).face ((tubeMap M base h).flip dt)) ≫
                              eqToHom p₂) ≫
                          contractLeg (legPairing (tubeOrientation base o h) Xt dt)
                              (hollowVertex (leftDualColours (tubeColours f g Y)) ψt
                                ((tubeMap M base h).face dt) ≫ eqToHom p₁) ▷
                            listObj (leg (tubeMap M base h) (tubeOrientation base o h) Xt) K₂ ≫
                          (appIso (leg (tubeMap M base h) (tubeOrientation base o h) Xt) WP
                            K₂).inv)
                        ψt c)) (M'.face d') ≫ eqToHom pT) ▷
                  listObj (leg M' o' fun e => Xt (em e)) H₂ ≫
                (appIso (leg M' o' fun e => Xt (em e)) H₁ H₂).inv)
              (fun c => discTurn M' (leg M' o' fun e => Xt (em e)) (hB c) (leftDualColours Y' c)
                (hBY c)
                (hM.vertices hg₁ hY' Xt
                  ((hollowVertex (leftDualColours (tubeColours f g Y)) ψt
                      ((tubeMap M base h).face ((tubeMap M base h).flip dt)) ≫ eqToHom p₂) ≫
                    contractLeg (legPairing (tubeOrientation base o h) Xt dt)
                        (hollowVertex (leftDualColours (tubeColours f g Y)) ψt
                          ((tubeMap M base h).face dt) ≫ eqToHom p₁) ▷
                      listObj (leg (tubeMap M base h) (tubeOrientation base o h) Xt) K₂ ≫
                    (appIso (leg (tubeMap M base h) (tubeOrientation base o h) Xt) WP K₂).inv)
                  ψt c)) c)) =
        eqToHom (congrArg discSource hS₂.ordinary).symm ≫
          discTurn M₂ (leg M₂ o₂ X₂) (hbT f₂) (leftDualColours Y₂ f₂) (hbTY f₂) (ψ₂ f₂) ≫
            eqToHom (congrArg (listObj (leg M₂ o₂ X₂)) hS₂.word_eq) ≫
              (TQ.value (⇑(M₂.rot⁻¹ * M₂.flip)) z' v' (pairTo o₂ X₂) 0 (bT f₂) (G := 𝟙_ C) (𝟙 _) ≫
                (ρ_ _).hom) ≫ eqToHom (congrArg (·.1) hb) := by
  intro Xt φ ψt dt WP K₂
  let j₁ : D₁ → D ⊕ Bool := fun x => Sum.inl (ι₁.dart x)
  let j₂ : D₂ → D ⊕ Bool := fun x => Sum.inl (ι₂.dart x)
  have hW₁ : walk M₁ (b₁.1 f₁) = (b₁.1 f₁) ::
      List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) ((⇑(M₁.rot⁻¹ * M₁.flip)) (b₁.1 f₁))
        (TP.len 0) := hS₁.word_eq
  have hXX₁ : ∀ e, X₁ e = Xt (Sum.inl (ι₁.edge e)) := unionColour_left hU X₁ X₂
  have hXX₂ : ∀ e, X₂ e = Xt (Sum.inl (ι₂.edge e)) := unionColour_right hU X₁ X₂
  have hφ₁ : ∀ c, φ (ι₁.face c) = partVertex ι₁ (ι₁.leg_eq (X := fun e => Xt (Sum.inl e)) hXX₁)
      (leftDualColours_part hY₁) c (ψ₁ c) :=
    unionVertices_left hU _ _ _ _ ψ₁ ψ₂
  have hφ₂ : ∀ c, φ (ι₂.face c) = partVertex ι₂ (ι₂.leg_eq (X := fun e => Xt (Sum.inl e)) hXX₂)
      (leftDualColours_part hY₂) c (ψ₂ c) :=
    unionVertices_right hU _ _ _ _ ψ₁ ψ₂
  -- the two parts are apart
  have hdisj : ∀ x y, ι₁.face x ≠ ι₂.face y := fun x y e =>
    absurd (hU.face.injective (a₁ := Sum.inl x) (a₂ := Sum.inr y) e) Sum.inl_ne_inr
  have hdart : ∀ x y, ι₁.dart x ≠ ι₂.dart y := fun x y e =>
    hdisj (M₁.face x) (M₂.face y) (by
      rw [← face_part_dart ι₁ b₁.2 base.2, ← face_part_dart ι₂ b₂.2 base.2, e])
  have hb₁f : M₁.face (b₁.1 f₁) = f₁ := b₁.2 f₁
  have hleaf₁ : (b₁.1 f₁) ∈ (TreeShape.leaf TP).leaves (⇑(M₁.rot⁻¹ * M₁.flip)) (b₁.1 f₁) :=
    List.mem_cons_self
  have hfa : ∀ x, M₁.face x = f₁ → ι₁.face (M₁.face x) ≠ f ∧ ι₁.face (M₁.face x) ≠ g := by
    intro x hx
    rw [hx, ← hf₁, ← hg₂]
    refine ⟨fun e => hS₁.face_flip_ne hleaf₁ ?_, fun e => hdisj _ _ e⟩
    exact (Sum.inl_injective (hU.face.injective (a₁ := Sum.inl f₁)
      (a₂ := Sum.inl (M₁.face (M₁.flip (b₁.1 f₁)))) e)).symm
  have hmem : a₂ ∈ walk M₂ (bT f₂) := by
    rw [hS₂.word_eq]
    exact TQ.mem_word_of_mem_leaves _ _ hl₂
  have hfa₂ : M₂.face a₂ = f₂ := ((mem_walk_iff M₂ _ _).1 hmem).trans (hS₂.face_base f₂)
  -- the tube
  have hi : walk M (base.1 f) = [M.flip (ι₁.dart (b₁.1 f₁))] := by
    rw [← hf₁, ← ι₁.walk_map, hS₁.disc (b₁.1 f₁) hleaf₁, List.map_singleton, ι₁.map_flip]
  have hd₂ : b₂.1 (M₂.face (M₂.flip a₂)) = bT (M₂.face (M₂.flip a₂)) := hbTY _ (by
    simp [leftDualColours, (hY₂ _).trans ((congrArg Y hg₂).trans hg)])
  have hj : walk M (base.1 g) = [ι₂.dart (M₂.flip a₂)] := by
    rw [← hg₂, ← ι₂.walk_map, hd₂, hS₂.disc a₂ hl₂, List.map_singleton]
  have hK₂ : ((tubeBase M base h).1 ⟨f, h⟩ = Sum.inl (M.flip (ι₁.dart (b₁.1 f₁)))) ∧
      walk (tubeMap M base h) ((tubeBase M base h).1 ⟨f, h⟩) =
        Sum.inl (M.flip (ι₁.dart (b₁.1 f₁))) :: K₂ := by
    refine ⟨?_, walk_tubeMap_single h hi hj⟩
    have := congrArg List.head? hi
    rw [TuraevViro.Excision.head?_walk] at this
    exact congrArg Sum.inl (Option.some.inj this)
  have hfd : (tubeMap M base h).face ((tubeMap M base h).flip dt) = ⟨f, h⟩ := by
    show (tubeMap M base h).face (Sum.inl (M.flip (ι₁.dart (b₁.1 f₁)))) = _
    rw [← hK₂.1]
    exact (tubeBase M base h).2 _
  have hYf : ι₁.face (M₁.face (b₁.1 f₁)) ≠ g := (hfa (b₁.1 f₁) hb₁f).2
  have hfd₁ : (tubeMap M base h).face dt = ⟨ι₁.face f₁, by rwa [hb₁f] at hYf⟩ := by
    refine (face_tubeMap_inl h (by rwa [face_part_dart ι₁ b₁.2 base.2])).trans (Subtype.ext ?_)
    exact (face_part_dart ι₁ b₁.2 base.2 _).trans (congrArg ι₁.face hb₁f)
  have hbd : (tubeBase M base h).1 ((tubeMap M base h).face dt) = dt := by
    rw [hfd₁]
    exact congrArg Sum.inl (ι₁.map_base f₁).symm
  have hwdt : walk (tubeMap M base h) dt = dt :: WP := by
    rw [show dt = Sum.inl (ι₁.dart (b₁.1 f₁)) from rfl, walk_tubeMap_inl h
      (by rw [face_part_dart ι₁ b₁.2 base.2]; exact (hfa (b₁.1 f₁) hb₁f).1)
      (by rw [face_part_dart ι₁ b₁.2 base.2]; exact (hfa (b₁.1 f₁) hb₁f).2),
      ← map_walk_part ι₁, hW₁,
      List.map_map]
    rfl
  have hKY : ∀ y ∈ WP ++ [Sum.inr false, j₂ (M₂.flip a₂), Sum.inr true],
      (leftDualColours (tubeColours f g Y)) ((tubeMap M base h).face y) = none := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · have hy' : y ∈ walk (tubeMap M base h) dt := hwdt ▸ List.mem_cons_of_mem _ hy
      rw [(mem_walk_iff (tubeMap M base h) _ _).1 hy',
        show dt = Sum.inl (ι₁.dart (b₁.1 f₁)) from rfl]
      rw [← colour_tubeMap_part ι₁ h Y hY₁ (hfa (b₁.1 f₁) hb₁f).1 (hfa (b₁.1 f₁) hb₁f).2, hb₁f]
      exact hS₁.ordinary
    · have hy' : y ∈ walk (tubeMap M base h) ((tubeBase M base h).1 ⟨f, h⟩) :=
        hK₂.2 ▸ List.mem_cons_of_mem _ hy
      rw [(mem_walk_iff (tubeMap M base h) _ _).1 hy', (tubeBase M base h).2]
      simp [leftDualColours, tubeColours]
      rfl
  have hnew : M'.face d' = g₁ := by
    have hm : ι d' ∈ (walk M' (base' g₁)).map ι := by
      rw [hM.walk_new, hd]
      simp
    obtain ⟨x, hx, hxd⟩ := List.mem_map.1 hm
    rw [← hM.injective hxd, (mem_walk_iff M' _ _).1 hx, hM.face_base]
  have hold : M'.face (M'.flip d') ≠ g₁ := by
    intro e
    have hm : M'.flip d' ∈ walk M' (base' g₁) :=
      (mem_walk_iff M' _ _).2 (e.trans (hM.face_base g₁).symm)
    have hm' := List.mem_map_of_mem (f := ι) hm
    rw [hM.walk_new, hM.flip_apply, hd] at hm'
    change Sum.inl (M.flip (ι₂.dart (M₂.flip a₂))) ∈ _ at hm'
    rw [← ι₂.map_flip, M₂.flip_flip, List.mem_append] at hm'
    rcases hm' with hm' | hm'
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 hm'
      exact hdart x a₂ (Sum.inl_injective hx)
    · simp [ι₂.dart_injective.eq_iff, (M₂.flip_ne a₂).symm] at hm'
  obtain ⟨hfd', σ, σ₂, P₁, P₂, hP, ha₁, ha₂, hσ, hWt, h₀, h₁, hσ₁, hlast, hσ₂, hm, hp, hgraft,
    hRt⟩ := exists_tubeSteps (C := C) (TP := TP) (TQ := TQ) hS₂ hl₂ hb₂ hU hf₁ hg₂ hM hM' hd hold
      hf' hoff hwd' hwf' hrange hR
  have hWP : WP = List.iterate σ (σ (Sum.inr true)) (TP.len 0) :=
    TreeShape.map_iterate (⇑(M₁.rot⁻¹ * M₁.flip)) σ j₁ hσ₁
  have hw : List.iterate σ₂ (j₂ (bT f₂)) (TQ.len 0) = P₁.map j₂ ++ j₂ a₂ :: P₂.map j₂ := by
    rw [← TreeShape.map_iterate (⇑(M₂.rot⁻¹ * M₂.flip)) σ₂ j₂ hσ₂, ← hS₂.word_eq, hP,
      List.map_append, List.map_cons]
  have hgraft' : @TreeShape.graft (D ⊕ Bool) (fun a b => Classical.propDecidable (a = b)) σ₂
      (j₂ a₂) TQ TP (j₂ (bT f₂)) = TQ.graft (⇑(M₂.rot⁻¹ * M₂.flip)) a₂ TP (bT f₂) := by
    rw [← hgraft]
    congr 1
  revert hS
  rw [← hgraft']
  intro hS
  -- the colours and the mates on the darts of the tube
  let At := leg (tubeMap M base h) (tubeOrientation base o h) Xt
  let zt : D ⊕ Bool → Center C := fun y =>
    treeColour (leftDualColours (tubeColours f g Y)
      ((tubeMap M base h).face ((tubeMap M base h).flip y)))
  let zq : D ⊕ Bool → Center C := fun y =>
    if y = j₂ a₂ then TP.block σ zt (σ (Sum.inr true)) else zt y
  have hzq₀ : zq (j₂ a₂) = TP.block σ zt (σ (Sum.inr true)) := if_pos rfl
  have hzq : ∀ y, y ≠ j₂ a₂ → zq y = zt y := fun y hy => if_neg hy
  let u₁ := sideVertex k o Y (fun e => Xt (Sum.inl e)) hf (M.flip (ι₁.dart (b₁.1 f₁))) (φ f)
  let vg := sideVertex k o Y (fun e => Xt (Sum.inl e)) hg (ι₂.dart (M₂.flip a₂)) (φ g)
  have p₁ : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
      ((tubeMap M base h).face dt) = listObj At (dt :: WP) := by
    unfold boundaryWord
    rw [hbd, hwdt]
  let φ₁ : 𝟙_ C ⟶ At dt ⊗ listObj At WP :=
    hollowVertex (leftDualColours (tubeColours f g Y)) ψt ((tubeMap M base h).face dt) ≫ eqToHom p₁
  let hmt : z₂.1 ⟶ (TP.block σ zt (σ (Sum.inr true))).1 := contractLeg π.f (φ₁ ≫
    (contractLeg (pairTo (tubeOrientation base o h) Xt dt ((tubeMap M base h).flip dt))
        (turnEquiv z₁.1 _ u₁) ⊗ₘ
      ((castIso At hWP).hom ≫ TP.value σ zt
        (leafMate (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (leftDualColours (tubeColours f g Y)) Xt ψt)
        (pairTo (tubeOrientation base o h) Xt) 0 (σ (Sum.inr true)) (G := 𝟙_ C) (𝟙 _) ≫
          (ρ_ _).hom)))
  let vq : ∀ y, At y ⟶ (zq y).1 := fun y =>
    if hy : y = j₂ a₂ then eqToHom (congrArg At hy) ≫
      tubeMate κ (pairTo (tubeOrientation base o h) Xt (j₂ a₂) (j₂ (M₂.flip a₂))) vg hmt ≫
        eqToHom (congrArg (fun y => (zq y).1) hy.symm ▸ congrArg (·.1) hzq₀.symm)
    else leafMate (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
      (leftDualColours (tubeColours f g Y)) Xt ψt y ≫ eqToHom (congrArg (·.1) (hzq y hy).symm)
  have p₂ : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
      ((tubeMap M base h).face ((tubeMap M base h).flip dt)) =
      listObj At ((tubeMap M base h).flip dt :: K₂) := by
    unfold boundaryWord
    rw [hfd, hK₂.2]
    rfl
  have hFa : ι₂.face (M₂.face a₂) ≠ f ∧ ι₂.face (M₂.face a₂) ≠ g := by
    rw [hfa₂, ← hg₂, ← hf₁]
    refine ⟨fun e => hdisj _ _ e.symm, fun e => hS₂.face_flip_ne hl₂ ?_⟩
    exact (Sum.inr_injective (hU.face.injective (a₁ := Sum.inr f₂)
      (a₂ := Sum.inr (M₂.face (M₂.flip a₂))) e)).symm
  have hQn : leftDualColours (tubeColours f g Y) ((tubeMap M base h).face (j₂ a₂)) = none := by
    rw [← colour_tubeMap_part ι₂ h Y hY₂ hFa.1 hFa.2, hfa₂]
    exact hS₂.ordinary
  have hl₂' : boundaryWord M₂ o₂ bT X₂ f₂ = listObj At (P₁.map j₂ ++ j₂ a₂ :: P₂.map j₂) :=
    listObj_eq_of_map (ι := j₂) (leg_tubeMap_part ι₂ h hXX₂)
      (by rw [hP, List.map_append, List.map_cons])
  let φQ : 𝟙_ C ⟶ listObj At (P₁.map j₂ ++ j₂ a₂ :: P₂.map j₂) :=
    eqToHom (congrArg discSource hS₂.ordinary).symm ≫
      discTurn M₂ (leg M₂ o₂ X₂) (hbT f₂) (leftDualColours Y₂ f₂) (hbTY f₂) (ψ₂ f₂) ≫
        eqToHom hl₂'
  have hWt' : walk (tubeMap M base h) (j₂ a₂) =
      j₂ a₂ :: (P₂.map j₂ ++ P₁.map j₂) := by
    rw [hWt, List.map_append]
  have p₃ : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
      ((tubeMap M base h).face (j₂ a₂)) = listObj At (j₂ a₂ :: P₂.map j₂ ++ P₁.map j₂) := by
    have hba : (tubeBase M base h).1 ((tubeMap M base h).face (j₂ a₂)) = j₂ a₂ := by
      rw [face_tubeMap_inl h (by rw [face_part_dart ι₂ b₂.2 base.2]; exact hFa.2)]
      show Sum.inl (base.1 (M.face (ι₂.dart a₂))) = _
      rw [face_part_dart ι₂ b₂.2 base.2, hfa₂, ← ι₂.map_base, hb₂]
    unfold boundaryWord
    rw [hba, hWt']
    rfl
  have hφQ : hollowVertex (leftDualColours (tubeColours f g Y)) ψt
      ((tubeMap M base h).face (j₂ a₂)) ≫ eqToHom p₃ =
      turnList At (P₁.map j₂) (j₂ a₂ :: P₂.map j₂) rfl rfl φQ := by
    have key : ∀ (c : {c : F // c ≠ g}) (hc : c = (tubeMap M base h).face (j₂ a₂))
        (p : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
          c = listObj At (j₂ a₂ :: P₂.map j₂ ++ P₁.map j₂)),
        hollowVertex (leftDualColours (tubeColours f g Y)) ψt c ≫ eqToHom p =
        hollowVertex (leftDualColours (tubeColours f g Y)) ψt ((tubeMap M base h).face (j₂ a₂)) ≫
          eqToHom p₃ := by
      rintro _ rfl p
      rfl
    have hcg : ι₂.face f₂ ≠ g := by rw [← hfa₂]; exact hFa.2
    have hc : (⟨ι₂.face f₂, hcg⟩ : {c : F // c ≠ g}) =
        (tubeMap M base h).face (j₂ a₂) := by
      rw [face_tubeMap_inl h (by rw [face_part_dart ι₂ b₂.2 base.2]; exact hFa.2)]
      exact Subtype.ext ((face_part_dart ι₂ b₂.2 base.2 a₂).trans (congrArg ι₂.face hfa₂)).symm
    have hwa : (walk M₂ (b₂.1 f₂)).map j₂ = j₂ a₂ :: P₂.map j₂ ++ P₁.map j₂ := by
      rw [hb₂, (TuraevViro.Excision.walk_eq_cons_of_split hP).2, List.map_cons, List.map_append]
      rfl
    have hf₂f : ι₂.face f₂ ≠ f := by rw [← hfa₂]; exact hFa.1
    refine (key _ hc (by rw [hc]; exact p₃)).symm.trans ?_
    set θ := eqToHom (congrArg discSource hS₂.ordinary).symm ≫ ψ₂ f₂ ≫
      eqToHom (listObj_eq_of_map (ι := j₂) (leg_tubeMap_part ι₂ h hXX₂) hwa)
    have hθ : ∀ (p : boundaryWord (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h).1 Xt ⟨ι₂.face f₂, hcg⟩ = listObj At (j₂ a₂ :: P₂.map j₂ ++ P₁.map j₂)),
        hollowVertex (leftDualColours (tubeColours f g Y)) ψt ⟨ι₂.face f₂, hcg⟩ ≫ eqToHom p =
          θ := by
      intro p
      refine (congrArg (· ≫ eqToHom p) (hollowVertex_of_eq ψt (f := ⟨ι₂.face f₂, hcg⟩) ?_)).trans ?_
      · simp [leftDualColours, tubeColours, hf₂f, ← hY₂]
        exact hS₂.ordinary
      show (_ ≫ tubeVertices o h Y k hf hg π Xt φ _) ≫ _ = _
      rw [tubeVertices_of_ne k o h Y hf hg π Xt φ (fun e => hf₂f (congrArg Subtype.val e)), hφ₂ f₂]
      simp [partVertex, θ]
      rfl
    have hT := TuraevViro.Excision.turnWalk_of_map (α := D ⊕ Bool) (emb := id) (A := At) (B := At)
      (ι₁ := j₂) (Sum.inl_injective.comp ι₂.dart_injective) (fun _ => rfl)
      (leg_tubeMap_part ι₂ h hXX₂) (hbT f₂) (L₁ := j₂ a₂ :: P₂.map j₂) (L₂ := P₁.map j₂)
      rfl rfl (by rw [hwa, List.map_id]) (by rw [hP, List.map_append, List.map_cons, List.map_id])
      θ (listObj_eq_of_map (ι := j₂) (leg_tubeMap_part ι₂ h hXX₂) hwa).symm hl₂'.symm
    have hq : φQ = turnList At (j₂ a₂ :: P₂.map j₂) (P₁.map j₂) rfl rfl θ := by
      show eqToHom _ ≫ discTurn M₂ (leg M₂ o₂ X₂) (hbT f₂) (leftDualColours Y₂ f₂) (hbTY f₂)
        (ψ₂ f₂) ≫ eqToHom hl₂' = _
      refine (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom hl₂')
        (discTurn_of_eq_none (y := leftDualColours Y₂ f₂) (leg M₂ o₂ X₂) (hbT f₂) hS₂.ordinary
          (hbTY f₂) (ψ₂ f₂))).trans ?_
      simp only [Category.assoc]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))).trans ((Category.id_comp _).trans ?_)
      have : eqToHom (discSource_eq_unit hS₂.ordinary).symm ≫ ψ₂ f₂ =
          θ ≫ eqToHom (listObj_eq_of_map (ι := j₂) (leg_tubeMap_part ι₂ h hXX₂) hwa).symm := by
        simp [θ]
        rfl
      refine (congrArg (fun m => turnWalk M₂ (leg M₂ o₂ X₂) (hbT f₂) m ≫ eqToHom hl₂') this).trans
        ((congrArg (· ≫ eqToHom hl₂') hT).trans ?_)
      simp
    have hinv := turnList_comp_turnList (A := At) (K := j₂ a₂ :: P₂.map j₂) (L := P₁.map j₂)
      (L' := P₁.map j₂) (𝟙 _) θ
    simp only [id_whiskerRight, Category.id_comp, Iso.hom_inv_id, Category.comp_id,
      MonoidalCategory.whiskerLeft_id] at hinv
    rw [hq]
    exact (hθ _).trans ((Category.comp_id θ).symm.trans hinv.symm)
  obtain ⟨pT, pQ, hbl, hev⟩ := evalGraph_tube (TP := TP) (TQ := TQ) (X := Xt)
    (Y := leftDualColours (tubeColours f g Y)) (σ₂ := σ₂) (iQ := j₂ (bT f₂))
    (a := j₂ a₂) (a' := j₂ (M₂.flip a₂)) (K := Sum.inr false) (K' := Sum.inr true)
    (d := dt) (WP := WP) (P₁ := P₁.map j₂) (P₂ := P₂.map j₂) (z₂ := z₂) (z₁ := z₁.1) (Xκ := κ)
    hM hg₁ hY' hB hBY hM' hg₂' hY'' hnew hold hd' hf' hoff hwd' hwf'
    (fun c hc => hnew ▸ hold' c hc) hbR hbY hS σ hσ ψt hd hfd' hWP hlast hKY hWt' hQn hw
    (fun hm => ha₁ (by
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact (Sum.inl_injective.comp ι₂.dart_injective) e ▸ hx))
    (fun hm => ha₂ (by
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact (Sum.inl_injective.comp ι₂.dart_injective) e ▸ hx))
    (by convert hRt) (tubeMap M base h).flip hm hp (fun y hy => by convert h₀ y hy)
    (by convert h₁) hzq₀ hzq vq
    (fun y _ hy => dif_neg hy) π.f u₁ vg rfl rfl
    (pairTo_flip (tubeOrientation base o h) Xt (Sum.inr false))
    φ₁ ((dif_pos rfl).trans (Category.id_comp _)) (φ := φQ) (p₃ := p₃) hφQ
  -- the colours on the second part
  have hone : ∀ y, M₂.face (M₂.flip y) = M₂.face (M₂.flip a₂) → y = a₂ := fun y hy => by
    have := (mem_walk_iff M₂ (b₂.1 (M₂.face (M₂.flip a₂))) (M₂.flip y)).2
      (hy.trans (b₂.2 _).symm)
    rw [hd₂, hS₂.disc a₂ hl₂, List.mem_singleton] at this
    exact M₂.flip.injective this
  have hoff₂ : ∀ y, y ≠ a₂ →
      ι₂.face (M₂.face (M₂.flip y)) ≠ f ∧ ι₂.face (M₂.face (M₂.flip y)) ≠ g := fun y hy =>
    ⟨fun e => hdisj _ _ (hf₁.trans e.symm), fun e => hy (hone y (Sum.inr_injective
      (hU.face.injective (a₁ := Sum.inr _) (a₂ := Sum.inr _) (e.trans hg₂.symm))))⟩
  have hone₁ : ∀ y, M₁.face (M₁.flip y) = M₁.face (M₁.flip (b₁.1 f₁)) → y = b₁.1 f₁ :=
    fun y hy => by
      have := (mem_walk_iff M₁ (b₁.1 (M₁.face (M₁.flip (b₁.1 f₁)))) (M₁.flip y)).2
        (hy.trans (b₁.2 _).symm)
      rw [hS₁.disc _ hleaf₁, List.mem_singleton] at this
      exact M₁.flip.injective this
  have hoff₁ : ∀ y ∈ TP.leaves (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)),
      ι₁.face (M₁.face (M₁.flip y)) ≠ f ∧ ι₁.face (M₁.face (M₁.flip y)) ≠ g := fun y hy =>
    ⟨fun e => by
      have hy' := hone₁ y (Sum.inl_injective (hU.face.injective (a₁ := Sum.inl _)
        (a₂ := Sum.inl _) (e.trans hf₁.symm)))
      have hm := TP.mem_word_of_mem_leaves _ _ hy
      rw [hy'] at hm
      have hn := nodup_walk M₁ (b₁.1 f₁)
      rw [hW₁] at hn
      exact (List.nodup_cons.1 hn).1 hm,
    fun e => hdisj _ _ (e.trans hg₂.symm)⟩
  have hzc : ∀ y, y ≠ a₂ →
      zt (j₂ y) = treeColour (leftDualColours Y₂ (M₂.face (M₂.flip y))) := fun y hy => by
    refine congrArg treeColour ?_
    rw [colour_tubeMap_part ι₂ h Y hY₂ (hoff₂ y hy).1 (hoff₂ y hy).2, ι₂.map_flip]
    rfl
  have hzc₁ : ∀ y ∈ TP.leaves (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)),
      treeColour (leftDualColours Y₁ (M₁.face (M₁.flip y))) = zt (j₁ y) := fun y hy => by
    refine congrArg treeColour ?_
    rw [colour_tubeMap_part ι₁ h Y hY₁ (hoff₁ y hy).1 (hoff₁ y hy).2, ι₁.map_flip]
    rfl
  have hB₁ : TP.block (⇑(M₁.rot⁻¹ * M₁.flip))
      (fun i => treeColour (leftDualColours Y₁ (M₁.face (M₁.flip i))))
      ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) = TP.block σ zt (σ (Sum.inr true)) :=
    (TreeShape.block_congr _ TP _ hzc₁).trans (TreeShape.block_map _ σ j₁ zt TP 0 hσ₁)
  have hzj : ∀ y, zq (j₂ y) = z' y := fun y => by
    by_cases hy : y = a₂
    · rw [hy, hzq₀, hz₀, hB₁]
    · rw [hzq _ fun e => hy (ι₂.dart_injective (Sum.inl_injective e)), hzc y hy, hz y hy]
  -- the mate of the first tree
  have hmeq : hmt = contractLeg π.f (evalGraph o₁ hS₁ X₁ ψ₁ ≫
      (eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
          ((hY₁ _).trans ((congrArg Y hf₁).trans hf)))) ≫
        (DrinfeldCenter.forget C).map (leafColourIso z₁).hom) ▷ _) ≫
      eqToHom (congrArg (·.1) hB₁) := by
    have hside : contractLeg (pairTo (tubeOrientation base o h) Xt dt
          ((tubeMap M base h).flip dt)) (turnEquiv z₁.1 _ u₁) =
        eqToHom (leg_tubeMap_part ι₁ h hXX₁ (b₁.1 f₁)).symm ≫
          leafMate M₁ o₁ b₁.1 (leftDualColours Y₁) X₁ ψ₁ (b₁.1 f₁) ≫
            eqToHom (congrArg (·.1) (treeColour_leftDualColours Y₁
              ((hY₁ _).trans ((congrArg Y hf₁).trans hf)))) ≫
              (DrinfeldCenter.forget C).map (leafColourIso z₁).hom :=
      contractLeg_sideVertex_part k Y ι₁ h hXX₁ hY₁ φ ψ₁ (hS₁.disc _ hleaf₁) hf₁ hf (hφ₁ _)
    -- the rest of the first tree
    have hA₁ := leg_tubeMap_part ι₁ h hXX₁
    let z₃ : D₁ → Center C := fun x => zt (j₁ x)
    have hb₃ : TP.block (⇑(M₁.rot⁻¹ * M₁.flip)) z₃ ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) =
        TP.block σ zt (σ (Sum.inr true)) := TreeShape.block_map _ σ j₁ zt TP 0 hσ₁
    let v₃ : ∀ x, leg M₁ o₁ X₁ x ⟶ (z₃ x).1 := fun x => eqToHom (hA₁ x) ≫
      leafMate (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
        (leftDualColours (tubeColours f g Y)) Xt ψt (j₁ x)
    have hvalT := TreeShape.value_transport (⇑(M₁.rot⁻¹ * M₁.flip)) σ j₁ TP hσ₁ hA₁
      (z := zt) (z' := z₃) (fun _ => rfl) (v := leafMate (tubeMap M base h)
        (tubeOrientation base o h) (tubeBase M base h).1 (leftDualColours (tubeColours f g Y))
        Xt ψt)
      (v' := v₃) (fun x _ => congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm)
      (e := pairTo (tubeOrientation base o h) Xt) (fun x l => pairTo_tubeMap_part ι₁ h hXX₁ x l)
      (listObj_eq_of_map (ι := j₁) hA₁ (TreeShape.map_iterate _ σ j₁ hσ₁)).symm hb₃
    have hblk : TP.block (⇑(M₁.rot⁻¹ * M₁.flip))
        (fun i => treeColour (leftDualColours Y₁ (M₁.face (M₁.flip i))))
        ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) =
        TP.block (⇑(M₁.rot⁻¹ * M₁.flip)) z₃ ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) :=
      TreeShape.block_congr _ TP _ hzc₁
    have hvalC := TreeShape.value_congr_colours (⇑(M₁.rot⁻¹ * M₁.flip))
      (v := leafMate M₁ o₁ b₁.1 (leftDualColours Y₁) X₁ ψ₁) (v' := v₃) (pairTo o₁ X₁) TP 0
      ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (fun x hx => ⟨hzc₁ x hx, by
        obtain ⟨q, hq⟩ := leafMate_tubeMap_part ι₁ h hXX₁ k Y hY₁ hf hg π φ ψ₁
          (hS₁.disc x (List.mem_cons_of_mem _ hx)) (hoff₁ x hx).1 (hoff₁ x hx).2 (hφ₁ _)
        rw [hq]
        simp [v₃, ψt, j₁]⟩) hblk (G := 𝟙_ C) (𝟙 _)
    have hwf : walk M₁ (b₁.1 f₁) = b₁.1 f₁ :: List.iterate (⇑(M₁.rot⁻¹ * M₁.flip))
        ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (TP.len 0) := hW₁
    -- the vertex of the first tree on the tube
    have hlT : listObj (leg M₁ o₁ X₁) (List.iterate (⇑(M₁.rot⁻¹ * M₁.flip))
        ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (TP.len 0)) = listObj At WP :=
      listObj_eq_of_map (ι := j₁) hA₁ rfl
    let φc : 𝟙_ C ⟶ leg M₁ o₁ X₁ (b₁.1 f₁) ⊗ listObj (leg M₁ o₁ X₁)
        (List.iterate (⇑(M₁.rot⁻¹ * M₁.flip)) ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (TP.len 0)) :=
      eqToHom (congrArg discSource hS₁.ordinary).symm ≫ ψ₁ f₁ ≫
        eqToHom (congrArg (listObj (leg M₁ o₁ X₁)) hwf)
    have hφc : φ₁ = φc ≫ (eqToHom (hA₁ (b₁.1 f₁)) ⊗ₘ eqToHom hlT) := by
      have key : ∀ (c : {c : F // c ≠ g}) (hc : c = ⟨ι₁.face f₁, by
            rw [← hb₁f]; exact (hfa _ hb₁f).2⟩)
          (p : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
            c = listObj At (dt :: WP)),
          hollowVertex (leftDualColours (tubeColours f g Y)) ψt c ≫ eqToHom p =
            φc ≫ (eqToHom (hA₁ (b₁.1 f₁)) ⊗ₘ eqToHom hlT) := by
        rintro _ rfl p
        have hff : ι₁.face f₁ ≠ f := by rw [← hb₁f]; exact (hfa _ hb₁f).1
        refine (congrArg (· ≫ eqToHom p) (hollowVertex_of_eq ψt ?_)).trans ?_
        · simp [leftDualColours, tubeColours, hff, ← hY₁]
          exact hS₁.ordinary
        show (_ ≫ tubeVertices o h Y k hf hg π Xt φ _) ≫ _ = _
        rw [tubeVertices_of_ne k o h Y hf hg π Xt φ (fun e => hff (congrArg Subtype.val e)),
          hφ₁ f₁]
        have hk : ∀ {P P' W W' Z : C} (a : P = P') (w : W = W') (q : Z = P ⊗ W)
            (r : Z = P' ⊗ W') (S : C) (φ : S ⟶ Z),
            φ ≫ eqToHom r = φ ≫ eqToHom q ≫ (eqToHom a ⊗ₘ eqToHom w) := by
          intro P P' W W' Z a w q r S φ
          subst a w q
          simp
        simp only [partVertex, φc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
        exact congrArg (_ ≫ ·) (hk _ _ _ _ _ (ψ₁ f₁))
      exact key _ hfd₁ p₁
    have hfinal : ∀ {P P' W W' Q Z Z₂ B B' : C} (p : P = P') (w : W = W') (wi : W' = W)
        (π₀ : Z₂ ⊗ Z ⟶ 𝟙_ C) (φ₀ : 𝟙_ C ⟶ P ⊗ W) (lm : P ⟶ Q) (jm : Q ⟶ Z) (val : W ⟶ B)
        (hBB : B = B'),
        contractLeg π₀ ((φ₀ ≫ (eqToHom p ⊗ₘ eqToHom w)) ≫
            ((eqToHom p.symm ≫ lm ≫ jm) ⊗ₘ (eqToHom wi ≫ val ≫ eqToHom hBB))) =
          contractLeg π₀ ((φ₀ ≫ (lm ⊗ₘ val)) ≫ jm ▷ B) ≫ eqToHom hBB := by
      intro P P' W W' Q Z Z₂ B B' p w wi π₀ φ₀ lm jm val hBB
      subst p w hBB
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [id_tensorHom_id, Category.comp_id, Category.assoc, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.comp_id]
    have hval : (castIso At hWP).hom ≫ TP.value σ zt
        (leafMate (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (leftDualColours (tubeColours f g Y)) Xt ψt)
        (pairTo (tubeOrientation base o h) Xt) 0 (σ (Sum.inr true)) (G := 𝟙_ C) (𝟙 _) ≫
          (ρ_ _).hom =
        eqToHom hlT.symm ≫
          (TP.value (⇑(M₁.rot⁻¹ * M₁.flip))
            (fun i => treeColour (leftDualColours Y₁ (M₁.face (M₁.flip i))))
            (leafMate M₁ o₁ b₁.1 (leftDualColours Y₁) X₁ ψ₁) (pairTo o₁ X₁) 0
            ((M₁.rot⁻¹ * M₁.flip) (b₁.1 f₁)) (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
            eqToHom (congrArg (·.1) hB₁) := by
      rw [hvalT, hvalC]
      have k : ∀ {W W₁ W' : C} {b b' b'' : Center C} (c : W' = W₁) (l : W₁ = W) (d : W' = W)
          (v : W ⟶ b.1 ⊗ 𝟙_ C) (hbb : b = b') (hb' : b' = b'') (hb'' : b = b''),
          eqToHom c ≫ eqToHom l ≫
              ((v ≫ eqToHom (congrArg (fun b : Center C => b.1 ⊗ 𝟙_ C) hbb)) ≫ (ρ_ b'.1).hom) ≫
              eqToHom (congrArg (·.1) hb') =
            eqToHom d ≫ (v ≫ (ρ_ b.1).hom) ≫ eqToHom (congrArg (·.1) hb'') := by
        intro W W₁ W' b b' b'' c l d v hbb hb' hb''
        subst hbb hb' c l
        simp
      exact k (congrArg (listObj At) hWP) _ hlT.symm _ hblk hb₃ hB₁
    show contractLeg π.f _ = _
    rw [hside, hφc, hval]
    refine (hfinal (hA₁ (b₁.1 f₁)) hlT hlT.symm π.f φc _ _ _ (congrArg (·.1) hB₁)).trans ?_
    refine congrArg (fun m => contractLeg π.f (m ≫ _) ≫ _) ?_
    have hk2 : ∀ {P W S : C} {b c : Center C} (p : S = P ⊗ W) (φ : 𝟙_ C ⟶ S) (lm : P ⟶ b.1)
        (val : W ⟶ c.1 ⊗ 𝟙_ C),
        (φ ≫ eqToHom p) ≫ (lm ⊗ₘ (val ≫ (ρ_ c.1).hom)) =
          φ ≫ eqToHom p ≫ ((lm ⊗ₘ val) ≫ (α_ b.1 c.1 (𝟙_ C)).inv) ≫ (ρ_ (b.1 ⊗ c.1)).hom := by
      intro P W S b c p φ lm val
      simp [MonoidalCategory.tensorHom_def]
    unfold evalGraph wordValue
    refine (congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans ((hk2 _ _ _ _).trans ?_)
    simp only [TreeShape.value, Category.assoc]
    exact congrArg (fun m => _ ≫ _ ≫ _ ≫ m) (Category.assoc _ _ _).symm
  have hvj : ∀ y ∈ TQ.leaves (⇑(M₂.rot⁻¹ * M₂.flip)) (bT f₂),
      v' y = eqToHom (leg_tubeMap_part ι₂ h hXX₂ y) ≫ vq (j₂ y) ≫
        eqToHom (congrArg (·.1) (hzj y)) := by
    intro y hy
    by_cases hya : y = a₂
    · rw [hya, hva]
      have hnat : ∀ {c : Center C} {A₂ A₂' S S' Q : C} {B B' Z : Center C} (p : A₂ = A₂')
          (p' : A₂' = A₂') (q : S = S') (hBB : B = B') (e₂ : A₂ ⊗ S ⟶ 𝟙_ C)
          (e₂' : A₂' ⊗ S' ⟶ 𝟙_ C)
          (_ : e₂ = eqToHom (congrArg₂ (fun P R : C => P ⊗ R) p q) ≫ e₂')
          (u : 𝟙_ C ⟶ c.1 ⊗ S) (u' : 𝟙_ C ⟶ c.1 ⊗ S') (_ : u' = u ≫ c.1 ◁ eqToHom q)
          (m : c.1 ⟶ B.1) (m' : c.1 ⟶ B'.1) (_ : m' = m ≫ eqToHom (congrArg (·.1) hBB))
          (r : B.1 = Z.1) (s : B'.1 = Q) (t : Q = Z.1),
          tubeMate κ e₂ u m ≫ eqToHom r =
            eqToHom p ≫ (eqToHom p' ≫ tubeMate κ e₂' u' m' ≫ eqToHom s) ≫ eqToHom t := by
        intro c A₂ A₂' S S' Q B B' Z p p' q hBB e₂ e₂' he u u' hu m m' hm r s t
        subst p q hBB he hu hm s
        simp
      rw [show vq (j₂ a₂) = _ from dif_pos rfl]
      exact hnat (leg_tubeMap_part ι₂ h hXX₂ a₂) rfl
        (leg_tubeMap_part ι₂ h hXX₂ (M₂.flip a₂)) hB₁ _ _
        (pairTo_tubeMap_part ι₂ h hXX₂ a₂ (M₂.flip a₂)) _ vg
        (sideVertex_part k Y ι₂ hXX₂ hY₂ φ ψ₂ (hd₂.symm ▸ hS₂.disc a₂ hl₂) hg₂
          ((hY₂ _).trans ((congrArg Y hg₂).trans hg)) hg (hφ₂ _))
        _ hmt hmeq _ _ _
    · have hy₂ : b₂.1 (M₂.face (M₂.flip y)) = bT (M₂.face (M₂.flip y)) := by
        have := (mem_walk_iff M₂ (bT (M₂.face (M₂.flip y))) (b₂.1 (M₂.face (M₂.flip y)))).2
          (hbT _)
        rw [hS₂.disc y hy, List.mem_singleton] at this
        have h₂ := congrArg List.head? (hS₂.disc y hy)
        rw [TuraevViro.Excision.head?_walk] at h₂
        exact this.trans (Option.some.inj h₂).symm
      obtain ⟨q, hq⟩ := leafMate_tubeMap_part ι₂ h hXX₂ k Y hY₂ hf hg π φ ψ₂
        (hy₂ ▸ hS₂.disc y hy) (hoff₂ y hya).1 (hoff₂ y hya).2 (hφ₂ _)
      refine (hv y hy hya).trans ((congrArg (· ≫ _) ((leafMate_congr_side (ψ := ψ₂) y hy₂
        (discTurn_of_side_eq (leg M₂ o₂ X₂) hy₂ (hbT _) _ (hbTY _) (ψ₂ _))).trans hq)).trans ?_)
      rw [show vq (j₂ y) = _ from dif_neg fun e => hya (ι₂.dart_injective (Sum.inl_injective e))]
      simp [ψt, j₂]
  have hbq : TQ.block (⇑(M₂.rot⁻¹ * M₂.flip)) z' (bT f₂) =
      TQ.block σ₂ zq (j₂ (bT f₂)) := by
    rw [← TreeShape.block_map (⇑(M₂.rot⁻¹ * M₂.flip)) σ₂ j₂ zq TQ 0 hσ₂]
    exact TreeShape.block_congr _ TQ _ fun y _ => (hzj y).symm
  have hvalue := TreeShape.value_transport (⇑(M₂.rot⁻¹ * M₂.flip)) σ₂ j₂ TQ hσ₂
    (leg_tubeMap_part ι₂ h hXX₂) hzj (v := vq) hvj
    (e := pairTo (tubeOrientation base o h) Xt) (fun x l => pairTo_tubeMap_part ι₂ h hXX₂ x l)
    (listObj_eq_of_map (ι := j₂) (leg_tubeMap_part ι₂ h hXX₂)
      (TreeShape.map_iterate _ σ₂ j₂ hσ₂)).symm hbq
  -- the vertex of the tube
  have hχ : hollowVertex (leftDualColours (tubeColours f g Y)) ψt
        ((tubeMap M base h).face ((tubeMap M base h).flip dt)) ≫ eqToHom p₂ =
      crossCup (z₂.2.β κ).inv (contractLeg π.f u₁) (η_ κ (κᘁ : C)) vg ≫
        At ((tubeMap M base h).flip dt) ◁ (eqToHom rfl ⊗ₘ
          At (j₂ (M₂.flip a₂)) ◁ (eqToHom rfl ≫ (ρ_ (At (Sum.inr true))).inv)) := by
    have key : ∀ (c : {c : F // c ≠ g}) (hc : c = ⟨f, h⟩)
        (p : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 Xt
          c = listObj At ((tubeMap M base h).flip dt :: K₂)),
        hollowVertex (leftDualColours (tubeColours f g Y)) ψt c ≫ eqToHom p =
          crossCup (z₂.2.β κ).inv (contractLeg π.f u₁) (η_ κ (κᘁ : C)) vg ≫
            leg M o (fun e => Xt (Sum.inl e)) (M.flip (ι₁.dart (b₁.1 f₁))) ◁ (κ ◁
              leg M o (fun e => Xt (Sum.inl e)) (ι₂.dart (M₂.flip a₂)) ◁
                (ρ_ (κᘁ : C)).inv) := by
      rintro _ rfl p
      exact hollowVertex_tubeVertices k o h Y hf hg π Xt hi hj φ p
    refine (key _ hfd p₂).trans (congrArg (_ ≫ ·) (congrArg (_ ◁ ·) ?_))
    exact ((congrArg₂ (fun a b => a ⊗ₘ At (j₂ (M₂.flip a₂)) ◁ b) (eqToHom_refl κ rfl)
      (Category.id_comp (ρ_ (κᘁ : C)).inv)).trans (id_tensorHom _ _)).symm
  refine ⟨p₁, p₂, pT, pQ, hbq.trans hbl, ?_⟩
  rw [hχ]
  refine Eq.trans hev ?_
  refine (congrArg (fun m => φQ ≫ _ ≫ m ≫ _) hvalue).trans ?_
  simp only [φQ, castIso, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

end ShortProofs.TuraevViroExtended

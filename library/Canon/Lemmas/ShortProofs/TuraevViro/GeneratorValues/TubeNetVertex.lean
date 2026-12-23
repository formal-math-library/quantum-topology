/-
A vertex of valency two off two discs erased under a tube, on coloured graphs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetErase

/-!
# A vertex erased under a tube

The vertex of a tube is natural in the legs of the two discs, also for morphisms that bundle
legs.  Hence the insertion of a tube commutes on coloured graphs with the erasure of a vertex of
valency two that is not the first vertex of one of the two discs; it may lie on their circles.

## Main results

* `tubeListIso_hom_blockMap`, `tubeMapWordIso_hom_blockMap`: bundling along the word of a tube.
* `tubeVertices_natural`: the vertex of the tube after morphisms on the legs of the two discs.
* `tubeNet_extendedEraseVertexNet`: the square commutes.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Bundling along two words joined by two single legs is bundling along each of the words. -/
theorem tubeListIso_hom_blockMap {L L' : Type t} {A : L → C} {B : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) {L₁ L₂ W : List L'} {i₁ i₂ : L'} {K₁ K₂ U : List L}
    {j₁ j₂ : L} (h₁ : s i₁ = [j₁]) (h₂ : s i₂ = [j₂]) (hK₁ : L₁.flatMap s = K₁)
    (hK₂ : L₂.flatMap s = K₂) (hW : W = L₁ ++ i₁ :: (L₂ ++ [i₂]))
    (hU : U = K₁ ++ j₁ :: (K₂ ++ [j₂])) (e : U = W.flatMap s) :
    (tubeListIso A hU).hom ≫ (castIso A e).hom ≫ Autonomous.blockMap s g W =
      (((castIso A hK₁.symm).hom ≫ Autonomous.blockMap s g L₁) ⊗ₘ
        (((ρ_ (A j₁)).inv ≫ (castIso A h₁.symm).hom ≫ g i₁) ⊗ₘ
          (((castIso A hK₂.symm).hom ≫ Autonomous.blockMap s g L₂) ⊗ₘ
            ((ρ_ (A j₂)).inv ≫ (castIso A h₂.symm).hom ≫ g i₂)))) ≫ (tubeListIso B hW).hom := by
  subst hK₁ hK₂ hW hU
  have happ : ∀ (l₁ l₂ : List L') (q : l₁.flatMap s ++ l₂.flatMap s = (l₁ ++ l₂).flatMap s),
      (appIso A (l₁.flatMap s) (l₂.flatMap s)).inv ≫ (castIso A q).hom ≫
          Autonomous.blockMap s g (l₁ ++ l₂) =
        (Autonomous.blockMap s g l₁ ⊗ₘ Autonomous.blockMap s g l₂) ≫ (appIso B l₁ l₂).inv := by
    intro l₁ l₂ q
    rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, ← blockMap_append s g l₁ l₂,
      ← Category.assoc (castIso A q).hom, castIso_hom_trans, castIso_refl, Iso.refl_hom,
      Category.id_comp, Iso.inv_hom_id_assoc]
  have hcons : ∀ (x : L') (l : List L') (y : L) (hx : s x = [y]) (V : List L)
      (q : y :: V = (x :: l).flatMap s) (q' : V = l.flatMap s),
      (castIso A q).hom ≫ Autonomous.blockMap s g (x :: l) =
        ((ρ_ (A y)).inv ≫ (castIso A hx.symm).hom ≫ g x) ⊗ₘ
          ((castIso A q').hom ≫ Autonomous.blockMap s g l) := by
    intro x l y hx V q q'
    subst q'
    rw [blockMap_cons_single s g x l hx, ← Category.assoc, castIso_hom_trans, castIso_refl,
      castIso_refl, Iso.refl_hom, Iso.refl_hom, Category.id_comp]
    exact congrArg (_ ⊗ₘ ·) (Category.id_comp _).symm
  have h₂' : [j₂] = [i₂].flatMap s := by simp [h₂]
  have hin : L₂.flatMap s ++ [j₂] = (L₂ ++ [i₂]).flatMap s := by simp [h₂]
  have hmid : j₁ :: (L₂.flatMap s ++ [j₂]) = (i₁ :: (L₂ ++ [i₂])).flatMap s := by simp [h₁, h₂]
  have hq : ∀ {P : List L} {X Y : List L} (q : X = Y),
      (appIso A P X).inv ≫ (castIso A (congrArg (P ++ ·) q)).hom =
        listObj A P ◁ (castIso A q).hom ≫ (appIso A P Y).inv := by
    rintro P X _ rfl
    simp
  simp only [tubeListIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, castIso_refl,
    Iso.refl_inv, Category.comp_id, Category.assoc]
  have outer : (appIso A (L₁.flatMap s) (j₁ :: (L₂.flatMap s ++ [j₂]))).inv ≫
      (castIso A e).hom ≫ Autonomous.blockMap s g (L₁ ++ i₁ :: (L₂ ++ [i₂])) =
      (Autonomous.blockMap s g L₁ ⊗ₘ
        ((castIso A hmid).hom ≫ Autonomous.blockMap s g (i₁ :: (L₂ ++ [i₂])))) ≫
          (appIso B L₁ (i₁ :: (L₂ ++ [i₂]))).inv := by
    rw [← whiskerLeft_comp_tensorHom, Category.assoc, ← happ L₁ _ List.flatMap_append.symm,
      ← reassoc_of% hq hmid, castIso_hom_trans_assoc]
  have inner : (appIso A (L₂.flatMap s) [j₂]).inv ≫ (castIso A hin).hom ≫
      Autonomous.blockMap s g (L₂ ++ [i₂]) =
      (Autonomous.blockMap s g L₂ ⊗ₘ
        ((castIso A h₂').hom ≫ Autonomous.blockMap s g [i₂])) ≫ (appIso B L₂ [i₂]).inv := by
    rw [← whiskerLeft_comp_tensorHom, Category.assoc, ← happ L₂ _ List.flatMap_append.symm,
      ← reassoc_of% hq h₂', castIso_hom_trans_assoc]
  rw [outer, hcons i₁ _ j₁ h₁ _ hmid hin]
  simp only [Iso.refl_hom, Category.id_comp]
  have last : (castIso A h₂').hom ≫ Autonomous.blockMap s g [i₂] =
      ((ρ_ (A j₂)).inv ≫ (castIso A h₂.symm).hom ≫ g i₂) ⊗ₘ 𝟙 (𝟙_ C) := by
    rw [hcons i₂ [] j₂ h₂ [] h₂' rfl, castIso_refl, Iso.refl_hom, Category.id_comp]
    rfl
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, Category.assoc]
  refine congrArg (· ≫ _) (congrArg (_ ⊗ₘ ·) (congrArg (_ ⊗ₘ ·) ?_))
  rw [inner, last, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  refine congrArg (· ≫ _) (congrArg (_ ⊗ₘ ·) ?_)
  rw [tensorHom_id, ← rightUnitor_inv_naturality]
  simp only [Category.assoc]

/-- Casts after each block are a cast after the bundling. -/
theorem blockMap_comp_eqToHom {L L' : Type t} {A : L → C} {B B' : L' → C} (s : L' → List L)
    (g : ∀ x, listObj A (s x) ⟶ B x) (hB : ∀ x, B x = B' x) :
    ∀ (l : List L') (b : listObj B l = listObj B' l),
      Autonomous.blockMap s g l ≫ eqToHom b =
        Autonomous.blockMap s (fun x => g x ≫ eqToHom (hB x)) l
  | [], b => Category.comp_id _
  | x :: l, b => by
    have hb : listObj B l = listObj B' l := listObj_congr fun y _ => hB y
    rw [blockMap_cons, blockMap_cons, Category.assoc, ← blockMap_comp_eqToHom s g hB l hb,
      eqToHom_tensorObj (hB x) hb, tensorHom_comp_tensorHom]

section Map

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {f g : F} {f' g' : F'}

/-- Bundling along the word of a tube. -/
theorem tubeMapWordIso_hom_blockMap (h : f ≠ g) (h' : f' ≠ g') {B : D ⊕ Bool → C}
    {B' : D' ⊕ Bool → C} (s : D' ⊕ Bool → List (D ⊕ Bool))
    (u : ∀ z, listObj B (s z) ⟶ B' z) (h₀ : s (Sum.inr false) = [Sum.inr false])
    (h₁ : s (Sum.inr true) = [Sum.inr true])
    (hKf : ((walk M' (base'.1 f')).map Sum.inl).flatMap s = (walk M (base.1 f)).map Sum.inl)
    (hKg : ((walk M' (base'.1 g')).map Sum.inl).flatMap s = (walk M (base.1 g)).map Sum.inl)
    (e : walk (tubeMap M base h) (Sum.inl (base.1 f)) =
      (walk (tubeMap M' base' h') (Sum.inl (base'.1 f'))).flatMap s)
    (a : listObj (fun d => B (Sum.inl d)) (walk M (base.1 f)) ⟶
      listObj (fun d => B' (Sum.inl d)) (walk M' (base'.1 f')))
    (b : listObj (fun d => B (Sum.inl d)) (walk M (base.1 g)) ⟶
      listObj (fun d => B' (Sum.inl d)) (walk M' (base'.1 g')))
    (ha : a ≫ eqToHom (listObj_eq_of_map (ι := Sum.inl) (fun _ => rfl) rfl) =
      eqToHom (listObj_eq_of_map (P := B) (ι := Sum.inl) (fun _ => rfl) rfl) ≫
        (castIso B hKf.symm).hom ≫ Autonomous.blockMap s u ((walk M' (base'.1 f')).map Sum.inl))
    (hb : b ≫ eqToHom (listObj_eq_of_map (ι := Sum.inl) (fun _ => rfl) rfl) =
      eqToHom (listObj_eq_of_map (P := B) (ι := Sum.inl) (fun _ => rfl) rfl) ≫
        (castIso B hKg.symm).hom ≫ Autonomous.blockMap s u ((walk M' (base'.1 g')).map Sum.inl)) :
    (tubeMapWordIso (M := M) (base := base) h B).hom ≫ (castIso B e).hom ≫
        Autonomous.blockMap s u (walk (tubeMap M' base' h') (Sum.inl (base'.1 f'))) =
      (a ⊗ₘ (((ρ_ _).inv ≫ (castIso B h₀.symm).hom ≫ u _) ⊗ₘ
          (b ⊗ₘ ((ρ_ _).inv ≫ (castIso B h₁.symm).hom ≫ u _)))) ≫
        (tubeMapWordIso (M := M') (base := base') h' B').hom := by
  simp only [tubeMapWordIso, Iso.trans_hom, tensorIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, eqToIso.hom, Category.assoc]
  rw [tubeListIso_hom_blockMap s u h₀ h₁ hKf hKg (walk_tubeMap M' base' h')
    (walk_tubeMap M base h) e, ← Category.assoc]
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id, ha, hb]

variable [RigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]

/-- The vertex colour of a disc after a morphism of its sides, at equal colours. -/
theorem stateVertex_comp_congr {y y' : Option (DrinfeldCenter C)} {z : Center C} (hy : y = some z)
    (hy' : y' = some z) {W W' : C} (φ : discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C)) ⟶ W)
    (a : W ⟶ W') (p : discSource (y'.map fun Z => (ᘁZ : DrinfeldCenter C)) =
      discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C))) :
    stateVertex k y' (eqToHom p ≫ φ ≫ a) ≫ eqToHom (congrArg (discWord · W') hy') =
      (stateVertex k y φ ≫ eqToHom (congrArg (discWord · W) hy)) ≫ z.1 ◁ a := by
  obtain rfl : y' = y := hy'.trans hy.symm
  rw [eqToHom_refl, Category.id_comp]
  exact stateVertex_comp_eqToHom k hy φ a

variable {o : Orientation M} {o' : Orientation M'} (h : f ≠ g) (h' : f' ≠ g')
  (Y : F → Option (Center C)) (Y' : F' → Option (Center C)) {z₁ z₂ : Center C}
  (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f' = some z₁) (hg' : Y' g' = some z₂)
  (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

/-- **The vertex of the tube after morphisms on the legs of the two discs.** -/
theorem tubeVertices_natural (X : E → C) (X' : E' → C) (c : C)
    (φ : ∀ x, discSource (leftDualColours Y x) ⟶ boundaryWord M o base.1 X x)
    (φ' : ∀ x, discSource (leftDualColours Y' x) ⟶ boundaryWord M' o' base'.1 X' x)
    {a : boundaryWord M o base.1 X f ⟶ boundaryWord M' o' base'.1 X' f'}
    {b : boundaryWord M o base.1 X g ⟶ boundaryWord M' o' base'.1 X' g'}
    {pf : discSource (leftDualColours Y' f') = discSource (leftDualColours Y f)}
    {pg : discSource (leftDualColours Y' g') = discSource (leftDualColours Y g)}
    (hφf : φ' f' = eqToHom pf ≫ φ f ≫ a) (hφg : φ' g' = eqToHom pg ≫ φ g ≫ b)
    (T : boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
        (Sum.elim X fun _ => c) ⟨f, h⟩ ⟶
      boundaryWord (tubeMap M' base' h') (tubeOrientation base' o' h') (tubeBase M' base' h').1
        (Sum.elim X' fun _ => c) ⟨f', h'⟩)
    (hT : (tubeWordIso o h (Sum.elim X fun _ => c)).hom ≫ T =
      (a ⊗ₘ (c ◁ (b ▷ (cᘁ : C)))) ≫ (tubeWordIso o' h' (Sum.elim X' fun _ => c)).hom) :
    tubeVertices o' h' Y' k hf' hg' π (Sum.elim X' fun _ => c) φ' ⟨f', h'⟩ =
      eqToHom ((discSource_tubeColours h' Y' rfl).trans (discSource_tubeColours h Y rfl).symm) ≫
        tubeVertices o h Y k hf hg π (Sum.elim X fun _ => c) φ ⟨f, h⟩ ≫ T := by
  simp only [tubeVertices, dif_pos, tubeVertex, Category.assoc, eqToHom_trans_assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (· ≫ _) (congrArg₂ (fun u v => circleVertex z₂ (contractLeg π.f u) v _)
    ((congrArg (fun x => stateVertex k (Y' f') x ≫ eqToHom _) hφf).trans
      (stateVertex_comp_congr k hf hf' (φ f) a pf))
    ((congrArg (fun x => stateVertex k (Y' g') x ≫ eqToHom _) hφg).trans
      (stateVertex_comp_congr k hg hg' (φ g) b pg)))).trans ?_
  refine (congrArg (fun u => circleVertex z₂ u _ _ ≫ _)
    (contractLeg_comp_whiskerLeft _ _ _)).trans ?_
  refine (congrArg (· ≫ _) (crossCup_natural_legs _ _ _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (circleVertex z₂ _ _ _ ≫ ·) ?_)
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hT.symm).trans
    (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (T ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
    ((Category.comp_id _).trans ?_)
  exact ((congrArg (· ≫ T) (eqToHom_refl _ _)).trans (Category.id_comp _)).symm

end Map

variable [RigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {f g : F} {f' g' : F'}
  {o : Orientation M} {o' : Orientation M'} (h : f ≠ g) (h' : f' ≠ g')
  (Y : F → Option (Center C)) (Y' : F' → Option (Center C))
  {z₁ z₂ : Center C} (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- **A vertex of valency two erased under the tube.** -/
theorem tubeNet_extendedEraseVertexNet (he : M.IsVertexErasure M' ι d)
    (hif : ι (base'.1 f') = base.1 f) (hig : ι (base'.1 g') = base.1 g)
    (hvf : M.vert d ≠ M.vert (base.1 f)) (hvg : M.vert d ≠ M.vert (base.1 g))
    (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f' = some z₁) (hg' : Y' g' = some z₂)
    (hι : ∀ x, o'.1 x = o.1 (ι x))
    (hιt : ∀ z, (tubeOrientation base' o' h').1 z =
      (tubeOrientation base o h).1 (Sum.map ι id z))
    (hbase : ∀ c, base.1 (M.face (ι (base'.1 c))) = ι (base'.1 c))
    (hbt : ∀ a, (tubeBase M base h).1
        ((tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 a))) =
      Sum.map ι id ((tubeBase M' base' h').1 a))
    (hY : ∀ c, leftDualColours Y (M.face (ι (base'.1 c))) = leftDualColours Y' c)
    (hYt : ∀ a, leftDualColours (tubeColours f g Y)
        ((tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 a))) =
      leftDualColours (tubeColours f' g' Y') a)
    (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    extendedEraseVertexNet k (isVertexErasure_tube he h h' hif hig hvf hvg) hιt hbt
        (tubeBase M' base' h').2 hYt (tubeNet o h Y k hf hg π r x) =
      tubeNet o' h' Y' k hf' hg' π r
        (extendedEraseVertexNet k he hι hbase base'.2 hY x) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hT := isVertexErasure_tube he h h' hif hig hvf hvg
  let L := extendedEraseVertexNet k hT hιt hbt (tubeBase M' base' h').2 hYt
  suffices key : L ∘ₗ tubeNet o h Y k hf hg π r = tubeNet o' h' Y' k hf' hg' π r ∘ₗ
      extendedEraseVertexNet k he hι hbase base'.2 hY from LinearMap.congr_fun key x
  refine extendedHom_ext fun X ψ => ?_
  refine (congrArg L (tubeNet_mk o h Y k hf hg π r X ψ)).trans ((map_sum L _ _).trans
    (Eq.trans ?_ ((congrArg (tubeNet o' h' Y' k hf' hg' π r)
      (extendedEraseVertexNet_mk k he hι hbase base'.2 hY X ψ)).trans
        (tubeNet_mk o' h' Y' k hf' hg' π r _ _)).symm))
  refine Finset.sum_congr rfl fun κ _ =>
    (map_smul L (r.1 κ ^ 2) _).trans (congrArg (r.1 κ ^ 2 • ·) ?_)
  refine (extendedEraseVertexNet_mk k hT hιt hbt (tubeBase M' base' h').2 hYt _ _).trans ?_
  have hd₀ : tubeRot M base f g (Sum.inl d) = Sum.inl (M.rot d) :=
    tubeRot_of_ne (fun e => hvf (congrArg M.vert e)) fun e => hvg (congrArg M.vert e)
  have hm : ∀ z, isMerged (tubeMap M base h) (Sum.map ι id) (Sum.inl d) (Sum.inl z) =
      isMerged M ι d z := fun z => by
    rw [Bool.eq_iff_iff, isMerged_eq_true_iff, isMerged_eq_true_iff]
    show (_ = _ ∨ _ = (tubeMap M base h).flip (tubeRot M base f g (Sum.inl d))) ↔ _
    rw [hd₀]
    exact or_congr Sum.inl_injective.eq_iff Sum.inl_injective.eq_iff
  have hnew : ∀ b, isMerged (tubeMap M base h) (Sum.map ι id) (Sum.inl d) (Sum.inr b) = false :=
    fun b => by
      rw [Bool.eq_false_iff]
      intro e
      rcases (isMerged_eq_true_iff _).1 e with e | e
      · exact Sum.inr_ne_inl e
      · change _ = (tubeMap M base h).flip (tubeRot M base f g (Sum.inl d)) at e
        rw [hd₀] at e
        exact Sum.inr_ne_inl e
  have hnext : ∀ z, isMerged M ι d z = true →
      ((tubeMap M base h).rot⁻¹ * (tubeMap M base h).flip) (Sum.inl (ι z)) =
        Sum.inl ((M.rot⁻¹ * M.flip) (ι z)) := fun z hz => by
    have hn := he.faceStep_notMem_range z ((isMerged_eq_true_iff z).1 hz)
    rw [tubeMap_step, tubeStep_inl M base h, if_neg fun e => hn ⟨_, hif.trans e.symm⟩,
      if_neg fun e => hn ⟨_, hig.trans e.symm⟩]
  have hcol : ∀ z, eraseVertexColour (tubeMap M base h) (Sum.map ι id) (Sum.inl d)
      (tubeOrientation base' o' h') (Sum.elim X fun _ => κ.out) ((tubeMap M' base' h').edge z) =
      Sum.elim (eraseVertexColour M ι d o' X) (fun _ => κ.out)
        ((tubeMap M' base' h').edge z) := by
    rintro (z | z)
    · exact eraseVertexColour_edge_congr hT he (hm z) rfl rfl fun hz => by
        show Sum.elim X _ ((tubeMap M base h).edge (((tubeMap M base h).rot⁻¹ *
          (tubeMap M base h).flip) (Sum.inl (ι z)))) = _
        rw [hnext z ((hm z).symm.trans hz)]
        rfl
    · rw [eraseVertexColour_edge_of_isMerged_eq_false hT _ (hnew z)]
      rfl
  have hX : eraseVertexColour (tubeMap M base h) (Sum.map ι id) (Sum.inl d)
      (tubeOrientation base' o' h') (Sum.elim X fun _ => κ.out) =
      Sum.elim (eraseVertexColour M ι d o' X) fun _ => κ.out := funext fun e => by
    obtain ⟨z, rfl⟩ := (tubeMap M' base' h').edge_surjective e
    exact hcol z
  refine extendedMk_eq_extendedMk_of_eqToHom k _ hX _ _ fun a q => ?_
  let sM := fun z => sides M (isMerged M ι d z) (ι z)
  let sT := fun z => sides (tubeMap M base h)
    (isMerged (tubeMap M base h) (Sum.map ι id) (Sum.inl d) z) (Sum.map ι id z)
  let B := leg (tubeMap M base h) (tubeOrientation base o h) (Sum.elim X fun _ => κ.out)
  let B' := leg (tubeMap M' base' h') (tubeOrientation base' o' h')
    (Sum.elim (eraseVertexColour M ι d o' X) fun _ => κ.out)
  have hB : ∀ z, leg (tubeMap M' base' h') (tubeOrientation base' o' h')
      (eraseVertexColour (tubeMap M base h) (Sum.map ι id) (Sum.inl d)
        (tubeOrientation base' o' h') (Sum.elim X fun _ => κ.out)) z = B' z := fun z =>
    congrArg (signed _) (hcol z)
  let u := fun z => (legIso hT hιt (Sum.elim X fun _ => κ.out) z).hom ≫ eqToHom (hB z)
  have hs : ∀ z, (sM z).map Sum.inl = sT (Sum.inl z) := fun z => by
    show _ = sides (tubeMap M base h) _ (Sum.inl (ι z))
    rw [hm]
    cases hz : isMerged M ι d z with
    | false => simp [sM, hz, sides]
    | true =>
      simp only [sM, hz, sides, List.map_cons, List.map_nil, hnext z hz]
  have hbm : ∀ (l : List D')
      (p : listObj (leg M o X) (l.flatMap sM) = listObj B ((l.map Sum.inl).flatMap sT))
      (p' : listObj (leg M' o' (eraseVertexColour M ι d o' X)) l = listObj B' (l.map Sum.inl)),
      Autonomous.blockMap sM (fun z => (legIso he hι X z).hom) l ≫ eqToHom p' =
        eqToHom p ≫ Autonomous.blockMap sT u (l.map Sum.inl) :=
    blockMap_eqToHom_map Sum.inl Sum.inl (fun _ => rfl) (fun _ => rfl) hs _ u fun z => by
      have h1 := legIso_congr he hT hι hιt (X := X) (Z := Sum.elim X fun _ => κ.out)
        (x := z) (y := Sum.inl z) (hm z).symm rfl rfl (fun hz => by
          show _ = Sum.elim X _ ((tubeMap M base h).edge (((tubeMap M base h).rot⁻¹ *
            (tubeMap M base h).flip) (Sum.inl (ι z))))
          rw [hnext z hz]
          rfl) (listObj_eq_of_map (P' := leg M o X) (P := B) (ι := Sum.inl) (fun _ => rfl) (hs z))
        (congrArg (signed _) (hcol (Sum.inl z)).symm)
      refine Eq.trans ?_ ((congrArg (· ≫ eqToHom (hB (Sum.inl z))) h1).trans (Category.assoc _ _ _))
      exact (congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm
  by_cases ha : a = ⟨f', h'⟩
  · subst ha
    have hflat : ∀ (c : F) (c' : F'), ι (base'.1 c') = base.1 c →
        walk M (base.1 c) = (walk M' (base'.1 c')).flatMap sM := fun c c' hcc =>
      (congrArg (walk M) hcc.symm).trans (walk_eq_flatMap_sides he (base'.1 c'))
    have hK : ∀ (c : F) (c' : F'), ι (base'.1 c') = base.1 c →
        ((walk M' (base'.1 c')).map Sum.inl).flatMap sT = (walk M (base.1 c)).map Sum.inl :=
      fun c c' hcc => by
        rw [hflat c c' hcc, List.map_flatMap, List.flatMap_map]
        exact congrArg (fun s => List.flatMap s _) (funext fun z => (hs z).symm)
    have h₀ : ∀ b, sT (Sum.inr b) = [Sum.inr b] := fun b => by simp [sT, hnew b, sides]
    have eW : walk (tubeMap M base h) (Sum.inl (base.1 f)) =
        (walk (tubeMap M' base' h') (Sum.inl (base'.1 f'))).flatMap sT :=
      (congrArg (fun z => walk (tubeMap M base h) (Sum.inl z)) hif.symm).trans
        (walk_eq_flatMap_sides hT (Sum.inl (base'.1 f')))
    have hsingle : ∀ b, ∃ e : B (Sum.inr b) = B' (Sum.inr b),
        (ρ_ _).inv ≫ (castIso B (h₀ b).symm).hom ≫ u (Sum.inr b) = eqToHom e := fun b => by
      obtain ⟨hs', e, hl⟩ := legIso_single (o := tubeOrientation base o h)
        (X := Sum.elim X fun _ => κ.out) hT hιt (hnew b)
      refine ⟨e.trans (hB _), ?_⟩
      refine Eq.trans ?_ ((congrArg (· ≫ eqToHom (hB _)) hl).trans (eqToHom_trans e (hB _)))
      simp only [u, Category.assoc]
      rfl
    have hpart : ∀ (c : F) (c' : F') (hcc : ι (base'.1 c') = base.1 c),
        ∃ (p : discSource (leftDualColours Y' c') = discSource (leftDualColours Y c))
          (a : boundaryWord M o base.1 X c ⟶
            boundaryWord M' o' base'.1 (eraseVertexColour M ι d o' X) c'),
          restrictVertices hY ψ c' ≫ (wordIso he hι hbase X c').hom = eqToHom p ≫ ψ c ≫ a ∧
          a ≫ eqToHom (listObj_eq_of_map (P := B') (ι := Sum.inl) (fun _ => rfl) rfl) =
            eqToHom (listObj_eq_of_map (P := B) (ι := Sum.inl) (fun _ => rfl) rfl) ≫
              (castIso B (hK c c' hcc).symm).hom ≫
                Autonomous.blockMap sT u ((walk M' (base'.1 c')).map Sum.inl) := by
      intro c c' hcc
      have hface : M.face (ι (base'.1 c')) = c := (congrArg M.face hcc).trans (base.2 c)
      refine ⟨(congrArg discSource (hY c')).symm.trans
          (congrArg (fun x => discSource (leftDualColours Y x)) hface),
        eqToHom (congrArg (boundaryWord M o base.1 X) hface.symm) ≫
        (wordIso he hι hbase X c').hom, ?_, ?_⟩
      · simp only [restrictVertices]
        rw [vertex_congr ψ hface]
        simp only [Category.assoc, eqToHom_trans_assoc]
      · simp only [wordIso, Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom, Category.assoc,
          eqToHom_trans_assoc]
        exact (congrArg (eqToHom _ ≫ ·) (hbm (walk M' (base'.1 c'))
          (listObj_eq_of_map (P' := leg M o X) (P := B) (ι := Sum.inl) (fun _ => rfl) (by
            rw [List.map_flatMap, List.flatMap_map]
            exact congrArg (fun s => List.flatMap s _) (funext hs))) _)).trans
          (eqToHom_trans_assoc _ _ _)
    obtain ⟨pf, af, hφf, haf⟩ := hpart f f' hif
    obtain ⟨pg, ag, hφg, hag⟩ := hpart g g' hig
    obtain ⟨e₀, h₀'⟩ := hsingle false
    obtain ⟨e₁, h₁'⟩ := hsingle true
    have hnat := tubeVertices_natural (o := o) (o' := o') k h h' Y Y' hf hg hf' hg' π X
      (eraseVertexColour M ι d o' X) κ.out ψ
      (fun c => restrictVertices hY ψ c ≫ (wordIso he hι hbase X c).hom) hφf hφg
      ((castIso B eW).hom ≫ Autonomous.blockMap sT u _) (by
        refine (tubeMapWordIso_hom_blockMap h h' sT u (h₀ false) (h₀ true) (hK f f' hif)
          (hK g g' hig) eW af ag haf hag).trans ?_
        rw [h₀', h₁']
        refine congrArg (· ≫ _) (congrArg (af ⊗ₘ ·) ?_)
        exact (congrArg₂ (· ⊗ₘ ·) (eqToHom_refl _ e₀)
          (congrArg (ag ⊗ₘ ·) (eqToHom_refl _ e₁))).trans
            ((congrArg (𝟙 _ ⊗ₘ ·) (tensorHom_id _ _)).trans (id_tensorHom _ _)))
    refine Eq.trans ?_ hnat.symm
    have hfc : (tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 ⟨f', h'⟩)) =
        ⟨f, h⟩ :=
      (congrArg (fun z => (tubeMap M base h).face (Sum.inl z)) hif).trans
        ((tubeBase M base h).2 ⟨f, h⟩)
    simp only [restrictVertices, wordIso, Iso.trans_hom, blockIso_hom, Category.assoc]
    rw [vertex_congr (tubeVertices o h Y k hf hg π (Sum.elim X fun _ => κ.out) ψ) hfc]
    simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    exact blockMap_comp_eqToHom sT
      (fun z => (legIso hT hιt (Sum.elim X fun _ => κ.out) z).hom) hB
      (walk (tubeMap M' base' h') (Sum.inl (base'.1 f'))) q
  · have hac : a.1 ≠ f' := fun e => ha (Subtype.ext e)
    have hne : ∀ (c : F) (c' : F'), ι (base'.1 c') = base.1 c → a.1 ≠ c' →
        M.face (ι (base'.1 a.1)) ≠ c := fun c c' hcc hn e => by
      refine hn ?_
      rw [← base'.2 a.1, ← base'.2 c']
      exact congrArg M'.face (he.injective ((hbase a.1).symm.trans
        ((congrArg base.1 e).trans hcc.symm)))
    refine Eq.trans ?_ (tubeVertices_of_ne k o' h' Y' hf' hg' π _ _ ha).symm
    have hval := coe_face_tube (base := base) (base' := base') he.injective hbase h h' hig a
    obtain ⟨p, q', e⟩ := exists_tubeVertices_eq k h π Y hf hg (Sum.elim X fun _ => κ.out) ψ hval
      (hne f f' hif hac)
    simp only [restrictVertices]
    refine (congrArg (fun u => ((eqToHom _ ≫ u) ≫ _) ≫ eqToHom q) e).trans ?_
    simp only [wordIso, Iso.trans_hom, blockIso_hom, castIso, eqToIso.hom, Category.assoc,
      eqToHom_trans_assoc]
    have tidy : ∀ {S U A B B₁ B₂ B₃ W T : C} (φ : A ⟶ B) (K : B₁ ⟶ W) (R : B₂ ⟶ T)
        (a₀ : S = A) (b₀ : B = B₃) (c₀ : B₃ = B₂) (a₁ : S = U) (a₂ : U = A) (c₁ : B = B₁)
        (w : W = T),
        (∃ p, K ≫ eqToHom w = eqToHom p ≫ R) →
        eqToHom a₀ ≫ (φ ≫ eqToHom b₀) ≫ eqToHom c₀ ≫ R =
          eqToHom a₁ ≫ (eqToHom a₂ ≫ φ ≫ eqToHom c₁ ≫ K) ≫ eqToHom w := by
      intro S U A B B₁ B₂ B₃ W T φ K R a₀ b₀ c₀ a₁ a₂ c₁ w hKR
      subst a₀ a₁ w b₀ c₀
      obtain ⟨p, hK⟩ := hKR
      subst c₁
      simp only [eqToHom_refl, Category.comp_id] at hK
      simp [hK]
    refine tidy _ _ _ _ _ _ _ _ _ _ ?_
    have hrun : ∀ (W : List (D' ⊕ Bool)), W = (walk M' (base'.1 a.1)).map Sum.inl →
        ∀ {Z : C} (q₁ : listObj (leg (tubeMap M' base' h') (tubeOrientation base' o' h')
            (eraseVertexColour (tubeMap M base h) (Sum.map ι id) (Sum.inl d)
              (tubeOrientation base' o' h') (Sum.elim X fun _ => κ.out))) W = Z)
          (q₂ : listObj (leg M' o' (eraseVertexColour M ι d o' X)) (walk M' (base'.1 a.1)) = Z),
        ∃ p, Autonomous.blockMap sM (fun z => (legIso he hι X z).hom) (walk M' (base'.1 a.1)) ≫
            eqToHom q₂ = eqToHom p ≫ Autonomous.blockMap sT
              (fun z => (legIso hT hιt (Sum.elim X fun _ => κ.out) z).hom) W ≫ eqToHom q₁ := by
      rintro _ rfl Z q₁ q₂
      refine ⟨listObj_eq_of_map (P' := leg M o X) (P := B) (ι := Sum.inl) (fun _ => rfl) (by
        rw [List.map_flatMap, List.flatMap_map]
        exact congrArg (fun s => List.flatMap s _) (funext hs)), ?_⟩
      have k₁ := hbm (walk M' (base'.1 a.1)) (listObj_eq_of_map (P' := leg M o X) (P := B)
        (ι := Sum.inl) (fun _ => rfl) (by
        rw [List.map_flatMap, List.flatMap_map]
        exact congrArg (fun s => List.flatMap s _) (funext hs)))
        (listObj_eq_of_map (P := B') (ι := Sum.inl) (fun _ => rfl) rfl)
      have k₂ := blockMap_comp_eqToHom sT
        (fun z => (legIso hT hιt (Sum.elim X fun _ => κ.out) z).hom) hB
        ((walk M' (base'.1 a.1)).map Sum.inl) (listObj_congr fun y _ => hB y)
      rw [← k₂] at k₁
      refine Eq.trans ?_ ((congrArg (· ≫ eqToHom ((listObj_eq_of_map (P := B') (ι := Sum.inl)
        (fun _ => rfl) rfl).symm.trans q₂)) k₁).trans ?_)
      · exact (congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm
      · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (eqToHom_trans _ _)))))
    exact hrun _ (walk_tubeMap_inl h' (by rwa [base'.2]) (by rw [base'.2]; exact a.2)) _ _

end ShortProofs.TuraevViroExtended

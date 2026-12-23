import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureMatched

/-!
# The naturality cells of associators and unitors are matched

A sentence is read in front of a list through the squares of its factors, and these commute with
the readings of associators and unitors. So the naturality cells of associators and unitors at
sentences match identifications of paths.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

/-- A composite behind a tensor product with an identity passes through the tensorators. -/
theorem SymmetricMonoidalBicategoryData.tensorComp_tensorPath {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategory B] {a a' b b' b'' : B} (f : a ⟶ a') (P : b ⟶ b') (Q : b' ⟶ b'')
    {S : b ⟶ b''} (e : P ≫ Q ⟶ S) :
    ((tensorComp f (𝟙 b) (𝟙 a') P).hom ≫ tensorHom₂ (ρ_ f).hom (λ_ P).hom) ▷ tensorHom (𝟙 a') Q ≫
        (tensorComp f P (𝟙 a') Q).hom ≫ tensorHom₂ (ρ_ f).hom e =
      (α_ _ _ _).hom ≫
        tensorHom f (𝟙 b) ◁ ((compTensorLeft a' P Q).hom ≫ tensorHom₂ (𝟙 (𝟙 a')) e) ≫
        (tensorComp f (𝟙 b) (𝟙 a') S).hom ≫ tensorHom₂ (ρ_ f).hom (λ_ S).hom := by
  have hN₁ := HomFunctor.tensorComp_natural (ρ_ f).hom (λ_ P).hom (𝟙 (𝟙 a')) (𝟙 Q)
  have hN₂ := fun {X X' : a' ⟶ a'} {Y Y' : b ⟶ b''} (η : X ⟶ X') (θ : Y ⟶ Y') =>
    HomFunctor.tensorComp_natural (𝟙 f) (𝟙 (𝟙 b)) η θ
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id] at hN₁ hN₂
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, Iso.trans_hom]
  rw [reassoc_of% hN₁, reassoc_of% tensorComp_assoc]
  rw [show (tensorIso (λ_ (𝟙 a')) (Iso.refl (P ≫ Q))).hom =
    tensorHom₂ (λ_ (𝟙 a')).hom (𝟙 (P ≫ Q)) from rfl]
  rw [reassoc_of% hN₂, reassoc_of% hN₂]
  simp only [← HomFunctor.tensorHom₂_comp]
  congr 3
  refine congrArg₂ (fun p q => tensorHom₂ p q) ?_ ?_
  · bicategory
  · bicategory

/-- The tensor product of a square with an identity, between the comparisons of composition. -/
theorem SymmetricMonoidalBicategoryData.compTensorRight_tensor_id {B : Type u}
    [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {a a' b b' L : B} {p : a ⟶ b}
    {q : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} (s : BicatSquare p q f g) :
    (compTensorRight p g L).hom ≫ tensorHom₂ s.inv (𝟙 (𝟙 L)) =
      (BicatSquare.tensor s (BicatSquare.id (𝟙 L))).inv ≫ (compTensorRight f q L).hom := by
  change ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) _) ≫ _ =
    _ ≫ (tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) _
  simp [← HomFunctor.tensorHom₂_comp, unitors_equal]
  change _ = tensorHom₂ _ (𝟙 _) ≫ tensorHom₂ (𝟙 _) _
  rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp]

/-- Right unitors of a tensor product, through the tensorators. -/
theorem SymmetricMonoidalBicategoryData.tensorHom_rightUnitor {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategory B] {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (C : c ⟶ c') :
    tensorHom (tensorHom f g) (𝟙 c) ◁ tensorHom₂ (tensorId a' b').hom (𝟙 C) ≫
        (tensorComp (tensorHom f g) (𝟙 c) (𝟙 (tensorObj a' b')) C ≪≫
          tensorIso (ρ_ (tensorHom f g)) (λ_ C)).hom =
      (tensorComp (tensorHom f g) (𝟙 c) (tensorHom (𝟙 a') (𝟙 b')) C ≪≫
          tensorIso (tensorComp f g (𝟙 a') (𝟙 b')) (Iso.refl _)).hom ≫
        tensorHom₂ (tensorHom₂ (ρ_ f).hom (ρ_ g).hom) (λ_ C).hom := by
  have hr : (tensorComp f g (𝟙 a') (𝟙 b')).hom ≫ tensorHom₂ (ρ_ f).hom (ρ_ g).hom =
      tensorHom f g ◁ (tensorId a' b').hom ≫ (ρ_ (tensorHom f g)).hom := by
    rw [show tensorHom₂ (ρ_ f).hom (ρ_ g).hom =
      tensor.map₂ (ρ_ (f ×ₘ g : (a, b) ⟶ (a', b'))).hom from rfl, tensor.map₂_right_unitor]
    simp
  have h₁ := HomFunctor.tensorComp_natural (𝟙 (tensorHom f g)) (𝟙 (𝟙 c)) (tensorId a' b').hom (𝟙 C)
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.id_comp] at h₁
  change _ ≫ (tensorComp _ _ _ _).hom ≫ tensorHom₂ _ _ =
    ((tensorComp _ _ _ _).hom ≫ tensorHom₂ _ (𝟙 _)) ≫ tensorHom₂ _ _
  rw [reassoc_of% h₁, Category.assoc, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp,
    hr]

/-- Naturality from a square with changed sides. -/
theorem BicatSquare.IsNatural.changeSides_left {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B}
    {u : a ⟶ b} {v : a' ⟶ b'} {f f' f₁ : a ⟶ a'} {g g' g₁ : b ⟶ b'} {s : BicatSquare u v f g}
    {t : BicatSquare u v f₁ g₁} {p : f ⟶ f₁} {q : g ⟶ g₁} (h : IsNatural s t p q) {i : f ≅ f'}
    {j : g ≅ g'} {p' : f' ⟶ f₁} {q' : g' ⟶ g₁} (hp : i.hom ≫ p' = p) (hq : j.hom ≫ q' = q) :
    IsNatural (BicatSquare.changeSides i j s) t p' q' := by
  subst hp hq
  convert (BicatSquare.isNatural_changeSides s i j).inv_cells.trans h using 1 <;> simp

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom}
  {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}

/-- The paths of a tensor product in front of a further path, regrouped. -/
theorem layers_tensor_append {a a' b b' : Word O} (f : Sentence H a a') (g : Sentence H b b')
    {m m' : List O} (C : Layers G m m') :
    (R.layers (.tensor f g) m).append ((Word.tensor a' b').liftLayers C) =
      (R.layers f (b.flatten m)).append
        (a'.liftLayers ((R.layers g m).append (b'.liftLayers C))) := by
  rw [a'.liftLayers_append]
  exact Layers.append_assoc _ _ _

/-- The square of a tensor product with a path is pasted from those of its factors with the
path. -/
theorem isNatural_tensorPathSquare_tensor {a a' b b' : Word O} (f : Sentence H a a')
    (g : Sentence H b b') {m m' : List O} (C : Layers G m m') :
    BicatSquare.IsNatural (tensorPathSquare (R.square (.tensor f g) m) C)
      (BicatSquare.paste
        (associatorNat (f.eval obj hom) (g.eval obj hom) (C.eval obj layerHom))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (f.eval obj hom))
            (tensorPathSquare (R.square g m) C))
          (tensorPathSquare (R.square f (b.flatten m))
            ((R.layers g m).append (b'.liftLayers C)))))
      (𝟙 _) (eqToHom (congrArg (Layers.eval obj layerHom) (layers_tensor_append f g C))) := by
  change BicatSquare.IsNatural (BicatSquare.changeSides _ _ (BicatSquare.comp
      (BicatSquare.paste (associatorNat (f.eval obj hom) (g.eval obj hom) (𝟙 (nest obj m)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (f.eval obj hom)) (R.square g m))
          (BicatSquare.changeSides _ _ (BicatSquare.comp (R.square f (b.flatten m))
            (a'.slide obj layerHom (R.layers g m))))))
      (BicatSquare.paste (BicatSquare.changeSides _ _
          (associatorNat (𝟙 (a'.eval obj)) (𝟙 (b'.eval obj)) (C.eval obj layerHom)))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 (a'.eval obj))) (b'.slide obj layerHom C))
          (a'.slide obj layerHom (b'.liftLayers C)))))) _ _ _
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste, BicatSquare.comp_changeSides_left,
    BicatSquare.comp_changeSides_right]
  have hA : BicatSquare.IsNatural
      (associatorNat (f.eval obj hom ≫ 𝟙 _) (g.eval obj hom ≫ 𝟙 _)
        (𝟙 (nest obj m) ≫ C.eval obj layerHom))
      (associatorNat (f.eval obj hom) (g.eval obj hom) (C.eval obj layerHom)) _ _ :=
    SymmetricMonoidalBicategory.isTransformation.associatorNat_natural
      (ρ_ (f.eval obj hom)).hom (ρ_ (g.eval obj hom)).hom (λ_ (C.eval obj layerHom)).hom
  rw [SymmetricMonoidalBicategory.isTransformation.associatorNat_comp'] at hA
  have hA' := (BicatSquare.isNatural_changeSides _ _ _).trans hA
  have hB := (BicatSquare.isNatural_id (ρ_ (f.eval obj hom)).hom).tensor
    ((BicatSquare.isNatural_refl
        (BicatSquare.comp (R.square g m) (b'.slide obj layerHom C))).trans
      (BicatSquare.isNatural_changeSides
        (BicatSquare.comp (R.square g m) (b'.slide obj layerHom C))
        (tensorComp (g.eval obj hom) (𝟙 (nest obj m)) (𝟙 (b'.eval obj)) (C.eval obj layerHom) ≪≫
          tensorIso (ρ_ (g.eval obj hom)) (λ_ (C.eval obj layerHom)))
        (Layers.evalAppend obj layerHom (R.layers g m) (b'.liftLayers C)).symm))
  rw [← BicatSquare.id_comp, BicatSquare.tensor_comp] at hB
  have hB' := (BicatSquare.isNatural_changeSides _ _ _).trans hB
  have hS := BicatSquare.isNatural_changeSides
    (BicatSquare.comp (a'.slide obj layerHom (R.layers g m))
      (a'.slide obj layerHom (b'.liftLayers C)))
    (compTensorLeft (a'.eval obj) ((R.layers g m).eval obj layerHom)
        ((b'.liftLayers C).eval obj layerHom) ≪≫
      tensorIso (Iso.refl (𝟙 (a'.eval obj)))
        ((Layers.evalAppend obj layerHom (R.layers g m) (b'.liftLayers C)).symm ≪≫
          eqToIso (congrArg (Layers.eval obj layerHom) (Eq.refl _))))
    ((Layers.evalAppend obj layerHom (a'.liftLayers (R.layers g m))
        (a'.liftLayers (b'.liftLayers C))).symm ≪≫
      eqToIso (congrArg (Layers.eval obj layerHom)
        (a'.liftLayers_append (R.layers g m) (b'.liftLayers C)).symm))
  rw [← a'.slide_append (R.layers g m) (b'.liftLayers C) _ rfl] at hS
  have hC := ((BicatSquare.isNatural_comp_assoc (R.square f (b.flatten m))
        (a'.slide obj layerHom (R.layers g m)) (a'.slide obj layerHom (b'.liftLayers C))).trans
      ((BicatSquare.isNatural_refl (R.square f (b.flatten m))).comp hS)).trans
    ((BicatSquare.isNatural_changeSides _
      (tensorComp (f.eval obj hom) (𝟙 (nest obj (b.flatten m))) (𝟙 (a'.eval obj))
          (((R.layers g m).append (b'.liftLayers C)).eval obj layerHom) ≪≫
        tensorIso (ρ_ (f.eval obj hom)) (λ_ _))
      (Layers.evalAppend obj layerHom (R.layers f (b.flatten m))
        (a'.liftLayers ((R.layers g m).append (b'.liftLayers C)))).symm))
  refine BicatSquare.IsNatural.changeSides_left
    (p := (tensorComp (tensorHom (f.eval obj hom) (g.eval obj hom)) (𝟙 (nest obj m))
          (𝟙 ((Word.tensor a' b').eval obj)) (C.eval obj layerHom) ≪≫
        tensorIso (ρ_ _) (λ_ _)).hom)
    (q := (Layers.evalAppend obj layerHom (R.layers (.tensor f g) m)
          ((Word.tensor a' b').liftLayers C)).inv ≫
        eqToHom (congrArg (Layers.eval obj layerHom) (layers_tensor_append f g C)))
    ?_ (Category.comp_id _) rfl
  refine BicatSquare.IsNatural.paste (BicatSquare.IsNatural.changeSides_left hA' ?p₁ ?q₁)
    (hB'.paste (BicatSquare.IsNatural.changeSides_left hC ?p₃ ?q₃))
  case p₁ => exact tensorHom_rightUnitor _ _ _
  case q₁ =>
    simp only [whiskerLeftIso_hom, Iso.refl_hom]
    erw [Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    change (tensorComp _ _ _ _).hom ≫
        tensorHom₂ _ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ _ _) =
      ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) _) ≫ tensorHom₂ _ _
    rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp]
  case p₃ =>
    simp only [Category.id_comp, id_whiskerRight, eqToIso_refl, Iso.trans_refl, Category.assoc]
    exact tensorComp_tensorPath _ _ _ _
  case q₃ =>
    have h := Layers.evalAppend_assoc (obj := obj) (hom := layerHom) (R.layers f (b.flatten m))
      (a'.liftLayers (R.layers g m)) (a'.liftLayers (b'.liftLayers C))
    have hn : ∀ {L L' L'' : List O} (A : Layers G L L') {X Y : Layers G L' L''} (e : X = Y),
        A.eval obj layerHom ◁ eqToHom (congrArg (Layers.eval obj layerHom) e) ≫
            (A.evalAppend obj layerHom Y).inv =
          (A.evalAppend obj layerHom X).inv ≫
            eqToHom (congrArg (fun Z => (A.append Z).eval obj layerHom) e) := by
      intro _ _ _ A X Y e
      subst e
      simp
    simp only [Category.id_comp, id_whiskerRight, Iso.trans_hom, whiskerRightIso_hom,
      Iso.symm_hom, eqToIso.hom, Bicategory.whiskerLeft_comp, Category.assoc,
      LayerReading.layers]
    rw [hn _ (a'.liftLayers_append (R.layers g m) (b'.liftLayers C)).symm,
        ← cancel_epi (((Layers.evalAppend obj layerHom
        ((R.layers f (b.flatten m)).append (a'.liftLayers (R.layers g m)))
        (a'.liftLayers (b'.liftLayers C))).hom) ≫
      (Layers.evalAppend obj layerHom (R.layers f (b.flatten m))
        (a'.liftLayers (R.layers g m))).hom ▷ _)]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% h]
    simp

/-- The paths of the two sides of the naturality cell of an associator. -/
theorem layers_assocNat {a a' b b' c c' : Word O} (f : Sentence H a a') (g : Sentence H b b')
    (k : Sentence H c c') (l : List O) :
    R.layers (.comp (.assoc a b c) (.tensor f (.tensor g k))) l =
      R.layers (.comp (.tensor (.tensor f g) k) (.assoc a' b' c')) l :=
  (layers_tensor_append f g (R.layers k l)).symm.trans (Layers.append_nil _).symm

/-- The naturality cell of an associator at sentences is matched. -/
theorem isMatched_assocNat (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {a a' b b' c c' : Word O} (f : Sentence H a a') (g : Sentence H b b') (k : Sentence H c c') :
    R.IsMatched P (f := .comp (.tensor (.tensor f g) k) (.assoc a' b' c'))
      (g := .comp (.assoc a b c) (.tensor f (.tensor g k)))
      (associatorNat (f.eval obj hom) (g.eval obj hom) (k.eval obj hom)) := by
  refine IsMatched.symm h (f := .comp (.assoc a b c) (.tensor f (.tensor g k)))
    (g := .comp (.tensor (.tensor f g) k) (.assoc a' b' c'))
    (η := (associatorNat (f.eval obj hom) (g.eval obj hom) (k.eval obj hom)).symm)
    (IsMatched.of_eqToHom h (layers_assocNat f g k) fun l => ?_)
  let I := (BicatSquare.tensor (associatorNat (f.eval obj hom) (g.eval obj hom) (k.eval obj hom))
    (BicatSquare.id (𝟙 (nest obj l)))).symm
  have hc := SymmetricMonoidalBicategoryData.isCompatible_rebracketIso (R.square k l)
    (tensorPathSquare (R.square g (c.flatten l)) (R.layers k l))
    (tensorPathSquare (R.square f (b.flatten (c.flatten l)))
      ((R.layers g (c.flatten l)).append (b'.liftLayers (R.layers k l))))
  have hK := (BicatSquare.isNatural_id (𝟙 (tensorHom (f.eval obj hom) (g.eval obj hom)))).tensor
    (BicatSquare.isNatural_refl (R.square k l))
  rw [HomFunctor.tensorHom₂_id, HomFunctor.tensorHom₂_id] at hK
  have hX := (BicatSquare.isNatural_refl
      (associatorNat (tensorHom (f.eval obj hom) (g.eval obj hom)) (k.eval obj hom)
        (𝟙 (nest obj l)))).paste
    (hK.paste (isNatural_tensorPathSquare_tensor (R := R) f g (R.layers k l)))
  have hS := BicatSquare.IsNatural.inv_cells (p := Iso.refl _)
    (q := eqToIso (congrArg (Layers.eval obj layerHom)
      (layers_tensor_append f g (R.layers k l)))) hX
  have hN := (BicatSquare.IsCompatible.isNatural_comp (I := I) hc).trans
    ((hS).comp (BicatSquare.isNatural_refl
      (rebracketIso (c'.reading obj l) (b'.reading obj (c'.flatten l))
        (a'.reading obj (b'.flatten (c'.flatten l))) ≪≫ (ρ_ _).symm)))
  refine hN.changeSides ?hp ?hq
  case hp =>
    simp only [Iso.refl_inv]
    erw [id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact compTensorRight_tensor_id
      (associatorNat (f.eval obj hom) (g.eval obj hom) (k.eval obj hom))
  case hq =>
    have e₀ : ∀ {L L' : List O} (p : Layers G L L'), (p.evalAppend obj layerHom (.nil L')).inv =
        (ρ_ (p.eval obj layerHom)).hom ≫
          eqToHom (congrArg (Layers.eval obj layerHom) (Layers.append_nil p).symm) := by
      intro L L' p
      rw [← cancel_epi (p.evalAppend obj layerHom (.nil L')).hom, Iso.hom_inv_id]
      rw [reassoc_of% Layers.evalAppend_nil (obj := obj) (hom := layerHom) p, eqToHom_trans,
        eqToHom_refl]
    simp only [LayerReading.layers, eqToIso.inv, Bicategory.whiskerLeft_id, Category.comp_id,
      Iso.symm_hom, e₀, Category.assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc,
      eqToHom_trans]
    simp [Layers.evalAppend]

/-- The square of the unit sentence with a path is the square of the left unitor at the path. -/
theorem tensorPathSquare_unit {m m' : List O} (q : Layers G m m') :
    tensorPathSquare (R.square (.id (.unit : Word O)) m) q = leftUnitorNat (q.eval obj layerHom) :=
        by
  change BicatSquare.changeSides _ _ (BicatSquare.comp
    (BicatSquare.changeSides _ _ (BicatSquare.idSides (leftUnitor (nest obj m)).hom))
    (leftUnitorNat (q.eval obj layerHom))) = _
  rw [BicatSquare.comp_changeSides_left, BicatSquare.idSides_comp,
      BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides]
  have hl : (tensorId (unit : B) (nest obj m)).inv ▷ tensorHom (𝟙 unit) (q.eval obj layerHom) ≫
      (tensorComp (𝟙 (unit : B)) (𝟙 (nest obj m)) (𝟙 unit) (q.eval obj layerHom)).hom ≫
        tensorHom₂ (λ_ (𝟙 (unit : B))).hom (λ_ (q.eval obj layerHom)).hom = (λ_ _).hom := by
    rw [show tensorHom₂ (λ_ (𝟙 (unit : B))).hom (λ_ (q.eval obj layerHom)).hom = tensor.map₂
      (λ_ (𝟙 (unit : B) ×ₘ q.eval obj layerHom : (unit, nest obj m) ⟶ (unit, nest obj m'))).hom
        from rfl, tensor.map₂_left_unitor]
    simp
  conv_rhs => rw [← BicatSquare.changeSides_refl (leftUnitorNat (q.eval obj layerHom))]
  congr 1
  · ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom]
    rw [Iso.inv_comp_eq, Category.comp_id]
    rw [unitors_equal] at hl
    exact hl
  · ext
    simp [Layers.evalAppend]

/-- Letters in front of the empty path behind a path leave it unchanged. -/
theorem append_liftLayers_nil {x' : Word O} {L : List O} {m : List O}
    (p : Layers G L (x'.flatten m)) : p.append (x'.liftLayers (.nil m)) = p := by
  rw [x'.liftLayers_nil]
  exact Layers.append_nil p

/-- The square of a tensor product with an empty path is that of its factor. -/
theorem isNatural_tensorPathSquare_nil {x x' : Word O} {m : List O} {f : x.eval obj ⟶ x'.eval obj}
    {p : Layers G (x.flatten m) (x'.flatten m)}
    (s : BicatSquare (x.reading obj m) (x'.reading obj m) (tensorHom f (𝟙 (nest obj m)))
      (p.eval obj layerHom)) :
    BicatSquare.IsNatural (tensorPathSquare s (.nil m)) s (𝟙 _)
      (eqToHom (congrArg (Layers.eval obj layerHom) (append_liftLayers_nil p))) := by
  change BicatSquare.IsNatural
    (BicatSquare.changeSides _ _ (BicatSquare.comp s (x'.slide obj layerHom (.nil m)))) _ _ _
  rw [x'.slide_eq_nil (Layers.nil (G := G) m) rfl, BicatSquare.comp_changeSides_right,
    BicatSquare.comp_idSides, BicatSquare.changeSides_changeSides,
    BicatSquare.changeSides_changeSides]
  refine BicatSquare.isNatural_of_changeSides ?_ ?_
  · have hr : tensorHom f (𝟙 (nest obj m)) ◁ (tensorId (x'.eval obj) (nest obj m)).inv ≫
        (tensorComp f (𝟙 (nest obj m)) (𝟙 (x'.eval obj)) (𝟙 (nest obj m))).hom ≫
          tensorHom₂ (ρ_ f).hom (λ_ (𝟙 (nest obj m))).hom = (ρ_ _).hom := by
      rw [unitors_equal, show tensorHom₂ (ρ_ f).hom (ρ_ (𝟙 (nest obj m))).hom = tensor.map₂
        (ρ_ (f ×ₘ 𝟙 (nest obj m) : (x.eval obj, nest obj m) ⟶ (x'.eval obj, nest obj m))).hom
          from rfl, tensor.map₂_right_unitor]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, eqToIso_refl, tensorIso_refl,
      Iso.trans_refl, Category.comp_id]
    rw [Iso.inv_comp_eq, Category.comp_id]
    exact hr
  · simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, eqToIso.hom, Category.assoc]
    rw [Iso.inv_comp_eq, Category.comp_id,
      reassoc_of% (show ∀ {Y : Layers G (x'.flatten m) (x'.flatten m)} (e : Y = .nil _),
        p.eval obj layerHom ◁ eqToHom (congrArg (Layers.eval obj layerHom) e.symm) ≫
            (p.evalAppend obj layerHom Y).inv =
          (p.evalAppend obj layerHom (.nil _)).inv ≫
            eqToHom (congrArg (fun Z => (p.append Z).eval obj layerHom) e.symm)
      by intro Y e; subst e; simp) (x'.liftLayers_nil m)]
    rw [Iso.inv_comp_eq, eqToHom_trans, Layers.evalAppend_nil]

/-- The naturality cell of a left unitor at a sentence is matched. -/
theorem isMatched_leftUnitorNat (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {a a' : Word O} (f : Sentence H a a') :
    R.IsMatched P (f := .comp (.tensor (.id .unit) f) (.leftUnitor a'))
      (g := .comp (.leftUnitor a) f) (leftUnitorNat (f.eval obj hom)) := by
  refine IsMatched.symm h (f := .comp (.leftUnitor a) f)
    (g := .comp (.tensor (.id .unit) f) (.leftUnitor a'))
    (η := (leftUnitorNat (f.eval obj hom)).symm)
    (IsMatched.of_eqToHom h (fun l => (Layers.append_nil (R.layers f l)).symm) fun l => ?_)
  let I := (BicatSquare.tensor (leftUnitorNat (f.eval obj hom))
    (BicatSquare.id (𝟙 (nest obj l)))).symm
  have hc := SymmetricMonoidalBicategoryData.isCompatible_leftUnitIso (R.square f l)
  rw [← tensorPathSquare_unit (R := R)] at hc
  refine (BicatSquare.IsCompatible.isNatural_comp (I := I) hc).changeSides ?hp ?hq
  case hp =>
    exact compTensorRight_tensor_id (leftUnitorNat (f.eval obj hom))
  case hq =>
    have e := Layers.evalAppend_nil (obj := obj) (hom := layerHom) (R.layers f l)
    simp only [LayerReading.layers, Iso.symm_hom]
    rw [← cancel_mono ((R.layers f l).evalAppend obj layerHom (.nil _)).hom,
      ← cancel_mono (ρ_ ((R.layers f l).eval obj layerHom)).hom]
    simp [Layers.evalAppend, e]

/-- The naturality cell of a right unitor at a sentence is matched. -/
theorem isMatched_rightUnitorNat (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)
    {a a' : Word O} (f : Sentence H a a') :
    R.IsMatched P (f := .comp f (.rightUnitor a'))
      (g := .comp (.rightUnitor a) (.tensor f (.id .unit))) (rightUnitorNat (f.eval obj hom)) := by
  refine IsMatched.symm h (f := .comp (.rightUnitor a) (.tensor f (.id .unit)))
    (g := .comp f (.rightUnitor a')) (η := (rightUnitorNat (f.eval obj hom)).symm)
    (IsMatched.of_eqToHom h (fun l => (append_liftLayers_nil (R.layers f l)).trans
      (Layers.append_nil (R.layers f l)).symm) fun l => ?_)
  let I := (BicatSquare.tensor (rightUnitorNat (f.eval obj hom))
    (BicatSquare.id (𝟙 (nest obj l)))).symm
  have hc := SymmetricMonoidalBicategoryData.isCompatible_rightUnitIso (R.square f l)
  have hu : leftUnitorNat (𝟙 (nest obj l)) = R.square (.id (.unit : Word O)) l :=
    SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id' _
  rw [hu] at hc
  have hT := (BicatSquare.isNatural_refl
      (BicatSquare.tensor (BicatSquare.id (f.eval obj hom))
          (R.square (.id (.unit : Word O)) l))).paste
    (isNatural_tensorPathSquare_nil (R.square f l))
  have hY := (BicatSquare.isNatural_refl
      (associatorNat (f.eval obj hom) (𝟙 (unit : B)) (𝟙 (nest obj l)))).paste hT
  refine (((BicatSquare.isNatural_refl
      (rightUnitIso (a.reading obj l) ≪≫ (ρ_ (a.reading obj l)).symm)).comp hY).trans
    (BicatSquare.IsCompatible.isNatural_comp (I := I) hc)).changeSides ?hp ?hq
  case hp =>
    simp only [id_whiskerRight]
    erw [Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact compTensorRight_tensor_id (rightUnitorNat (f.eval obj hom))
  case hq =>
    have e := Layers.evalAppend_nil (obj := obj) (hom := layerHom) (R.layers f l)
    simp only [LayerReading.layers, Iso.symm_hom]
    rw [← cancel_mono ((R.layers f l).evalAppend obj layerHom (.nil _)).hom,
      ← cancel_mono (ρ_ ((R.layers f l).eval obj layerHom)).hom]
    simp [Layers.evalAppend, e]
    generalize_proofs h₁ h₂
    revert h₁ h₂
    rw [append_liftLayers_nil (R.layers f l)]
    simp

end SymmetricMonoidalComputad.LayerReading

end Canon

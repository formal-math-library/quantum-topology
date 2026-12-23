import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Composition

/-!
# Sliding an empty or a concatenated path

The slide of the empty path through a reading is trivial, and that of a concatenation is the
composite of the slides.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u o g

/-- An identity square tensored with a square with changed sides. -/
theorem BicatSquare.tensor_id_changeSides {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] {a a' b b' c c' : B} (k : a ⟶ a') {u : b ⟶ c}
    {v : b' ⟶ c'} {f f₁ : b ⟶ b'} {g g₁ : c ⟶ c'} (p : f ≅ f₁) (q : g ≅ g₁)
    (s : BicatSquare u v f g) :
    BicatSquare.tensor (BicatSquare.id k) (BicatSquare.changeSides p q s) =
      BicatSquare.changeSides (tensorIso (Iso.refl k) p) (tensorIso (Iso.refl k) q)
        (BicatSquare.tensor (BicatSquare.id k) s) := by
  rw [← BicatSquare.tensor_changeSides, BicatSquare.changeSides_refl]

/-- Squares with identity sides paste when the changes of the shared side agree. -/
theorem BicatSquare.paste_changeSides_idSides {B : Type u} [Bicategory.{w, v} B] {a b c : B}
    {u : a ⟶ b} {u' : b ⟶ c} {f : a ⟶ a} {g : b ⟶ b} {h : c ⟶ c} {p : 𝟙 a ≅ f} {q q' : 𝟙 b ≅ g}
    {r : 𝟙 c ≅ h} (e : q' = q) :
    BicatSquare.paste (BicatSquare.changeSides p q (BicatSquare.idSides u))
        (BicatSquare.changeSides q' r (BicatSquare.idSides u')) =
      BicatSquare.changeSides p r (BicatSquare.idSides (u ≫ u')) := by
  rw [e, BicatSquare.paste_changeSides, BicatSquare.paste_idSides]

/-- An identity square with changed sides is the composite of the changes between the unitors. -/
theorem BicatSquare.changeSides_id_hom {B : Type u} [Bicategory.{w, v} B] {a b : B}
    {f f₁ f₂ : a ⟶ b} (p : f ≅ f₁) (q : f ≅ f₂) :
    (BicatSquare.changeSides p q (BicatSquare.id f)).hom =
      (ρ_ f₁).hom ≫ p.inv ≫ q.hom ≫ (λ_ f₂).inv := by
  simp [whiskerLeftIso, whiskerRightIso]

/-- Changing both sides of an identity square alike gives an identity square. -/
theorem BicatSquare.changeSides_id_same {B : Type u} [Bicategory.{w, v} B] {a b : B}
    {f f₁ : a ⟶ b} (p : f ≅ f₁) :
    BicatSquare.changeSides p p (BicatSquare.id f) = BicatSquare.id f₁ := by
  ext
  rw [BicatSquare.changeSides_id_hom]
  simp

/-- An identity square tensored with a composite of squares. -/
theorem BicatSquare.tensor_id_comp {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] (c : B) {a a' a'' b b' b'' : B} {u : a ⟶ b}
    {v : a' ⟶ b'} {w₀ : a'' ⟶ b''} {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''}
    (s : BicatSquare u v f g) (t : BicatSquare v w₀ f' g') :
    BicatSquare.tensor (BicatSquare.id (𝟙 c)) (BicatSquare.comp s t) =
      BicatSquare.changeSides (compTensorLeft c f f') (compTensorLeft c g g')
        (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 c)) s)
          (BicatSquare.tensor (BicatSquare.id (𝟙 c)) t)) := by
  conv_lhs =>
    rw [← BicatSquare.changeSides_id_same (λ_ (𝟙 c)),
      ← BicatSquare.changeSides_refl (BicatSquare.comp s t), BicatSquare.tensor_changeSides,
      ← BicatSquare.id_comp, BicatSquare.tensor_comp, BicatSquare.changeSides_changeSides]

/-- Three squares with changed sides paste when the changes of the shared sides agree. -/
theorem BicatSquare.paste₃_changeSides {B : Type u} [Bicategory.{w, v} B] {a a' b b' c c' d d' : B}
    {u : a ⟶ b} {v : a' ⟶ b'} {u' : b ⟶ c} {v' : b' ⟶ c'} {u'' : c ⟶ d} {v'' : c' ⟶ d'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'} {k k₁ : d ⟶ d'} {p : f ≅ f₁}
    {q q' : g ≅ g₁} {r r' : h ≅ h₁} {m : k ≅ k₁} (hq : q' = q) (hr : r' = r)
    (s : BicatSquare u v f g) (t : BicatSquare u' v' g h) (z : BicatSquare u'' v'' h k) :
    BicatSquare.paste (BicatSquare.changeSides p q s)
        (BicatSquare.paste (BicatSquare.changeSides q' r t) (BicatSquare.changeSides r' m z)) =
      BicatSquare.changeSides p m (BicatSquare.paste s (BicatSquare.paste t z)) := by
  rw [hq, hr, BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]

/-- Composites of tensor products of invertible 2-cells. -/
theorem SymmetricMonoidalBicategoryData.tensorIso_trans {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] {a a' b b' : B} {f f₁ f₂ : a ⟶ a'} {g g₁ g₂ : b ⟶ b'}
    (p : f ≅ f₁) (q : g ≅ g₁) (p' : f₁ ≅ f₂) (q' : g₁ ≅ g₂) :
    tensorIso p q ≪≫ tensorIso p' q' = tensorIso (p ≪≫ p') (q ≪≫ q') :=
  Iso.ext (HomFunctor.tensorHom₂_comp p.hom p'.hom q.hom q'.hom).symm

/-- The comparisons of the tensor product of four identities agree. -/
theorem SymmetricMonoidalBicategoryData.tensorComp_id {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategoryData B] (a b : B) :
    tensorComp (𝟙 a) (𝟙 b) (𝟙 a) (𝟙 b) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 b)) =
      whiskerRightIso (tensorId a b) _ ≪≫ λ_ _ := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  change (tensor.mapComp _ _).inv ≫ tensor.map₂ (λ_ (𝟙 (a, b))).hom = _
  rw [tensor.map₂_left_unitor]
  simp

namespace SymmetricMonoidalComputad.Word

variable {O : Type o} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- Letters put in front of the empty path give the empty path. -/
theorem liftLayers_nil : ∀ (x : Word O) (l : List O),
    x.liftLayers (Layers.nil (G := G) l) = .nil (x.flatten l)
  | .unit, _ => rfl
  | .of _, _ => rfl
  | .tensor x y, l => by
      simp only [liftLayers, liftLayers_nil y l, liftLayers_nil x (y.flatten l)]

/-- Letters put in front of a concatenation. -/
theorem liftLayers_append : ∀ (x : Word O) {l l' l'' : List O} (p : Layers G l l')
    (q : Layers G l' l''), x.liftLayers (p.append q) = (x.liftLayers p).append (x.liftLayers q)
  | .unit, _, _, _, _, _ => rfl
  | .of a, _, _, _, p, q => by
      change (p.append q).lift a = (p.lift a).append (q.lift a)
      induction p with
      | nil => rfl
      | cons f p ih => exact congrArg (Layers.cons (.cons a f)) (ih q)
  | .tensor x y, _, _, _, p, q => by
      simp only [liftLayers, liftLayers_append y p q, liftLayers_append x]

/-- The slide of a path equal to the empty one is trivial. -/
theorem slide_eq_nil : ∀ (x : Word O) {l : List O} (p : Layers G l l) (h : p = .nil l),
    x.slide obj hom p =
      BicatSquare.changeSides
        ((tensorId (x.eval obj) (nest obj l)).symm ≪≫
          tensorIso (Iso.refl (𝟙 (x.eval obj))) (eqToIso (congrArg (Layers.eval obj hom) h.symm)))
        (eqToIso (congrArg (Layers.eval obj hom)
          ((congrArg x.liftLayers h).trans (x.liftLayers_nil l)).symm))
        (BicatSquare.idSides (x.reading obj l))
  | .unit, l, p, h => by
      subst h
      change leftUnitorNat (𝟙 (nest obj l)) = _
      rw [SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_id']
      simp [tensorIso_refl]
  | .of a, l, p, h => by
      subst h
      ext
      simp [slide, Layers.evalLift, tensorIso_refl, whiskerLeftIso, whiskerRightIso,
        unitors_equal]
  | .tensor x y, l, p, h => by
      subst h
      simp only [slide]
      rw [slide_eq_nil y (Layers.nil (G := G) l) rfl,
        slide_eq_nil x (y.liftLayers (Layers.nil (G := G) l)) (y.liftLayers_nil l),
        SymmetricMonoidalBicategory.isTransformation.associatorNat_id',
        BicatSquare.changeSides_changeSides, BicatSquare.tensor_id_changeSides,
        BicatSquare.id_id, BicatSquare.tensor_idSides, BicatSquare.changeSides_changeSides]
      rw [BicatSquare.paste_changeSides_idSides, BicatSquare.paste_changeSides_idSides]
      · congr 1
        simp only [eqToIso_refl, tensorIso_refl]
        ext
        simp
      · simp only [eqToIso_refl, tensorIso_refl]
        ext
        simp
      · ext
        simp

/-- The slide of a concatenation is the composite of the slides. -/
theorem slide_append : ∀ (x : Word O) {l l' l'' : List O} (p : Layers G l l')
    (q : Layers G l' l'') (r : Layers G l l'') (h : r = p.append q),
    x.slide obj hom r =
      BicatSquare.changeSides
        (compTensorLeft (x.eval obj) (p.eval obj hom) (q.eval obj hom) ≪≫
          tensorIso (Iso.refl (𝟙 (x.eval obj)))
            ((Layers.evalAppend obj hom p q).symm ≪≫
              eqToIso (congrArg (Layers.eval obj hom) h.symm)))
        ((Layers.evalAppend obj hom (x.liftLayers p) (x.liftLayers q)).symm ≪≫
          eqToIso (congrArg (Layers.eval obj hom)
            ((congrArg x.liftLayers h).trans (x.liftLayers_append p q)).symm))
        (BicatSquare.comp (x.slide obj hom p) (x.slide obj hom q))
  | .unit, _, _, _, p, q, r, h => by
      subst h
      change leftUnitorNat ((p.append q).eval obj hom) = _
      rw [BicatSquare.eq_changeSides (p := tensorIso (Iso.refl _)
          (Layers.evalAppend obj hom p q).symm) (q := (Layers.evalAppend obj hom p q).symm)
          (SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural
            (Layers.evalAppend obj hom p q).inv),
        SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp',
        BicatSquare.changeSides_changeSides]
      congr 1 <;> simp
  | .of a, _, _, _, p, q, r, h => by
      subst h
      simp only [slide]
      rw [BicatSquare.comp_changeSides, BicatSquare.id_comp, BicatSquare.changeSides_changeSides]
      ext
      rw [BicatSquare.changeSides_id_hom, BicatSquare.changeSides_id_hom]
      have h := Layers.evalLift_append (obj := obj) (hom := hom) a p q
      have e : eqToIso (congrArg (Layers.eval obj hom) (Layers.lift_append a p q)) ≪≫
          Layers.evalAppend obj hom (p.lift a) (q.lift a) ≪≫
          (whiskerRightIso (Layers.evalLift obj hom a p) _ ≪≫
            whiskerLeftIso _ (Layers.evalLift obj hom a q)) ≪≫
          compTensorLeft (obj a) (p.eval obj hom) (q.eval obj hom) =
          Layers.evalLift obj hom a (p.append q) ≪≫
            tensorIso (Iso.refl (𝟙 (obj a))) (Layers.evalAppend obj hom p q) :=
        Iso.ext (by simpa using h)
      have e' := congrArg Iso.inv e
      simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, eqToIso.inv,
        Category.assoc] at e'
      simp only [Iso.refl_inv, Category.id_comp, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
        Iso.symm_inv, eqToIso.hom, id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.comp_id, Category.assoc, whisker_exchange_assoc] at e' ⊢
      erw [reassoc_of% e']
      simp only [eqToIso_refl, Iso.trans_refl]
      erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (𝟙 (𝟙 (obj a))) (𝟙 (𝟙 (obj a)))
        (Layers.evalAppend obj hom p q).hom (Layers.evalAppend obj hom p q).inv)]
      rw [Iso.hom_inv_id, HomFunctor.tensorHom₂_id]
      erw [Category.id_comp]
  | .tensor x y, _, _, _, p, q, r, h => by
      subst h
      simp only [slide]
      rw [slide_append y p q (p.append q) rfl,
        slide_append x (y.liftLayers p) (y.liftLayers q) (y.liftLayers (p.append q))
          (y.liftLayers_append p q),
        BicatSquare.eq_changeSides (p := tensorIso (tensorIso (λ_ (𝟙 (x.eval obj)))
            (λ_ (𝟙 (y.eval obj)))) (Layers.evalAppend obj hom p q).symm)
          (q := tensorIso (λ_ (𝟙 (x.eval obj))) (tensorIso (λ_ (𝟙 (y.eval obj)))
            (Layers.evalAppend obj hom p q).symm))
          (SymmetricMonoidalBicategory.isTransformation.associatorNat_natural
            (λ_ (𝟙 (x.eval obj))).hom (λ_ (𝟙 (y.eval obj))).hom
            (Layers.evalAppend obj hom p q).inv),
        SymmetricMonoidalBicategory.isTransformation.associatorNat_comp',
        BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
      rw [BicatSquare.tensor_id_changeSides, BicatSquare.tensor_id_comp,
        BicatSquare.changeSides_changeSides, ← BicatSquare.comp_paste, ← BicatSquare.comp_paste,
        BicatSquare.comp_changeSides]
      conv_rhs =>
        arg 3
        rw [← BicatSquare.changeSides_refl (BicatSquare.comp
          (BicatSquare.tensor (BicatSquare.id (𝟙 (x.eval obj))) (slide obj hom y p))
          (BicatSquare.tensor (BicatSquare.id (𝟙 (x.eval obj))) (slide obj hom y q)))]
        rw [← BicatSquare.changeSides_refl (BicatSquare.comp
          (slide obj hom x (y.liftLayers p)) (slide obj hom x (y.liftLayers q)))]
      rw [BicatSquare.paste₃_changeSides, BicatSquare.paste₃_changeSides,
        BicatSquare.changeSides_changeSides]
      · congr 1
        · simp only [Iso.trans_assoc, tensorIso_trans, eqToIso_refl, Iso.refl_trans,
            Iso.trans_refl, compTensorLeft]
          ext
          simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
          change _ = tensorHom₂ (tensorId _ _).hom (𝟙 _) ▷ _ ≫ _ ◁ tensorHom₂ (tensorId _ _).hom
            (𝟙 _) ≫ _
          rw [reassoc_of% (HomFunctor.tensorComp_natural (tensorId (x.eval obj) (y.eval obj)).hom
            (𝟙 (p.eval obj hom)) (tensorId (x.eval obj) (y.eval obj)).hom (𝟙 (q.eval obj hom)))]
          refine congrArg (_ ≫ ·) ?_
          change tensorHom₂ _ _ = tensorHom₂ _ _ ≫ tensorHom₂ _ _
          rw [← HomFunctor.tensorHom₂_comp]
          refine congrArg₂ (fun a b ↦ tensorHom₂ a b) ?_ (by simp)
          have h := congrArg Iso.hom
            (tensorComp_id (x.eval obj) (y.eval obj))
          simp only [Iso.trans_hom, whiskerRightIso_hom] at h
          simp only [Iso.trans_hom, Category.assoc]
          rw [reassoc_of% h]
          bicategory
        · simp
      · ext; simp
      · rfl
      · simp only [Iso.trans_assoc, tensorIso_trans, eqToIso_refl, Iso.refl_trans, Iso.trans_refl,
          compTensorLeft]
      · rfl

end SymmetricMonoidalComputad.Word

end Canon

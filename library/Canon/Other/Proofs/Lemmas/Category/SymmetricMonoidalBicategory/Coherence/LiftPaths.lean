import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LayerPaths
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# Concatenation of lifted paths

A letter put in front of a concatenation gives the concatenation of the lifted paths, compatibly
with the comparisons of their values.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u o g

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B] {a b c d : B}

/-- Tensoring on the left respects the left unitor of composition. -/
theorem compTensorLeft_id_comp (L : B) (f : a ⟶ b) :
    (tensorId L a).inv ▷ tensorHom (𝟙 L) f ≫ (compTensorLeft L (𝟙 a) f).hom ≫
        tensorHom₂ (𝟙 (𝟙 L)) (λ_ f).hom = (λ_ (tensorHom (𝟙 L) f)).hom := by
  change _ ≫ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 L)).hom (𝟙 _)) ≫ _ = _
  rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp, Category.comp_id]
  rw [show tensorHom₂ (λ_ (𝟙 L)).hom (λ_ f).hom =
    tensor.map₂ (λ_ (𝟙 L ×ₘ f : (L, a) ⟶ (L, b))).hom from rfl, tensor.map₂_left_unitor]
  simp

/-- Tensoring on the left respects the right unitor of composition. -/
theorem compTensorLeft_comp_id (x : B) {p q : B} (f : p ⟶ q) :
    tensorHom (𝟙 x) f ◁ (tensorId x q).inv ≫ (compTensorLeft x f (𝟙 q)).hom ≫
        tensorHom₂ (𝟙 (𝟙 x)) (ρ_ f).hom = (ρ_ (tensorHom (𝟙 x) f)).hom := by
  change _ ≫ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 x)).hom (𝟙 _)) ≫ _ = _
  rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp, Category.comp_id,
    unitors_equal]
  rw [show tensorHom₂ (ρ_ (𝟙 x)).hom (ρ_ f).hom =
    tensor.map₂ (ρ_ (Prod.mkHom (𝟙 x) f : (x, p) ⟶ (x, q))).hom from rfl,
    tensor.map₂_right_unitor]
  simp

/-- Tensoring on the left respects the associator of composition. -/
theorem compTensorLeft_assoc (L : B) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compTensorLeft L f g).hom ▷ tensorHom (𝟙 L) h ≫ (compTensorLeft L (f ≫ g) h).hom ≫
        tensorHom₂ (𝟙 (𝟙 L)) (α_ f g h).hom =
      (α_ _ _ _).hom ≫ tensorHom (𝟙 L) f ◁ (compTensorLeft L g h).hom ≫
        (compTensorLeft L f (g ≫ h)).hom := by
  have h₀ := HomFunctor.tensorComp_natural (λ_ (𝟙 L)).hom (𝟙 (f ≫ g)) (𝟙 (𝟙 L)) (𝟙 h)
  have h₁ := HomFunctor.tensorComp_natural (𝟙 (𝟙 L)) (𝟙 f) (λ_ (𝟙 L)).hom (𝟙 (g ≫ h))
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.comp_id, Category.id_comp] at h₀ h₁
  change ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 L)).hom (𝟙 _)) ▷ _ ≫
      ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 L)).hom (𝟙 _)) ≫ _ =
    _ ≫ _ ◁ ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 L)).hom (𝟙 _)) ≫
      ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (λ_ (𝟙 L)).hom (𝟙 _))
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₀, reassoc_of% h₁, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp,
    ← HomFunctor.tensorHom₂_comp]
  have hA := tensor.map₂_associator (𝟙 L ×ₘ f : (L, a) ⟶ (L, b)) (𝟙 L ×ₘ g) (𝟙 L ×ₘ h)
  have hB : tensorHom₂ ((λ_ (𝟙 L)).hom ▷ 𝟙 L ≫ (λ_ (𝟙 L)).hom) (α_ f g h).hom =
      tensor.map₂ (α_ (𝟙 L ×ₘ f : (L, a) ⟶ (L, b)) (𝟙 L ×ₘ g) (𝟙 L ×ₘ h)).hom ≫
        tensorHom₂ (𝟙 L ◁ (λ_ (𝟙 L)).hom ≫ (λ_ (𝟙 L)).hom) (𝟙 (f ≫ g ≫ h)) := by
    rw [show tensor.map₂ (α_ (𝟙 L ×ₘ f : (L, a) ⟶ (L, b)) (𝟙 L ×ₘ g) (𝟙 L ×ₘ h)).hom =
      tensorHom₂ (α_ (𝟙 L) (𝟙 L) (𝟙 L)).hom (α_ f g h).hom from rfl,
      ← HomFunctor.tensorHom₂_comp, Category.comp_id]
    congr 1
    bicategory
  simp only [Category.comp_id, Category.id_comp] at hB ⊢
  rw [hB, hA]
  simp

/-- A letter put in front of a concatenation. -/
theorem Layers.lift_append {O : Type o} {G : List O → List O → Type g} (x : O) :
    ∀ {L L' L'' : List O} (p : Layers G L L') (q : Layers G L' L''),
      (p.append q).lift x = (p.lift x).append (q.lift x)
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons f p, q => congrArg (Layers.cons (.cons x f)) (Layers.lift_append x p q)

/-- The comparisons of a lifted concatenation agree. -/
theorem Layers.evalLift_append {O : Type o} {obj : O → B} {G : List O → List O → Type g}
    {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} (x : O) :
    ∀ {L L' L'' : List O} (p : Layers G L L') (q : Layers G L' L''),
      eqToHom (congrArg (Layers.eval obj hom) (Layers.lift_append x p q)) ≫
          (Layers.evalAppend obj hom (p.lift x) (q.lift x)).hom ≫
          ((Layers.evalLift obj hom x p).hom ▷ _ ≫ _ ◁ (Layers.evalLift obj hom x q).hom) ≫
          (compTensorLeft (obj x) (p.eval obj hom) (q.eval obj hom)).hom =
        (Layers.evalLift obj hom x (p.append q)).hom ≫
          tensorHom₂ (𝟙 (𝟙 (obj x))) (Layers.evalAppend obj hom p q).hom
  | _, _, _, .nil _, q => by
      have h := compTensorLeft_id_comp (obj x) (q.eval obj hom)
      have h' : (tensorId (obj x) _).inv ▷ tensorHom (𝟙 (obj x)) (q.eval obj hom) ≫
          (compTensorLeft (obj x) (𝟙 _) (q.eval obj hom)).hom =
          (λ_ (tensorHom (𝟙 (obj x)) (q.eval obj hom))).hom ≫
            tensorHom₂ (𝟙 (𝟙 (obj x))) (λ_ (q.eval obj hom)).inv := by
        rw [← h, Category.assoc, Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp,
          Iso.hom_inv_id, HomFunctor.tensorHom₂_id, Category.comp_id]
      simp only [Layers.evalAppend, Layers.evalLift, eqToHom_refl, Category.id_comp,
        Iso.symm_hom]
      calc _ = (λ_ ((q.lift x).eval obj hom)).inv ≫ (𝟙 _ ◁ (Layers.evalLift obj hom x q).hom) ≫
            ((tensorId (obj x) _).inv ▷ tensorHom (𝟙 (obj x)) (q.eval obj hom) ≫
              (compTensorLeft (obj x) (𝟙 _) (q.eval obj hom)).hom) := by
            rw [Category.assoc, ← whisker_exchange_assoc]
        _ = _ := by rw [h']; simp
  | _, _, _, .cons f p, q => by
      have ih := congrArg (fun z ↦ tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁ z)
        (Layers.evalLift_append (hom := hom) x p q)
      simp only [Bicategory.whiskerLeft_comp, Category.assoc] at ih
      have hA := compTensorLeft_assoc (obj x) (f.eval obj hom) (p.eval obj hom) (q.eval obj hom)
      have hN := HomFunctor.compTensorLeft_natural_right (obj x) (f.eval obj hom)
        (Layers.evalAppend obj hom p q).hom
      rw [show Layers.lift_append x (.cons f p) q =
        congrArg (Layers.cons (.cons x f)) (Layers.lift_append x p q) from rfl,
        Layers.eqToHom_cons (Layer.cons x f) (Layers.lift_append x p q)]
      obtain ⟨e, he⟩ : ∃ e, eqToHom (congrArg (Layers.eval obj hom)
        (Layers.lift_append x p q)) = e := ⟨_, rfl⟩
      rw [he] at ih ⊢
      simp only [Layers.evalAppend, Layers.evalLift, Iso.trans_hom, whiskerLeftIso_hom,
        Iso.symm_hom]
      have hA' : (α_ _ _ _).inv ≫ (compTensorLeft (obj x) (f.eval obj hom) (p.eval obj hom)).hom ▷
            tensorHom (𝟙 (obj x)) (q.eval obj hom) ≫
            (compTensorLeft (obj x) (f.eval obj hom ≫ p.eval obj hom) (q.eval obj hom)).hom =
          tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁
              (compTensorLeft (obj x) (p.eval obj hom) (q.eval obj hom)).hom ≫
            (compTensorLeft (obj x) (f.eval obj hom) (p.eval obj hom ≫ q.eval obj hom)).hom ≫
            tensorHom₂ (𝟙 (𝟙 (obj x)))
              (α_ (f.eval obj hom) (p.eval obj hom) (q.eval obj hom)).inv := by
        rw [Iso.inv_comp_eq, ← reassoc_of% hA, ← HomFunctor.tensorHom₂_comp, Category.id_comp,
          Iso.hom_inv_id, HomFunctor.tensorHom₂_id, Category.comp_id]
      calc _ = (tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁ e ≫
            tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁
              (Layers.evalAppend obj hom (p.lift x) (q.lift x)).hom ≫
            tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁
              (Layers.evalLift obj hom x p).hom ▷ (q.lift x).eval obj hom) ≫ (α_ _ _ _).inv ≫
            ((compTensorLeft (obj x) (f.eval obj hom) (p.eval obj hom)).hom ▷
                (q.lift x).eval obj hom ≫
              tensorHom (𝟙 (obj x)) (f.eval obj hom ≫ p.eval obj hom) ◁
                (Layers.evalLift obj hom x q).hom) ≫
            (compTensorLeft (obj x) (f.eval obj hom ≫ p.eval obj hom) (q.eval obj hom)).hom := by
            simp only [comp_whiskerRight, Category.assoc, Iso.trans_hom,
              associator_inv_naturality_middle_assoc]
            rfl
        _ = (tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁ e ≫
            tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁
              (Layers.evalAppend obj hom (p.lift x) (q.lift x)).hom ≫
            tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁
              (Layers.evalLift obj hom x p).hom ▷ (q.lift x).eval obj hom ≫
            tensorHom (𝟙 (obj x)) (f.eval obj hom) ◁
              tensorHom (𝟙 (obj x)) (p.eval obj hom) ◁ (Layers.evalLift obj hom x q).hom) ≫
            (α_ _ _ _).inv ≫ (compTensorLeft (obj x) (f.eval obj hom) (p.eval obj hom)).hom ▷
                tensorHom (𝟙 (obj x)) (q.eval obj hom) ≫
            (compTensorLeft (obj x) (f.eval obj hom ≫ p.eval obj hom) (q.eval obj hom)).hom := by
            rw [← whisker_exchange]
            simp only [Category.assoc, associator_inv_naturality_right_assoc]
        _ = _ := by
            rw [hA']
            simp only [Category.assoc]
            rw [reassoc_of% ih, reassoc_of% hN, ← HomFunctor.tensorHom₂_comp, Category.id_comp]
            simp only [Iso.trans_hom, Category.assoc]
            rfl

end Canon.SymmetricMonoidalBicategoryData

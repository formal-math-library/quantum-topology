import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# 2-cells between sentences and between their paths

A 2-cell between the values of two sentences matches one between their paths when the two are
natural along the squares of the sentences. Either determines the other, and matching is closed
under composition, inverses, whiskering and tensor products.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

universe w v u t g

/-- Whiskering with a weakly invertible 1-morphism behind is injective. -/
theorem WeakInverse.whiskerRight_injective {B : Type u} [Bicategory.{w, v} B] {a b c : B}
    {u : b ⟶ c} {v : c ⟶ b} (i : WeakInverse u v) {h k : a ⟶ b} {p q : h ⟶ k}
    (e : p ▷ u = q ▷ u) : p = q :=
  have := HomFunctor.isEquivalence_postcomp a i
  (postcomp a u).map_injective e

namespace SymmetricMonoidalComputad

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B}

section Lift

variable {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- A 2-cell between paths, with the letters of a word put in front. -/
def Word.liftCell : ∀ (x : Word O) {l l' : List O} {p q : Layers G l l'},
    (p.eval obj layerHom ⟶ q.eval obj layerHom) →
      ((x.liftLayers p).eval obj layerHom ⟶ (x.liftLayers q).eval obj layerHom)
  | .unit, _, _, _, _, m => m
  | .of a, _, _, p, q, m =>
      (Layers.evalLift obj layerHom a p).hom ≫ tensorHom₂ (𝟙 (𝟙 (obj a))) m ≫
        (Layers.evalLift obj layerHom a q).inv
  | .tensor x y, _, _, _, _, m => Word.liftCell x (Word.liftCell y m)

/-- Sliding through a reading is natural. -/
theorem Word.isNatural_slide : ∀ (x : Word O) {l l' : List O} {p q : Layers G l l'}
    (m : p.eval obj layerHom ⟶ q.eval obj layerHom),
    BicatSquare.IsNatural (x.slide obj layerHom p) (x.slide obj layerHom q)
      (tensorHom₂ (𝟙 (𝟙 (x.eval obj))) m) (x.liftCell m)
  | .unit, _, _, _, _, m =>
      SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_natural m
  | .of a, _, _, p, q, m =>
      (BicatSquare.isNatural_id (tensorHom₂ (𝟙 (𝟙 (obj a))) m)).changeSides (by simp)
        (by simp [Word.liftCell])
  | .tensor x y, _, _, p, q, m => by
      refine BicatSquare.IsNatural.paste
        (q := tensorHom₂ (𝟙 (𝟙 (x.eval obj))) (tensorHom₂ (𝟙 (𝟙 (y.eval obj))) m)) ?_
        (((BicatSquare.isNatural_id _).tensor (Word.isNatural_slide y m)).paste
          (Word.isNatural_slide x (y.liftCell m)))
      refine BicatSquare.IsNatural.changeSides
        (SymmetricMonoidalBicategory.isTransformation.associatorNat_natural (𝟙 (𝟙 (x.eval obj)))
          (𝟙 (𝟙 (y.eval obj))) m) ?_ (by simp)
      change tensorHom₂ _ (𝟙 _) ≫ _ = _ ≫ tensorHom₂ _ (𝟙 _)
      rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, HomFunctor.tensorHom₂_id]
      simp

end Lift

namespace LayerReading

variable {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  (R : LayerReading obj hom G layerHom) {x y z : Word O}

/-- A 2-cell between sentences matches a 2-cell between their paths in front of `l`. -/
def Matches {f g : Sentence H x y} (η : f.eval obj hom ⟶ g.eval obj hom) (l : List O)
    (m : (R.layers f l).eval obj layerHom ⟶ (R.layers g l).eval obj layerHom) : Prop :=
  BicatSquare.IsNatural (R.square f l) (R.square g l) (tensorHom₂ η (𝟙 (𝟙 (nest obj l)))) m

variable {R}

/-- An identity matches an identity. -/
theorem Matches.refl (f : Sentence H x y) (l : List O) : R.Matches (𝟙 (f.eval obj hom)) l (𝟙 _) :=
    by
  rw [Matches, HomFunctor.tensorHom₂_id]
  exact BicatSquare.isNatural_refl (R.square f l)

/-- Composites of matching cells match. -/
theorem Matches.trans {f g h : Sentence H x y} {η : f.eval obj hom ⟶ g.eval obj hom}
    {θ : g.eval obj hom ⟶ h.eval obj hom} {l : List O}
    {m : (R.layers f l).eval obj layerHom ⟶ (R.layers g l).eval obj layerHom}
    {n : (R.layers g l).eval obj layerHom ⟶ (R.layers h l).eval obj layerHom}
    (hη : R.Matches η l m) (hθ : R.Matches θ l n) : R.Matches (η ≫ θ) l (m ≫ n) := by
  simpa [Matches, ← HomFunctor.tensorHom₂_comp] using
    BicatSquare.IsNatural.trans hη hθ

/-- Inverses of matching cells match. -/
theorem Matches.inv {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom} {l : List O}
    {m : (R.layers f l).eval obj layerHom ≅ (R.layers g l).eval obj layerHom}
    (hη : R.Matches η.hom l m.hom) : R.Matches η.inv l m.inv :=
  BicatSquare.IsNatural.inv_cells (p := tensorIso η (Iso.refl (𝟙 (nest obj l)))) (q := m) hη

/-- Horizontal composites of matching cells match the concatenation. -/
theorem Matches.hcomp {f f' : Sentence H x y} {g g' : Sentence H y z}
    {η : f.eval obj hom ⟶ f'.eval obj hom} {θ : g.eval obj hom ⟶ g'.eval obj hom} {l : List O}
    {m : (R.layers f l).eval obj layerHom ⟶ (R.layers f' l).eval obj layerHom}
    {n : (R.layers g l).eval obj layerHom ⟶ (R.layers g' l).eval obj layerHom}
    (hη : R.Matches η l m) (hθ : R.Matches θ l n) :
    R.Matches (f := .comp f g) (g := .comp f' g')
      (η ▷ g.eval obj hom ≫ f'.eval obj hom ◁ θ) l
      ((Layers.evalAppend obj layerHom _ _).hom ≫ (m ▷ _ ≫ _ ◁ n) ≫
        (Layers.evalAppend obj layerHom _ _).inv) := by
  refine (BicatSquare.IsNatural.comp hη hθ).changeSides ?_ (by simp)
  have h₀ := HomFunctor.tensorComp_natural η (𝟙 (𝟙 (nest obj l))) θ (𝟙 (𝟙 (nest obj l)))
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id] at h₀
  change ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ _).hom) ≫ _ =
    _ ≫ (tensorComp _ _ _ _).hom ≫ tensorHom₂ (𝟙 _) (λ_ _).hom
  simp only [Category.assoc]
  rw [reassoc_of% h₀, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

/-- The square of a tensor product with a path is natural. -/
theorem isNatural_tensorPathSquare {x' : Word O} {m m' : List O}
    {f f' : x.eval obj ⟶ x'.eval obj} {η : f ⟶ f'}
    {p p' : Layers G (x.flatten m) (x'.flatten m)} {q q' : Layers G m m'}
    {s : BicatSquare (x.reading obj m) (x'.reading obj m) (tensorHom f (𝟙 (nest obj m)))
      (p.eval obj layerHom)}
    {s' : BicatSquare (x.reading obj m) (x'.reading obj m) (tensorHom f' (𝟙 (nest obj m)))
      (p'.eval obj layerHom)}
    {a : p.eval obj layerHom ⟶ p'.eval obj layerHom}
    {b : q.eval obj layerHom ⟶ q'.eval obj layerHom}
    (hs : BicatSquare.IsNatural s s' (tensorHom₂ η (𝟙 (𝟙 (nest obj m)))) a) :
    BicatSquare.IsNatural (tensorPathSquare s q) (tensorPathSquare s' q') (tensorHom₂ η b)
      ((Layers.evalAppend obj layerHom _ _).hom ≫ (a ▷ _ ≫ _ ◁ x'.liftCell b) ≫
        (Layers.evalAppend obj layerHom _ _).inv) := by
  refine (hs.comp (x'.isNatural_slide b)).changeSides ?_ (by simp)
  have h₀ := HomFunctor.tensorComp_natural η (𝟙 (𝟙 (nest obj m))) (𝟙 (𝟙 (x'.eval obj))) b
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp] at h₀
  change ((tensorComp _ _ _ _).hom ≫ tensorHom₂ (ρ_ f).hom (λ_ _).hom) ≫ _ =
    _ ≫ (tensorComp _ _ _ _).hom ≫ tensorHom₂ (ρ_ f').hom (λ_ _).hom
  simp only [Category.assoc]
  rw [reassoc_of% h₀, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

/-- Tensor products of matching cells match. -/
theorem Matches.tensor {x' y' : Word O} {f f' : Sentence H x x'} {g g' : Sentence H y y'}
    {η : f.eval obj hom ⟶ f'.eval obj hom} {θ : g.eval obj hom ⟶ g'.eval obj hom} {l : List O}
    {m : (R.layers f (y.flatten l)).eval obj layerHom ⟶
      (R.layers f' (y.flatten l)).eval obj layerHom}
    {n : (R.layers g l).eval obj layerHom ⟶ (R.layers g' l).eval obj layerHom}
    (hη : R.Matches η (y.flatten l) m) (hθ : R.Matches θ l n) :
    R.Matches (f := .tensor f g) (g := .tensor f' g') (tensorHom₂ η θ) l
      ((Layers.evalAppend obj layerHom _ _).hom ≫ (m ▷ _ ≫ _ ◁ x'.liftCell n) ≫
        (Layers.evalAppend obj layerHom _ _).inv) :=
  BicatSquare.IsNatural.paste
    (SymmetricMonoidalBicategory.isTransformation.associatorNat_natural η θ (𝟙 _))
    (((BicatSquare.isNatural_id η).tensor hθ).paste (isNatural_tensorPathSquare hη))

/-- A 2-cell between paths is determined by a cell that it matches. -/
theorem Matches.move_eq {f g : Sentence H x y} {η : f.eval obj hom ⟶ g.eval obj hom} {l : List O}
    {m m' : (R.layers f l).eval obj layerHom ⟶ (R.layers g l).eval obj layerHom}
    (h : R.Matches η l m) (h' : R.Matches η l m') : m = m' := by
  rw [Matches, BicatSquare.IsNatural] at h h'
  refine whiskerLeft_injective_of_iso (x.readingInverse obj l).counit ?_
  rw [← cancel_epi (R.square f l).hom, ← h, ← h']

/-- A cell between sentences is determined by a 2-cell of paths that it matches. -/
theorem Matches.cell_eq {f g : Sentence H x y} {η η' : f.eval obj hom ⟶ g.eval obj hom}
    {m : (R.layers f []).eval obj layerHom ⟶ (R.layers g []).eval obj layerHom}
    (h : R.Matches η [] m) (h' : R.Matches η' [] m) : η = η' := by
  rw [Matches, BicatSquare.IsNatural, ← h', cancel_mono] at h
  have e : tensorHom₂ η (𝟙 (𝟙 unit)) = tensorHom₂ η' (𝟙 (𝟙 unit)) :=
    (y.readingInverse obj []).whiskerRight_injective h
  refine (WeakInverse.ofEquivalence (rightUnitor (y.eval obj))).whiskerRight_injective ?_
  rw [← cancel_mono (rightUnitorNat (g.eval obj hom)).hom,
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural,
    SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_natural, e]

end LayerReading

end SymmetricMonoidalComputad

end Canon

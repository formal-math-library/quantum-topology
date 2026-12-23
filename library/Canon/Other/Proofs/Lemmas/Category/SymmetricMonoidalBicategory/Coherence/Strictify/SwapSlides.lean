import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeComposites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Elbows
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.TensorSlides

/-!
# Exchanges of letters slide

Exchanging the path of the braiding of two letters with a path further to the right is the
interchange of the exchange with that path, so the braiding of two letters slides as soon as the
slide moves of single layers are in the congruence.

## Main results

* `SymmetricMonoidalComputad.PathReading.mem_exchange_swap`.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

universe w v u t

namespace SymmetricMonoidalComputad.PathReading

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G : List O → List O → Type t}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- Two letters in front of a path, as one tensor product. -/
abbrev liftTwiceIso (a b : O) {l l' : List O} (q : Layers G l l') :
    ((q.lift b).lift a).eval obj layerHom ≅
      tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (q.eval obj layerHom)) :=
  (q.lift b).evalLift obj layerHom a ≪≫ tensorIso (Iso.refl _) (q.evalLift obj layerHom b)

/-- The exchange of the braiding of two letters is their slide, undone. -/
theorem exchange_swap (a b : O) {l l' : List O} (q : Layers G l l') :
    LayerReading.exchange ((swap (obj := obj) (G := G) (layerHom := layerHom) a b).square l)
        ((swap (obj := obj) (G := G) (layerHom := layerHom) a b).square l') q =
      whiskerRightIso (ρ_ _) _ ≪≫ whiskerLeftIso _ (liftTwiceIso b a q) ≪≫
        (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj layerHom)).symm ≪≫
        whiskerRightIso (liftTwiceIso a b q).symm _ ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
  refine Iso.ext (BicatSquare.IsNatural.eq_transport
    ((Word.tensor (.of a) (.of b)).readingInverse obj l) ?_).symm
  let sl : ∀ (x y : O), BicatSquare _ _ _ _ := fun x y =>
    BicatSquare.changeSides (tensorIso (tensorId (obj x) (obj y)) (Iso.refl _))
      (liftTwiceIso x y q).symm
      (associatorNat (𝟙 (obj x)) (𝟙 (obj y)) (q.eval obj layerHom))
  refine BicatSquare.IsNatural.congr
    (s := BicatSquare.comp (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (swapHeadSquare (obj a) (obj b) (nest obj l))) (sl b a))
    (t := BicatSquare.comp (sl a b) (BicatSquare.changeSides (Iso.refl _) (ρ_ _).symm
      (swapHeadSquare (obj a) (obj b) (nest obj l'))))
    (P := (associatorReadingIso (obj a) (obj b) (nest obj l)).symm)
    (Q := (associatorReadingIso (obj b) (obj a) (nest obj l')).symm)
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp (Word.isCompatible_slide_pair b a q).symm)
    ((Word.isCompatible_slide_pair a b q).symm.comp (BicatSquare.isCompatible_changeEnds _ _ _))
    ?_
  simp only [sl]
  have e : ∀ x y z : M, swapHeadSquare x y z = BicatSquare.equivalenceSquare (associator x y z)
      (tensorHom (braiding x y) (𝟙 z)) (associator y x z).hom := fun x y z => rfl
  rw [e, e]
  rw [BicatSquare.comp_changeSides, BicatSquare.comp_changeSides]
  refine (BicatSquare.isNatural_equivalenceSquare
    (associatorNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj layerHom))
    (BicatSquare.tensor (braidingNat (𝟙 (obj a)) (𝟙 (obj b)))
      (BicatSquare.id (q.eval obj layerHom)))
    (associatorNat (𝟙 (obj b)) (𝟙 (obj a)) (q.eval obj layerHom))).changeSides ?_ ?_
  · rw [isTransformation.braidingNat_id', ← BicatSquare.changeSides_refl
        (BicatSquare.id (q.eval obj layerHom)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides_id]
    simp [whiskerLeftIso, whiskerRightIso]
    erw [← comp_whiskerRight, ← SymmetricMonoidalBicategoryData.tensor.map₂_comp]
    simp
    erw [SymmetricMonoidalBicategoryData.tensor.map₂_id]
    simp
  · change _ = (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj layerHom)).inv ≫ _
    generalize swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj layerHom) = W
    generalize liftTwiceIso (G := G) (obj := obj) (layerHom := layerHom) a b q = E₁
    generalize liftTwiceIso (G := G) (obj := obj) (layerHom := layerHom) b a q = E₂
    dsimp [whiskerLeftIso, whiskerRightIso]
    calc
      _ = 𝟙 _ ⊗≫ swapHead (obj a) (obj b) (nest obj l) ◁ (E₂.inv ≫ E₂.hom) ⊗≫ W.inv ⊗≫
          E₁.inv ▷ swapHead (obj a) (obj b) (nest obj l') ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- Two letters in front of a path, one layer at a time. -/
theorem liftTwiceIso_cons (a b : O) {l l' l'' : List O} (f : Layer G l l') (p : Layers G l' l'') :
    liftTwiceIso (obj := obj) (layerHom := layerHom) a b (.cons f p) =
      whiskerLeftIso _ (liftTwiceIso a b p) ≪≫
        compTensorLeftTwice (obj a) (obj b) (f.eval obj layerHom) (p.eval obj layerHom) := by
  have hn := HomFunctor.compTensorLeft_natural_right (obj a)
    (tensorHom (𝟙 (obj b)) (f.eval obj layerHom)) (p.evalLift obj layerHom b).hom
  ext
  simp only [liftTwiceIso, Layers.evalLift]
  have h₁ : (tensorIso (Iso.refl (𝟙 (obj a))) (whiskerLeftIso ((Layer.cons b f).eval obj layerHom)
        (p.evalLift obj layerHom b) ≪≫ compTensorLeft (obj b) _ _)).hom =
      tensorHom₂ (𝟙 (𝟙 (obj a))) (tensorHom (𝟙 (obj b)) (f.eval obj layerHom) ◁
          (p.evalLift obj layerHom b).hom) ≫
        tensorHom₂ (𝟙 (𝟙 (obj a)))
          (compTensorLeft (obj b) (f.eval obj layerHom) (p.eval obj layerHom)).hom := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
    rfl
  change (_ ◁ ((p.lift b).evalLift obj layerHom a).hom ≫
      (compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) (f.eval obj layerHom))
        ((p.lift b).eval obj layerHom)).hom) ≫ (tensorIso (Iso.refl (𝟙 (obj a))) _).hom =
    tensorHom (𝟙 (obj a)) (tensorHom (𝟙 (obj b)) (f.eval obj layerHom)) ◁
        (((p.lift b).evalLift obj layerHom a).hom ≫
          tensorHom₂ (𝟙 (𝟙 (obj a))) (p.evalLift obj layerHom b).hom) ≫
      (compTensorLeft (obj a) (tensorHom (𝟙 (obj b)) (f.eval obj layerHom))
          (tensorHom (𝟙 (obj b)) (p.eval obj layerHom))).hom ≫
        tensorHom₂ (𝟙 (𝟙 (obj a)))
          (compTensorLeft (obj b) (f.eval obj layerHom) (p.eval obj layerHom)).hom
  rw [h₁, Category.assoc, ← reassoc_of% hn, Bicategory.whiskerLeft_comp, Category.assoc]

/-- The slide of an exchange past a path, one layer at a time. -/
theorem swapPath_conj {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ x₂ y₀ y₁ y₂ : B} {S₀ : x₀ ⟶ y₀}
    {S₁ : x₁ ⟶ y₁} {S₂ : x₂ ⟶ y₂} {U : x₀ ⟶ x₁} {U' : x₁ ⟶ x₂} {V : y₀ ⟶ y₁} {V' : y₁ ⟶ y₂}
    {U₀ : x₁ ⟶ x₂} {V₀ : y₁ ⟶ y₂} {W : x₀ ⟶ x₂} {W' : y₀ ⟶ y₂} {A : x₁ ⟶ y₂}
    (app : A ≅ U₀ ≫ S₂ ≫ 𝟙 y₂) (eU : U₀ ≅ U') (eV : V₀ ≅ V') (nf : BicatSquare U V S₀ S₁)
    (np : BicatSquare U' V' S₁ S₂) (n : BicatSquare W W' S₀ S₂) (kU : U ≫ U' ≅ W)
    (kV : V ≫ V' ≅ W') (h : BicatSquare.IsCompatible (BicatSquare.paste nf np) n kU kV) :
    whiskerLeftIso S₀ (whiskerLeftIso V eV ≪≫ kV) ≪≫ n ≪≫
        whiskerRightIso (whiskerLeftIso U eU ≪≫ kU).symm S₂ ≪≫
        whiskerLeftIso (U ≫ U₀) (ρ_ S₂).symm ≪≫ (whiskerLeftIso U app ≪≫ (α_ _ _ _).symm).symm =
      ((whiskerLeftIso S₀ (whiskerLeftIso V (λ_ V₀).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm) ≪≫
          whiskerRightIso (whiskerLeftIso S₀ (ρ_ V) ≪≫ nf ≪≫ whiskerLeftIso U (ρ_ S₁).symm) V₀ ≪≫
          (whiskerLeftIso U (whiskerLeftIso S₁ (λ_ V₀).symm ≪≫ (α_ _ _ _).symm) ≪≫
            (α_ _ _ _).symm).symm) ≪≫
        whiskerLeftIso U (whiskerLeftIso S₁ eV ≪≫ np ≪≫ whiskerRightIso eU.symm S₂ ≪≫
          whiskerLeftIso U₀ (ρ_ S₂).symm ≪≫ app.symm) := by
  simp only [BicatSquare.IsCompatible] at h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ S₀ ◁ V ◁ eV.hom ⊗≫ (S₀ ◁ kV.hom ≫ n.hom) ⊗≫ kU.inv ▷ S₂ ⊗≫
        U ◁ eU.inv ▷ S₂ ⊗≫ U ◁ app.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ S₀ ◁ V ◁ eV.hom ⊗≫ nf.hom ▷ V' ⊗≫ U ◁ np.hom ⊗≫ (kU.hom ≫ kU.inv) ▷ S₂ ⊗≫
        U ◁ eU.inv ▷ S₂ ⊗≫ U ◁ app.inv ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ ((S₀ ≫ V) ◁ eV.hom ≫ nf.hom ▷ V') ⊗≫ U ◁ np.hom ⊗≫
        U ◁ eU.inv ▷ S₂ ⊗≫ U ◁ app.inv ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}
  (h : IsLayerCongruence (obj := obj) (hom := layerHom) P)

include h

/-- The braiding of two letters slides in a congruence containing the slide moves. -/
theorem mem_exchange_swap (a b : O)
    (hslide : ∀ {L L' : List O} (f : Layer G L L'),
      P ((Move.slide a b f).eval obj layerHom))
    {l l' : List O} (q : Layers G l l') :
    P (p := ((swap (obj := obj) (G := G) (layerHom := layerHom) a b).path l).append
          ((q.lift a).lift b))
      (q := ((q.lift b).lift a).append
          ((swap (obj := obj) (G := G) (layerHom := layerHom) a b).path l'))
      (((swap (obj := obj) (G := G) (layerHom := layerHom) a b).path l).evalAppend obj _ _ ≪≫
        LayerReading.exchange ((swap (obj := obj) (G := G) (layerHom := layerHom) a b).square l)
          ((swap (obj := obj) (G := G) (layerHom := layerHom) a b).square l') q ≪≫
        (((q.lift b).lift a).evalAppend obj _ _).symm) := by
  have hp : ∀ {L L' : List O} (r : Layers G L L'),
      P (p := Layers.cons (.swap a b L) ((r.lift a).lift b))
        (q := ((r.lift b).lift a).append (.single (.swap a b L')))
        (whiskerLeftIso _ (liftTwiceIso b a r) ≪≫
          (swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (r.eval obj layerHom)).symm ≪≫
          whiskerRightIso (liftTwiceIso a b r).symm _ ≪≫ whiskerLeftIso _ (ρ_ _).symm ≪≫
          (((r.lift b).lift a).evalAppend obj layerHom (.single (.swap a b L'))).symm) := by
    intro L L' r
    induction r with
    | nil L =>
      convert h.refl (Layers.single (G := G) (.swap a b L)) using 1
      ext
      simp only [Layers.evalAppend, swapHeadNat_id]
      have e : ∀ x y : O, liftTwiceIso (obj := obj) (layerHom := layerHom) x y (Layers.nil L) =
          (tensorIso (Iso.refl _) (tensorId (obj y) (nest obj L)) ≪≫
            tensorId (obj x) (tensorObj (obj y) (nest obj L))).symm := fun x y => Iso.ext rfl
      rw [e, e]
      generalize tensorIso (Iso.refl (𝟙 (obj a))) (tensorId (obj b) (nest obj L)) ≪≫
        tensorId (obj a) (tensorObj (obj b) (nest obj L)) = T
      generalize tensorIso (Iso.refl (𝟙 (obj b))) (tensorId (obj a) (nest obj L)) ≪≫
        tensorId (obj b) (tensorObj (obj a) (nest obj L)) = T'
      simp [Layers.eval, whiskerLeftIso, whiskerRightIso]
      bicategory
    | @cons L L' L'' f r ih =>
      rw [liftTwiceIso_cons, liftTwiceIso_cons]
      have hx :=
          h.trans (h.append ((r.lift a).lift b) (hslide f)) (h.prepend (.cons a (.cons b f)) ih)
      convert hx using 1
      exact swapPath_conj _ _ _ _ _ _ _ _
        (swapHeadNat_symm_paste (obj a) (obj b) (f.eval obj layerHom) (r.eval obj layerHom))
  refine (congrArg (fun i => P (p := Layers.cons (.swap a b l) ((q.lift a).lift b))
    (q := ((q.lift b).lift a).append (.single (.swap a b l'))) i) (Iso.ext ?_)).mpr (hp q)
  rw [exchange_swap]
  simp only [swap, Layers.evalAppend]
  generalize swapHeadNat (𝟙 (obj a)) (𝟙 (obj b)) (q.eval obj layerHom) = W
  generalize liftTwiceIso (G := G) (obj := obj) (layerHom := layerHom) a b q = E₁
  generalize liftTwiceIso (G := G) (obj := obj) (layerHom := layerHom) b a q = E₂
  generalize ((q.lift b).lift a).evalAppend obj layerHom (.single (.swap a b l')) = A
  simp [whiskerLeftIso, whiskerRightIso]

end SymmetricMonoidalComputad.PathReading

end Canon

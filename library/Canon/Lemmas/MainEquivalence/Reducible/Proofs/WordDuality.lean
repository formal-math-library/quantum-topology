import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DualIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DualWords

/-!
# Duality for words of labels

Let `V` and `V'` be functors from labels to sheaves on a classifying stack with dual values.  Then
the maps from the product of the sheaf of a word with a sheaf `A` to a sheaf `Z` on local systems
are the maps from the exterior product of `A` with the crystal of the word to the value of the dual
labels at `Z`.  This is natural in `A`, `Z` and the word, and compatible with further factors of the
label at `x`.

## Main definitions

* `MainEquivalence.LabelWord.sheafMaps`: the maps from products with the sheaves of words.
* `MainEquivalence.LabelWord.dualSheaf`: the duality for one word.
* `MainEquivalence.LabelWord.dualMap`: the duality as a natural map.

## Main results

* `MainEquivalence.LabelWord.bijective_dualMap`: it is bijective.
* `MainEquivalence.LabelWord.whiskerLeft_comp_dualMap`: it is natural in `A`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace SatakeTheory.MainEquivalence.WordMaps.Map

variable {𝔚 𝒞 : Type*} [Quiver 𝔚] [Category* 𝒞] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞} {A B : WordMaps 𝔚 v W'}

/-- Natural maps from bijections in the other direction. -/
def ofEquiv (e : ∀ a T, B.Hom a T ≃ A.Hom a T)
    (hc : ∀ {a T T'} (r : B.Hom a T) (f : T ⟶ T'), e a T' (B.comp r f) = A.comp (e a T r) f)
    (hm : ∀ {a b} (i : a ⟶ b) {T} (r : B.Hom b T), e a T (B.map i r) = A.map i (e b T r))
    (hs : ∀ {a T} (r : A.Hom (v a) T), (e a _).symm (A.step r) = B.step ((e _ T).symm r)) :
    A.Map B where
  app {a T} r := (e a T).symm r
  app_comp r f := (Equiv.symm_apply_eq _).2 (by rw [hc, Equiv.apply_symm_apply])
  app_map i _ r := (Equiv.symm_apply_eq _).2 (by rw [hm, Equiv.apply_symm_apply])
  app_step r := hs r

theorem bijective_ofEquiv (e : ∀ a T, B.Hom a T ≃ A.Hom a T) (hc hm hs) (a : 𝔚) (T : 𝒞) :
    Function.Bijective ((ofEquiv e hc hm hs).app (a := a) (T := T)) :=
  (e a T).symm.bijective

end SatakeTheory.MainEquivalence.WordMaps.Map

namespace MainEquivalence.LabelWord

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {V : 𝒱 ⥤ sheafColours B} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ sheafColours B} [V'.Monoidal]
  (h : DualPairing V V')

/-- **Duality for a word.** -/
def dualSheaf (a : LabelWord x 𝒱) (A Z : sheafColours (localSystems X B)) :
    (a.sheaf V ⊗ A ⟶ Z) ≃ ExteriorHom (𝟙 _) A a.crystal (a.dualValues V' ⊗
      (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj Z) :=
  let _ := a.exactPairing h
  integralDual (W := a.values V) A Z

theorem dualSheaf_comp (a : LabelWord x 𝒱) {A Z Z' : sheafColours (localSystems X B)}
    (g : a.sheaf V ⊗ A ⟶ Z) (f : Z ⟶ Z') :
    a.dualSheaf h A Z' (g ≫ f) = a.dualSheaf h A Z g ≫
      (colourPullback (prod.map (𝟙 _) (𝟙 (pointTuples X a.length)))).map
        (a.dualValues V' ◁ (colourPullback (prod.fst _ (pointTuples X a.length))).map f) :=
  let _ := a.exactPairing h
  integralDual_comp (W := a.values V) g f

theorem dualSheaf_whiskerLeft (a : LabelWord x 𝒱) {A A' Z : sheafColours (localSystems X B)}
    (f : A' ⟶ A) (g : a.sheaf V ⊗ A ⟶ Z) :
    a.dualSheaf h A' Z (a.sheaf V ◁ f ≫ g) =
      (colourPullback (prod.fst _ (pointTuples X a.length))).map f ▷ _ ≫ a.dualSheaf h A Z g :=
  let _ := a.exactPairing h
  integralDual_whiskerLeft (W := a.values V) f g

/-- **Duality is natural** for maps of words. -/
theorem dualSheaf_map {a b : LabelWord x 𝒱} (i : a.Hom b) {A Z : sheafColours (localSystems X B)}
    (g : b.sheaf V ⊗ A ⟶ Z) : a.dualSheaf h A Z (i.value ▷ A ≫ g) =
      ExteriorHom.along (M := a.dualValues V' ⊗
          (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj Z)
        (M' := b.dualValues V' ⊗
          (colourPullback (prod.fst (localSystems X B) (pointTuples X b.length))).obj Z)
        i.tuples i.crystals ((pullProducts (i.pullValues i.tuples_labelPoints)).app Z)
          (b.dualSheaf h A Z g) := by
  let _ := a.exactPairing h
  let _ := b.exactPairing h
  rw [i.value_eq V, crystalMap_eq]
  refine integralDual_map (W := b.values V) (W₁ := a.values V) (φ := i.values V) ?_ i.crystals g
  exact (congrArg (fun p => _ ≫ SatakeTheory.MainEquivalence.mapPairing _ p)
    (b.evaluation_exactPairing h)).trans ((i.values_pairing h).trans
      (congrArg (_ ≫ ·) (a.evaluation_exactPairing h).symm))

/-- **Duality with a further factor** of the label at `x`. -/
theorem evaluate_dualSheaf_symm (L : 𝒱) (a : LabelWord x 𝒱) {A Z : sheafColours (localSystems X B)}
    (r : ExteriorHom (𝟙 _) A a.crystal (dualValues (x := x) V'
      { a with labels := (L ⊗ a.labels.1, a.labels.2) } ⊗
        (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj Z)) :
    let _ := exactValue x h L
    evaluate (W := (colourPullback (evaluationAt x B)).obj (V.obj L)) ((a.dualSheaf h A
      ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)) ⊗ Z)).symm
        (ExteriorHom.along (M := a.dualValues V' ⊗
            (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj
              ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)) ⊗ Z)) (𝟙 _)
          (eqToHom (colourPullback_obj_of_id rfl a.crystal).symm)
            (eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _) ≫
              (splitTensor (a.factorValues V' L)).app Z) r)) =
      (α_ _ _ _).inv ≫ (multiplyWord x V (𝟭 _) L a.labels.1 a.labels.2 a.crystal).hom ▷ A ≫
        (dualSheaf (x := x) h { a with labels := (L ⊗ a.labels.1, a.labels.2) } A Z).symm r := by
  let _ := a.exactPairing h
  let _ := exactPairing (x := x) h { a with labels := (L ⊗ a.labels.1, a.labels.2) }
  let _ := exactValue x h L
  have h₂ : multiplyIntegral ((α_ _ _ _).inv ≫
      (eqToHom (colourPullback_obj_of_comp rfl (V.obj L)).symm ▷ a.values V ≫
        (multiplyValues x V (𝟭 _) L a.labels.1 a.labels.2).hom) ▷
          (colourPullback (prod.snd (localSystems X B) (pointTuples X a.length))).obj a.crystal) =
        (multiplyWord x V (𝟭 _) L a.labels.1 a.labels.2 a.crystal).hom := by
    refine congrArg multiplyIntegral ?_
    rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc]
    rfl
  exact (evaluate_integralDual_symm (a.factorValues_pairing h L) r).trans
    (congrArg (fun t => _ ≫ t ▷ A ≫ _) h₂)

variable (x) in
/-- Products with the dual values at `x` are right adjoint to products with the values. -/
abbrev valueAdjunction (L : 𝒱) : tensorLeft ((colourPullback (evaluationAt x B)).obj (V.obj L)) ⊣
    tensorLeft ((colourPullback (evaluationAt x B)).obj (V'.obj (op L))) :=
  let _ := exactValue x h L
  tensorLeftAdjunction _ _

private theorem dualSheaf_symm_step (L : 𝒱) (a : LabelWord x 𝒱)
    {A Z : sheafColours (localSystems X B)}
    (r : ExteriorHom (𝟙 _) A a.crystal (dualValues (x := x) V'
      { a with labels := (L ⊗ a.labels.1, a.labels.2) } ⊗
        (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj Z)) :
    (a.dualSheaf h A ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)) ⊗ Z)).symm
        (ExteriorHom.along (M := a.dualValues V' ⊗
            (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj
              ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)) ⊗ Z)) (𝟙 _)
          (eqToHom (colourPullback_obj_of_id rfl a.crystal).symm)
            (eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _) ≫
              (splitTensor (a.factorValues V' L)).app Z) r) =
      (valueAdjunction x h L).homEquiv (a.sheaf V ⊗ A) Z (((α_ _ _ _).inv ≫
        (multiplyWord x V (𝟭 _) L a.labels.1 a.labels.2 a.crystal).hom ▷ A) ≫
          (dualSheaf (x := x) h { a with labels := (L ⊗ a.labels.1, a.labels.2) } A Z).symm r) := by
  let _ := exactValue x h L
  exact (Equiv.symm_apply_eq _).1 ((tensorLeftAdjunction_homEquiv_symm _).trans
    ((a.evaluate_dualSheaf_symm h L r).trans (Category.assoc _ _ _).symm))

/-- The maps from the products of the sheaves of words with a sheaf. -/
abbrev sheafMaps (L : 𝒱) (A : sheafColours (localSystems X B)) : WordMaps (LabelWord x 𝒱)
    (mul L).obj (tensorLeft ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)))) :=
  .ofSheaves (𝟭 _) (sheaves V ⋙q (tensorRight A).toPrefunctor) (valueAdjunction x h L) fun a =>
    (α_ _ _ _).inv ≫ (multiplyWord x V (𝟭 _) L a.labels.1 a.labels.2 a.crystal).hom ▷ A

/-- **Duality for words of labels**, as a natural map. -/
def dualMap (L : 𝒱) (A : sheafColours (localSystems X B)) :
    ((systemValues x V' L).maps (𝟙 (localSystems X B)) A).Map (sheafMaps h L A) :=
  .ofEquiv (fun a Z => a.dualSheaf h A Z) (fun {a _ _} g f => a.dualSheaf_comp h g f)
    (fun i _ g => dualSheaf_map h i g) fun {a _} r =>
      (congrArg (a.dualSheaf h A _).symm (a.step_systemValues V' L r)).trans
        (a.dualSheaf_symm_step h L r)

theorem bijective_dualMap (L : 𝒱) (A : sheafColours (localSystems X B)) (a : LabelWord x 𝒱)
    (Z : sheafColours (localSystems X B)) :
    Function.Bijective ((dualMap h L A).app (a := a) (T := Z)) :=
  WordMaps.Map.bijective_ofEquiv _ _ _ _ a Z

/-- The duality is natural in the sheaf `A`. -/
theorem whiskerLeft_comp_dualMap (L : 𝒱) (a : LabelWord x 𝒱)
    {A A' Z : sheafColours (localSystems X B)} (f : A' ⟶ A)
    (r : ExteriorHom (𝟙 _) A a.crystal (a.dualValues V' ⊗
      (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj Z)) :
    a.sheaf V ◁ f ≫ (dualMap h L A).app (a := a) (T := Z) r = (dualMap h L A').app (a := a) (T := Z)
      ((colourPullback (prod.fst _ (pointTuples X a.length))).map f ▷ _ ≫ r) :=
  (Equiv.eq_symm_apply _).2 ((a.dualSheaf_whiskerLeft h f _).trans
    (congrArg (_ ≫ ·) ((a.dualSheaf h A Z).apply_symm_apply r)))

end MainEquivalence.LabelWord

end

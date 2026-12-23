/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.UnitorMaps

/-!
# The natural unitors of the convolution

If for every factorisation with trivial `G` the unit maps are acyclic maps, convolution with `U`
on either side is naturally isomorphic to the identity of the homotopy category.

## Main results

* `OblomkovRozansky.nonempty_leftUnitorIso`, `OblomkovRozansky.nonempty_rightUnitorIso`.
-/

noncomputable section

open CategoryTheory TensorProduct MatrixFactorization

namespace OblomkovRozansky

open MatrixFactorization.EquivariantFactorization

variable {n : ℕ} {U : MixedFactorization (configurationSpace n 2) (potential n)}
  (hU : U.LeftTrivial) {ε : U.carrier →ₗ[ℂ] ℂ}

/-- The isomorphism with a factorisation with trivial `G`. -/
def trivialForm (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    X ≅ (coordinateSection (n := n) (0 : Fin 2)).trivialise X :=
  (coordinateSection (n := n) (0 : Fin 2)).trivialiseIso X

theorem trivialForm_leftTrivial
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    ((coordinateSection (n := n) (0 : Fin 2)).trivialise X).LeftTrivial :=
  (coordinateSection (n := n) (0 : Fin 2)).trivialise_rep_left X

/-- A functor on the homotopy category that is computed on factorisations by `cv` is the identity
as soon as the trivial forms of `cv` map naturally to those of the identity by isomorphisms. -/
theorem nonempty_iso_id_of_natural
    {L : LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) ⥤
      LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false)}
    {cv : MixedFactorization (configurationSpace n 2) (potential n) →
      MixedFactorization (configurationSpace n 2) (potential n)}
    {cvm : ∀ {Y Y'}, (Y ⟶ Y') → (cv Y ⟶ cv Y')}
    (α : ∀ Y, L.obj ((CategoryTheory.Quotient.functor _).obj Y) ≅
      (CategoryTheory.Quotient.functor (homotopic (S := configurationSpace n 2)
        (F := potential n))).obj (cv Y))
    (hα : ∀ {Y Y'} (φ : Y ⟶ Y'),
      L.map ((CategoryTheory.Quotient.functor _).map φ) ≫ (α Y').hom =
        (α Y).hom ≫ (CategoryTheory.Quotient.functor _).map (cvm φ))
    {T : MixedFactorization (configurationSpace n 2) (potential n) →
      MixedFactorization (configurationSpace n 2) (potential n)}
    (τ : ∀ X, X ≅ T X) (f : ∀ Y, T (cv (T Y)) ⟶ T Y)
    (hf : ∀ Y, IsIso ((CategoryTheory.Quotient.functor
      (homotopic (S := configurationSpace n 2) (F := potential n))).map (f Y)))
    (hnat : ∀ {Y Y'} (φ : T Y ⟶ T Y'),
      ((τ _).inv ≫ cvm φ ≫ (τ _).hom) ≫ f Y' = f Y ≫ φ) :
    Nonempty (L ≅ 𝟭 _) := by
  let Q : MixedFactorization (configurationSpace n 2) (potential n) ⥤ _ :=
    CategoryTheory.Quotient.functor homotopic
  let η : ∀ Y, L.obj (Q.obj Y) ≅ Q.obj Y := fun Y =>
    L.mapIso (Q.mapIso (τ Y)) ≪≫ α (T Y) ≪≫ Q.mapIso (τ (cv (T Y))) ≪≫
      @asIso _ _ _ _ (Q.map (f Y)) (hf Y) ≪≫ (Q.mapIso (τ Y)).symm
  refine ⟨NatIso.ofComponents (fun Y => η Y.as) fun {Y Y'} g => ?_⟩
  obtain ⟨φ, rfl⟩ := Q.map_surjective g
  obtain ⟨Y⟩ := Y
  obtain ⟨Y'⟩ := Y'
  show L.map (Q.map φ) ≫ (η Y').hom = (η Y).hom ≫ Q.map φ
  let φ₀ : T Y ⟶ T Y' := (τ Y).inv ≫ φ ≫ (τ Y').hom
  have h1 : L.map (Q.map φ) ≫ L.map (Q.map (τ Y').hom) =
      L.map (Q.map (τ Y).hom) ≫ L.map (Q.map φ₀) := by
    simp only [φ₀, ← Functor.map_comp, Iso.hom_inv_id_assoc]
  have h2 : Q.map (cvm φ₀) ≫ Q.map (τ (cv (T Y'))).hom ≫ Q.map (f Y') =
      Q.map (τ (cv (T Y))).hom ≫ Q.map (f Y) ≫ Q.map φ₀ := by
    rw [← Q.map_comp (f Y) φ₀, ← hnat φ₀]
    simp only [← Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  have h3 : Q.map φ₀ ≫ Q.map (τ Y').inv = Q.map (τ Y).inv ≫ Q.map φ := by
    simp only [φ₀, ← Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [η, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, Functor.mapIso_inv,
    Category.assoc]
  rw [reassoc_of% h1, reassoc_of% (hα φ₀), reassoc_of% h2, h3]

/-- The maps of factorisations of left unit maps form a natural family. -/
theorem homOfModuleHom_leftUnitMap_natural {Y Y' C C' :
    MixedFactorization (configurationSpace n 2) (potential n)}
    {e : C ≅ convolutionObj U Y} {e' : C' ≅ convolutionObj U Y'} {hY : Y.LeftTrivial} {hY' :
        Y'.LeftTrivial}
    {hC : C.LeftTrivial} {hC' : C'.LeftTrivial} (hε : ε ∘ₗ U.sign = ε)
    (hf : IsModuleHom (Ω := (configurationSpace n 2).InvariantForms) C.freeAction Y.freeAction
      (freeTotal hC) (freeTotal hY) (leftUnitMap e hC hU hY ε))
    (hf' : IsModuleHom (Ω := (configurationSpace n 2).InvariantForms) C'.freeAction Y'.freeAction
      (freeTotal hC') (freeTotal hY') (leftUnitMap e' hC' hU hY' ε))
    {φ : Y ⟶ Y'} {ψ : C ⟶ C'} (hψ : ψ ≫ e'.hom = e.hom ≫ convolutionHom (𝟙 U) φ) :
    ψ ≫ homOfModuleHom hf' = homOfModuleHom hf ≫ φ := by
  rw [← homOfModuleHom_freeMap (hX := hC) (hY := hC') ψ,
    ← homOfModuleHom_freeMap (hX := hY) (hY := hY') φ, ← homOfModuleHom_comp,
    ← homOfModuleHom_comp]
  congr 1
  exact LinearMap.ext fun x => leftUnitMap_natural hU hY hY' hC hC' hε hψ x

/-- **The left unitor.** -/
theorem nonempty_leftUnitorIso (hε : ε ∘ₗ U.sign = ε)
    (hacyc : ∀ (Y C : MixedFactorization (configurationSpace n 2) (potential n))
      (e : C ≅ convolutionObj U Y) (hC : C.LeftTrivial) (hY : Y.LeftTrivial),
      IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC) (freeTotal hY)
        (leftUnitMap e hC hU hY ε)) :
    Nonempty (Prod.sectR ((CategoryTheory.Quotient.functor
        (homotopic (S := configurationSpace n 2) (F := potential n))).obj U) _ ⋙ convolution n ≅
      𝟭 (LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false))) := by
  refine nonempty_iso_id_of_natural (cv := fun Y => convolutionObj U Y)
    (cvm := fun φ => convolutionHom (𝟙 U) φ) (fun Y => Iso.refl _) (fun {Y Y'} φ => ?_)
    trivialForm
    (fun Y => homOfModuleHom (hacyc _ _ (trivialForm (convolutionObj U
      ((coordinateSection (n := n) (0 : Fin 2)).trivialise Y))).symm (trivialForm_leftTrivial _)
      (trivialForm_leftTrivial _)).moduleHom)
    (fun Y => isIso_homOfModuleHom (potential_mem_leftInvariants n) _
      (hacyc _ _ _ (trivialForm_leftTrivial _) (trivialForm_leftTrivial _)).acyclic)
    fun {Y Y'} φ => ?_
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans ?_ (convolution_map (𝟙 U) φ)
    rw [CategoryTheory.Functor.map_id]
    rfl
  · exact homOfModuleHom_leftUnitMap_natural (Y := (coordinateSection (n := n) (0 :
      Fin 2)).trivialise Y)
      (Y' := (coordinateSection (n := n) (0 : Fin 2)).trivialise Y')
      (e := (trivialForm (convolutionObj U ((coordinateSection (n := n) (0 :
          Fin 2)).trivialise Y))).symm) (e' :=
              (trivialForm (convolutionObj U ((coordinateSection (n := n) (0 :
                  Fin 2)).trivialise Y'))).symm) hU hε _ _
      (by simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id])
/-- The maps of factorisations of right unit maps form a natural family. -/
theorem homOfModuleHom_rightUnitMap_natural {Y Y' C C' :
    MixedFactorization (configurationSpace n 2) (potential n)}
    {e : C ≅ convolutionObj Y U} {e' : C' ≅ convolutionObj Y' U} {hY : Y.LeftTrivial} {hY' :
        Y'.LeftTrivial}
    {hC : C.LeftTrivial} {hC' : C'.LeftTrivial}
    (hf : IsModuleHom (Ω := (configurationSpace n 2).InvariantForms) C.freeAction Y.freeAction
      (freeTotal hC) (freeTotal hY) (rightUnitMap e hC hU hY ε))
    (hf' : IsModuleHom (Ω := (configurationSpace n 2).InvariantForms) C'.freeAction Y'.freeAction
      (freeTotal hC') (freeTotal hY') (rightUnitMap e' hC' hU hY' ε))
    {φ : Y ⟶ Y'} {ψ : C ⟶ C'} (hψ : ψ ≫ e'.hom = e.hom ≫ convolutionHom φ (𝟙 U)) :
    ψ ≫ homOfModuleHom hf' = homOfModuleHom hf ≫ φ := by
  rw [← homOfModuleHom_freeMap (hX := hC) (hY := hC') ψ,
    ← homOfModuleHom_freeMap (hX := hY) (hY := hY') φ, ← homOfModuleHom_comp,
    ← homOfModuleHom_comp]
  congr 1
  exact LinearMap.ext fun x => rightUnitMap_natural hU hY hY' hC hC' hψ x

/-- **The right unitor.** -/
theorem nonempty_rightUnitorIso
    (hacyc : ∀ (Y C : MixedFactorization (configurationSpace n 2) (potential n))
      (e : C ≅ convolutionObj Y U) (hC : C.LeftTrivial) (hY : Y.LeftTrivial),
      IsAcyclicMap (potential n) C.freeAction Y.freeAction (freeTotal hC) (freeTotal hY)
        (rightUnitMap e hC hU hY ε)) :
    Nonempty (Prod.sectL _ ((CategoryTheory.Quotient.functor
        (homotopic (S := configurationSpace n 2) (F := potential n))).obj U) ⋙ convolution n ≅
      𝟭 (LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false))) := by
  refine nonempty_iso_id_of_natural (cv := fun Y => convolutionObj Y U)
    (cvm := fun φ => convolutionHom φ (𝟙 U)) (fun Y => Iso.refl _) (fun {Y Y'} φ => ?_)
    trivialForm
    (fun Y => homOfModuleHom (hacyc _ _ (trivialForm (convolutionObj
      ((coordinateSection (n := n) (0 : Fin 2)).trivialise Y) U)).symm (trivialForm_leftTrivial _)
      (trivialForm_leftTrivial _)).moduleHom)
    (fun Y => isIso_homOfModuleHom (potential_mem_leftInvariants n) _
      (hacyc _ _ _ (trivialForm_leftTrivial _) (trivialForm_leftTrivial _)).acyclic)
    fun {Y Y'} φ => ?_
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.trans ?_ (convolution_map φ (𝟙 U))
    rw [CategoryTheory.Functor.map_id]
    rfl
  · exact homOfModuleHom_rightUnitMap_natural (Y := (coordinateSection (n := n) (0 :
      Fin 2)).trivialise Y)
      (Y' := (coordinateSection (n := n) (0 : Fin 2)).trivialise Y')
      (e := (trivialForm (convolutionObj ((coordinateSection (n := n) (0 :
          Fin 2)).trivialise Y) U)).symm) (e' :=
              (trivialForm (convolutionObj ((coordinateSection (n := n) (0 :
                  Fin 2)).trivialise Y') U)).symm) hU _ _
      (by simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id])
end OblomkovRozansky

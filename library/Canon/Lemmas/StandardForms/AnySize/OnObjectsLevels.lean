import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.StandardForms.AnySize.OnObjects

/-!
# The levels of the full sub-(∞,2)-category on a family of objects

The full sub-(∞,2)-category on a family of objects of a 2-uple simplicial space `X` has the indices
of the family as its objects, with no loops.  Over a pair of labels `(i, j)` its level `(1, b)` is
the level `b` of the space of arrows of `X` from the object labelled `i` to the one labelled `j`.
When `X` is a 2-uple Segal space it satisfies the Segal condition in both directions.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_onObjects_labels`: the objects are the labels.
* `StandardForms.AnySize.isPullback_onObjectsHom`: the spaces of arrows.
* `StandardForms.AnySize.isSegalSpace_onObjects_obj`,
  `StandardForms.AnySize.isSegalSpace_onObjects_flip_obj`: the Segal conditions.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram (levelRelabel)

noncomputable section

namespace StandardForms.AnySize

variable (X : NUpleSimplicialSpace.{w} 2) {ι : Type w} (x : ι → X.Obj)

/-! ### Forgetting the labels -/

/-- At every bidegree the map that forgets the labels is the projection of a homotopy fibre
product. -/
theorem onObjects.forget_app_app (a b : SimplexCategoryᵒᵖ) :
    ((onObjects.forget X x).app a).app b =
      hoPullback.fst
        ((((vertexMaps 1).app ((splitFirst 1).obj X)).app a).app
          (op fun _ : Fin 1 => b.unop))
        ((((vertexPowers 1).map (labelPoints X x)).app a).app (op fun _ : Fin 1 => b.unop)) := by
  refine Eq.trans ?_ (Category.comp_id _)
  rfl

/-- Forgetting the labels takes an arrow with labelled ends to the arrow. -/
theorem onObjects.forget_labelledArrow (x : ι → ((truncation 1 1).obj X).Obj) (i j : ι)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    (((onObjects.forget X fun p => ofTruncObj X (x p)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (labelledArrow X x i j f) =
      (X.map (levelRelabel ⦋1⦌).op).app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) f) := by
  rw [onObjects.forget_app_app, labelledArrow]
  refine (NatTrans.comp_app_apply ..).symm.trans ?_
  erw [hoPullback.map_fst]
  rfl

/-- When the labels are all the objects and the levels with first index `0` have only constant
paths, the full sub-(∞,2)-category on the labels is everything. -/
theorem onObjects.isIso_forget
    (h₀ : ∀ k, HasConstantPaths ((((splitFirst 1).obj X).obj (op ⦋0⦌)).obj k))
    (hb : ∀ k, IsIso ((labelPoints X x).app k)) : IsIso (onObjects.forget X x) := by
  have : ∀ a b, IsIso (((onObjects.forget X x).app a).app b) := fun a b => by
    rw [onObjects.forget_app_app]
    have := hb (op fun _ : Fin 1 => b.unop)
    exact @HasConstantPaths.isIso_hoPullback_fst _ _ _
      (hasConstantPaths_vertexPower_obj (h₀ _) a) _ _
      (inferInstanceAs (IsIso ((vertexPower.obj a).map
        ((labelPoints X x).app (op fun _ : Fin 1 => b.unop)))))
  have : ∀ a, IsIso ((onObjects.forget X x).app a) := fun a => NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- Arrows with different labels at their ends are different. -/
theorem labels_eq_of_labelledArrow_eq {x : ι → ((truncation 1 1).obj X).Obj} {i j i' j' : ι}
    {f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj}
    {f' : (((truncation 1 1).obj X).homSpace (x i') (x j')).Obj}
    (h : labelledArrow X x i j f = labelledArrow X x i' j' f') : i = i' ∧ j = j' := by
  have key : ∀ (i j : ι) (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj),
      (hoPullback.snd _ _).app (op ⦋0⦌) (labelledArrow X x i j f) =
        (fun v => ![i, j] v : Fin 2 → ι) := by
    intro i j f
    refine (NatTrans.comp_app_apply ..).symm.trans ?_
    erw [hoPullback.map_snd]
    rfl
  have e := (key i j f).symm.trans ((congrArg _ h).trans (key i' j' f'))
  exact ⟨congrFun e 0, congrFun e 1⟩

/-! ### The objects -/

/-- The label of an object in the level `(0, b)`. -/
abbrev onObjectsLabel (b : SimplexCategory) :
    (((onObjects X x) _⦋0⦌).obj (op b)) ⟶
      (vertexPower.obj (op ⦋0⦌)).obj ((SimplicialObject.const (Type w)).obj ι) :=
  hoPullback.snd
    ((((vertexMaps 1).app ((splitFirst 1).obj X)).app (op ⦋0⦌)).app (op fun _ : Fin 1 => b))
    ((((vertexPowers 1).map (labelPoints X x)).app (op ⦋0⦌)).app (op fun _ : Fin 1 => b))

/-- **The objects of the full sub-(∞,2)-category on a family are the labels**, with no loops. -/
theorem isWeakEquivalence_onObjects_labels (b : SimplexCategory) :
    IsWeakEquivalence (onObjectsLabel X x b) :=
  have := isIso_vertexMaps_app_app_zero ((splitFirst 1).obj X) (op fun _ : Fin 1 => b)
  isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-! ### The spaces of arrows -/

/-- A map of cospans that changes the base by an isomorphism and keeps the first corner gives a
pullback square over the second corners. -/
theorem isPullback_hoPullback_map_of_isIso {U Y Y' Z Z' : SSet.{w}} {f₀ : U ⟶ Z} {g₀ : Y' ⟶ Z}
    {f : U ⟶ Z'} {g : Y ⟶ Z'} (b : Y' ⟶ Y) (γ : Z ⟶ Z') [IsIso γ] (hf : f₀ ≫ γ = 𝟙 U ≫ f)
    (hg : g₀ ≫ γ = b ≫ g) :
    IsPullback (hoPullback.map (𝟙 U) b γ hf hg) (hoPullback.snd f₀ g₀) (hoPullback.snd f g) b := by
  let m := hoPullback.map (f := f₀) (g := g₀) (f' := f) (g' := b ≫ g) (𝟙 U) (𝟙 Y') γ hf
    (by rw [Category.id_comp]; exact hg)
  have : IsIso m := hoPullback.isIso_map _ _ _ _ _
  have left : IsPullback m (hoPullback.snd f₀ g₀) (hoPullback.snd f (b ≫ g)) (𝟙 Y') :=
    IsPullback.of_horiz_isIso ⟨hoPullback.map_snd _ _ _ _ _⟩
  have h := left.paste_horiz (isPullback_hoPullback_map_snd b f g)
  simpa [m, hoPullback.map_comp] using h

/-- A pair of simplices as a simplex of the power by the two vertices of an arrow. -/
def pairPowerIso (A : SSet.{w}) : A ⊗ A ≅ (vertexPower.obj (op ⦋1⦌)).obj A where
  hom := vertexPower.lift (op ⦋1⦌) (Fin.cons (fst _ _) fun _ => snd _ _)
  inv := lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ rfl rfl
  inv_hom_id := vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- Two maps to the power by the vertices of an arrow agree when their two entries agree. -/
theorem pairPower_hom_ext {W A : SSet.{w}} {φ ψ : W ⟶ (vertexPower.obj (op ⦋1⦌)).obj A}
    (h₀ : φ ≫ vertexPower.π (op ⦋1⦌) A (0 : Fin 2) = ψ ≫ vertexPower.π (op ⦋1⦌) A (0 : Fin 2))
    (h₁ : φ ≫ vertexPower.π (op ⦋1⦌) A (1 : Fin 2) = ψ ≫ vertexPower.π (op ⦋1⦌) A (1 : Fin 2)) :
    φ = ψ :=
  vertexPower.hom_ext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

/-- The labels of the vertices of the levels `(1, b)`. -/
abbrev onObjectsLabels (b : SimplexCategory) :
    (((onObjects X x) _⦋1⦌).obj (op b)) ⟶
      (vertexPower.obj (op ⦋1⦌)).obj ((SimplicialObject.const (Type w)).obj ι) :=
  hoPullback.snd
    ((((vertexMaps 1).app ((splitFirst 1).obj X)).app (op ⦋1⦌)).app (op fun _ : Fin 1 => b))
    ((((vertexPowers 1).map (labelPoints X x)).app (op ⦋1⦌)).app (op fun _ : Fin 1 => b))

/-- The pair of labels of an arrow. -/
def labelPair (i j : ι) : (Δ[0] : SSet.{w}) ⟶
    (vertexPower.obj (op ⦋1⦌)).obj ((SimplicialObject.const (Type w)).obj ι) where
  app _ := ↾fun _ => ![i, j]
  naturality _ _ _ := rfl

/-- The arrows of `X` from the object labelled `i` to the one labelled `j`, as 1-morphisms with
these labels. -/
def onObjectsHom (i j : ι) (b : SimplexCategory) :
    (X.homSpace (x i) (x j)).obj (op fun _ : Fin 1 => b) ⟶ (((onObjects X x) _⦋1⦌).obj (op b)) :=
  hoPullback.map
    (f' := (((vertexMaps 1).app ((splitFirst 1).obj X)).app (op ⦋1⦌)).app
      (op fun _ : Fin 1 => b))
    (g' := (((vertexPowers 1).map (labelPoints X x)).app (op ⦋1⦌)).app (op fun _ : Fin 1 => b))
    (𝟙 _) (labelPair i j) (pairPowerIso _).hom
    (pairPower_hom_ext rfl rfl)
    (pairPower_hom_ext (SSet.yonedaEquiv.injective rfl) (SSet.yonedaEquiv.injective rfl))

/-- **The spaces of arrows of the full sub-(∞,2)-category are those of the ambient space between
the labelled objects.** -/
theorem isPullback_onObjectsHom (i j : ι) (b : SimplexCategory) :
    IsPullback (onObjectsHom X x i j b) (hoPullback.snd _ _) (onObjectsLabels X x b)
      (labelPair i j) := by
  exact isPullback_hoPullback_map_of_isIso (labelPair i j) (pairPowerIso _).hom _ _

/-- The inclusion of the spaces of arrows is natural in the index of the 2-morphisms. -/
theorem onObjectsHom_naturality (i j : ι) {b b' : SimplexCategory} (θ : b' ⟶ b) :
    onObjectsHom X x i j b ≫ ((onObjects X x) _⦋1⦌).map θ.op =
      (X.homSpace (x i) (x j)).map (Quiver.Hom.op fun _ : Fin 1 => θ) ≫
        onObjectsHom X x i j b' := by
  let ψ : (op ⦋1⦌, op fun _ : Fin 1 => b) ⟶ (op ⦋1⦌, op fun _ : Fin 1 => b') :=
    (𝟙 _, Quiver.Hom.op fun _ => θ)
  let φ : (op fun _ : Fin 1 => b : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ op fun _ : Fin 1 => b' :=
    Quiver.Hom.op fun _ => θ
  let V := Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X))
  let L := Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))
  let S := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let P := lift (X.objPoint (x i)) (X.objPoint (x j))
  refine Eq.trans (b := onObjectsHom X x i j b ≫ hoPullback.map _ _ _ (V.naturality ψ).symm
    (L.naturality ψ).symm) rfl (Eq.trans (Eq.trans (hoPullback.map_comp ..) (Eq.trans ?_
      (hoPullback.map_comp (α := _) (β := _) (γ := _) (hf := (S.naturality φ).symm)
        (hg := (P.naturality φ).symm) ..).symm)) rfl)
  congr 1
  · exact (Category.id_comp _).trans
      ((congrArg (· ≫ _) (congrArg (fun t => t.app _) (((splitFirst 1).obj X).map_id _))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  · exact pairPower_hom_ext rfl rfl

/-! ### The Segal conditions -/

/-- One index as a multi-index. -/
abbrev oneEntryIndex : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory

variable {X} (hX : IsNUpleSegal X)

include hX

/-- With the first index fixed, the levels of a 2-uple Segal space form a Segal space. -/
theorem isSegalSpace_splitFirst_obj (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (oneEntryIndex.op ⋙ ((splitFirst 1).obj X).obj a) := by
  have h := hX (0 : Fin 1).succ ((consAt 1 a.unop).obj fun _ => a.unop)
  rw [← NUpleSimplicialSpace.slice_curry_obj] at h
  have e : sliceFunctor (0 : Fin 1) (fun _ => a.unop) = oneEntryIndex :=
    Functor.pi_ext _ _ fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  rwa [NUpleSimplicialSpace.slice, e] at h

/-- With the second index fixed, the levels of a 2-uple Segal space form a Segal space. -/
theorem isSegalSpace_splitFirst_flip (b : SimplexCategory) :
    IsSegalSpace ((splitFirst 1).obj X ⋙ (evaluation _ _).obj (op (oneEntryIndex.obj b))) := by
  have h := hX 0 fun _ => b
  rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at h
  exact h.of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by simp)

/-- With the first index fixed, the full sub-(∞,2)-category on a family is a Segal space. -/
theorem isSegalSpace_onObjects_obj (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((onObjects X x).obj a) := by
  let S := (splitFirst 1).obj X
  let K : SSet.{w} := (SimplicialObject.const (Type w)).obj ι
  have := discrete_kanComplex ι
  have : SSet.KanComplex ((vertexPower.obj a).obj K) := kanComplex_vertexPower a K
  let Φ := oneEntryIndex.op ⋙ Prod.sectR a (Fin 1 → SimplexCategory)ᵒᵖ
  let f := Functor.uncurry.map ((vertexMaps 1).app S)
  let g := Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))
  suffices h : IsSegalSpace (hoPullbackFunctor (Functor.whiskerLeft Φ f)
      (Functor.whiskerLeft Φ g)) from h.of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
        fun φ => (Category.comp_id _).trans (Category.id_comp _).symm)
  refine isSegalSpace_hoPullbackFunctor _ _ ?_ ?_ ?_
  · let e : oneEntryIndex.op ⋙ S.obj a ≅ Φ ⋙ Functor.uncurry.obj S :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} φ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (S.obj a).map (oneEntryIndex.op.map φ) =
          (S.map (𝟙 a)).app _ ≫ (S.obj a).map (oneEntryIndex.op.map φ)
        simp
    exact (isSegalSpace_splitFirst_obj hX a).of_iso e
  · exact (isSegalSpace_comp_vertexPower_obj (isSegalSpace_splitFirst_obj hX (op ⦋0⦌)) a).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} φ => by simp [Φ, S])
  · exact (isSegalSpace_const ((vertexPower.obj a).obj K)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} φ => by simp [Φ])

/-- With the second index fixed, the full sub-(∞,2)-category on a family is a Segal space. -/
theorem isSegalSpace_onObjects_flip_obj (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((onObjects X x).flip.obj b) := by
  let S := (splitFirst 1).obj X
  let K : SSet.{w} := (SimplicialObject.const (Type w)).obj ι
  let k : (Fin 1 → SimplexCategory)ᵒᵖ := oneEntryIndex.op.obj b
  have : SSet.KanComplex K := discrete_kanComplex ι
  have : SSet.KanComplex ((S.obj (op ⦋0⦌)).obj k) := (isSegalSpace_splitFirst_flip hX b.unop).1 0
  let Φ := Prod.sectL SimplexCategoryᵒᵖ k
  let f := Functor.uncurry.map ((vertexMaps 1).app S)
  let g := Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))
  suffices h : IsSegalSpace (hoPullbackFunctor (Functor.whiskerLeft Φ f)
      (Functor.whiskerLeft Φ g)) from h.of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
        fun φ => (Category.comp_id _).trans (Category.id_comp _).symm)
  refine isSegalSpace_hoPullbackFunctor _ _ ?_ ?_ ?_
  · let e : S ⋙ (evaluation _ _).obj k ≅ Φ ⋙ Functor.uncurry.obj S :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (S.map φ).app k = (S.map φ).app k ≫ (S.obj a').map (𝟙 k)
        simp
    exact (isSegalSpace_splitFirst_flip hX b.unop).of_iso e
  · let e : vertexPower.flip.obj ((S.obj (op ⦋0⦌)).obj k) ≅
        Φ ⋙ Functor.uncurry.obj ((vertexPowers 1).obj (S.obj (op ⦋0⦌))) :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (vertexPower.map φ).app ((S.obj (op ⦋0⦌)).obj k) =
          (((vertexPowers 1).obj (S.obj (op ⦋0⦌))).map φ).app k ≫
            (((vertexPowers 1).obj (S.obj (op ⦋0⦌))).obj a').map (𝟙 k)
        simp
        rfl
    exact (isSegalSpace_vertexPower_flip_obj ((S.obj (op ⦋0⦌)).obj k)).of_iso e
  · exact (isSegalSpace_vertexPower_flip_obj K).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by simp [Φ])

end StandardForms.AnySize

import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors

/-!
# Products of torsors with a given torsor

Let `G` be the product of the groups `G₁` and `G₂` and `P` a torsor for `G₂` on `Z`.  For a scheme
`Y` over `Z` a torsor `E` for `G₁` on `Y` gives one for `G`, the product of `E` with the inverse
image of `P`.  It is determined by its maps to `E` and to `P`, and maps of torsors for `G₁` over
changes of `Y` give maps of the products in exactly one way.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.PairMaps`: the maps from a product of torsors to the factors.
* `AlgebraicGeometry.SchemeTorsor.PairMaps.ofComponents`: the map to a product with given
  components.
* `AlgebraicGeometry.SchemeTorsor.PairMaps.mapOver`: the map of products of a map of torsors.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_pairMaps`: products exist.
* `AlgebraicGeometry.SchemeTorsor.PairMaps.isPullback`: they are fibre products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits LanglandsTheory.BunPicard
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂]
  {Y Y' Z : Over B}

/-- **The maps from a torsor of a product of two groups to its factors**: a torsor on the same base
and a torsor on another one. -/
structure PairMaps (π₁ : G ⟶ G₁) (π₂ : G ⟶ G₂) (F : SchemeTorsor G Y) (E : SchemeTorsor G₁ Y)
    (P : SchemeTorsor G₂ Z) (y : Y ⟶ Z) where
  /-- The map to the first factor. -/
  left : F.tot ⟶ E.tot
  /-- The map to the second factor. -/
  right : F.tot ⟶ P.tot
  left_proj : left ≫ E.proj = F.proj
  right_proj : right ≫ P.proj = F.proj ≫ y
  act_left : F.act ≫ left = lift (fst _ _ ≫ left) (snd _ _ ≫ π₁) ≫ E.act
  act_right : F.act ≫ right = lift (fst _ _ ≫ right) (snd _ _ ≫ π₂) ≫ P.act

variable {π₁ : G ⟶ G₁} {π₂ : G ⟶ G₂} {F : SchemeTorsor G Y} {E : SchemeTorsor G₁ Y}
  {P : SchemeTorsor G₂ Z} {y : Y ⟶ Z} {F' : SchemeTorsor G Y'} {E' : SchemeTorsor G₁ Y'}
  {y' : Y' ⟶ Z} [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)]

variable (π₁ π₂ E P y) in
/-- **Products of torsors** with the inverse images of a torsor exist. -/
theorem exists_pairMaps : ∃ F : SchemeTorsor G Y, Nonempty (PairMaps π₁ π₂ F E P y) := by
  have := isMonHom_lift π₁ π₂
  refine ⟨ofGroupIso (E.prod (P.pullback y)) (lift π₁ π₂), ⟨
    { left := E.prodFst (P.pullback y)
      right := E.prodSnd (P.pullback y) ≫ P.pullbackFst y
      left_proj := rfl
      right_proj := ?_
      act_left := ?_
      act_right := ?_ }⟩⟩
  · change (E.prodSnd (P.pullback y) ≫ P.pullbackFst y) ≫ P.proj =
      (E.prodFst (P.pullback y) ≫ E.proj) ≫ y
    rw [Category.assoc, pullbackFst_proj, (E.isPullback_prodFst (P.pullback y)).w, Category.assoc]
  · change (lift (fst (E.prod (P.pullback y)).tot G)
      (snd (E.prod (P.pullback y)).tot G ≫ lift π₁ π₂) ≫ (E.prod (P.pullback y)).act) ≫
        E.prodFst (P.pullback y) =
      lift (fst (E.prod (P.pullback y)).tot G ≫ E.prodFst (P.pullback y))
        (snd (E.prod (P.pullback y)).tot G ≫ π₁) ≫ E.act
    simp [act_prodFst]
  · change (lift (fst (E.prod (P.pullback y)).tot G)
      (snd (E.prod (P.pullback y)).tot G ≫ lift π₁ π₂) ≫ (E.prod (P.pullback y)).act) ≫
        E.prodSnd (P.pullback y) ≫ P.pullbackFst y =
      lift (fst (E.prod (P.pullback y)).tot G ≫ E.prodSnd (P.pullback y) ≫ P.pullbackFst y)
        (snd (E.prod (P.pullback y)).tot G ≫ π₂) ≫ P.act
    rw [Category.assoc, act_prodSnd_assoc, P.act_pullbackFst y]
    simp only [← Category.assoc]
    exact congrArg (· ≫ P.act) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

namespace PairMaps

attribute [reassoc] left_proj act_left

/-- **The product is the fibre product** of its factors. -/
theorem isPullback (T : PairMaps π₁ π₂ F E P y) :
    IsPullback T.left T.right (E.proj ≫ y) P.proj := by
  have := isMonHom_lift π₁ π₂
  let P' := P.pullback y
  let r : F.tot ⟶ P'.tot := (P.isPullback_pullbackFst y).lift T.right F.proj T.right_proj
  have hr : r ≫ P'.proj = F.proj := (P.isPullback_pullbackFst y).lift_snd _ _ _
  have hr' : r ≫ P.pullbackFst y = T.right := (P.isPullback_pullbackFst y).lift_fst _ _ _
  have w : T.left ≫ E.proj = r ≫ P'.proj := T.left_proj.trans hr.symm
  have ar : F.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ π₂) ≫ P'.act := by
    apply (P.isPullback_pullbackFst y).hom_ext
    · rw [Category.assoc, hr', T.act_right, Category.assoc, act_pullbackFst, comp_lift_assoc,
        lift_fst_assoc, lift_snd, Category.assoc, hr']
    · rw [Category.assoc, hr, F.act_proj, Category.assoc, P'.act_proj, lift_fst_assoc,
        Category.assoc, hr]
  let φ : F ⟶ ofGroupIso (E.prod P') (lift π₁ π₂) :=
    { hom := (E.isPullback_prodFst P').lift _ _ w
      hom_proj := by
        change _ ≫ E.prodFst P' ≫ E.proj = _
        rw [IsPullback.lift_fst_assoc, T.left_proj]
      act_hom := by
        rw [ofGroupIso_act]
        change F.act ≫ _ = lift (fst F.tot G ≫ _) (snd F.tot G) ≫
          lift (fst (E.prod P').tot G) (snd (E.prod P').tot G ≫ lift π₁ π₂) ≫ (E.prod P').act
        apply (E.isPullback_prodFst P').hom_ext
        · simp [T.act_left, act_prodFst, comp_lift_assoc]
        · simp [ar, act_prodSnd, comp_lift_assoc] }
  have h : IsPullback T.left r E.proj P'.proj :=
    IsPullback.of_iso_pullback ⟨w⟩ (@asIso _ _ _ _ φ.hom (isIso_hom φ))
      (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)
  rw [← hr']
  exact (h.flip.paste_horiz (P.isPullback_pullbackFst y)).flip

variable (T : PairMaps π₁ π₂ F E P y)

include T in
/-- Maps to a product agree when their components do. -/
theorem hom_ext {A : Over B} {n n' : A ⟶ F.tot} (h₁ : n ≫ T.left = n' ≫ T.left)
    (h₂ : n ≫ T.right = n' ≫ T.right) : n = n' :=
  T.isPullback.hom_ext h₁ h₂

section Components

variable {f : Y' ⟶ Y} {l : F'.tot ⟶ E.tot} {r : F'.tot ⟶ P.tot} (hl : l ≫ E.proj = F'.proj ≫ f)
  (hr : r ≫ P.proj = F'.proj ≫ f ≫ y)
  (al : F'.act ≫ l = lift (fst _ _ ≫ l) (snd _ _ ≫ π₁) ≫ E.act)
  (ar : F'.act ≫ r = lift (fst _ _ ≫ r) (snd _ _ ≫ π₂) ≫ P.act)

/-- **The map to a product with given components.** -/
def ofComponents : MapOver f F' F :=
  have w : l ≫ E.proj ≫ y = r ≫ P.proj := by rw [reassoc_of% hl, hr]
  have h₁ : T.isPullback.lift l r w ≫ T.left = l := T.isPullback.lift_fst _ _ w
  have h₂ : T.isPullback.lift l r w ≫ T.right = r := T.isPullback.lift_snd _ _ w
  have ha : F'.act ≫ T.isPullback.lift l r w =
      lift (fst F'.tot G ≫ T.isPullback.lift l r w) (snd F'.tot G) ≫ F.act := by
    apply T.hom_ext
    · rw [Category.assoc, h₁, al, Category.assoc, T.act_left]
      simp [h₁]
    · rw [Category.assoc, h₂, ar, Category.assoc, T.act_right]
      simp [h₂]
  { hom := T.isPullback.lift l r w
    isPullback := isPullback_of_equivariant _ (by rw [← T.left_proj, reassoc_of% h₁, hl]) ha
    act_hom := ha }

@[reassoc (attr := simp)]
theorem ofComponents_left : (T.ofComponents hl hr al ar).hom ≫ T.left = l :=
  T.isPullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem ofComponents_right : (T.ofComponents hl hr al ar).hom ≫ T.right = r :=
  T.isPullback.lift_snd _ _ _

end Components

variable (T' : PairMaps π₁ π₂ F' E' P y') {f : Y' ⟶ Y} (hf : f ≫ y = y') (m : MapOver f E' E)

/-- **The map of products** of a map of torsors. -/
def mapOver : MapOver f F' F :=
  T.ofComponents (l := T'.left ≫ m.hom) (r := T'.right)
    (by rw [Category.assoc, m.isPullback.w, T'.left_proj_assoc]) (by rw [T'.right_proj, hf])
    (by rw [T'.act_left_assoc, m.act_hom]; simp [comp_lift_assoc]) T'.act_right

@[reassoc]
theorem mapOver_left : (mapOver T T' hf m).hom ≫ T.left = T'.left ≫ m.hom :=
  T.ofComponents_left _ _ _ _

@[reassoc]
theorem mapOver_right : (mapOver T T' hf m).hom ≫ T.right = T'.right :=
  T.ofComponents_right _ _ _ _

end PairMaps

end AlgebraicGeometry.SchemeTorsor

end

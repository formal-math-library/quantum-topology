import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomNFold
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SliceSpread
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeFamilies

/-!
# Classifications and slices

At a fixed first index an injectively fibrant `(n + 1)`-fold Segal space is an injectively fibrant
`n`-fold Segal space, whose classification in a direction is that of the next direction of the
whole space, at this index.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplex

/-- Putting a given simplex in front of multi-indices. -/
abbrev consFunctor {n : ℕ} (a : SimplexCategory) : MultiSimplex n ⥤ MultiSimplex (n + 1) :=
  (Functor.curry.obj (cons n)).obj a

end Canon.MultiSimplex

namespace Canon.MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)}

/-- The slices of an injectively fibrant space are injectively fibrant. -/
theorem isInjectivelyFibrant_slice (hX : IsInjectivelyFibrant X) (a : SimplexCategory) :
    IsInjectivelyFibrant (X.slice.obj (op a)) :=
  ((isInjectivelyFibrant_uncurry_slice hX).sectR (op a)).of_diagramIso
    (NatIso.ofComponents (fun k ↦ Iso.refl _) fun {k k'} f ↦ by
      change (X.slice.map (𝟙 _)).app k ≫ (X.slice.obj (op a)).map f ≫ 𝟙 _ =
        𝟙 _ ≫ (X.slice.obj (op a)).map f
      simp)

/-- Putting an index in front commutes with the maps of the fixed indices. -/
theorem consDirectionIso_naturality (j : Fin n) (a : SimplexCategory) {k k' : MultiSimplex n}
    (u : k ⟶ k') :
    Functor.whiskerRight ((directionFunctors j).map u) (consFunctor a) ≫
        (consDirectionIso j k' a).hom =
      (consDirectionIso j k a).hom ≫
        (directionFunctors j.succ).map ((consFunctor a).map u) := by
  refine NatTrans.ext (funext fun b ↦ funext fun l ↦ ?_)
  change (consFunctor a).map (((directionFunctors j).map u).app b) l ≫
      (eqToHom (cons_directionFunctor_obj j k' a b) : _ ⟶ _) l =
    (eqToHom (cons_directionFunctor_obj j k a b) : _ ⟶ _) l ≫ dite _ _ _
  rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
  cases l using Fin.cases with
  | zero =>
    rw [dif_neg (Fin.succ_ne_zero j).symm]
    exact (Category.id_comp _).trans (((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
      (Category.id_comp _)).trans (eqToHom_trans _ _))).trans (eqToHom_trans _ _))).symm
  | succ l =>
    by_cases h : l = j
    · refine (congrArg (· ≫ _) (dif_pos h)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (dif_pos (congrArg Fin.succ h))).symm)
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    · refine (congrArg (· ≫ _) (dif_neg h)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (dif_neg (by simpa using h))).symm)
      change (_ ≫ u l ≫ _) ≫ _ = _ ≫ _ ≫ u l ≫ _
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
      exact (congrArg (_ ≫ ·) (congrArg (u l ≫ ·) (eqToHom_trans _ _))).trans
        (eqToHom_trans_assoc _ _ _).symm

variable (X)

/-- The directions of a slice are the later directions of the space. -/
def sliceDirectionIso (a : SimplexCategory) (j : Fin n) (k : MultiSimplex n) :
    (X.slice.obj (op a)).direction j k ≅ X.direction j.succ ((consFunctor a).obj k) :=
  (Functor.isoWhiskerRight (NatIso.op (consDirectionIso j k a)).symm X :)

/-- The slices of an injectively fibrant `(n + 1)`-fold Segal space are `n`-fold Segal spaces. -/
theorem IsNFoldSegalSpace.slice {X : MultiSimplicialSpace.{u} (n + 1)} (hN : X.IsNFoldSegalSpace)
    (a : SimplexCategory) : (X.slice.obj (op a)).IsNFoldSegalSpace where
  isKan _ := hN.isKan _
  isSegal j k := (hN.isSegal j.succ _).of_levelwise (F := (sliceDirectionIso X a j k).inv)
    (fun b ↦ IsWeakEquivalence.of_isIso ((sliceDirectionIso X a j k).inv.app b))
    fun _ ↦ hN.isKan _
  essentiallyConstant _ _ hk := hN.isWeakEquivalence_slice_toZeroAbove a hk

/-- The vertices along a direction of a slice are those along the next direction. -/
def directionVerticesSliceIso (a : SimplexCategory) (i : Fin n) :
    directionVertices i (X.slice.obj (op a)) ≅
      (consFunctor a).op ⋙ directionVertices i.succ X :=
  NatIso.ofComponents
    (fun k ↦ (Functor.isoWhiskerRight (sliceDirectionIso X a i k.unop)
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) :))
    fun {k k'} u ↦ by
      refine NatTrans.ext (funext fun b ↦ ?_)
      change (X.map
          ((consFunctor a).map (((directionFunctors i).map u.unop).app b.unop)).op).app _ ≫
          (X.map ((consDirectionIso i k'.unop a).inv.app b.unop).op).app _ =
        (X.map ((consDirectionIso i k.unop a).inv.app b.unop).op).app _ ≫
          (X.map (((directionFunctors i.succ).map
            ((consFunctor a).map u.unop)).app b.unop).op).app _
      have key := (Iso.inv_comp_eq ((consDirectionIso i k'.unop a).app b.unop)).2
        ((Category.assoc _ _ _).symm.trans
          ((Iso.comp_inv_eq ((consDirectionIso i k.unop a).app b.unop)).2
            (NatTrans.congr_app (consDirectionIso_naturality i a u.unop) b.unop).symm)).symm
      exact congrArg (fun f ↦ NatTrans.app f (op ⦋0⦌)) ((X.map_comp _ _).symm.trans
        ((congrArg (fun f ↦ X.map (Quiver.Hom.op f)) key).trans (X.map_comp _ _)))

/-- Vanishing above a direction commutes with putting an index in front. -/
theorem zeroAbove_succ_cons (a : SimplexCategory) (i : Fin n) (k : MultiSimplex n) :
    zeroAbove i.succ ((consFunctor a).obj k) = (consFunctor a).obj (zeroAbove i k) := by
  funext l
  cases l using Fin.cases with
  | zero => exact if_neg (Fin.not_lt_zero _)
  | succ l =>
    change ite _ _ _ = ite _ _ _
    exact if_congr Fin.succ_lt_succ_iff rfl rfl

/-- The collapse above a direction commutes with putting an index in front. -/
theorem toZeroAbove_succ_cons (a : SimplexCategory) (i : Fin n) (k : MultiSimplex n) :
    toZeroAbove i.succ ((consFunctor a).obj k) =
      (consFunctor a).map (toZeroAbove i k) ≫ eqToHom (zeroAbove_succ_cons a i k).symm := by
  funext l
  change dite _ _ _ = (consFunctor a).map (toZeroAbove i k) l ≫
    (eqToHom (zeroAbove_succ_cons a i k).symm : _ ⟶ _) l
  rw [Functor.eqToHom_proj]
  cases l using Fin.cases with
  | zero =>
    exact (dif_neg (Fin.not_lt_zero _)).trans (Category.id_comp _).symm
  | succ l =>
    change _ = dite _ _ _ ≫ _
    by_cases h : i < l
    · refine (dif_pos (Fin.succ_lt_succ_iff.2 h)).trans
        (Eq.trans ?_ (congrArg (· ≫ _) (dif_pos h)).symm)
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm
    · refine (dif_neg (fun e ↦ h (Fin.succ_lt_succ_iff.1 e))).trans
        (Eq.trans ?_ (congrArg (· ≫ _) (dif_neg h)).symm)
      exact (eqToHom_trans _ _).symm

private theorem directionObjects_succ_eq (a : SimplexCategory) (i : Fin n) (k : MultiSimplex n) :
    directionObjects i.succ X (op ((consFunctor a).obj k)) =
      (SSet.core
        ((directionVertices i.succ X).obj (op ((consFunctor a).obj (zeroAbove i k))))).image
        ((directionVertices i.succ X).map ((consFunctor a).map (toZeroAbove i k)).op) := by
  refine le_antisymm ?_ ?_ <;> rintro l _ ⟨x, hx, rfl⟩
  · refine ⟨((directionVertices i.succ X).map
        (eqToHom (zeroAbove_succ_cons a i k).symm).op).app l x,
      SSet.core_le_preimage _ l hx, ?_⟩
    refine ((congrArg (fun f ↦ ((directionVertices i.succ X).map (Quiver.Hom.op f)).app l x)
      (toZeroAbove_succ_cons a i k)).trans ?_).symm
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((directionVertices i.succ X).map_comp _ _) l) x
  · refine ⟨((directionVertices i.succ X).map (eqToHom (zeroAbove_succ_cons a i k)).op).app l x,
      SSet.core_le_preimage _ l hx, ?_⟩
    have e : toZeroAbove i.succ ((consFunctor a).obj k) ≫ eqToHom (zeroAbove_succ_cons a i k) =
        (consFunctor a).map (toZeroAbove i k) := by
      rw [toZeroAbove_succ_cons, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    refine (Eq.trans ?_ (congrArg (fun f ↦ ((directionVertices i.succ X).map
      (Quiver.Hom.op f)).app l x) e))
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((directionVertices i.succ X).map_comp _ _) l) x).symm

/-- Images of cores are carried along by natural maps. -/
private theorem image_core_le_preimage {C : Type*} [Category C] {D D' : C ⥤ SSet.{u}} (F : D ⟶ D')
    {z k : C} (t : z ⟶ k) :
    (SSet.core (D.obj z)).image (D.map t) ≤
      ((SSet.core (D'.obj z)).image (D'.map t)).preimage (F.app k) := by
  rintro l _ ⟨x, hx, rfl⟩
  exact ⟨(F.app z).app l x, SSet.core_le_preimage (F.app z) l hx,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality t) l) x).symm⟩

private theorem directionObjects_le_sliceHom (a : SimplexCategory) (i : Fin n)
    (k : (MultiSimplex n)ᵒᵖ) :
    directionObjects i (X.slice.obj (op a)) k ≤
      (directionObjects i.succ X (op ((consFunctor a).obj k.unop))).preimage
        ((directionVerticesSliceIso X a i).hom.app k) := by
  have h := image_core_le_preimage (directionVerticesSliceIso X a i).hom (toZeroAbove i k.unop).op
  intro l y hy
  exact (directionObjects_succ_eq X a i k.unop).ge l (h l hy)

private theorem directionObjects_le_sliceInv (a : SimplexCategory) (i : Fin n)
    (k : (MultiSimplex n)ᵒᵖ) :
    directionObjects i.succ X (op ((consFunctor a).obj k.unop)) ≤
      (directionObjects i (X.slice.obj (op a)) k).preimage
        ((directionVerticesSliceIso X a i).inv.app k) := by
  have h := image_core_le_preimage (directionVerticesSliceIso X a i).inv (toZeroAbove i k.unop).op
  intro l y hy
  exact h l ((directionObjects_succ_eq X a i k.unop).le l hy)

/-- The classifications along a direction of a slice are those along the next direction. -/
noncomputable def classifyFamilySliceIso (a : SimplexCategory) (i : Fin n) :
    classifyFamily i (X.slice.obj (op a)) ≅ (consFunctor a).op ⋙ classifyFamily i.succ X :=
  NatIso.ofComponents
    (fun k ↦
      { hom := pinnedDiagramMap _ (directionObjects_le_sliceHom X a i k)
        inv := pinnedDiagramMap _ (directionObjects_le_sliceInv X a i k)
        hom_inv_id := (pinnedDiagramMap_comp _ _ (directionObjects_le_sliceHom X a i k)
            (directionObjects_le_sliceInv X a i k) (fun l x hx ↦
              directionObjects_le_sliceInv X a i k l
                (directionObjects_le_sliceHom X a i k l hx))).symm.trans
          ((pinnedDiagramMap_congr ((directionVerticesSliceIso X a i).hom_inv_id_app k) _
            (fun _ _ hx ↦ hx)).trans (pinnedDiagramMap_id _ _))
        inv_hom_id := (pinnedDiagramMap_comp _ _ (directionObjects_le_sliceInv X a i k)
            (directionObjects_le_sliceHom X a i k) (fun l x hx ↦
              directionObjects_le_sliceHom X a i k l
                (directionObjects_le_sliceInv X a i k l hx))).symm.trans
          ((pinnedDiagramMap_congr ((directionVerticesSliceIso X a i).inv_hom_id_app k) _
            (fun _ _ hx ↦ hx)).trans (pinnedDiagramMap_id _ _)) })
    fun {k k'} u ↦ by
      refine (pinnedDiagramMap_comp _ _ (directionObjects_le_preimage i _ u)
        (directionObjects_le_sliceHom X a i k') (fun l x hx ↦
          directionObjects_le_sliceHom X a i k' l
            (directionObjects_le_preimage i _ u l hx))).symm.trans
        ((pinnedDiagramMap_congr ((directionVerticesSliceIso X a i).hom.naturality u) _ _).trans
          (pinnedDiagramMap_comp _ _ (directionObjects_le_sliceHom X a i k)
            (directionObjects_le_preimage i.succ X ((consFunctor a).op.map u)) (fun l x hx ↦
              directionObjects_le_preimage i.succ X ((consFunctor a).op.map u) l
                (directionObjects_le_sliceHom X a i k l hx))))

/-- The classification in a direction of a slice is the slice of that in the next direction. -/
noncomputable def classifySliceIso (a : SimplexCategory) (i : Fin n) :
    classify i (X.slice.obj (op a)) ≅ (classify i.succ X).slice.obj (op a) :=
  (Functor.isoWhiskerLeft (Functor.prod' (𝟭 _) (Pi.eval _ i).op)
    (Functor.uncurry.mapIso (classifyFamilySliceIso X a i)) :)

end Canon.MultiSimplicialSpace

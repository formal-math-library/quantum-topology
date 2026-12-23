import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CompletePower
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Interchange
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MultiPower
import Mathlib.Tactic.IntervalCases

/-!
# Completeness in all directions and at all indices

An injectively fibrant complete `n`-fold Segal space is complete in each direction at every index:
essential constancy treats a vanishing next index, interchange treats the index one, and the Segal
condition treats the others. So its exponential by any multi-simplicial space is complete Segal in
each direction.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace Canon

namespace SimplicialSpace

variable {X : SimplicialSpace.{u}}

/-- A discretely fibrant Segal space is complete exactly when restriction to the first vertex of
the walking chain is a trivial fibration. -/
theorem IsDiscretelyFibrant.isCompleteSegalSpace_iff (hF : X.IsDiscretelyFibrant)
    (hS : X.IsSegalSpace) :
    X.IsCompleteSegalSpace ↔ X.restrictionEquivalences invertibleChainVertex := by
  rw [hF.restrictionEquivalences_iff, ← hF.isWeakEquivalence_toInvertibleEdges_iff hS]
  exact ⟨fun h ↦ h.complete, fun h ↦ ⟨hS, h⟩⟩

end SimplicialSpace

namespace MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ} {Z : MultiSimplicialSpace.{u} n}

/-- A direction does not depend on the index in that direction. -/
theorem direction_update (Z : MultiSimplicialSpace.{u} n) (i : Fin n) (k : MultiSimplex n)
    (x : SimplexCategory) : Z.direction i (Function.update k i x) = Z.direction i k := by
  refine congrArg (fun F : Fin n → (SimplexCategory ⥤ SimplexCategory) ↦
    (Functor.pi' F).op ⋙ Z) (funext fun l ↦ ?_)
  by_cases h : l = i
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Function.update_of_ne h]

/-- Letting a coordinate vary puts the variable in that coordinate. -/
theorem directionFunctor_obj (j : Fin n) (k : MultiSimplex n) (b : SimplexCategory) :
    (directionFunctor j k).obj b = Function.update k j b := funext fun l ↦ by
  by_cases h : l = j
  · subst h
    rw [directionFunctor_obj_self, Function.update_self]
  · rw [directionFunctor_obj_of_ne h, Function.update_of_ne h]

/-- The exponential of an injectively fibrant `n`-uple Segal space is Segal in each direction. -/
theorem isSegalSpace_direction_diagramExp (hZ : Z.IsNUpleSegalSpace) (hZ' : IsInjectivelyFibrant Z)
    (W : MultiSimplicialSpace.{u} n) (i : Fin n) (k : MultiSimplex n) :
    (direction (diagramExp W Z) i k).IsSegalSpace := by
  have hW := isInjectivelyFibrant_diagramExp W hZ'
  have hK : ∀ a, SSet.KanComplex ((direction (diagramExp W Z) i k).obj a) := fun a ↦
    hW.kanComplex_obj _
  refine ⟨hK, fun m l ↦ ((isDiscretelyFibrant_direction hW i k).isHomotopyPullback_iff hK m l).2 ?_⟩
  obtain ⟨e⟩ := nonempty_arrowIso_spineMap (direction (diagramExp W Z) i k) m l
  refine (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1 ?_
  exact restrictionEquivalences_direction_diagramExp i hZ' _ (fun j ↦
    restrictionEquivalences_of_innerAnodyne (isDiscretelyFibrant_direction hZ' i j)
      (hZ.isSegal i j) ((innerAnodyne_spine m l).whiskerLeft _)) W k

/-- In a second direction completeness propagates from the indices zero and one. -/
theorem isCompleteSegalSpace_direction_of_segal (hZ : Z.IsNUpleSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) {i j : Fin n} (hij : i ≠ j) (k : MultiSimplex n)
    (h : ∀ a : ℕ, a ≤ 1 → (Z.direction i (Function.update k j ⦋a⦌)).IsCompleteSegalSpace) :
    (Z.direction i k).IsCompleteSegalSpace := by
  let k' := Function.update k i ⦋0⦌
  let f₀ := (alongDirection i (fun _ ↦ ⦋0⦌)).map (discreteSpaceMap invertibleChainVertex.{u})
  let F := (MonoidalClosed.pre f₀).app Z
  -- completeness at an index is a level of this map
  have key : ∀ l : MultiSimplex n, l i = ⦋0⦌ →
      ((Z.direction i l).IsCompleteSegalSpace ↔ IsWeakEquivalence (F.app (op l))) := fun l hl ↦ by
    rw [(isDiscretelyFibrant_direction hZ' i l).isCompleteSegalSpace_iff (hZ.isSegal i l),
      mapSpace.isWeakEquivalence_pre_app_iff, isWeakEquivalence_precomp_alongCorep_iff i hZ',
      hl, restrictionEquivalences_point_tensor_iff]
  let G := Functor.whiskerLeft (directionFunctor j k').op F
  have hG : ∀ a : ℕ, IsWeakEquivalence (G.app (op ⦋a⦌)) ↔
      (Z.direction i (Function.update k j ⦋a⦌)).IsCompleteSegalSpace := fun a ↦ by
    rw [← direction_update Z i (Function.update k j ⦋a⦌) ⦋0⦌, key _ (Function.update_self _ _ _)]
    change IsWeakEquivalence (F.app (op ((directionFunctor j k').obj ⦋a⦌))) ↔ _
    rw [directionFunctor_obj, Function.update_comm hij]
  have hX := isSegalSpace_direction_diagramExp hZ hZ'
  have := (hG (k j).len).1 ((isDiscretelyFibrant_direction
      (isInjectivelyFibrant_diagramExp _ hZ') j k').isWeakEquivalence_app_of_segal G (hX _ j k')
    (isDiscretelyFibrant_direction (isInjectivelyFibrant_diagramExp _ hZ') j k') (hX _ j k')
    ((hG 0).2 (h 0 zero_le_one)) ((hG 1).2 (h 1 le_rfl)) _)
  rwa [show (⦋(k j).len⦌ : SimplexCategory) = k j from rfl, Function.update_eq_self] at this

/-- The maps of multi-indices fixed in one coordinate given by maps in the others. -/
def directionMap (i : Fin n) {k k' : MultiSimplex n} (u : k ⟶ k') :
    directionFunctor i k ⟶ directionFunctor i k' where
  app a l := if h : l = i then eqToHom (by
    rw [h, directionFunctor_obj_self, directionFunctor_obj_self])
    else eqToHom (directionFunctor_obj_of_ne h a) ≫ u l ≫
      eqToHom (directionFunctor_obj_of_ne h a).symm
  naturality a b f := funext fun l ↦ by
    change (directionFunctor i k).map f l ≫ dite _ _ _ = dite _ _ _ ≫
        (directionFunctor i k').map f l
    by_cases h : l = i
    · subst h
      rw [directionFunctor_map_self, directionFunctor_map_self, dif_pos rfl, dif_pos rfl]
      simp
    · rw [directionFunctor_map_of_ne h, directionFunctor_map_of_ne h, dif_neg h, dif_neg h]
      simp

/-- Fixing the other coordinates as a functor of them. -/
def directionFunctors (i : Fin n) : MultiSimplex n ⥤ SimplexCategory ⥤ MultiSimplex n where
  obj k := directionFunctor i k
  map u := directionMap i u
  map_id k := NatTrans.ext (funext fun a ↦ funext fun l ↦ by
    change dite _ _ _ = 𝟙 _
    split_ifs <;> simp)
  map_comp u v := NatTrans.ext (funext fun a ↦ funext fun l ↦ by
    change dite _ _ _ = dite _ _ _ ≫ dite _ _ _
    split_ifs <;> simp)

/-- A map of multi-indices vanishing at a coordinate which is the identity below it induces a weak
equivalence. -/
theorem isWeakEquivalence_map_of_zero (hZ : Z.IsNFoldSegalSpace) {i : Fin n} {x y : MultiSimplex n}
    (φ : x ⟶ y) (hx : x i = ⦋0⦌) (hy : y i = ⦋0⦌)
    (hφ : ∀ l ≤ i, ∃ h : x l = y l, φ l = eqToHom h) : IsWeakEquivalence (Z.map φ.op) := by
  have e : zeroAbove i x = zeroAbove i y := funext fun l ↦ by
    change ite _ _ _ = ite _ _ _
    split_ifs with h
    · rfl
    · exact (hφ l (not_lt.1 h)).1
  have hφ' : φ ≫ toZeroAbove i y = toZeroAbove i x ≫ eqToHom e := funext fun l ↦ by
    change φ l ≫ dite _ _ _ = dite _ _ _ ≫ (eqToHom e) l
    by_cases h : i < l
    · have : Subsingleton (x l ⟶ zeroAbove i y l) := by
        rw [show zeroAbove i y l = ⦋0⦌ from if_pos h]
        infer_instance
      exact Subsingleton.elim _ _
    · obtain ⟨h', e'⟩ := hφ l (not_lt.1 h)
      rw [dif_neg h, dif_neg h, e', Functor.eqToHom_proj]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  refine (IsWeakEquivalence.comp_iff_right (hZ.essentiallyConstant i y hy)).1 ?_
  rw [← Z.map_comp, ← op_comp, hφ', op_comp, Z.map_comp]
  exact (IsWeakEquivalence.of_isIso _).comp (hZ.essentiallyConstant i x hx)

/-- A complete `n`-fold Segal space is complete in a direction at every index whose entry in the
next direction vanishes. -/
theorem isCompleteSegalSpace_direction_of_next_zero (hZ : Z.IsCompleteNFoldSegalSpace) {i j : Fin n}
    (hij : i < j) (hj : ∀ l, i < l → j ≤ l) {k : MultiSimplex n} (hk : k j = ⦋0⦌) :
    (Z.direction i k).IsCompleteSegalSpace := by
  have h₀ : ∀ l, i < l → zeroAbove j k l = ⦋0⦌ := fun l hl ↦ by
    change (if j < l then _ else _) = _
    rcases (hj l hl).eq_or_lt with h | h
    · rw [← h, if_neg (lt_irrefl _), hk]
    · rw [if_pos h]
  refine (hZ.isComplete i (zeroAbove j k) h₀).of_levelwise
    (F := Functor.whiskerRight (NatTrans.op ((directionFunctors i).map (toZeroAbove j k))) Z)
    (fun a ↦ ?_) fun _ ↦ hZ.isKan _
  refine isWeakEquivalence_map_of_zero hZ.toIsNFoldSegalSpace (i := j) _ ?_ ?_ fun l hl ↦ ?_
  · exact (directionFunctor_obj_of_ne hij.ne' _).trans hk
  · exact (directionFunctor_obj_of_ne hij.ne' _).trans (h₀ j hij)
  · change ∃ h, (dite _ _ _) = eqToHom h
    by_cases h : l = i
    · exact ⟨_, dif_pos h⟩
    · have e : zeroAbove j k l = k l := if_neg (not_lt.2 hl)
      refine ⟨(directionFunctor_obj_of_ne h _).trans
        (e.symm.trans (directionFunctor_obj_of_ne h _).symm), ?_⟩
      refine (dif_neg h).trans ?_
      rw [toZeroAbove, dif_neg (not_lt.2 hl)]
      exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)

/-- The multi-simplicial space restricted to two directions, as a simplicial object in simplicial
spaces. -/
def bidirection (Z : MultiSimplicialSpace.{u} n) (i j : Fin n) (k : MultiSimplex n) :
    SimplexCategoryᵒᵖ ⥤ SimplicialSpace.{u} :=
  (directionFunctor j k ⋙ directionFunctors i).op ⋙ Functor.opHom _ _ ⋙
    (Functor.whiskeringLeft _ _ _).flip.obj Z

/-- Fixing one coordinate and letting a second vary commute. -/
theorem column_obj {i j : Fin n} (hij : i ≠ j) (k : MultiSimplex n) (b : SimplexCategory) :
    (directionFunctor i ((directionFunctor j k).obj b)).obj ⦋1⦌ =
      (directionFunctor j (Function.update k i ⦋1⦌)).obj b := by
  rw [directionFunctor_obj, directionFunctor_obj, directionFunctor_obj, Function.update_comm hij]

/-- The column of degree one of two directions is the second direction, up to transport. -/
def columnIso {i j : Fin n} (hij : i ≠ j) (k : MultiSimplex n) :
    (directionFunctor j k ⋙ directionFunctors i).flip.obj ⦋1⦌ ≅
      directionFunctor j (Function.update k i ⦋1⦌) :=
  NatIso.ofComponents
    (fun b ↦ eqToIso (column_obj hij k b))
    fun {b b'} f ↦ funext fun l ↦ by
      change dite _ _ _ ≫ (eqToHom (column_obj hij k b') : _ ⟶ _) l =
        (eqToHom (column_obj hij k b) : _ ⟶ _) l ≫
          (directionFunctor j (Function.update k i ⦋1⦌)).map f l
      rw [Functor.eqToHom_proj, Functor.eqToHom_proj]
      by_cases h : l = i
      · subst h
        refine (congrArg (· ≫ _) (dif_pos rfl)).trans ?_
        rw [directionFunctor_map_of_ne hij]
        exact (eqToHom_trans _ _).trans
          ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
      · refine (congrArg (· ≫ _) (dif_neg h)).trans ?_
        by_cases h' : l = j
        · subst h'
          rw [directionFunctor_map_self, directionFunctor_map_self]
          simp only [Category.assoc, eqToHom_trans_assoc]
          exact congrArg (_ ≫ ·) (congrArg (f ≫ ·) (eqToHom_trans _ _))
        · rw [directionFunctor_map_of_ne h', directionFunctor_map_of_ne h']
          simp only [eqToHom_trans]

/-- Two consecutive directions satisfy the hypotheses of the interchange argument when the second
is complete. -/
theorem isInterchangeable_bidirection (hZ : Z.IsCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) {i j : Fin n} (hij : i < j) (hnext : ∀ l, i < l → j ≤ l)
    (k : MultiSimplex n)
    (hj : (Z.direction j (Function.update k i ⦋1⦌)).IsCompleteSegalSpace) :
    IsInterchangeable (bidirection Z i j k) where
  fibrant b := isDiscretelyFibrant_direction hZ' i ((directionFunctor j k).obj b.unop)
  segal b := hZ.isSegal i ((directionFunctor j k).obj b.unop)
  constant := by
    refine isWeakEquivalence_map_of_zero hZ.toIsNFoldSegalSpace (i := i)
      (((directionFunctors i).map ((directionFunctor j k).map
        (SimplexCategory.σ (0 : Fin 1)))).app ⦋0⦌)
      (directionFunctor_obj_self _) (directionFunctor_obj_self _) fun l hl ↦ ?_
    change ∃ h, (dite _ _ _) = eqToHom h
    by_cases h : l = i
    · exact ⟨_, dif_pos h⟩
    · have hlj : l ≠ j := (lt_of_le_of_lt hl hij).ne
      refine ⟨(directionFunctor_obj_of_ne h _).trans ((directionFunctor_obj_of_ne hlj _).trans
        ((directionFunctor_obj_of_ne hlj _).symm.trans (directionFunctor_obj_of_ne h _).symm)), ?_⟩
      refine (dif_neg h).trans ?_
      rw [directionFunctor_map_of_ne hlj]
      exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans
        (eqToHom_trans _ _))).trans (eqToHom_trans _ _)
  completeRow :=
    isCompleteSegalSpace_direction_of_next_zero hZ hij hnext (directionFunctor_obj_self (k := k) _)
  completeColumn :=
    hj.of_levelwise (F := Functor.whiskerRight (NatTrans.op (columnIso hij.ne k).hom) Z)
      (fun b ↦ IsWeakEquivalence.of_isIso (Z.map ((columnIso hij.ne k).hom.app b.unop).op))
      fun _ ↦ hZ.isKan _

/-- An injectively fibrant complete `n`-fold Segal space is complete in each direction at every
index. -/
theorem IsCompleteNFoldSegalSpace.isCompleteSegalSpace_direction (hZ : Z.IsCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) (i : Fin n) (k : MultiSimplex n) :
    (Z.direction i k).IsCompleteSegalSpace := by
  induction hd : n - (i : ℕ) using Nat.strong_induction_on generalizing i k with
  | _ d ih =>
    by_cases hlast : (i : ℕ) + 1 = n
    · exact hZ.isComplete i k fun l hl ↦
        absurd hl (by have := l.isLt; rw [Fin.lt_def]; omega)
    let j : Fin n := ⟨i + 1, by have := i.isLt; omega⟩
    have hij : i < j := Fin.lt_def.2 (Nat.lt_succ_self _)
    have hnext : ∀ l, i < l → j ≤ l := fun l hl ↦ Fin.le_def.2 (Fin.lt_def.1 hl)
    refine isCompleteSegalSpace_direction_of_segal hZ.toIsNFoldSegalSpace.toIsNUpleSegalSpace hZ'
      hij.ne k fun a ha ↦ ?_
    interval_cases a
    · exact isCompleteSegalSpace_direction_of_next_zero hZ hij hnext (Function.update_self _ _ _)
    · rw [← directionFunctor_obj]
      exact ⟨hZ.isSegal _ _, (isInterchangeable_bidirection hZ hZ' hij hnext k
        (ih (n - (j : ℕ)) (by simp only [j]; omega) j _ rfl)).isWeakEquivalence_toInvertibleEdges⟩

/-- The exponential of an injectively fibrant complete `n`-fold Segal space by any multi-simplicial
space is a complete Segal space in each direction at every index. -/
theorem IsCompleteNFoldSegalSpace.isCompleteSegalSpace_direction_diagramExp
    (hZ : Z.IsCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z)
    (W : MultiSimplicialSpace.{u} n) (i : Fin n) (k : MultiSimplex n) :
    (direction (diagramExp W Z) i k).IsCompleteSegalSpace :=
  ((isDiscretelyFibrant_direction (isInjectivelyFibrant_diagramExp W hZ') i
      k).isCompleteSegalSpace_iff
    (isSegalSpace_direction_diagramExp hZ.toIsNFoldSegalSpace.toIsNUpleSegalSpace hZ' W i k)).2
    (restrictionEquivalences_direction_diagramExp i hZ' _ (fun l ↦
      (isDiscretelyFibrant_direction hZ' i l).restrictionEquivalences_vertex_tensor
        (hZ.isCompleteSegalSpace_direction hZ' i l) _) W k)

end MultiSimplicialSpace

end Canon

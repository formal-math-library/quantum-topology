import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CommutativeModules.AdmissibleExistence
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.Supplements.AlgebrasUnder.MarkedSets

/-!
# The tensor products of copies of two algebras

Let `G` be a map of commutative algebras `A ⟶ A'` in a symmetric monoidal infinity-category.  Then
there is a functor on pointed finite sets with marked points whose value is the tensor family of a
copy of `A'` for every marked point and of `A` for the others.

## Main results

* `Supplements.AlgebrasUnder.exists_tensors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.KanExtension

noncomputable section

namespace Supplements.AlgebrasUnder

open MarkedSet

/-- A chain of two pointed sets with no points but the base points. -/
abbrev emptyChain : ComposableArrows FinPtd.{u} 1 :=
  (Functor.const _).obj (FinPtd.of 0)

/-- The maps out of the chain are the pointed sets with a position. -/
@[simps]
def toTimes : SemiInertOver emptyChain.{u} ⥤ FinPtd.{u} × Fin (1 + 1) where
  obj a := (a.obj.right, a.obj.left)
  map f := (f.hom.right, f.hom.left)

/-- A pointed set with a position as a map out of the chain. -/
@[simps]
def ofTimes : FinPtd.{u} × Fin (1 + 1) ⥤ SemiInertOver emptyChain.{u} where
  obj a := ⟨{ left := a.2, right := a.1, hom := fun i => i.elim0 }, fun i => i.elim0⟩
  map f := ObjectProperty.homMk { left := f.2, right := f.1, w := funext fun i => i.elim0 }

open Classical in
/-- Marked points have the label `1` and the others the label `0`. -/
def toLabelled : MarkedSet.{u} ⥤ LabelledSemiInert emptyChain.{u} where
  obj a :=
    { base := ofTimes.{u}.obj (a.points, 0)
      label := fun z => if a.IsMarked z then 1 else 0
      lev_le_label := fun _ => Fin.zero_le _
      label_eq_of_mem_image := fun i => i.elim0 }
  map {a b} f := ⟨ofTimes.{u}.map (f.toHom, 𝟙 _), fun z z' h => by
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (f.isMarked z z' h h₁) h₂
    · exact Fin.zero_le _
    · exact le_rfl⟩

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- A commutative algebra sends inert edges to coCartesian edges. -/
theorem isCoCartesianEdge_of_isOperadMap {s : NFin.{u} ⟶ C} (hs : IsOperadMap (𝟙 _) q s)
    {e : NFin.{u} _⦋1⦌} (he : NFin.IsInertEdge e) : IsCoCartesianEdge q (s.app _ e) :=
  (hs.2 e ⟨he, isCoCartesianEdge_id _⟩).2

variable {G : NFin.{u} ⊗ Δ[1] ⟶ C} (hG : G ≫ q = fst _ _)
  (h₀ : IsOperadMap (𝟙 _) q (ι₀ ≫ G)) (h₁ : IsOperadMap (𝟙 _) q (ι₁ ≫ G))

include h₀ h₁ in
/-- At one end of the interval, inert maps go to coCartesian edges. -/
theorem isCoCartesianEdge_app (e : NFin.{u} _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌)
    (he : NFin.IsInertEdge e) (ht : t 0 = t 1) : IsCoCartesianEdge q (G.app _ (e, t)) := by
  obtain h | h : t = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : NFin.{u} ⟶ Δ[1]).app _ e ∨
      t = (SSet.const (stdSimplex.obj₀Equiv.symm 1) : NFin.{u} ⟶ Δ[1]).app _ e := by
    obtain h | h := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) (t 0)
    · refine Or.inl (SSet.stdSimplex.ext _ _ fun i => ?_)
      fin_cases i
      · exact h
      · exact ht.symm.trans h
    · refine Or.inr (SSet.stdSimplex.ext _ _ fun i => ?_)
      fin_cases i
      · exact h
      · exact ht.symm.trans h
  · subst h
    exact isCoCartesianEdge_of_isOperadMap h₀ he
  · subst h
    exact isCoCartesianEdge_of_isOperadMap h₁ he

/-- A map of algebras, on the pointed sets with a position. -/
abbrev onPositions (G : NFin.{u} ⊗ Δ[1] ⟶ C) : nerve (SemiInertOver emptyChain.{u}) ⟶ C :=
  nerveMap toTimes.{u} ≫ timesSplit FinPtd.{u} 1 ≫ G

include hG h₀ h₁ in
/-- At one position, inert maps go to coCartesian edges. -/
theorem isInertPreserving_onPositions :
    SemiInertOver.IsInertPreserving emptyChain.{u} q (onPositions G) := by
  refine ⟨congrArg (nerveMap toTimes.{u} ≫ timesSplit FinPtd.{u} 1 ≫ ·) hG, fun a b g hl hg => ?_⟩
  exact isCoCartesianEdge_app h₀ h₁ _ _ hg hl

/-- All points are marked at the position `1` and none at the position `0`. -/
def marksAt : FinPtd.{u} × Fin (1 + 1) ⥤ MarkedSet.{u} :=
  withMarks (CategoryTheory.Prod.fst _ _) (fun a _ => a.2 = 1) fun f _ _ _ h =>
    le_antisymm (Fin.le_last _) (h ▸ leOfHom f.2)

/-- Marking all points, as a homotopy. -/
def marks : NFin.{u} ⊗ Δ[1] ⟶ nerve MarkedSet.{u} :=
  timesJoin FinPtd.{u} 1 ≫ nerveMap marksAt

/-- Marking points does not change the pointed sets. -/
theorem marks_forget : marks.{u} ≫ nerveMap forget = fst _ _ :=
  rfl

/-- At the start no points are marked. -/
theorem ι₀_marks : ι₀ ≫ marks.{u} = nerveMap unmarked :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    withMarks_congr (fun _ _ => ⟨fun h => absurd h zero_ne_one, False.elim⟩)
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h

/-- At the end all points are marked. -/
theorem ι₁_marks : ι₁ ≫ marks.{u} = nerveMap allMarked :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    withMarks_congr (fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩)
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h

/-- The label of a point at a position is the position. -/
theorem toLabelled_marksAt_label (a : FinPtd.{u} × Fin (1 + 1)) (z : Fin a.1.card) :
    (toLabelled.obj (marksAt.{u}.obj a)).label z = a.2 := by
  by_cases h : a.2 = 1
  · exact (if_pos h).trans h.symm
  · exact (if_neg h).trans
      ((by decide : ∀ k : Fin (1 + 1), k = 0 ∨ k = 1) a.2 |>.resolve_right h).symm

/-- A pointed set at the position `0` with the labels of a position goes to that position. -/
def toPosition : marksAt.{u} ⋙ toLabelled ⟶ ofTimes ⋙ LabelledSemiInert.ofSemiInert _ where
  app a := ⟨ofTimes.{u}.map (X := (a.1, 0)) (𝟙 a.1, homOfLE (Fin.zero_le _)), fun z _ _ =>
    (toLabelled_marksAt_label a z).le⟩
  naturality a b f := LabelledSemiInert.hom_ext (by
    ext
    · exact Subsingleton.elim _ _
    · exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- These maps are inert and keep the labels. -/
theorem isInertHom_toPosition (a : FinPtd.{u} × Fin (1 + 1)) :
    LabelledSemiInert.IsInertHom (toPosition.app a) where
  isInert := fun j => ⟨j, rfl, fun _ h => Option.some.inj h⟩
  label_eq := fun z _ _ => toLabelled_marksAt_label a z
  lev_eq_or_isNull := Or.inr fun i => i.elim0

variable [IsSymmetricMonoidal q]

/-- At the position `0` the labels are those of the position. -/
theorem nerveHomotopy_toPosition : nerveMap (Prod.sectL FinPtd.{u} (0 : Fin (1 + 1))) ▷ Δ[1] ≫
    nerveHomotopy toPosition.{u} = fst _ _ ≫ nerveMap (Prod.sectL FinPtd.{u} (0 : Fin (1 + 1)) ⋙
      ofTimes ⋙ LabelledSemiInert.ofSemiInert _) := by
  rw [nerveMap_whiskerRight_nerveHomotopy, ← nerveHomotopy_id]
  have h (a : FinPtd.{u}) : toLabelled.obj (marksAt.{u}.obj (a, 0)) =
      (LabelledSemiInert.ofSemiInert _).obj (ofTimes.{u}.obj (a, 0)) :=
    (LabelledSemiInert.IsPure.eq fun z => toLabelled_marksAt_label (a, 0) z).symm
  refine nerveHomotopy_congr (CategoryTheory.Functor.hext h fun a b f => ?_) rfl fun a => ?_
  · exact congr_arg_heq (fun f : Arrow _ => f.hom) (LabelledSemiInert.arrow_ext (h a) (h b) rfl)
  · exact congr_arg_heq (fun f : Arrow _ => f.hom) (LabelledSemiInert.arrow_ext (h a) rfl
      (congrArg Arrow.mk (ofTimes.{u}.map_id (a, 0))))

include hG h₀ h₁ in
/-- **The tensor products of copies of two algebras.**  If all points are marked or none, they give
the map of algebras back, up to a natural equivalence that is constant where no point is marked. -/
theorem exists_tensors :
    ∃ Φ : nerve MarkedSet.{u} ⟶ C, Φ ≫ q = nerveMap forget ∧ nerveMap unmarked ≫ Φ = ι₀ ≫ G ∧
      (∀ {a b : MarkedSet.{u}} (f : a ⟶ b), FinPtd.IsInert f.toHom →
        (∀ z z', f.toHom z = some z' → (a.IsMarked z ↔ b.IsMarked z')) →
          IsCoCartesianEdge q (Φ.app _ (nerve.edgeMk f).edge)) ∧
      ∃ T : (NFin.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, ι₀ ≫ T = marks ≫ Φ ∧ ι₁ ≫ T = G ∧
        IsInvertibleTransformation T ∧ ι₀ ▷ Δ[1] ≫ T = fst _ _ ≫ ι₀ ≫ G := by
  obtain ⟨F, ⟨hF, hFc⟩, hFG⟩ := LabelledSemiInert.exists_isAdmissible
    (isInertPreserving_onPositions hG h₀ h₁)
  refine ⟨nerveMap toLabelled ≫ F, ?_, ?_, fun {a b} f hf hm => ?_, ?_⟩
  · rw [Category.assoc, hF]
    rfl
  · refine Eq.trans (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
      (congrArg (nerveMap (Prod.sectL FinPtd.{u} (0 : Fin (1 + 1)) ⋙ ofTimes) ≫ ·) hFG)
    exact congrArg (F.app n) (LabelledSemiInert.comp_forget_ofSemiInert
      ((x : ComposableArrows FinPtd.{u} n.unop.len) ⋙ unmarked ⋙ toLabelled)
        fun _ _ => if_neg id).symm
  · refine (congrArg (IsCoCartesianEdge q) (congrArg (F.app _) ?_)).mpr
      (hFc _ _ (toLabelled.map f) ⟨hf, fun z z' h => ?_, Or.inl rfl⟩)
    · exact nerveMap_app_mk₁ toLabelled f
    · classical exact if_congr (hm z z' h) rfl rfl
  · have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
    have hq : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory C := quasicategory_of_innerFibration q
    have hT : IsInvertibleTransformation (nerveHomotopy toPosition.{u} ≫ F) := fun k => by
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
      have e : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫
          nerveHomotopy toPosition.{u} ≫ F) =
            F.app _ (nerve.edgeMk (toPosition.{u}.app a)).edge := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
        rfl
      refine isInvertibleEdge_of_edge_eq (f := (nerve.edgeMk (toPosition.{u}.app a)).map F) e.symm
        ((isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hq _
          (hFc _ _ _ (isInertHom_toPosition a)) ?_))
      have h : (LabelledSemiInert.target emptyChain.{u}).app _
          (nerve.edgeMk (toPosition.{u}.app a)).edge = (nerve.edgeMk (𝟙 a.1)).edge :=
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      rw [← hF] at h
      exact h ▸ (isInvertibleEdge_iff_edge (nerve.edgeMk (𝟙 a.1))).1
        (isInvertibleEdge_edgeMk_of_isIso _)
    refine ⟨timesJoin FinPtd.{u} 1 ▷ Δ[1] ≫ nerveHomotopy toPosition.{u} ≫ F, ?_, ?_, ?_, ?_⟩
    · exact congrArg (timesJoin FinPtd.{u} 1 ≫ ·) (ι₀_nerveHomotopy_assoc toPosition.{u} F)
    · refine (congrArg (timesJoin FinPtd.{u} 1 ≫ ·) (ι₁_nerveHomotopy_assoc toPosition.{u} F)).trans
        ((congrArg (fun φ => timesJoin FinPtd.{u} 1 ≫ nerveMap ofTimes.{u} ≫ φ) hFG).trans ?_)
      exact congrArg (· ≫ G) (@timesJoin_timesSplit FinPtd.{u} _ 1)
    · exact hT.restrict (timesJoin FinPtd.{u} 1)
    · exact (congrArg (· ≫ F) nerveHomotopy_toPosition.{u}).trans (congrArg (fun φ =>
        fst _ _ ≫ nerveMap (Prod.sectL FinPtd.{u} (0 : Fin (1 + 1)) ⋙ ofTimes) ≫ φ) hFG)

end Supplements.AlgebrasUnder

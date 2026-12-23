import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollageBase
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertCategory
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.InertLimit
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHornDual
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.CellData
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory
import Mathlib.CategoryTheory.Join.Opposites

/-!
# Stages of the extension over the collage

A section on partial grids extends over the collage in stages, by the number of discs at the end
of a simplex, with values in the opposite of the relative nerve. A stage lies over the pointed
sets, agrees with the section on partial grids and sends inert legs to coCartesian edges.

## Main definitions

* `Canon.PartialGrid.Stage`
* `Canon.PartialGrid.IsStage`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

/-- A component at the last vertex of an edge is an equivalence exactly when the edge is
coCartesian. -/
theorem RelativeNerve.isEquivalenceEdge_lastValue_iff {I : Type} [SmallCategory I]
    {F : I ⥤ SSet.{u}} (r : (relativeNerve F) _⦋1⦌) {c : I}
    (h : r.base.obj (Fin.last 1) = c) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (RelativeNerve.lastValue r h)) ↔
      RelativeNerve.IsCocartesianEdge r := by
  subst h
  have e : RelativeNerve.lastValue r rfl = r.fibre (Fin.last 1) := by
    show (F.map (𝟙 _)).app _ _ = _
    rw [F.map_id]
    rfl
  exact ⟨SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e,
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e.symm⟩

namespace PartialGrid

open RelativeExtension

variable (n : ℕ) (S : SymmetricMonoidalQuasicategory.{u})

/-- The collage in the universe of the values. -/
noncomputable abbrev upCollage : SSet.{u} := SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0})

/-- The values: the opposite of the relative nerve. -/
abbrev valueSpace : SSet.{u} := (relativeNerve S.diagram).op

instance quasicategory_valueSpace : SSet.Quasicategory (valueSpace S) :=
  have := RelativeNerve.quasicategory_relativeNerve S.diagram S.isQuasicategory
  inferInstance

/-- The values, on the category with one map. -/
abbrev valueDiagram : Discrete PUnit.{1} ⥤ SSet.{u} := (Functor.const _).obj (valueSpace S)

/-- The map to a point. -/
noncomputable def toPoint :
    upCollage.{u} n ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1})) where
  app _ := ↾fun _ ↦ ⟨(Functor.const _).obj ⟨PUnit.unit⟩⟩
  naturality _ _ _ := by
    ext
    exact ULift.ext _ _ rfl

/-- The vertices of partial grids. -/
noncomputable abbrev IsUpGrid : (upCollage.{u} n) _⦋0⦌ → Prop := fun v ↦ IsGrid v.down

/-- A section on the simplices with at most `k` discs at the end. -/
abbrev Stage (k : ℕ) := PartialSection (toPoint.{u} n) (valueDiagram S)
  fun {m} σ ↦ Short (IsUpGrid.{u} n) k (m := m) σ

variable {n S} {k : ℕ} {m m' : SimplexCategoryᵒᵖ}

/-- A simplex as one over the point. -/
noncomputable def overPoint (σ : (upCollage.{u} n).obj m) :
    (over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj m :=
  RelativeExtension.mk (toPoint n) σ (eqToHom (Subsingleton.elim _ _))

theorem eq_overPoint (x : (over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj m) :
    x = overPoint (under x) :=
  (eq_mk x).trans (congrArg (RelativeExtension.mk _ _) (Subsingleton.elim _ _))

namespace Stage

/-- The value of a stage at a simplex. -/
noncomputable def valAt (Φ : Stage n S k) (σ : (upCollage.{u} n).obj m)
    (h : Short (IsUpGrid.{u} n) k σ) : (valueSpace S).obj m :=
  Φ.val ⟨PUnit.unit⟩ (overPoint σ) h

theorem val_eq_valAt (Φ : Stage n S k) (x : (over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj m)
    (h : Short (IsUpGrid.{u} n) k (under x)) :
    Φ.val ⟨PUnit.unit⟩ x h = Φ.valAt (under x) h :=
  Φ.val_congr (eq_overPoint x) _ _

theorem valAt_congr (Φ : Stage n S k) {σ σ' : (upCollage.{u} n).obj m} (e : σ = σ')
    (h : Short (IsUpGrid.{u} n) k σ) (h' : Short (IsUpGrid.{u} n) k σ') :
    Φ.valAt σ h = Φ.valAt σ' h' := by
  subst e
  rfl

theorem valAt_map (Φ : Stage n S k) (g : m ⟶ m') (σ : (upCollage.{u} n).obj m)
    (h : Short (IsUpGrid.{u} n) k σ)
    (h' : Short (IsUpGrid.{u} n) k ((upCollage.{u} n).map g σ)) :
    Φ.valAt ((upCollage.{u} n).map g σ) h' = (valueSpace S).map g (Φ.valAt σ h) :=
  by
  have h₁ := Φ.val_map g (overPoint σ) h h'
  have h₂ := Φ.val_eq_valAt
    ((over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).map g (overPoint σ)) h'
  exact h₂.symm.trans h₁

end Stage

/-- An inert leg has one disc at the end. -/
theorem short_of_isInertLeg {e : (collage n : SSet.{0}) _⦋1⦌} (he : IsInertLeg e) :
    Short (IsUpGrid.{u} n) 1 (m := op ⦋1⦌) ⟨e⟩ := fun i hi ↦ by
  obtain rfl : i = 0 := Fin.ext (show (i : ℕ) = 0 by
    change (i : ℕ) + 1 ≤ 1 at hi
    omega)
  exact he.1

/-- A stage lies over the pointed sets, agrees with a map on partial grids and sends inert legs to
coCartesian edges. -/
structure IsStage (Ψ : SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n)ᵒᵖ) ⟶ valueSpace S)
    (Φ : Stage n S k) : Prop where
  onGrids : ∀ {m : SimplexCategoryᵒᵖ} (τ : (nerve (PartialGrid n)ᵒᵖ).obj m) (h),
    Φ.valAt ⟨(gridsIncl n).app m τ⟩ h = Ψ.app m ⟨τ⟩
  base : ∀ {m : SimplexCategoryᵒᵖ} (σ : (upCollage.{u} n).obj m) (h),
    (RelativeNerve.reversedBase S.diagram).app m (Φ.valAt σ h) =
      ⟨(collageBase n).app m σ.down⟩
  legs : ∀ (e : (collage n : SSet.{0}) _⦋1⦌) (h), 1 ≤ k → IsInertLeg e →
    RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Φ.valAt (m := op ⦋1⦌) ⟨e⟩ h))

/-- The values at faces lie over the pointed sets. -/
theorem IsStage.base_missValue
    {Ψ : SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n)ᵒᵖ) ⟶ valueSpace S}
    {Φ : Stage n S k} (hΦ : IsStage Ψ Φ) {a b : SimplexCategory}
    (x : (over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).obj (op a))
    (hx : Short (IsUpGrid.{u} n) (k + 1) (under x)) (y : b ⟶ a) (hy : Missed k y) :
    (RelativeNerve.reversedBase S.diagram).app (op b) (missValue Φ x hx y hy) =
      ⟨(collageBase n).app (op b) ((upCollage.{u} n).map y.op (under x)).down⟩ := by
  have hs := short_map_of_injective hx (injective_imageι y) hy.imageι
  let z := (over (toPoint.{u} n) ⟨PUnit.unit⟩ : SSet.{u}).map (Limits.image.ι y).op x
  have h₁ : (RelativeNerve.reversedBase S.diagram).app _ (Φ.val ⟨PUnit.unit⟩ z hs) =
      ⟨(collageBase n).app _ (under z).down⟩ :=
    (congrArg _ (Φ.val_eq_valAt z hs)).trans (hΦ.base (under z) hs)
  have h₂ := NatTrans.naturality_apply (RelativeNerve.reversedBase S.diagram)
    (Limits.factorThruImage y).op (Φ.val ⟨PUnit.unit⟩ z hs)
  rw [h₁] at h₂
  have h₃ := NatTrans.naturality_apply (collageBase n) (Limits.factorThruImage y).op
    (under z).down
  have h₄ : (upCollage.{u} n).map (Limits.factorThruImage y).op (under z) =
      (upCollage.{u} n).map y.op (under x) := by
    refine (map_op_map_op (X := upCollage.{u} n) (Limits.factorThruImage y)
      (Limits.image.ι y) (under x)).trans ?_
    rw [Limits.image.fac]
  refine h₂.trans ?_
  exact congrArg ULift.up
    (h₃.symm.trans (congrArg (fun w ↦ (collageBase n).app (op b) w.down) h₄))

/-- The values of a stage at joins lie over the pointed sets. -/
theorem IsStage.base_cellBoundary
    {Ψ : SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n)ᵒᵖ) ⟶ valueSpace S}
    {Φ : Stage n S k} (hΦ : IsStage Ψ Φ) {ρ : (upCollage.{u} n) _⦋k⦌} {a b : SimplexCategory}
    (κ : (overSimplex (IsUpGrid.{u} n) ρ : SSet.{u}).obj (op a))
    (y : b ⟶ RelativeJoin.joinObj k a) (hy : RelativeJoin.MissesRight y) :
    (RelativeNerve.reversedBase S.diagram).app (op b) ((cellBoundary Φ ρ).val κ y hy) =
      ⟨(collageBase n).app (op b) ((upCollage.{u} n).map y.op κ.1).down⟩ :=
  hΦ.base_missValue (joinEl (toPoint n) (IsUpGrid n) ρ κ) (short_join κ) y
    (missed_of_missesRight hy)

/-- The values of a stage at faces of a simplex lie over the pointed sets. -/
theorem IsStage.base_topValue
    {Ψ : SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n)ᵒᵖ) ⟶ valueSpace S}
    {Φ : Stage n S k} (hΦ : IsStage Ψ Φ) (ρ : (upCollage.{u} n) _⦋k⦌) {b : SimplexCategory}
    (s : b ⟶ ⦋k⦌) (hs : ∃ i, ∀ l, s.toOrderHom l ≠ i) :
    (RelativeNerve.reversedBase S.diagram).app (op b) (topValue Φ ρ s hs) =
      ⟨(collageBase n).app (op b) ((upCollage.{u} n).map s.op ρ).down⟩ :=
  hΦ.base_missValue (topEl (toPoint n) ρ) (short_top ρ) s (missed_of_notSurjective hs)

end PartialGrid

namespace InertLimit

open scoped CategoryTheory.Join

variable (E : Type) [SmallCategory E] (k : ℕ)

/-- The opposite of a chain is the chain read backwards. -/
def revPlace : (Fin (k + 1))ᵒᵖ ⥤ Fin (k + 1) where
  obj i := i.unop.rev
  map f := homOfLE (Fin.rev_le_rev.2 (leOfHom f.unop))

/-- A chain read backwards in the opposite of the chain. -/
def placeRev : Fin (k + 1) ⥤ (Fin (k + 1))ᵒᵖ where
  obj i := op i.rev
  map f := (homOfLE (Fin.rev_le_rev.2 (leOfHom f))).op

/-- The opposite of a chain followed by a category, read backwards. -/
def unreverseJoin : (Fin (k + 1) ⋆ E)ᵒᵖ ⥤ Eᵒᵖ ⋆ Fin (k + 1) :=
  (Join.opEquiv _ _).functor ⋙ Join.mapPair (𝟭 _) (revPlace k)

/-- A category followed by a chain, read backwards. -/
def reverseJoin : Eᵒᵖ ⋆ Fin (k + 1) ⥤ (Fin (k + 1) ⋆ E)ᵒᵖ :=
  Join.mkFunctor (Join.inclRight _ _).op (placeRev k ⋙ (Join.inclLeft _ _).op)
    { app := fun x ↦ (Join.edge x.2.rev x.1.unop).op
      naturality := fun _ _ _ ↦ Quiver.Hom.unop_inj
        (Subsingleton.elim (α := PUnit) _ _) }

theorem unreverseJoin_reverseJoin : unreverseJoin E k ⋙ reverseJoin E k = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
  · obtain ⟨i | U⟩ := x
    · exact congrArg (fun j ↦ op (Join.left j)) i.rev_rev
    · rfl
  · have key : ∀ {a a' b b' : Fin (k + 1) ⋆ E} (_ : a = a') (_ : b = b') (g : a ⟶ b)
        (g' : a' ⟶ b'), g ≍ g' → g.op ≍ g'.op := by
      rintro a _ b _ rfl rfl g g' h
      rw [eq_of_heq h]
    obtain ⟨i | U⟩ := x <;> obtain ⟨j | V⟩ := y
    · refine key (congrArg Join.left j.rev_rev) (congrArg Join.left i.rev_rev) _ f.unop ?_
      exact Subsingleton.helim (α := ULift (j.rev.rev ⟶ i.rev.rev)) (β := ULift (j ⟶ i))
        (by rw [i.rev_rev, j.rev_rev]) _ _
    · exact (Join.false_of_right_to_left f.unop).elim
    · refine key (congrArg Join.left j.rev_rev) rfl _ f.unop ?_
      exact Subsingleton.helim (α := PUnit) (β := PUnit) rfl _ _
    · rfl

theorem reverseJoin_unreverseJoin : reverseJoin E k ⋙ unreverseJoin E k = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) fun x y f ↦ ?_
  · rcases x with U | i
    · rfl
    · exact congrArg Join.right i.rev_rev
  · rcases x with U | i <;> rcases y with V | j
    · rfl
    · refine Subsingleton.helim (α := PUnit) (β := PUnit) rfl _ _
    · exact (Join.false_of_right_to_left f).elim
    · exact Subsingleton.helim (α := ULift (i.rev.rev ⟶ j.rev.rev)) (β := ULift (i ⟶ j))
        (by rw [i.rev_rev, j.rev_rev]) _ _

end InertLimit

namespace PartialGrid

open scoped CategoryTheory.Join

variable {n : ℕ}

/-- The category of inert maps out of a pointed set, mapping to the maps under it. -/
noncomputable abbrev inertUnderFunctor (m : SegalGamma) : InertArrows n m ⥤ Under m :=
  ObjectProperty.ι _ ⋙ StructuredArrow.pre m (occupied n) (𝟭 SegalGamma)

/-- The pointed sets under a simplex, read backwards. -/
noncomputable abbrev chainBelow {k : ℕ} (ρ : (upCollage.{u} n) _⦋k⦌) :
    ComposableArrows SegalGamma k :=
  reverseChain ((collageBase n).app (op ⦋k⦌) ρ.down : ComposableArrows SegalGammaᵒᵖ k)

/-- The pointed sets under a simplex preceded by inert arrows out of its first one. -/
noncomputable abbrev cellBase {k : ℕ} (ω : ComposableArrows SegalGamma k) :
    (InertArrows n ω.right)ᵒᵖ ⋆ Fin (k + 1) ⥤ SegalGammaᵒᵖ :=
  InertLimit.reverseJoin _ k ⋙
    (InertLimit.joinFunctor ω (inertUnderFunctor (n := n) ω.right)).op

end PartialGrid

end Canon

import Canon.Lemmas.RibbonTangleFunctor.ElementaryTangles
import Canon.Lemmas.RibbonTangleFunctor.Generators
import Canon.Lemmas.RibbonTangleFunctor.Proofs.ElementaryReadings
import Canon.Lemmas.RibbonTangleFunctor.Proofs.Expressions
import Canon.Lemmas.RibbonTangleFunctor.Proofs.Juxtaposition
import Canon.Lemmas.RibbonTangleFunctor.Proofs.Stacking

/-!
# Ribbon tangles of given expressions

Every expression without coupons is read from a ribbon tangle: the generators are read from
elementary tangles, and these are stacked and put side by side.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_tangle_isReadAs`: the statement.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : FreeMonoidalCategory (V × Bool)}

/-- Isotopic expressions are read from the same ribbon tangles. -/
theorem IsReadAs.congr {K : RibbonTangle V} {E E' : RibbonDiagramB V X Y} (h : IsReadAs K E)
    (hE : E.IsotopicB E') : IsReadAs K E' := by
  obtain ⟨D, F, hD, hF, hDF⟩ := h
  obtain ⟨F', hF'⟩ := isDrawn E'
  exact ⟨D, F', hD, hF', hDF.trans
    ((FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hF hF').1 hE)⟩

/-- The classes of expressions that are read from ribbon tangles. -/
def readClasses (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] :
    MorphismProperty (GraphCat V) := fun X Y f =>
  ∃ (K : RibbonTangle V) (E : RibbonDiagramB V X Y), IsReadAs K E ∧ GraphCat.homMk E = f

/-- Rebracketings are read from vertical bands. -/
theorem readClasses_rebracket (s : X ⟶ Y) : readClasses V (GraphCat.rebracket s) :=
  ⟨_, _, isReadAs_verticalOn s, rfl⟩

instance : (readClasses V).IsMultiplicative where
  id_mem X := GraphCat.rebracket_id X ▸ readClasses_rebracket _
  comp_mem := by
    rintro _ _ _ _ _ ⟨K, E, h, rfl⟩ ⟨K', E', h', rfl⟩
    exact ⟨_, _, h.stackTangle h' (h.target_eq.trans h'.source_eq.symm), rfl⟩

instance : (readClasses V).IsMonoidalStable where
  toIsMonoidal := .mk' _ (by
    rintro _ _ _ _ _ _ ⟨K, E, h, rfl⟩ ⟨K', E', h', rfl⟩
    exact ⟨_, _, h.juxt h', rfl⟩)
  associator_hom_mem _ _ _ := readClasses_rebracket _
  associator_inv_mem _ _ _ := readClasses_rebracket _
  leftUnitor_hom_mem _ := readClasses_rebracket _
  leftUnitor_inv_mem _ := readClasses_rebracket _
  rightUnitor_hom_mem _ := readClasses_rebracket _
  rightUnitor_inv_mem _ := readClasses_rebracket _

/-- All ribbon tangles among the ribbon graphs are read from ribbon tangles in space. -/
theorem tangles_le_readClasses : GraphCat.tangles V ≤ readClasses V := by
  have hrow : ∀ x : V × Bool, ∃ y, row [y] = .of x := fun x => ⟨(x.1, !x.2), by simp [row]⟩
  refine tangles_le (fun x y => ?_) (fun x => ?_) (fun x => ?_) fun x => ?_
  · obtain ⟨x, hx⟩ := hrow x
    obtain ⟨y, hy⟩ := hrow y
    obtain ⟨K, hK⟩ := exists_isCrossing true x y
    obtain ⟨K', hK'⟩ := exists_isCrossing false y x
    rw [← hx, ← hy]
    exact ⟨⟨K, _, hK.isReadAs, rfl⟩, K', _, hK'.isReadAs, rfl⟩
  all_goals obtain ⟨x, hx⟩ := hrow x; rw [← hx]
  · obtain ⟨K, hK⟩ := exists_isFullTwist x
    exact ⟨K, _, hK.isReadAs, rfl⟩
  · obtain ⟨K, hK⟩ := exists_isCup x
    exact ⟨K, _, hK.isReadAs, rfl⟩
  · obtain ⟨K, hK⟩ := exists_isCap x
    exact ⟨K, _, hK.isReadAs, rfl⟩

/-- **Every expression without coupons is read from a ribbon tangle.** -/
theorem exists_tangle_isReadAs {E : RibbonDiagramB V X Y} (hE : E.IsTangle) :
    ∃ K, IsReadAs K E := by
  obtain ⟨K, E', hK, h⟩ := tangles_le_readClasses _ ⟨E, hE, rfl⟩
  exact ⟨K, hK.congr (Quotient.exact h)⟩

end ComparisonTheorems.RibbonTangleFunctor

/-
The right action of a monoidal infinity-category on itself, seen over the operad of right modules.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.RightCut
import Canon.InfinityCat.RightSelfTensored
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut

/-!
# The forgetting of a marked first point in the operad of right modules

The natural transformation that forgets a further first vertex of an interval, followed by the
cut functor to `Assoc^⊗`, lifts to the category of operators `RM^⊗` of right modules: at the
source the point of the new first interval carries the colour of the module and all others that
of the algebra, at the target all points carry that of the algebra.  On nerves this is a map
`Δ[1] ⊗ N(Δᵒᵖ) ⟶ RM^⊗` over the homotopy `NDelta.markedFirstArrow`.

## Main definitions and results

* `FurtherTheory.RightCut.gammaRight`: the map to the nerve of `RM^⊗`.
* `FurtherTheory.RightCut.gammaRight_comp`: it lies over `NDelta.markedFirstArrow`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FurtherTheory.RightCut

/-- The cut functor to `Assoc^⊗`, as a map out of the nerve of the opposite of the simplex
category in the universe of simplicial sets. -/
def assocCut : NDelta.{u} 1 ⟶ assNerve.{u} where
  app _ := ↾fun x => ULift.up ((x ⋙ AssociativeCut.toSimplexOp) ⋙ SimplexCategory.cutFunctor)
  naturality _ _ _ := rfl

/-- The forgetting of the marked first vertex, cut into ordered pointed sets. -/
def markedAssoc : Fin 2 × (DeltaN.{u} 1)ᵒᵖ ⥤ Assoc :=
  transformationFunctor (NatTrans.op DeltaN.skipMarkedFirst :
    DeltaN.addMarkedFirst.{u}.op ⟶ 𝟭 _) ⋙
      AssociativeCut.toSimplexOp ⋙ SimplexCategory.cutFunctor

/-- The colours along the forgetting: at the source the first point is the module, and every
other point, and every point at the target, is the algebra. -/
def colour (j : Fin 2 × (DeltaN.{u} 1)ᵒᵖ) (k : Fin (show ℕ from markedAssoc.{u}.obj j)) :
    LM.Color :=
  if j.1 = 0 ∧ k.val = 0 then .m else .a

/-- A sorted list through the first point, coloured with the module at that point only, is read
backwards as algebra points followed by one module point. -/
theorem isColoring_reverse_of_zero_mem {n : ℕ} (X : Fin n → LM.Color) (z : Fin n)
    (hz : (z : ℕ) = 0) (hX : X z = .m) (hX' : ∀ k, k ≠ z → X k = .a) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) → z ∈ l → LM.IsColoring X .m l.reverse := by
  intro l hp h
  cases l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l =>
    obtain ⟨ha, -⟩ := List.pairwise_cons.1 hp
    have e : a = z := by
      rcases List.mem_cons.1 h with h | h
      · exact h.symm
      · exact absurd (ha z h) (by rw [Fin.lt_def, hz]; exact Nat.not_lt_zero _)
    subst e
    refine ⟨l.length, ?_⟩
    have hl : ∀ k ∈ l.reverse, X k = .a := fun k hk =>
      hX' k (ne_of_gt (ha k (List.mem_reverse.1 hk)))
    rw [List.reverse_cons, List.map_append, List.map_congr_left hl, List.map_const',
      List.length_reverse]
    simp [hX]

/-- A list of algebra points is a colouring of an algebra point. -/
theorem isColoring_of_forall {n : ℕ} (X : Fin n → LM.Color) (l : List (Fin n))
    (h : ∀ k ∈ l, X k = .a) : LM.IsColoring X .a l :=
  ⟨l.length, by rw [List.map_congr_left h, List.map_const']; simp⟩

/-- Of a map that keeps the first vertex and no other at `0`, the cut sends the first interval
to the first interval. -/
theorem cutMap_zero {m n : ℕ} (α : Fin (m + 2) →o Fin (n + 2))
    (h₀ : α 0 = 0) (h : ∀ i : Fin (m + 1), α i.succ ≠ 0) :
    SimplexCategory.cutMap α (0 : Fin (n + 1)) = some 0 := by
  have ht : SimplexCategory.cutThreshold α 1 = 1 := by
    rw [SimplexCategory.cutThreshold, Finset.card_eq_one]
    refine ⟨0, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Nat.lt_one_iff, Fin.val_eq_zero_iff]
    exact ⟨fun hx => by
      induction x using Fin.cases with
      | zero => rfl
      | succ i => exact absurd hx (h i), fun hx => hx ▸ h₀⟩
  simp [SimplexCategory.cutMap, ht]

/-- Of a map that misses the first vertex the cut forgets the first interval. -/
theorem cutMap_zero_eq_none {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (z : Fin n)
    (hz : (z : ℕ) = 0) (h : ∀ i, (α i : ℕ) ≠ 0) : SimplexCategory.cutMap α z = none := by
  have ht : SimplexCategory.cutThreshold α 1 = 0 := by
    rw [SimplexCategory.cutThreshold, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x _ hx => h x (Nat.lt_one_iff.1 hx)
  simp [SimplexCategory.cutMap, hz, ht]

/-- The colours are respected by the forgetting. -/
theorem isColoring_map {j j' : Fin 2 × (DeltaN.{u} 1)ᵒᵖ} (φ : j ⟶ j')
    (l : Fin (show ℕ from markedAssoc.{u}.obj j')) :
    LM.IsColoring (colour j) (colour j' l)
      (Ass.Hom.fibre (markedAssoc.{u}.map φ) l).reverse := by
  obtain ⟨i, X⟩ := j
  obtain ⟨i', X'⟩ := j'
  obtain ⟨t, f⟩ := φ
  fin_cases i <;> fin_cases i'
  · let α := ((transformationFunctor (NatTrans.op DeltaN.skipMarkedFirst :
      DeltaN.addMarkedFirst.{u}.op ⟶ 𝟭 _)).map
        (show ((0 : Fin 2), X) ⟶ (0, X') from (t, f))).unop 0
    have hα : α = SimplexCategory.addBottom.map (f.unop 0) := by
      ext k : 3
      rfl
    have hα₀ : α.toOrderHom 0 = 0 := by rw [hα]; rfl
    have hα₁ : ∀ k, α.toOrderHom (Fin.succ k) ≠ 0 := fun k => by
      rw [hα]; exact Fin.succ_ne_zero _
    have hcut := cutMap_zero α.toOrderHom hα₀ hα₁
    have hmem : ∀ (k : Fin _), (k : ℕ) = 0 →
        (k ∈ Ass.Hom.fibre (markedAssoc.{u}.map
          (show ((0 : Fin 2), X) ⟶ (0, X') from (t, f))) l ↔ (l : ℕ) = 0) := fun k hk => by
      obtain rfl : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk
      refine (Ass.Hom.mem_fibre _ _ _).trans ⟨fun h => ?_, fun h => ?_⟩
      · exact congrArg Fin.val (Option.some_injective _ (h.symm.trans hcut))
      · exact hcut.trans (congrArg some (Fin.ext h.symm))
    by_cases hl : (l : ℕ) = 0
    · have hY : colour ((0 : Fin 2), X') l = .m := if_pos ⟨rfl, hl⟩
      refine LM.IsColoring.of_eq ?_ hY.symm
      exact isColoring_reverse_of_zero_mem _ ⟨0, Nat.succ_pos _⟩ rfl (if_pos ⟨rfl, rfl⟩)
        (fun k hk => if_neg fun h => hk (Fin.ext h.2)) _
        (((List.sortedLT_finRange _).pairwise).filter _) ((hmem _ rfl).2 hl)
    · have hY : colour ((0 : Fin 2), X') l = .a := if_neg fun h => hl h.2
      refine LM.IsColoring.of_eq ?_ hY.symm
      exact isColoring_of_forall _ _ fun k hk =>
        if_neg fun h => hl ((hmem k h.2).1 (List.mem_reverse.1 hk))
  · have hY : colour ((1 : Fin 2), X') l = .a :=
      if_neg fun h => absurd (congrArg Fin.val h.1) Nat.one_ne_zero
    refine LM.IsColoring.of_eq (isColoring_of_forall _ _ fun k hk => if_neg fun h => ?_) hY.symm
    let α := ((transformationFunctor (NatTrans.op DeltaN.skipMarkedFirst :
      DeltaN.addMarkedFirst.{u}.op ⟶ 𝟭 _)).map
        (show ((0 : Fin 2), X) ⟶ (1, X') from (t, f))).unop 0
    have hcut : SimplexCategory.cutMap α.toOrderHom k = none := by
      refine cutMap_zero_eq_none _ k h.2 fun x hx => ?_
      exact absurd hx (Nat.succ_ne_zero _)
    exact Option.some_ne_none l
      (((Ass.Hom.mem_fibre _ _ _).1 (List.mem_reverse.1 hk)).symm.trans hcut)
  · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom t) (by decide)
  · have hY : colour ((1 : Fin 2), X') l = .a :=
      if_neg fun h => absurd (congrArg Fin.val h.1) Nat.one_ne_zero
    exact LM.IsColoring.of_eq
      (isColoring_of_forall _ _ fun k _ =>
        if_neg fun h => absurd (congrArg Fin.val h.1) Nat.one_ne_zero) hY.symm

/-- The forgetting of the marked first vertex as a functor to the operators of right modules. -/
def markedRM : Fin 2 × (DeltaN.{u} 1)ᵒᵖ ⥤ RM where
  obj j := ⟨markedAssoc.{u}.obj j, colour j⟩
  map φ :=
    ⟨markedAssoc.{u}.map φ, ⟨Ass.reverse.map (markedAssoc.{u}.map φ), isColoring_map φ⟩, rfl⟩
  map_id j := RM.Hom.ext ((markedAssoc.{u}.map_id j).trans rfl)
  map_comp f g := RM.Hom.ext (markedAssoc.map_comp f g)

/-- The map `Δ[1] ⊗ N(Δᵒᵖ) ⟶ RM^⊗` that forgets the marked first point. -/
def gammaRight : (Δ[1] : SSet.{u}) ⊗ NDelta.{u} 1 ⟶ rmNerve.{u} where
  app _ := ↾fun x => ULift.up
    (((SimplexCategory.toCat.map (stdSimplex.objEquiv x.1)).toFunctor.prod' x.2) ⋙ markedRM)
  naturality _ _ _ := rfl

/-- At the vertex `0` the marked point is the first one and alone carries the module. -/
theorem markedRM_obj_zero (X : (DeltaN.{u} 1)ᵒᵖ) :
    (markedRM.obj (0, X)).n = (X.unop.shape 0).len + 1 ∧
      ∀ k, (markedRM.obj (0, X)).col k = if k.val = 0 then LM.Color.m else LM.Color.a :=
  ⟨rfl, fun k => by simp [markedRM, colour]⟩

/-- Forgetting the colours gives the cut of the forgetting of the marked first vertex. -/
theorem gammaRight_comp : gammaRight.{u} ≫ EkModule.rmToAss =
    MonoidalClosed.uncurry NDelta.markedFirstArrow ≫ assocCut := by
  rw [NDelta.markedFirstArrow, MonoidalClosed.uncurry_curry]
  rfl

end FurtherTheory.RightCut

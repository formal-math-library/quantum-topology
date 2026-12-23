import Canon.Lemmas.Bordism.Higher.IntervalKan
import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Exact
import Canon.Lemmas.HigherCat.ConnectedAdjoints
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Invariance
import Canon.Lemmas.Supplements.MoritaObjects.LastDirectionMonoids

/-!
# Completed monoids

A monoid in three directions is a monoid in two directions in Segal spaces with one object.  The
completions of these Segal spaces form a monoid in (∞,1)-categories: a braided category with duals
in which all objects are equivalent to the unit.

## Main results

* `Supplements.IsLastCompletion.isIteratedMonoid`, `Supplements.IsLastCompletion.hasAdjoints`,
  `Supplements.IsLastCompletion.subsingleton_π₀`: the completion of a monoid.
* `Supplements.IsLastCompletion.isWeakEquivalence_app`: equivalent spaces have equivalent
  completions.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
open AdditionalLemmas.Completion HigherCat.NUpleSimplicialSpace

namespace Supplements

variable {W W' : SimplicialObject (NUpleSimplicialSpace.{u} 2)} {φ : W ⟶ W'}

/-- Let the rows of a monoid in three directions map to other simplicial spaces by completions.
Then these form a monoid in two directions in (∞,1)-categories: completions keep products. -/
theorem isIteratedMonoid_of_isCompletion (hW : IsIteratedMonoid 3 (k := 0) (joinThird.obj W))
    (h : ∀ κ, IsCompletion (ofSimplicial.map (Functor.whiskerRight φ ((evaluation _ _).obj κ)))) :
    IsIteratedMonoid 2 (k := 1) (joinThird.obj W') := by
  obtain ⟨h₁, h₂, h₃⟩ := isIteratedMonoid_three_joinThird_iff.1 hW
  have k (c κ) : SSet.KanComplex ((W.obj c).obj κ) := (h κ).1.kanComplex_level (op fun _ => c.unop)
  have k' (c κ) : SSet.KanComplex ((W'.obj c).obj κ) := (h κ).2.1.2.1 fun _ => c.unop
  have hB (i : Fin 2) (κ : Fin 2 → SimplexCategory) (hκ : κ i = ⦋0⦌) :
      IsCompleteNFoldSegal (ofSimplicial.obj (W ⋙ (evaluation _ _).obj (op κ))) :=
    isCompleteNFoldSegal_of_isWeakEquivalence_toUnit _ (fun _ => k _ _)
      fun K => (isIteratedMonoid_zero_iff.1 (h₁ (op (K.unop 0)))).1 i κ hκ
  refine isIteratedMonoid_two_joinThird_iff.2 ⟨fun d => isIteratedMonoid_zero_iff.2
    ⟨fun i κ hκ => ?_, fun i κ => ⟨fun m => k' _ _, fun p q => ?_⟩⟩, fun κ =>
      (isCompleteNFoldSegal_ofSimplicial_iff _).1 (h κ).2.1⟩
  · have e : toUnit ((W.obj d).obj (op κ)) = (φ.app d).app (op κ) ≫ toUnit _ := toUnit_unique _ _
    exact ((h (op κ)).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal (hB i κ hκ) (h (op κ)).2.1
      (op fun _ => d.unop)).of_comp_left (e ▸ (isIteratedMonoid_zero_iff.1 (h₁ d)).1 i κ hκ)
  · let r (V : SimplicialObject (NUpleSimplicialSpace.{u} 2)) {x y : SimplexCategory} (θ : x ⟶ y) :=
      ofSimplicial.map (Functor.whiskerLeft V ((evaluation _ _).map ((sliceFunctor i κ).map θ).op))
    have w {x y : SimplexCategory} (θ : x ⟶ y) :
        r W θ ≫ ofSimplicial.map (Functor.whiskerRight φ ((evaluation _ _).obj _)) =
          ofSimplicial.map (Functor.whiskerRight φ ((evaluation _ _).obj _)) ≫ r W' θ :=
      NatTrans.ext (funext fun K => (φ.app (op (K.unop 0))).naturality _)
    exact isHomotopyPullback_app_of_isCompletion (a' := r W' _) (c' := r W' _) (f' := r W' _)
      (g' := r W' _) (fun K => ((isIteratedMonoid_zero_iff.1 (h₁ (op (K.unop 0)))).2 i κ).2 p q)
      (NatTrans.ext (funext fun K =>
        map_subinterval_comp_map_const ((W'.obj (op (K.unop 0))).slice i κ) p q)) (w _) (w _) (w _)
      (w _) (fun _ => k _ _) (fun _ => k _ _) (fun _ => k _ _)
      (hB i _ (SimplexCategory.ext (by rw [sliceFunctor_len, if_pos rfl]))) (h _) (h _) (h _) (h _)
      (op fun _ => d.unop)

variable {X Y : NUpleSimplicialSpace.{u} 3} {f : X ⟶ Y}

/-- Every multi-index is a simplex behind two others. -/
theorem lastDirection_obj (x : Fin 3 → SimplexCategory) :
    (lastDirection ((initFunctor 2).obj x)).obj (fun _ => x 2) = x :=
  funext fun i => by fin_cases i <;> rfl

/-- The levels of a completion are Kan complexes. -/
theorem IsLastCompletion.kanComplex (hf : IsLastCompletion f) (K) : SSet.KanComplex (Y.obj K) := by
  have h : SSet.KanComplex (Y.obj (op ((lastDirection ((initFunctor 2).obj K.unop)).obj
    fun _ => K.unop 2))) := (hf _).2.1.2.1 _
  rwa [lastDirection_obj] at h

/-- **The completion of a monoid in three directions is a monoid in (∞,1)-categories.** -/
theorem IsLastCompletion.isIteratedMonoid (hf : IsLastCompletion f)
    (hX : IsIteratedMonoid 3 (k := 0) X) : IsIteratedMonoid 2 (k := 1) Y := by
  have kX (K) : SSet.KanComplex (X.obj K) := (isIteratedMonoid_zero_iff.1 hX).2.kanComplex_obj 0 _
  have hX' := (isIteratedMonoid_iff_of_levelwise (n := 3) (k := 0) (splitJoinThird.hom.app X)
    (fun _ => kX _) kX fun _ => isWeakEquivalence_of_isIso _).2 hX
  exact (isIteratedMonoid_iff_of_levelwise (n := 2) (k := 1) (splitJoinThird.hom.app Y)
    (fun _ => hf.kanComplex _) hf.kanComplex fun _ => isWeakEquivalence_of_isIso _).1
      (isIteratedMonoid_of_isCompletion (φ := splitThird.map f) hX' fun κ => hf κ.unop)

/-- In the completion of a monoid all objects are equivalent. -/
theorem IsLastCompletion.subsingleton_π₀ (hf : IsLastCompletion f)
    (hX : IsIteratedMonoid 3 (k := 0) X) {x : Fin 3 → SimplexCategory} (hx : x 2 = ⦋0⦌) :
    Subsingleton (SSet.π₀ (Y.obj (op x))) := by
  rw [← lastDirection_obj x, hx]
  obtain ⟨-, hY, hs, -⟩ := hf ((initFunctor 2).obj x)
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨a', ha⟩ := hs a
  obtain ⟨b', hb⟩ := hs b
  rw [isEquivalentObj_iff_of_isCompleteNFoldSegal hY] at ha hb
  refine ha.symm.trans (Eq.trans ?_ hb)
  exact congrArg (SSet.mapπ₀ (f.app (op ((lastDirection _).obj (zeroIndex 1)))))
    (π₀_mk_eq_of_isWeakEquivalence_toUnit (hX.2.1 (Fin.last 2) _ rfl) a' b')

/-- The completion of a monoid in three directions has adjoints. -/
theorem IsLastCompletion.hasAdjoints (hf : IsLastCompletion f)
    (hX : IsIteratedMonoid 3 (k := 0) X) : HasAdjoints Y := by
  intro j hj hj'
  have hx : (cellIndexFunctor j 3).obj (⦋1⦌, ⦋0⦌) 2 = ⦋0⦌ := by interval_cases j <;> rfl
  have : Subsingleton (SSet.π₀ (((Y.cells j) _⦋1⦌) _⦋0⦌)) := hf.subsingleton_π₀ hX hx
  exact admitsAdjoints_of_subsingleton_π₀ hf.kanComplex

/-- **Equivalent spaces have equivalent completions.**  In a commuting square whose first two sides
are completions in the last direction, the map of the completions is a levelwise weak equivalence if
the other map is a Dwyer–Kan equivalence in this direction. -/
theorem IsLastCompletion.isWeakEquivalence_app {X' Y' : NUpleSimplicialSpace.{u} 3} {f' : X' ⟶ Y'}
    {g : X ⟶ X'} {g' : Y ⟶ Y'} (hf : IsLastCompletion f) (hf' : IsLastCompletion f')
    (w : f ≫ g' = g ≫ f')
    (hg : ∀ κ, IsDwyerKanEquivalence (Functor.whiskerLeft (lastDirection κ).op g)) (K) :
    IsWeakEquivalence (g'.app K) := by
  let κ := (initFunctor 2).obj K.unop
  let r {A B : NUpleSimplicialSpace.{u} 3} (u : A ⟶ B) :=
    Functor.whiskerLeft (lastDirection κ).op u
  have e : r f ≫ r g' = r g ≫ r f' := by
    rw [← Functor.whiskerLeft_comp, w, Functor.whiskerLeft_comp]
  have h := ((hf κ).2.2.of_comp_left_of_isCompleteNFoldSegal (e ▸ (hg κ).comp_of_isNFoldSegal
    (hf' κ).2.2 (hf' κ).2.1.1) (hf κ).1 (hf κ).2.1
      (hf' κ).2.1).isWeakEquivalence_app_of_isCompleteNFoldSegal (hf κ).2.1 (hf' κ).2.1
        (op fun _ => K.unop 2)
  have h' : IsWeakEquivalence (g'.app (op ((lastDirection κ).obj fun _ => K.unop 2))) := h
  rwa [lastDirection_obj] at h'

end Supplements

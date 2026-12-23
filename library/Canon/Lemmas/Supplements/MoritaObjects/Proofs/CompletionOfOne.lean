import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.BaseChange
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.Supplements.MoritaObjects.LastDirectionSlices

/-!
# Completions of 3-uple Segal spaces with one object

A 3-uple Segal space that is contractible at the multi-indices with a zero among the first two
entries is determined, in these directions, by its value at one interval in each: its other rows in
the last direction are homotopy fibre products of copies of this one over contractible spaces.  So a
map of such spaces is a completion in the last direction as soon as it is one for this row.

## Main results

* `Supplements.isLastCompletion_of_one`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat
open AdditionalLemmas.Completion HigherCat.NUpleSimplicialSpace

namespace Supplements

variable {F F' : NUpleSimplicialSpace.{u} 3} {t : F ⟶ F'}

/-- The rows in the last direction are complete Segal spaces when the slices in it are. -/
theorem isCompleteSegalSpace_splitThird_comp_of_slice (hF : ∀ k, IsCompleteSegalSpace (F.slice 2 k))
    (κ : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace (splitThird.obj F ⋙ (evaluation _ _).obj (op κ)) := by
  have h := ((hF (appendEntry.obj (⦋0⦌, κ))).of_iso (Functor.isoWhiskerLeft
    (sliceFunctor (Fin.last 2) _).op (splitJoinThird.symm.app F))).of_iso (sliceLastIso _ _)
  rwa [initFunctor_obj_appendEntry] at h

/-- Let a map of 3-uple Segal spaces, whose target is complete in the last direction, be a levelwise
weak equivalence where the entry of one of the first two directions is zero.  If it is a Dwyer–Kan
equivalence in the last direction for two values of this entry, it is one for their sum. -/
theorem isDwyerKanEquivalence_lastDirection_add (hF : IsNUpleSegal F) (hF' : IsNUpleSegal F')
    (hc : ∀ k, IsCompleteSegalSpace (F'.slice 2 k)) (i : Fin 2) (κ : Fin 2 → SimplexCategory)
    (h : ∀ K, IsWeakEquivalence ((Functor.whiskerLeft
      (lastDirection ((sliceFunctor i κ).obj ⦋0⦌)).op t).app K)) {p q : ℕ}
    (hp : IsDwyerKanEquivalence (Functor.whiskerLeft
      (lastDirection ((sliceFunctor i κ).obj ⦋p⦌)).op t))
    (hq : IsDwyerKanEquivalence (Functor.whiskerLeft
      (lastDirection ((sliceFunctor i κ).obj ⦋q⦌)).op t)) :
    IsDwyerKanEquivalence (Functor.whiskerLeft
      (lastDirection ((sliceFunctor i κ).obj ⦋p + q⦌)).op t) := by
  let r (V : SimplicialObject (NUpleSimplicialSpace.{u} 2)) {x y : SimplexCategory} (θ : x ⟶ y) :=
    ofSimplicial.map (Functor.whiskerLeft V ((evaluation _ _).map ((sliceFunctor i κ).map θ).op))
  let W := splitThird.obj F
  let W' := splitThird.obj F'
  let φ (κ : Fin 2 → SimplexCategory) := Functor.whiskerLeft (lastDirection κ).op t
  have w {x y : SimplexCategory} (θ : x ⟶ y) : r W θ ≫ φ _ = φ _ ≫ r W' θ :=
    NatTrans.ext (funext fun K => ((splitThird.map t).app (op (K.unop 0))).naturality _)
  have k (κ K) : SSet.KanComplex (((lastDirection κ).op ⋙ F).obj K) :=
    (isSegalSpace_splitThird_comp hF κ).1 _
  have c (κ) : IsCompleteNFoldSegal ((lastDirection κ).op ⋙ F') :=
    (isCompleteNFoldSegal_ofSimplicial_iff _).2
      (isCompleteSegalSpace_splitThird_comp_of_slice hc κ)
  exact isDwyerKanEquivalence_of_isHomotopyPullback (a := r W _) (c := r W _) (f := r W _)
    (g := r W _) (a' := r W' _) (c' := r W' _) (f' := r W' _) (g' := r W' _)
    (fun K => (isSegalSpace_slice_splitThird_obj hF (K.unop 0) i κ).2 p q)
    (fun K => (isSegalSpace_slice_splitThird_obj hF' (K.unop 0) i κ).2 p q)
    (w _) (w _) (w _) (w _) (k _) (k _) (k _) (k _) (c _) (c _) (c _) (c _) h hp hq

/-- **A completion for one interval.** Let a map of 3-uple Segal spaces that are contractible at the
multi-indices with a zero among the first two entries have a target that is complete in the last
direction. If the map is a Dwyer–Kan equivalence in the last direction when the first two entries
are intervals, it is a completion in the last direction. -/
theorem isLastCompletion_of_one (hF : IsNUpleSegal F) (hF' : IsNUpleSegal F')
    (h : ∀ c, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (F.obj (op c))))
    (h' : ∀ c, c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (F'.obj (op c))))
    (hc : ∀ k, IsCompleteSegalSpace (F'.slice 2 k))
    (ht : IsDwyerKanEquivalence (Functor.whiskerLeft (lastDirection ![⦋1⦌, ⦋1⦌]).op t)) :
    IsLastCompletion t := by
  have w (κ : Fin 2 → SimplexCategory) (hκ : κ 0 = ⦋0⦌ ∨ κ 1 = ⦋0⦌) (K) :
      IsWeakEquivalence ((Functor.whiskerLeft (lastDirection κ).op t).app K) := by
    refine (h' ((lastDirection κ).obj K.unop) hκ).of_comp_right ?_
    rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    exact h ((lastDirection κ).obj K.unop) hκ
  have s (i : Fin 2) (κ : Fin 2 → SimplexCategory) (hκ : (sliceFunctor i κ).obj ⦋1⦌ = κ)
      (h₁ : IsDwyerKanEquivalence (Functor.whiskerLeft (lastDirection κ).op t)) (n : ℕ) :
      IsDwyerKanEquivalence (Functor.whiskerLeft
        (lastDirection ((sliceFunctor i κ).obj ⦋n⦌)).op t) := by
    have w₀ := w ((sliceFunctor i κ).obj ⦋0⦌) (by fin_cases i; exacts [.inl rfl, .inr rfl])
    induction n with
    | zero =>
      exact isDwyerKanEquivalence_of_forall_isWeakEquivalence _
        (fun K => (isSegalSpace_splitThird_comp hF _).1 _)
        (fun K => (isSegalSpace_splitThird_comp hF' _).1 _) w₀
    | succ n ih =>
      exact isDwyerKanEquivalence_lastDirection_add hF hF' hc i κ w₀ ih (by rwa [hκ])
  intro κ
  refine ⟨(isNFoldSegal_ofSimplicial_iff _).2 (isSegalSpace_splitThird_comp hF κ),
    (isCompleteNFoldSegal_ofSimplicial_iff _).2
      (isCompleteSegalSpace_splitThird_comp_of_slice hc κ), ?_⟩
  have e := s 0 _ (funext fun i => by fin_cases i <;> rfl)
    (s 1 ![⦋1⦌, ⦋1⦌] (funext fun i => by fin_cases i <;> rfl) ht (κ 1).len) (κ 0).len
  rwa [show (sliceFunctor 0 ((sliceFunctor 1 ![⦋1⦌, ⦋1⦌]).obj ⦋(κ 1).len⦌)).obj ⦋(κ 0).len⦌ = κ from
    funext fun i => by fin_cases i <;> rfl] at e

end Supplements

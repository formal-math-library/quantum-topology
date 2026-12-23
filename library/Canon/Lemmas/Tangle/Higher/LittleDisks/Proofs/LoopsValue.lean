import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.LoopsMonoid

/-!
# The value of loops at one disk

The `m`-fold loops in an `m`-fold iterated monoid in `(∞, k)`-categories have the underlying
`(∞, k)`-category as their value at one disk.

## Main definitions and results

* `HigherTangle.wholeDisk m l`: the whole disk between walls.
* `HigherTangle.diskLoops.value x l`: the value of loops there.
* `HigherTangle.isWeakEquivalence_value_app`, `HigherTangle.exists_value_diskLoops`: it is a weak
  equivalence to the underlying `(∞, k)`-category.
-/

open CategoryTheory Opposite Simplicial HigherBord HigherCat
open TangleGeneral.DimensionZero

noncomputable section

namespace HigherTangle

variable {m k : ℕ}

variable (m) in
/-- The placement of the whole disk between two walls in each direction. -/
def DiskPlacement.whole (l : ℕ) : DiskPlacement m l 1 (cellIndex m m) where
  I j :=
    { a := fun c _ => 3 * (c : ℕ) - 2
      b := fun c _ => 3 * (c : ℕ) - 1
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by linarith
      a_mono := fun c c' h _ => by
        have h' : ((c : ℕ) : ℝ) ≤ (c' : ℕ) := by exact_mod_cast h
        linarith
      b_mono := fun c c' h _ => by
        have h' : ((c : ℕ) : ℝ) ≤ (c' : ℕ) := by exact_mod_cast h
        linarith }
  part _ := some (oneCell (cellIndex_len_self m), DiskFamily.id m l)
  apart i i' _ _ _ _ h := absurd (Subsingleton.elim i i') h
  between i x h s j := by
    obtain rfl := Option.some.inj h
    constructor
    · simp [oneCell, DiskFamily.id]
    · simp [oneCell, DiskFamily.id]
      norm_num

/-- The multi-indices that begin with ones. -/
theorem sectR_comp_joinIndex : Prod.sectR (cellIndex m m) _ ⋙ joinIndex m k =
    prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    rw [Functor.assoc, joinIndex_comp_eval_castAdd, prependIndexFunctor_comp_eval_castAdd]
    exact congrArg (Functor.const _).obj (if_pos i.isLt)
  | right j =>
    rw [Functor.assoc, joinIndex_comp_eval_natAdd, prependIndexFunctor_comp_eval_natAdd]
    rfl

variable (m) in
/-- The whole disk, as a vertex of the placements of one disk in every simplicial degree. -/
def wholeDisk (l : SimplexCategory) :
    (((pointedPlacements m).obj (op ((DiskOperators.degrees m 1).obj (op l)))).obj
      ((1 : Fin 2), op (cellIndex m m))) _⦋0⦌ :=
  ((SimplexCategory.const ⦋0⦌ l 0, DiskPlacement.whole m 0) :
    (⦋0⦌ ⟶ l) × DiskPlacement m 0 1 (cellIndex m m))

variable (m) in
/-- The centre of the whole disk is the origin. -/
theorem diskColours_wholeDisk (l : SimplexCategory) :
    ((diskColours (m := m) 1 (op l)).app (op (cellIndex m m))).app (op ⦋0⦌) (wholeDisk m l) =
      colouredPoint m 0 := by
  refine Coloured.ext (Finset.ext fun b => mem_restrict_toColoured_centres.trans
    (Iff.trans ?_ Finset.mem_singleton.symm))
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    obtain rfl := Option.some.inj hx
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · rintro rfl
    exact ⟨(0 : Fin 1), _, rfl, rfl⟩

/-- The value of loops at the whole disk. -/
def diskLoops.value {C : NUpleSimplicialSpace.{0} (m + k)} (x : C.Obj) (l : SimplexCategory) :
    Prod.sectR ((DiskOperators.degrees m 1).obj (op l)) _ ⋙ diskLoops m k (pointedDiagram C x) ⟶
      (Prod.sectR (cellIndex m m) _ ⋙ joinIndex m k).op ⋙ C where
  app K := coherentNat.evalAt (G := pointedHead C x K) _ (wholeDisk m l)
  naturality K K' f := by
    change (coherentNat.precomp ((pointedPlacements m).map (𝟙 _)) _ ≫ coherentNat.postcomp _
      ((currySecond (joinArrow m k ⋙ pointedDiagram C x)).map f)) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, coherentNat.precomp_id, Category.id_comp]
    exact (coherentNat.postcomp_evalAt _ _ _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- **The loops at one disk are the underlying category.**  Let `m ≥ 1` and let `C` be an
`E_m`-monoidal `(∞, k)`-category.  The value at the whole disk is a weak equivalence from its
`m`-fold loops at one input to the levels `(1, …, 1, •)` of `C`. -/
theorem isWeakEquivalence_value_app (hm : 1 ≤ m) (C : EnMonoidalCategory.{0} m k)
    (x : C.carrier.Obj) (l : SimplexCategory) (K : (Fin k → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((diskLoops.value x l).app K) := by
  have kZ := fun P => kanComplex_pointedHead_enMonoidal C x K (1, P)
  have hc := isWeakEquivalence_precomp_diskColours (isNUpleSegal_pointedHead C x K) kZ 1 (op l)
  have hv := isWeakEquivalence_evalAt_colouredPoint hm (isNUpleSegal_pointedHead C x K) kZ
    (isWeakEquivalence_toUnit_pointedHead C x K)
  rw [← diskColours_wholeDisk m l] at hv
  have e := coherentNat.precomp_evalAt (G := Prod.sectR (1 : Fin 2) _ ⋙ pointedHead C.carrier x K)
    (diskColours (m := m) 1 (op l)) (op (cellIndex m m)) (wholeDisk m l)
  have h := (isWeakEquivalence_reindex_pointedPlacements C x K hm
    (op ((DiskOperators.degrees m 1).obj (op l)))).comp (hc.of_comp_left (e ▸ hv))
  rw [coherentNat.reindex_evalAt (Prod.sectR (1 : Fin 2) (Fin m → SimplexCategory)ᵒᵖ)
    ((pointedPlacements m).obj (op ((DiskOperators.degrees m 1).obj (op l))))
    (pointedHead C.carrier x K) (op (cellIndex m m)) (wholeDisk m l)] at h
  exact h

/-- The loops of an `E_m`-monoidal `(∞, k)`-category at one input are the `(∞, k)`-category that
carries the structure, up to weak equivalence. -/
theorem exists_value_diskLoops (hm : 1 ≤ m) (C : EnMonoidalCategory.{0} m k) (x : C.carrier.Obj)
    (l : SimplexCategory) :
    ∃ ψ : Prod.sectR ((DiskOperators.degrees m 1).obj (op l)) _ ⋙
        diskLoops m k (pointedDiagram C.carrier x) ⟶ C.underlying,
      ∀ K, IsWeakEquivalence (ψ.app K) := by
  have e : (Prod.sectR (cellIndex m m) _ ⋙ joinIndex m k).op ⋙ C.carrier = C.underlying :=
    congrArg (fun F => Functor.op F ⋙ C.carrier) sectR_comp_joinIndex
  exact ⟨diskLoops.value x l ≫ eqToHom e, fun K =>
    (isWeakEquivalence_value_app hm C x l K).comp (isWeakEquivalence_of_isIso _)⟩

end HigherTangle

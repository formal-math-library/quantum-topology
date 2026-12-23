import Canon.Lemmas.Tangle.Higher.Colimit.Sequence
import Canon.Lemmas.Tangle.Higher.Colimit.SequenceCocone
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.Tangle.Higher.PointStabilisation
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# The units of the shifted sequences of framed tangles

At the unit levels the shifted sequence of tangles consists of spaces of intervals, which
contract to the standard intervals compatibly with stabilisation, and framed bordisms have
contractible units there: the comparison is a weak equivalence at these levels.

## Main results

* `HigherTangle.Bridge.isWeakEquivalence_desc_tangSequence_zero`.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherTangle.Bridge

open HigherBord HigherCat

variable {n : ℕ}

/-- The standard intervals in all directions of a level of `Int^n`. -/
noncomputable def stdVertex (K : (Fin n → SimplexCategory)ᵒᵖ) : ((IntN n).obj K) _⦋0⦌ :=
  fun i => standardIntervals (K.unop i).len 0

/-- The motion of all intervals to the standard ones. -/
noncomputable def stdContraction (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (IntN n).obj K ⊗ (Δ[1] : SSet.{0}) ⟶ (IntN n).obj K where
  app L := TypeCat.ofHom fun p i =>
    IntSimplex.conv (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) (p.1 i)
      (standardIntervals (K.unop i).len L.unop.len)
  naturality L L' f := by
    ext p : 3
    funext i
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply]
    exact (IntSimplex.conv_spatial f.unop.toOrderHom
      (fun j => (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) (p.1 i)
        (standardIntervals _ _)).symm

/-- The motion starts at the identity. -/
theorem ι₀_stdContraction (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ stdContraction K = 𝟙 _ := by
  ext L I
  funext i
  exact IntSimplex.conv_eq_left
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_zero) (I i) (standardIntervals _ _)

/-- The motion ends at the standard intervals. -/
theorem ι₁_stdContraction (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.ι₁ ≫ stdContraction K = SSet.const (stdVertex K) := by
  ext L I
  funext i
  exact IntSimplex.conv_eq_right
    (c := fun j => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L I).2).toOrderHom j : ℕ) : ℝ))
    (fun j => Nat.cast_one) (I i) (standardIntervals _ _)

/-- Moving to the standard intervals commutes with putting in the standard pair. -/
theorem conv_insertAux {m k l : ℕ} (K : Fin (m + k) → SimplexCategory) (c : Fin (l + 1) → ℝ)
    (I : ∀ j, IntSimplex (K j).len l) (o : Option (Fin (m + k))) :
    IntSimplex.conv c (insertAux K I o) (standardIntervals _ l) =
      insertAux K (fun j => IntSimplex.conv c (I j) (standardIntervals _ l)) o := by
  cases o with
  | none => exact IntSimplex.conv_self c _
  | some j => rfl

/-- The motions commute with putting in the standard pair. -/
theorem stdContraction_comp_intsInsert (m k : ℕ) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    stdContraction K ≫ (intsInsert m k).app K =
      (intsInsert m k).app K ▷ Δ[1] ≫ stdContraction ((insertIndex m k).op.obj K) := by
  ext L p
  funext i
  exact (conv_insertAux K.unop _ p.1 (insertSlot m k i)).symm

/-- Putting in the standard pair keeps the standard vertex. -/
theorem intsInsert_stdVertex (m k : ℕ) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    ((intsInsert m k).app K).app _ (stdVertex K) = stdVertex ((insertIndex m k).op.obj K) :=
  funext fun i => insertAux_standardIntervals K.unop (insertSlot m k i)

variable {m k : ℕ} (K : (Fin (m + k) → SimplexCategory)ᵒᵖ)

/-- At a unit level the colimit of the sequence of tangles is weakly contractible. -/
theorem isWeakEquivalence_toUnit_tangSequence_zero {c : Cocone (tangSequence m k)}
    (hc : IsColimit c) : IsWeakEquivalence (toUnit (c.pt.obj ((0 : Fin 2), K))) := by
  let ev := (evaluation (Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) SSet.{0}).obj (0, K)
  have hX := isColimitOfPreserves ev hc
  let z : ∀ j, (IntN (m + j + k)).obj ((insertIndexIter m k j).op.obj K) ⟶ c.pt.obj (0, K) :=
    fun j => (c.ι.app j).app (0, K)
  have hz : ∀ j, (intsInsert (m + j) k).app _ ≫ z (j + 1) = z j := fun j => by
    have h := congr_app (c.w (homOfLE (Nat.le_succ j))) ((0 : Fin 2), K)
    simp only [tangSequence, Functor.ofSequence_map_homOfLE_succ] at h
    refine Eq.trans ?_ h
    exact congrArg (· ≫ z (j + 1))
      (Tang.stabilisationPointed_app (m + j) k _).1.symm
  refine isWeakEquivalence_toUnit_of_contraction
    (sequenceTensorDesc hX Δ[1] (fun j => stdContraction _ ≫ z j) fun j => ?_) ?_
    (SSet.const ((z 0).app _ (stdVertex _))) ?_
  · change ((tangSequence m k).map (homOfLE j.le_succ)).app (0, K) ▷ Δ[1] ≫ _ = _
    simp only [tangSequence, Functor.ofSequence_map_homOfLE_succ]
    refine (congrArg (fun f => f ▷ Δ[1] ≫ stdContraction _ ≫ z (j + 1))
      (Tang.stabilisationPointed_app (m + j) k _).1).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z (j + 1))
      (stdContraction_comp_intsInsert (m + j) k _).symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (stdContraction _ ≫ ·) (hz j))
  · refine hX.hom_ext fun j => ?_
    have e : z j ≫ SSet.ι₀ = SSet.ι₀ ≫ z j ▷ (Δ[1] : SSet.{0}) := by simp
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·)
      (ι_whiskerRight_sequenceTensorDesc hX _ _ _ j)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z j) (ι₀_stdContraction _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  · refine hX.hom_ext fun j => ?_
    have e : z j ≫ SSet.ι₁ = SSet.ι₁ ≫ z j ▷ (Δ[1] : SSet.{0}) := by simp
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·)
      (ι_whiskerRight_sequenceTensorDesc hX _ _ _ j)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ z j) (ι₁_stdContraction _)).trans ?_)
    rw [SSet.comp_const, SSet.comp_const]
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    clear e
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Eq.trans ?_ ih
      rw [← hz j]
      exact congrArg ((z (j + 1)).app _) (intsInsert_stdVertex (m + j) k _).symm

/-- At a unit level every comparison of a colimit of the sequence with framed bordisms is a weak
equivalence. -/
theorem isWeakEquivalence_desc_tangSequence_zero {c : Cocone (tangSequence m k)}
    (hc : IsColimit c) :
    IsWeakEquivalence ((hc.desc (tangSequenceCocone m k)).app ((0 : Fin 2), K)) :=
  IsWeakEquivalence.of_comp_right
    (PBordStrGamma.isWeakEquivalence_toUnit_zero (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k k (op ((tailIndex m k).obj K.unop)))
    (by
      convert isWeakEquivalence_toUnit_tangSequence_zero K hc using 1
      exact toUnit_unique _ _)

end HigherTangle.Bridge

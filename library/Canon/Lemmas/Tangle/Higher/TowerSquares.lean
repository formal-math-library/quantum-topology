import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.HigherCat.CoherentMapComp
import Canon.Lemmas.Tangle.Higher.BordStabilisation
import Canon.Tangle.Higher.Empty

/-!
# The units under stabilisation and under the map to framed bordisms

Stabilisation and the map to framed bordisms carry the empty tangles to the units: the empty
tangles over the intervals with the new pair, and the empty tuples.  So both are maps of the
diagrams on the product of the arrow with the multi-indices.

## Main definitions

* `HigherTangle.Tang.stabilisationPointed m k`, `HigherTangle.Tang.toBordPointed m k`: the maps.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherBord HigherCat InfinityCat

/-- Putting the standard pair of intervals in the new direction, as a map of the spaces of
intervals. -/
noncomputable def intsInsert (m k : ℕ) :
    IntN (m + k) ⟶ (insertIndex m k).op ⋙ IntN (m + 1 + k) where
  app K :=
    { app := fun _ => TypeCat.ofHom fun I => insertIntervals K.unop I
      naturality := fun L L' f => by
        ext I : 3
        exact funext fun i => insertAux_spatial K.unop f.unop.toOrderHom I (insertSlot m k i) }
  naturality K K' g := by
    ext L I : 4
    exact funext fun i => insertAux_reindex g.unop I (insertSlot m k i)

/-- Stabilisation carries empty tangles to empty tangles. -/
theorem empty_comp_stabilisation (m k : ℕ) :
    Tang.empty 0 m k ≫ Tang.stabilisationDelooped m k =
      intsInsert m k ≫ Functor.whiskerLeft (insertIndex m k).op (Tang.empty 0 (m + 1) k) := by
  ext K L I : 6
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl ?_) fun s v hv hv' t => hv'.elim
  ext x
  exact ⟨fun h => h.1.elim, fun h => h.elim⟩

/-- The empty tuples over the intervals of the last `k` directions. -/
noncomputable def intsToBord (m k : ℕ) :
    IntN (m + k) ⟶ unitIndex m k ⋙ Functor.uncurry.obj (PBordFrGamma k k) where
  app K :=
    { app := fun L => TypeCat.ofHom fun I => PBordStrGamma.emptySimplex
        (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k 0
        (K := op ((tailIndex m k).obj K.unop)) (L := L) fun j => I (Fin.natAdd m j)
      naturality := fun L L' f => by
        ext I : 3
        exact Subtype.ext (Prod.ext rfl (funext fun β => β.elim0)) }
  naturality K K' g := by
    ext L I : 4
    exact Subtype.ext (Prod.ext rfl (funext fun β => β.elim0))

/-- The map to framed bordisms carries empty tangles to the units. -/
theorem empty_comp_toBord (m k : ℕ) :
    Tang.empty 0 m k ≫ Tang.toBord m k =
      intsToBord m k ≫
        Functor.whiskerRight (deloopIndexUnit m k) (Functor.uncurry.obj (PBordFrGamma k k)) := by
  ext K L I : 6
  refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
  · exact funext fun j => rfl
  · refine Eq.trans ?_ (Eq.symm ?_) (b := (∅ : Set (GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k L.unop.len)))
    · exact Set.eq_empty_iff_forall_notMem.2 fun z hz => by
        obtain ⟨x, -⟩ := (TangSimplex.mem_graphInf_framedPiece _).1 hz
        exact x.2.elim
    · exact Set.eq_empty_iff_forall_notMem.2 fun z hz => by
        obtain ⟨c, -, -⟩ := Set.mem_iUnion₂.1 hz.1
        exact c.elim0

/-- Stabilisation as a map of the pointed diagrams. -/
noncomputable def Tang.stabilisationPointed (m k : ℕ) :
    arrowFunctor (Tang.empty 0 m k) ⟶
      (𝟭 (Fin 2)).prod (insertIndex m k).op ⋙ arrowFunctor (Tang.empty 0 (m + 1) k) :=
  arrowFunctor.homMk (intsInsert m k) (Tang.stabilisationDelooped m k) (empty_comp_stabilisation m k) ≫
    eqToHom (prod_comp_arrowFunctor _ _).symm

/-- The map to framed bordisms as a map of the pointed diagrams. -/
noncomputable def Tang.toBordPointed (m k : ℕ) :
    arrowFunctor (Tang.empty 0 m k) ⟶ underlyingEm.pointed m (PBordFrGamma k k) :=
  arrowFunctor.homMk (intsToBord m k) (Tang.toBord m k) (empty_comp_toBord m k) ≫
    eqToHom (arrowFunctor_comp _ _).symm

/-- The components of the map of pointed diagrams that stabilisation gives. -/
theorem Tang.stabilisationPointed_app (m k : ℕ) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (Tang.stabilisationPointed m k).app ((0 : Fin 2), K) = (intsInsert m k).app K ∧
      (Tang.stabilisationPointed m k).app ((1 : Fin 2), K) = (Tang.stabilisationDelooped m k).app K := by
  constructor <;> exact (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)

/-- The components of the map of pointed diagrams to framed bordisms. -/
theorem Tang.toBordPointed_app (m k : ℕ) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (Tang.toBordPointed m k).app ((0 : Fin 2), K) = (intsToBord m k).app K ∧
      (Tang.toBordPointed m k).app ((1 : Fin 2), K) = (Tang.toBord m k).app K := by
  constructor <;> exact (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)

/-- The empty tuples over the intervals with the new pair are those over the old intervals. -/
theorem intsInsert_comp_intsToBord (m k : ℕ) (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    (intsInsert m k).app K ≫ (intsToBord (m + 1) k).app ((insertIndex m k).op.obj K) =
      (intsToBord m k).app K ≫ eqToHom (congrArg (Functor.uncurry.obj (PBordFrGamma k k)).obj
        (Functor.congr_obj (insertIndex_comp_unitIndex m k) K).symm) := by
  have hX := (Functor.congr_obj (insertIndex_comp_unitIndex m k) K).symm
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun I => ?_)
  rw [← eqToHom_map (Functor.uncurry.obj (PBordFrGamma k k)) hX]
  exact (map_eqToHom_bordTuple hX ((intsToBord m k).app K |>.app L I)
    ((intsToBord (m + 1) k).app ((insertIndex m k).op.obj K) |>.app L
      ((intsInsert m k).app K |>.app L I))
    (fun j => heq_insertIntervals I j) fun β => β.elim0).symm

/-- The maps of pointed diagrams to framed bordisms commute with stabilisation. -/
theorem Tang.stabilisationPointed_comp_toBordPointed (m k : ℕ) :
    Tang.stabilisationPointed m k ≫
        Functor.whiskerLeft ((𝟭 (Fin 2)).prod (insertIndex m k).op)
          (Tang.toBordPointed (m + 1) k) ≫
        eqToHom (prod_insertIndex_comp_pointed m (PBordFrGamma k k)) =
      Tang.toBordPointed m k := by
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨i, K⟩ := X
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app]
  fin_cases i
  · refine (congrArg₂ (fun a b => a ≫ b ≫ _) (Tang.stabilisationPointed_app m k K).1
      (Tang.toBordPointed_app (m + 1) k (op ((insertIndex m k).obj K.unop))).1).trans ?_
    refine Eq.trans ?_ (Tang.toBordPointed_app m k K).1.symm
    exact (Category.assoc _ _ _).symm.trans
      (((congrArg (· ≫ eqToHom _) (intsInsert_comp_intsToBord m k K)).trans
        (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
          (Category.comp_id _)))
  · refine (congrArg₂ (fun a b => a ≫ b ≫ _) (Tang.stabilisationPointed_app m k K).2
      (Tang.toBordPointed_app (m + 1) k (op ((insertIndex m k).obj K.unop))).2).trans ?_
    refine Eq.trans ?_ (Tang.toBordPointed_app m k K).2.symm
    have h1 := (congr_app (Tang.stabilisation_comp_toBord m k) K).trans
      (congrArg (_ ≫ ·) (eqToHom_app _ _))
    exact (Category.assoc _ _ _).symm.trans
      (((congrArg (· ≫ eqToHom _) h1).trans
        (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
          (Category.comp_id _)))

end HigherTangle

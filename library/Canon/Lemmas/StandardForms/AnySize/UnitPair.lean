import Canon.Lemmas.StandardForms.AnySize.CounitExamples
import Canon.Lemmas.StandardForms.AnySize.StrictPairs
import Canon.Lemmas.StandardForms.AnySize.TracePair

/-!
# The Calabi–Yau object of the unit, in any universe

The theory constant at a unit of a symmetric monoidal complete 2-fold Segal space gives a pair of a
theory on 1-manifolds and a family of 2-morphisms.  Its value on every disc is the identity of the
identity of the unit, the counit of the adjunction of that identity with itself, so it is a
Calabi–Yau object.

## Main results

* `StandardForms.AnySize.isCounitOnDiscs_unitPair`
* `StandardForms.AnySize.unitPair_mem_calabiYauSpace`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)

/-- The 2-morphism of the theory constant at a unit is a counit on the discs. -/
theorem isCounitOnDiscs_unitPair (u : (C.obj (0 : ℕ)).Obj) :
    IsCounitOnDiscs hC (unitPair E C u).1.1 (unitPair E C u).1.2 := by
  let Y := C.obj (1 : ℕ)
  let o : Y.Obj := unitCell C u (1 : ℕ) (op (zeroIndex (1 + 1)))
  refine (isCounitOnDiscs_ofNatTrans_iff (unitPair E C u) (theoryRestrict_ofNatTrans _)
    (discValues_ofNatTrans _)).2 fun k T _ => ?_
  have hk : ((liftedDiscFaces E ≫ Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map
      (unitTransFrom (liftGamma.{w} (ncPart E)) C u))).app discTop).app _ (ULift.up k) =
      unitCell C u (1 : ℕ) cellTop.2 :=
    unitTransFrom_app_app (liftGamma.{w} (ncPart E)) C u (1 : ℕ) cellTop.2
      (((liftedDiscFaces E).app discTop).app _ (ULift.up k))
  refine ⟨HoArrow.id (degenerateSimplex (pairLevels Y) 1 (degenerateLevelPoint Y o ⦋0⦌)),
    HoArrow.id (degenerateSimplex (pairLevels Y) 1 (degenerateLevelPoint Y o ⦋0⦌)),
    HoArrow.isIso_id _, ?_, ?_⟩
  · rw [hk]
    exact id_degenerateSimplex_unitCell u ▸ HoArrow.isComposite_id _
  · refine (congrArg (fun t => IsCounitArrow Y _ t _) ?_).mpr
      (isCounitArrow_degenerate Y (hC.2 (1 : ℕ)) o)
    refine (congrArg (((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _)
      (unitTransFrom_app_app (liftGamma.{w} (ncPart E)) C u (1 : ℕ)
        (op ((appendZeroFunctor 1 1).obj fun _ => ⦋2⦌)) (ULift.up T))).trans ?_
    exact (unitCell_map_level C u (1 : ℕ) _).trans (degenerateLevelPoint_unitCell u ⦋0⦌ _).symm

/-- The theory constant at a unit gives a Calabi–Yau object. -/
theorem unitPair_mem_calabiYauSpace [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
    (hE : IsOrientationBundle 2 E) (u : (C.obj (0 : ℕ)).Obj) :
    (unitPair E C u).1 ∈ (calabiYauSpace hE hC).obj (op ⦋0⦌) :=
  (mem_calabiYauSpace_vertex_iff hE (unitPair E C u)).2
    ⟨isDualizable_unitPair E hC u, isCounitOnDiscs_unitPair hC u⟩

end StandardForms.AnySize

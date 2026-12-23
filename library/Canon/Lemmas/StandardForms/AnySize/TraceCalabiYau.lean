import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Canon.Lemmas.StandardForms.AnySize.OrientedPlanes
import Canon.Lemmas.StandardForms.AnySize.UnitPair
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Traces that are Calabi–Yau structures, in any universe

In the 2-category of the free module of rank one over a ring whose only unit is `1` a counit of an
adjunction is `1`, so the pair of the trace `r` is a Calabi–Yau object exactly when `r = 1`, that is
exactly when `r` is invertible.

## Main results

* `StandardForms.AnySize.isCounitArrow_traceCell_iff`
* `StandardForms.AnySize.isCounitOnDiscs_tracePair_iff`
* `StandardForms.AnySize.tracePair_mem_calabiYauSpace_iff`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

/-- The trace pairing of a linear form on a commutative ring is perfect exactly when its value at
`1` is a unit. -/
theorem bijective_tracePairing_iff {R : Type w} [CommRing R] (t : R →ₗ[R] R) :
    Function.Bijective ((LinearMap.mul R R).compr₂ t) ↔ IsUnit (t 1) := by
  have ht : ∀ x, t x = x * t 1 := fun x => by
    simpa [smul_eq_mul] using t.map_smul x 1
  refine ⟨fun h => ?_, fun h => ⟨fun x y hxy => ?_, fun f => ⟨f 1 * ↑h.unit⁻¹, ?_⟩⟩⟩
  · obtain ⟨x, hx⟩ := h.2 LinearMap.id
    have h1 : t x = 1 := by simpa using LinearMap.congr_fun hx 1
    exact .of_mul_eq_one_right _ ((ht x).symm.trans h1)
  · refine h.mul_right_cancel ((ht x).symm.trans (Eq.trans ?_ (ht y)))
    simpa using LinearMap.congr_fun hxy 1
  · refine LinearMap.ext fun y => ?_
    have hy : f y = y * f 1 := by simpa [smul_eq_mul] using f.map_smul y 1
    rw [LinearMap.compr₂_apply, LinearMap.mul_apply', ht, hy]
    rw [mul_right_comm, mul_assoc (f 1), h.val_inv_mul, mul_one, mul_comm]

variable {M : Type w} [CommMonoid M]

namespace ringTarget

/-- A counit has the value `1`, when `1` is the only unit. -/
theorem value_eq_one_of_isCounitArrow [Subsingleton Mˣ]
    (hY : IsCompleteNFoldSegal ((ringTarget M).obj (1 : ℕ)))
    {t : ((pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {e : HoArrow (pairLevels ((ringTarget M).obj (1 : ℕ)) _⦋1⦌)}
    (h : IsCounitArrow ((ringTarget M).obj (1 : ℕ)) hY t e) : value e 0 1 = 1 := by
  obtain ⟨-, a, ω, η, ε, W, v, h, hW, -, -, hv, hqv⟩ := h
  let Y := pairLevels ((ringTarget M).obj (1 : ℕ))
  let φ : onObjects ((ringTarget M).obj (1 : ℕ)) a ⟶ Y :=
    onObjects.forget ((ringTarget M).obj (1 : ℕ)) a
  have h' : UnitCounitCellOf Y (((φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
      (η.map (φ.app (op ⦋1⦌))) (ε.map (φ.app (op ⦋1⦌))) :=
    (show UnitCounitCellOf (onObjects ((ringTarget M).obj (1 : ℕ)) a) ω η ε from h).map φ
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, -, -, -, -, -, -, -, -, -, -, -,
    ⟨D, -, -, hD2, -, hD1⟩, -, -, -, z, hz, hz'⟩ := h'
  have hz0 : value z 0 1 = 1 :=
    eq_one_of_mul_right ((value_of_isComposite hz' 0 1).symm.trans (value_id _ 0 1))
  have hr : value rε 0 1 = 1 :=
    eq_one_of_mul_left ((value_of_isComposite hz 0 1).symm.trans hz0)
  have hD : value D 0 1 * value D 1 2 = 1 :=
    (value_zero_two D).symm.trans
      ((value_map_δ D 1).symm.trans ((congrArg (fun u => value u 0 1) hD1).trans hr))
  have hε : value (ε.map (φ.app (op ⦋1⦌))) 0 1 = 1 :=
    (congrArg (fun u => value u 0 1) hD2).symm.trans
      ((value_map_δ D 2).trans (eq_one_of_mul_right hD))
  have hv1 : value v 0 1 = 1 := by
    rw [value_of_isComposite hqv 0 1, value_of_isIso (hW.map _), mul_one]
    exact hε
  exact eq_one_of_mul_left ((value_of_isComposite hv 0 1).symm.trans hv1)

end ringTarget

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [Subsingleton Mˣ]

/-- The trace `r` is a counit on the discs exactly when `r = 1`. -/
theorem isCounitOnDiscs_tracePair_iff
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    (r : M) :
    IsCounitOnDiscs (isSymmetricMonoidalComplete_ringTarget M) (tracePair E r).1.1
      (tracePair E r).1.2 ↔ r = 1 := by
  constructor
  · intro h
    obtain ⟨p, ⟨b⟩⟩ := exists_orthonormalBasis E hE
    obtain ⟨q, e, -, he, hc⟩ := (isCounitOnDiscs_ofNatTrans_iff (tracePair E r)
      (theoryRestrict_ofNatTrans _) rfl).1 h (modelDisc p b) (modelCut p b)
      ⟨modelCut_comp p b, modelCut_hemispheres p b⟩
    have h1 := ringTarget.value_eq_one_of_isCounitArrow _ hc
    rw [ringTarget.value_of_isComposite he] at h1
    exact (entry_traceCellFaces r _).symm.trans
      ((ringTarget.value_ofEdge _ 0 1).symm.trans (eq_one_of_mul_right h1))
  · rintro rfl
    rw [tracePair_one]
    exact isCounitOnDiscs_unitPair _ _

/-- **A trace is a Calabi–Yau object exactly when it is `1`**, that is when it is invertible. -/
theorem tracePair_mem_calabiYauSpace_iff
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] (hE : IsOrientationBundle 2 E)
    (r : M) : (tracePair E r).1 ∈ (calabiYauSpace hE
      (isSymmetricMonoidalComplete_ringTarget M)).obj (op ⦋0⦌) ↔ r = 1 := by
  refine ⟨fun h => (isCounitOnDiscs_tracePair_iff E hE r).1
    ((mem_calabiYauSpace_vertex_iff hE _).1 h).2, ?_⟩
  rintro rfl
  rw [tracePair_one]
  exact unitPair_mem_calabiYauSpace _ hE _

/-- Of the endomorphisms of the identity of the unit exactly `1` is a counit, when `1` is the only
unit. -/
theorem isCounitArrow_traceCell_iff (r : M)
    (t : ((pairLevels ((CobordismProgram.ringTarget M).obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    IsCounitArrow ((CobordismProgram.ringTarget M).obj (1 : ℕ))
        ((isSymmetricMonoidalComplete_ringTarget M).2 (1 : ℕ)) t
        (HoArrow.ofEdge ((((CobordismProgram.ringTarget M).obj (1 : ℕ)).map
          (relabelHigh ⦋1⦌).op).app _ (traceCell r))) ↔ r = 1 := by
  constructor
  · intro h
    have h1 := ringTarget.value_eq_one_of_isCounitArrow _ h
    exact (ringTarget.value_ofEdge _ 0 1).symm.trans h1
  · rintro rfl
    have h := isCounitArrow_degenerate ((CobordismProgram.ringTarget M).obj (1 : ℕ))
      ((isSymmetricMonoidalComplete_ringTarget M).2 (1 : ℕ))
      (unitCell (CobordismProgram.ringTarget M) (ringTargetUnit M) (1 : ℕ) (op (zeroIndex (1 + 1))))
    rw [id_degenerateSimplex_unitCell, ← traceCell_one] at h
    exact (congrArg (fun z => IsCounitArrow _ _ z _) (CobordismProgram.ringTarget.eq_of_len_eq_zero
      (M := M) (d := ((1 : ℕ), op ((consFunctor 1).obj (⦋2⦌, fun _ => ⦋0⦌)))) (i := (1 : Fin 2))
      rfl _ t)).mp h

end StandardForms.AnySize

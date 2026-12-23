import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Circle

/-!
# The cellular chain complex of the circle

Lifts of the two cells of the circle to the line, the based cellular chain complex, whose only
differential is `u - 1` for the class `u` of the loop once round, and paths to the centres.
-/

noncomputable section

namespace Canon.TorsionExample

open Topology Metric Set CircleHomology

attribute [local instance] cwComplex finite_cwComplex deckAction

/-- The lift of the vertex at an integer. -/
def vertexLift (m : ℤ) : CellLift cover 0 vertexCell where
  map := ContinuousMap.const _ (m : ℝ)
  proj_map _ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, zsmul_one m⟩

/-- The lift of the edge that starts at an integer. -/
def edgeLift (m : ℤ) : CellLift cover 1 edgeCell where
  map := (⟨fun v => ((v : Fin 1 → ℝ) 0 + 1) / 2 + m,
    ((((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2).add
      continuous_const⟩ : C(closedBall (0 : Fin 1 → ℝ) 1, ℝ))
  proj_map v := by
    change (((v : Fin 1 → ℝ) 0 + 1) / 2 + m : ℝ) = ((((v : Fin 1 → ℝ) 0 + 1) / 2 : ℝ) : Circ)
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, zsmul_one m⟩, add_zero]

theorem vertexLift_simplex (m : ℤ) : (vertexLift m).simplex = pointSimplex (m : ℝ) := rfl

theorem simplexToCube_one (t : stdSimplex ℝ (Fin 2)) :
    (simplexToCube 1 t : Fin 1 → ℝ) 0 = 2 * t.1 1 - 1 := by
  have hs : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
  have hoff : simplexOffset 1 t 0 = t.1 1 - 1 / 2 := by
    simp only [simplexOffset, Fin.succ_zero_eq_one, Nat.cast_one]
    norm_num
  have hg : simplexGauge 1 t = 2 * |t.1 1 - 1 / 2| := by
    rw [simplexGauge]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
    · have h1 := le_abs_self (t.1 1 - 1 / 2)
      have h2 := neg_abs_le (t.1 1 - 1 / 2)
      fin_cases i
      · change 1 - (((1 : ℕ) : ℝ) + 1) * t.1 0 ≤ _
        push_cast
        linarith
      · change 1 - (((1 : ℕ) : ℝ) + 1) * t.1 1 ≤ _
        push_cast
        linarith
    · rcases abs_choice (t.1 1 - 1 / 2) with h | h <;> rw [h]
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
        simp only [Nat.cast_one]
        linarith
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))
        simp only [Nat.cast_one]
        linarith
  change (simplexGauge 1 t / ‖simplexOffset 1 t‖) * simplexOffset 1 t 0 = _
  rw [norm_fin_one, hoff, hg]
  by_cases h : t.1 1 - 1 / 2 = 0
  · rw [h]
    simp
    linarith
  · rw [mul_div_assoc, div_self (abs_ne_zero.mpr h)]
    ring

theorem edgeLift_simplex (m : ℤ) : (edgeLift m).simplex = segment (m : ℝ) (m + 1) := by
  ext t
  change ((simplexToCube 1 t : Fin 1 → ℝ) 0 + 1) / 2 + m = t.1 0 * (m : ℝ) + t.1 1 * ((m : ℝ) + 1)
  have hs : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
  rw [simplexToCube_one, show t.1 0 = 1 - t.1 1 by linarith]
  ring

/-- The number of cells in each degree. -/
def cellCount : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

/-- The matrix of the boundary. -/
def differential : ∀ i, Matrix (Fin (cellCount i)) (Fin (cellCount (i + 1))) (MonoidAlgebra ℤ HOne)
  | 0 => Matrix.of fun _ _ => MonoidAlgebra.of ℤ HOne generator - 1
  | _ + 1 => 0

/-- The complex `ℤ[H] → ℤ[H]`, multiplication by `u - 1`. -/
def circleBased : BasedChainComplex (MonoidAlgebra ℤ HOne) where
  length := 1
  rank := cellCount
  rank_eq_zero i hi := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
    rfl
  differential := differential
  differential_mul i := by
    ext a b
    exact b.elim0

/-- The single cell in each of the degrees `0` and `1`. -/
def cellOrder : ∀ i, Fin (cellCount i) ≃ Cell Circ i
  | 0 => (finOneEquiv : Fin 1 ≃ Unit)
  | 1 => (finOneEquiv : Fin 1 ≃ Unit)
  | _ + 2 => (finZeroEquiv : Fin 0 ≃ Empty)

/-- The lifts starting at the origin. -/
def cellLifts : ∀ i j, CellLift cover i (cellOrder i j)
  | 0, _ => vertexLift 0
  | 1, _ => edgeLift 0
  | _ + 2, j => j.elim0

theorem skeletonPreimage_zero : cover.skeletonPreimage 0 = ∅ := by
  rw [MaximalAbelianCover.skeletonPreimage, Nat.cast_zero, RelCWComplex.skeletonLT_zero_eq_base]
  rfl

theorem circleBased_boundary :
    ((singularChainsOver ℤ ℝ).d 1 0).hom (simplexChain ℤ (segment 0 1))
      = cover.cellChain (vertexLift 0) (MonoidAlgebra.of ℤ HOne generator - 1) := by
  rw [d_segment, MaximalAbelianCover.cellChain_sub, MonoidAlgebra.of_apply,
    MaximalAbelianCover.cellChain_single, one_smul, MaximalAbelianCover.cellChain_one,
    vertexLift_simplex, Int.cast_zero]
  congr 2
  ext t
  exact ((generator_smul (0 : ℝ)).trans (add_zero 1)).symm

/-- The cellular chain complex of the line over the circle. -/
def circleComplex : CellularChainComplex cover where
  complex := circleBased
  order := cellOrder
  orientation _ _ := 1
  lift := cellLifts
  differential_spec
    | 0, j => ⟨0, Submodule.zero_mem _, by
        rw [skeletonPreimage_zero, SingularChainsOver.chainsSupportedIn_empty, Submodule.mem_bot,
          map_zero, sub_zero, sub_eq_zero]
        simp only [Units.val_one, one_smul]
        erw [Fin.sum_univ_one]
        change ((singularChainsOver ℤ ℝ).d 1 0).hom (simplexChain ℤ (edgeLift 0).simplex) = _
        rw [edgeLift_simplex, Int.cast_zero, zero_add]
        exact circleBased_boundary⟩
    | _ + 1, j => j.elim0

/-- The same complex with the vertex oriented negatively, whose differential is `1 - u`. -/
def circleReversed : CellularChainComplex cover where
  complex :=
    { circleBased with
      differential := fun i => -circleBased.differential i
      differential_mul := fun i => by
        rw [Matrix.neg_mul, Matrix.mul_neg, circleBased.differential_mul i, neg_zero, neg_zero] }
  order := circleComplex.order
  orientation i _ := if i = 0 then -1 else 1
  lift := circleComplex.lift
  differential_spec i j := by
    rcases i with _ | i
    · obtain ⟨w, hw, h⟩ := circleComplex.differential_spec 0 (0 : Fin 1)
      refine ⟨w, hw, ?_⟩
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have hn : ∀ (L : CellLift cover 0 vertexCell) (c : MonoidAlgebra ℤ HOne),
          ((-1 : ℤˣ) : ℤ) • cover.cellChain L (-c) = ((1 : ℤˣ) : ℤ) • cover.cellChain L c :=
        fun L c => by
          change ((-1 : ℤˣ) : ℤ) • MaximalAbelianCover.cellChainHom cover L (-c) = _
          rw [map_neg]
          simp
          rfl
      refine Eq.mp ?_ h
      refine congrArg (· ∈ _) (congrArg (· - _) (congrArg (_ - ·) ?_))
      exact Finset.sum_congr rfl fun k _ => (hn _ _).symm
    · exact j.elim0

/-- The paths from the origin to the two centres: the constant one and the first half of the
loop. -/
def circleArc : ∀ a : Σ n, Cell Circ n, Path.Homotopic.Quotient (0 : Circ) (cellCenter a.1 a.2)
  | ⟨0, _⟩ => Path.Homotopic.Quotient.mk
      (⟨ContinuousMap.const _ 0, rfl, rfl⟩ : Path (0 : Circ) 0)
  | ⟨1, _⟩ => Path.Homotopic.Quotient.mk
      (⟨⟨fun t => (((t : ℝ) / 2 : ℝ) : Circ),
          continuous_quotient_mk'.comp (continuous_subtype_val.div_const 2)⟩,
        by change (((0 : ℝ) / 2 : ℝ) : Circ) = 0; rw [zero_div]; rfl,
        by change (((1 : ℝ) / 2 : ℝ) : Circ) = ((((0 : Fin 1 → ℝ) 0 + 1) / 2 : ℝ) : Circ)
           simp⟩ : Path (0 : Circ) (cellCenter 1 edgeCell))
  | ⟨_ + 2, j⟩ => (j : Empty).elim

theorem center_circleComplex_lift : ∀ i j, (circleComplex.lift i j).center
      = cover.isQuotientCoveringMap.isCoveringMap.monodromy
        (circleArc ⟨i, circleComplex.order i j⟩) origin
  | 0, _ => by
    have h := cover.isQuotientCoveringMap.isCoveringMap.monodromy_eq_of_map_eq
      (γ := circleArc ⟨0, vertexCell⟩) (ex := origin)
      (ey := (⟨(0 : ℝ), rfl⟩ : cover.proj ⁻¹' {cellCenter 0 vertexCell}))
      (Path.Homotopic.Quotient.mk (⟨ContinuousMap.const _ 0, rfl, rfl⟩ : Path (0 : ℝ) 0)) rfl
    exact (Int.cast_zero (R := ℝ)).trans (congrArg Subtype.val h).symm
  | 1, _ => by
    have h := cover.isQuotientCoveringMap.isCoveringMap.monodromy_eq_of_map_eq
      (γ := circleArc ⟨1, edgeCell⟩) (ex := origin)
      (ey := (⟨(1 / 2 : ℝ), by
        change ((1 / 2 : ℝ) : Circ) = ((((0 : Fin 1 → ℝ) 0 + 1) / 2 : ℝ) : Circ)
        simp⟩ : cover.proj ⁻¹' {cellCenter 1 edgeCell}))
      (Path.Homotopic.Quotient.mk
        (⟨⟨fun t => (t : ℝ) / 2, continuous_subtype_val.div_const 2⟩,
          by simp only [Set.Icc.coe_zero, zero_div], by simp⟩ :
          Path (0 : ℝ) (1 / 2))) rfl
    refine Eq.trans ?_ (congrArg Subtype.val h).symm
    change ((0 : Fin 1 → ℝ) 0 + 1) / 2 + ((0 : ℤ) : ℝ) = 1 / 2
    simp
  | _ + 2, j => j.elim0

end Canon.TorsionExample

end

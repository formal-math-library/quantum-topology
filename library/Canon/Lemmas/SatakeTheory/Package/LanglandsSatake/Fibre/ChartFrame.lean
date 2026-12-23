import Canon.Lemmas.LanglandsSatake.Fibre.FrameLoop
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.BigCellWindow

/-!
# Polynomial frames on charts of the lattice ambient

Round the point of a loop of level `N` there are a chart of the lattice ambient of level `N` and
matrices of polynomials in `t`, with coefficients regular on the chart, that at each point of a
loop of level `N` are `t ^ N` times the matrices of a polynomial loop with the same class.  So
their lattices are the universal one there, and their graphs make sense with any root in place
of `t`.

## Main results

* `LanglandsSatake.frameWindow_eq_window`: the lattice of a frame is the window.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N : ℕ}

/-- A product with a vector of polynomials, scaled. -/
theorem scaledFrame_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) (Polynomial k))
    (v : Fin n → Polynomial k) :
    (fun c => scaledSeries (-(N : ℤ)) ((B *ᵥ v) c)) =
      scaledFrame N B *ᵥ fun c => scaledSeries (0 : ℤ) (v c) := by
  funext c
  simp only [Matrix.mulVec, dotProduct, scaledFrame, Matrix.map_apply, map_sum, ← scaledSeries_mul,
    add_zero]

/-- **The lattice of the frame of a loop is its window.** -/
theorem frameWindow_eq_window {y : LoopGroup k H k} (hy : ρ.IsBounded N y) (j : Fin ρ.count)
    {B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (Polynomial k)}
    (hB : scaledFrame N B = ρ.matrix y j) :
    frameWindow (((Polynomial.X : Polynomial k) ^ N) ^ 2) (2 * N) B =
      (ρ.window N y j).map (LinearMap.funLeft k k ULift.up) := by
  classical
  have hK : ((Polynomial.X : Polynomial k) ^ N) ^ 2 = Polynomial.X ^ (2 * N) := by
    rw [← pow_mul, mul_comm]
  have key : ∀ v, windowRemainder (((Polynomial.X : Polynomial k) ^ N) ^ 2) (ρ.size j) (2 * N)
      (B *ᵥ v) = LinearMap.funLeft k k ULift.up (windowClass ρ N j
        (ρ.matrix y j *ᵥ fun c => scaledSeries (0 : ℤ) (v c))) := fun v => by
    rw [hK, windowRemainder_pow_X, scaledFrame_mulVec, hB]
    rfl
  have hmem : ∀ v : Fin (ρ.size j) → Polynomial k, (fun c => scaledSeries (0 : ℤ) (v c)) ∈
      bound (0 : ℤ) := fun v c => scaledSeries_mem_degreeGE _ _
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨_, (windowClass_mem_window_iff ρ j hy (LaurentSeries.mulVec_mem_bound
      ((matrix_mem_degreeGE ρ hy j).1) (by omega) (hmem v))).2 ?_, (key v).symm⟩
    rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2, Matrix.one_mulVec]
    exact hmem v
  · rintro _ ⟨w, hw, rfl⟩
    let v := windowVec N fun q => w ⟨q⟩
    have hvw : windowClass ρ N j v = w := funext fun p =>
      congrFun (truncate_windowVec fun q => w ⟨q⟩) p.down
    let u := ρ.matrix y⁻¹ j *ᵥ v
    have hu : u ∈ bound (0 : ℤ) :=
      (windowClass_mem_window_iff ρ j hy (windowVec_mem_bound _)).1 (by rwa [hvw])
    -- cut at the degree `2 N`
    let P : Fin (ρ.size j) → Polynomial k := fun c =>
      ∑ i ∈ Finset.range (2 * N), Polynomial.monomial i ((u c).coeff i)
    refine ⟨P, ?_⟩
    rw [LinearMap.comp_apply, polyMulVec_apply, key]
    congr 1
    rw [← hvw, ← sub_eq_zero, ← map_sub]
    refine windowClass_eq_zero ρ N j ?_
    have hd : (fun c => scaledSeries (0 : ℤ) (P c)) - u ∈ bound ((2 * N : ℕ) : ℤ) :=
        fun c m hm => by
      rw [Pi.sub_apply, HahnSeries.coeff_sub, scaledSeries_coeff]
      rcases lt_or_ge m 0 with h0 | h0
      · rw [if_neg (by omega), hu c m h0, sub_self]
      · rw [if_pos h0, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
        rw [if_pos (by omega), show ((m - 0).toNat : ℤ) = m by omega, sub_self]
    have := LaurentSeries.mulVec_mem_bound (q := (N : ℤ)) ((matrix_mem_degreeGE ρ hy j).1)
      (by omega) hd
    rwa [Matrix.mulVec_sub, show ρ.matrix y j *ᵥ u = v by
      rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1, Matrix.one_mulVec]] at this

end SatakePackage.LanglandsSatake

end

import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Disc
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lattice
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.AffineGrassmannian.PointLattice
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.BeilinsonDrinfeld.OrderLattice

/-!
# Lattices of loops as admissible lattices

A weight representation whose coefficients generate gives, with a normalised integral, a matrix
model of the group.  Over the ground field its admissible lattice of a loop is the lattice of that
loop, and the two notions of band agree.

## Main definitions

* `HopfAlgebra.WeightRep.matrixModel`: the matrix model.

## Main results

* `HopfAlgebra.WeightRep.mem_pointLattice_iff`: the two lattices of a loop agree.
* `HopfAlgebra.WeightRep.inBand_pointLattice_iff`: so do the bands.
-/

noncomputable section

open CategoryTheory PowerSeries

open AlgebraicGeometry (LoopGroup ArcGroup loopQuotientPoint loopQuotientPoint_ground_eq_iff)

open LaurentSeries (degreeGE bound mem_degreeGE_zero_iff)

universe u

namespace SatakePackage.LaurentSeries

open _root_.LaurentSeries

variable {k : Type*} [Field k]

/-- Multiplying by a power of `t` raises the bounds by it. -/
theorem algebraMap_X_pow_mul_mem_iff {r : LaurentSeries k} {N : ℕ} {m : ℤ} :
    algebraMap k⟦X⟧ (LaurentSeries k) (X ^ N) * r ∈ degreeGE m ↔ r ∈ degreeGE (m - N) := by
  have h : algebraMap k⟦X⟧ (LaurentSeries k) (X ^ N) = HahnSeries.single (N : ℤ) (1 : k) :=
    HahnSeries.ofPowerSeries_X_pow N
  simp only [h, mem_degreeGE, HahnSeries.coeff_single_mul, one_mul]
  exact ⟨fun hr j hj => by simpa using hr (j + N) (by omega), fun hr j hj => hr _ (by omega)⟩

end SatakePackage.LaurentSeries

namespace SatakePackage.HopfAlgebra.WeightRep

open _root_.HopfAlgebra _root_.HopfAlgebra.WeightRep

open SatakePackage

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type*}
  [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

/-- The matrix model of a generating weight representation and a normalised integral. -/
def matrixModel (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) : MatrixModel k H :=
  ⟨n, V.c, V.isComatrix, hgen, μ, hμ⟩

/-- The lattice of a loop is the lattice of its point. -/
theorem mem_pointLattice_iff {g : LoopGroup k H k} {v : Fin n → LaurentSeries k} :
    v ∈ pointLattice k⟦X⟧ V.c g.1.ofConv ↔ v ∈ V.lattice g := by
  have h : (Matrix.of V.c).map (g.1.ofConv.comp (antipodeAlgHom k H)) = V.mat g⁻¹ := by
    ext i j
    rw [V.mat_inv_apply]
    rfl
  rw [mem_lattice, LaurentSeries.mem_bound, ← h]
  exact forall_congr' fun _ => LaurentSeries.mem_range_algebraMap_iff

/-- The two notions of band agree. -/
theorem inBand_pointLattice_iff {g : LoopGroup k H k} {N : ℕ} :
    HopfAlgebra.InBand (PowerSeries.X : k⟦X⟧) N (pointLattice k⟦X⟧ V.c g.1.ofConv) ↔
      LaurentSeries.InBand N (V.lattice g) := by
  refine ⟨fun h => ⟨fun v hv => ?_, fun v hv i => ?_⟩, fun h => ⟨fun s => ?_, fun v hv i => ?_⟩⟩
  · choose s hs using fun i => LaurentSeries.mem_range_algebraMap_iff.2
      (show HahnSeries.single (-(N : ℤ)) (1 : k) * v i ∈ degreeGE 0 from fun j hj => by
        rw [HahnSeries.coeff_single_mul, one_mul]; exact hv i _ (by omega))
    have hv' : v = fun i => algebraMap k⟦X⟧ (LaurentSeries k) (PowerSeries.X ^ N * s i) :=
      funext fun i => by
        rw [map_mul, hs i, ← mul_assoc,
          show algebraMap k⟦X⟧ (LaurentSeries k) (PowerSeries.X ^ N) =
            HahnSeries.single (N : ℤ) (1 : k) from HahnSeries.ofPowerSeries_X_pow N,
          HahnSeries.single_mul_single, add_neg_cancel, one_mul]
        exact (one_mul _).symm
    rw [hv', ← mem_pointLattice_iff]
    exact h.lower s
  · have h1 : algebraMap k⟦X⟧ (LaurentSeries k) (PowerSeries.X ^ N) * v i ∈ degreeGE 0 :=
      LaurentSeries.mem_range_algebraMap_iff.1
        ((mem_upperBound _).1 (h.upper (V.mem_pointLattice_iff.2 hv)) i)
    rwa [LaurentSeries.algebraMap_X_pow_mul_mem_iff, zero_sub] at h1
  · rw [mem_pointLattice_iff]
    refine h.1 fun i => ?_
    rw [map_mul, LaurentSeries.algebraMap_X_pow_mul_mem_iff, sub_self]
    exact LaurentSeries.mem_range_algebraMap_iff.1 ⟨_, rfl⟩
  · refine LaurentSeries.mem_range_algebraMap_iff.2
      (LaurentSeries.algebraMap_X_pow_mul_mem_iff.2 ?_)
    rw [zero_sub]
    exact h.2 (V.mem_pointLattice_iff.1 hv) i

/-- Two loops give one `k`-point exactly when they have one lattice. -/
theorem lattice_eq_iff_loopQuotientPoint [IsAlgClosed k] {g g' : LoopGroup k H k} :
    V.lattice g = V.lattice g' ↔
      loopQuotientPoint k H (CommAlgCat.of k k) g =
        loopQuotientPoint k H (CommAlgCat.of k k) g' :=
  V.lattice_eq_iff.trans loopQuotientPoint_ground_eq_iff.symm

end SatakePackage.HopfAlgebra.WeightRep

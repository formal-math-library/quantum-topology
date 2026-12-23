import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Monomial
import Canon.Lemmas.MainEquivalence.Nilpotency.Residue

/-!
# Powers of the coordinate

A coweight `y` gives the loop `t ^ y` in the torus.  Its velocity `y / t` has a simple pole, so a
residue against it sees only constant terms.

## Main definitions and results

* `HopfAlgebra.pole`: the tangent vector `v / t`.
* `HopfAlgebra.CellDatum.power`: the loop `t ^ y`.
* `HopfAlgebra.WeightRep.tangentMat_velocity_power`: its velocity.
* `HopfAlgebra.WeightRep.mem_range_toLoopGroup_of_map`: arcs among the loops.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open Matrix
open scoped PowerSeries LaurentSeries

universe u

namespace LaurentSeries

variable {K n : Type*} [Field K] [Fintype n]

/-- The residue of a trace with a simple pole. -/
theorem coeff_neg_one_trace_mul (A : Matrix n n K⟦X⟧) (B : Matrix n n K) :
    (A.map (HahnSeries.ofPowerSeries ℤ K) *
      ((HahnSeries.single (-1 : ℤ) 1 : K⸨X⸩) • B.map HahnSeries.C)).trace.coeff (-1) =
        (A.map PowerSeries.constantCoeff * B).trace := by
  have h (f : K⟦X⟧) : (HahnSeries.ofPowerSeries ℤ K f).coeff 0 = PowerSeries.constantCoeff f := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) f 0
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  refine (HahnSeries.coeff_single_mul_add (r := (1 : K)) (a := 0) (b := (-1 : ℤ))).trans ?_
  simp [Matrix.trace, Matrix.mul_apply, h, HahnSeries.coeff_sum]

end LaurentSeries

namespace HopfAlgebra

variable {k H K X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  {ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The tangent vector `v / t` with a simple pole. -/
def pole {A : Type*} [CommRing A] [Algebra k A] (v : tangentSpace k H A) :
    tangentSpace k H A⸨X⸩ :=
  (HahnSeries.single (-1 : ℤ) (1 : A) : A⸨X⸩) •
    integral (tangentBaseChange (IsScalarTower.toAlgHom k A A⟦X⟧) v)

/-- The power `t ^ y` of the coordinate. -/
def CellDatum.power (y : Y) : LoopGroup k H K :=
  D.tor (cocharacterPoint (D.P.toLinearMap.flip y) (LaurentSeries.unitT K))

/-- The adjoint action of a product. -/
theorem tangentAdjoint_mul_apply {R : Type*} [CommRing R] [Algebra k R] (g g' : Points k H R)
    (v : tangentSpace k H R) :
    tangentAdjoint (g * g') v = tangentAdjoint g (tangentAdjoint g' v) := by
  rw [tangentAdjoint_mul]
  rfl

/-- The adjoint action of the inverse. -/
theorem tangentAdjoint_inv_tangentAdjoint {R : Type*} [CommRing R] [Algebra k R]
    (g : Points k H R) (v : tangentSpace k H R) : tangentAdjoint g⁻¹ (tangentAdjoint g v) = v := by
  rw [← tangentAdjoint_mul_apply, inv_mul_cancel, tangentAdjoint_one]
  rfl

namespace WeightRep

variable {D} {n : ℕ} (V : WeightRep D.torus n)

/-- The matrix of a tangent vector with a simple pole. -/
theorem tangentMat_pole (v : tangentSpace k H K) : V.tangentMat (pole v) =
    (HahnSeries.single (-1 : ℤ) 1 : K⸨X⸩) • (V.tangentMat v).map HahnSeries.C := by
  have h : V.tangentMat (integral (tangentBaseChange (IsScalarTower.toAlgHom k K K⟦X⟧) v)) =
      (V.tangentMat v).map HahnSeries.C :=
    Matrix.ext fun i j ↦ HahnSeries.ofPowerSeries_C _
  rw [pole, map_smul, h]

/-- The matrix of a power of the coordinate. -/
theorem mat_power (y : Y) : V.mat (D.power y : LoopGroup k H K) =
    diagonal fun i ↦ HahnSeries.single (V.exps y i) 1 := by
  rw [CellDatum.power, mat_tor]
  exact congrArg diagonal (funext fun i ↦ LaurentSeries.coe_unitT_zpow _)

/-- The matrix of the inverse of a power of the coordinate. -/
theorem mat_power_inv (y : Y) : V.mat (D.power y : LoopGroup k H K)⁻¹ =
    diagonal fun i ↦ HahnSeries.single (-V.exps y i) 1 := by
  refine left_inv_eq_right_inv (V.mat_inv_mul _) ?_
  rw [mat_power, diagonal_mul_diagonal, ← diagonal_one]
  simp

/-- The velocity of a power of the coordinate has a simple pole. -/
theorem tangentMat_velocity_power (y : Y) :
    V.tangentMat (velocity (LaurentSeries.derivationT k K) (D.power y)) =
      (HahnSeries.single (-1 : ℤ) 1 : K⸨X⸩) •
        (diagonal fun i ↦ (V.exps y i : K)).map HahnSeries.C := by
  rw [tangentMat_velocity, mat_power, mat_power_inv, diagonal_map (map_zero _),
    diagonal_map (map_zero _), diagonal_mul_diagonal, ← diagonal_smul]
  refine congrArg diagonal (funext fun i ↦ ?_)
  have h : V.exps y i - 1 + -V.exps y i = -1 := by ring
  have h' : ((V.exps y i : ℤ) : K⸨X⸩) = HahnSeries.single 0 (V.exps y i : K) :=
    (map_intCast (HahnSeries.C : K →+* K⸨X⸩) _).symm
  simp [LaurentSeries.derivative_apply, h, h']

/-- The trace form is invariant. -/
theorem trace_tangentMat_mul_tangentAdjoint {R : Type*} [CommRing R] [Algebra k R]
    (g : Points k H R) (u w : tangentSpace k H R) :
    (V.tangentMat u * V.tangentMat (tangentAdjoint g w)).trace =
      (V.tangentMat (tangentAdjoint g⁻¹ u) * V.tangentMat w).trace := by
  rw [V.tangentMat_tangentAdjoint, V.tangentMat_tangentAdjoint, inv_inv, ← mul_assoc,
    Matrix.trace_mul_comm]
  simp only [mul_assoc]

/-- A loop whose matrix and inverse matrix are integral is an arc. -/
theorem mem_range_toLoopGroup_of_map {g : LoopGroup k H K} {A B : Matrix (Fin n) (Fin n) K⟦X⟧}
    (h : V.mat g = A.map (HahnSeries.ofPowerSeries ℤ K))
    (h' : V.mat g⁻¹ = B.map (HahnSeries.ofPowerSeries ℤ K)) :
    g ∈ (ArcGroup.toLoopGroup k H K).range := by
  let ψ := LaurentSeries.ofPowerSeriesAlgHom k K
  have hle : Algebra.adjoin k ((Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ∪
      Set.range fun p : Fin n × Fin n => HopfAlgebra.antipode k (V.c p.1 p.2)) ≤
        ψ.range.comap g.val.ofConv := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact ⟨A i j, (congrFun₂ h i j).symm⟩
    · exact ⟨B i j, ((V.mat_inv_apply g i j).symm.trans (congrFun₂ h' i j)).symm⟩
  rw [V.adjoin_eq_top] at hle
  have hinj : Function.Injective ψ := HahnSeries.ofPowerSeries_injective
  let f : H →ₐ[k] K⟦X⟧ := (AlgEquiv.ofInjective ψ hinj).symm.toAlgHom.comp
    (g.toAlgHom.codRestrict ψ.range fun a => hle (Algebra.mem_top (x := a)))
  refine ⟨Points.ofAlgHom k H f, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective ψ hinj).apply_symm_apply _)

/-- Conjugates of nilpotent tangent vectors are nilpotent. -/
theorem isNilpotent_tangentMat_tangentAdjoint {R : Type*} [CommRing R] [Algebra k R]
    {v : tangentSpace k H R} (hv : IsNilpotent (V.tangentMat v)) (g : Points k H R) :
    IsNilpotent (V.tangentMat (tangentAdjoint g v)) := by
  obtain ⟨m, hm⟩ := hv
  let G : (Matrix (Fin n) (Fin n) R)ˣ := ⟨V.mat g, V.mat g⁻¹, V.mat_mul_inv _, V.mat_inv_mul _⟩
  refine ⟨m, ?_⟩
  rw [V.tangentMat_tangentAdjoint]
  exact (Units.conj_pow G _ m).trans (by rw [hm, mul_zero, zero_mul])

end WeightRep

end HopfAlgebra

import Canon.Lemmas.LanglandsStatement.Satake.CellAttractor
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Mathlib.Algebra.Group.Pi.Units

/-!
# One-parameter groups on the charts of weight bases

In weight bases a constant point of a torus multiplies the coordinates of a chart of the lattice
ambient by the differences of the weights. Schubert varieties are stable under these points.

## Main results

* `LanglandsStatement.MatrixRealisation.slotShift_basis_mul_torusPoint`: points of the torus on
  slots.
* `MainEquivalence.frameChart_scale_mem_schubertVariety`: scaled points of Schubert varieties.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement PowerSeries
open LanglandsStatement.MatrixRealisation
open Grassmannian (ProductVariables variableWeight)

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ}

/-- The jets of a constant arc. -/
theorem map_jetMatrix_constant (p : Points k H k) (j : Fin ρ.count) :
    (ρ.jetMatrix j N).map (ArcGroup.jetPoint
        (pointsMap k H (Algebra.ofId k k⟦X⟧) p : ArcGroup k H k) (2 * N)) =
      slotShift N ((Matrix.of (ρ.coeff j)).map p.val.ofConv) 0 := by
  refine Matrix.ext fun ⟨b, s'⟩ ⟨a, s⟩ => ?_
  simp only [Matrix.map_apply, jetMatrix, slotShift, Matrix.of_apply, add_zero]
  by_cases h : s' ≤ s
  · rw [if_pos h, ArcGroup.jetPoint_coordinate _ (by omega)]
    refine (PowerSeries.coeff_C _ _).trans (if_congr ?_ rfl rfl)
    rw [Nat.sub_eq_zero_iff_le]
    exact ⟨fun h' => le_antisymm h' h, le_of_eq⟩
  · rw [if_neg h, map_zero, if_neg fun h' => h (le_of_eq (Fin.ext h').symm)]

/-- Points of the torus are diagonal on the slots of weight bases. -/
theorem slotShift_basis_mul_torusPoint {Λ : Type*} [AddCommGroup Λ]
    {τ : H →ₐc[k] AddMonoidAlgebra k Λ} (F : ∀ j, FDComod.WeightFrame τ (ρ.coeff j))
    (t : Multiplicative Λ →* k) (j : Fin ρ.count) :
    slotShift N (F j).basis 0 *
        slotShift N ((Matrix.of (ρ.coeff j)).map (torusPoint (τ : H →ₐ[k] _) t).val.ofConv) 0 =
      Matrix.diagonal (fun p : ρ.Slots j N => t (.ofAdd ((F j).weight p.down.1))) *
        slotShift N (F j).basis 0 := by
  have h := congrArg ((F j).basis * ·) ((F j).pointMatrix_torusPoint t)
  have hmap : ∀ A : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k, A.map (algebraMap k k) = A :=
    fun A => Matrix.ext fun _ _ => rfl
  simp only [FDComod.WeightFrame.pointMatrix, hmap, ← Matrix.mul_assoc, (F j).mul_inv,
    Matrix.one_mul] at h
  rw [slotShift_mul_slotShift, h, ← slotShift_mul_slotShift, slotShift_diagonal]

end LanglandsStatement.MatrixRealisation

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  (σ : MatrixRealisation k H) {N : ℕ} {μ : Λ →+ ℤ}
  (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j)) {d : σ.AmbientDim N}
  {J : ∀ j, Fin (d j) → σ.Slots j N} (hJ : ∀ j, Function.Injective (J j))

include hH in
/-- **One-parameter groups scale the coordinates of a chart**, and keep the Schubert varieties. -/
theorem frameChart_scale_mem_schubertVariety {y : ProductVariables J → k}
    (hy : σ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y) ∈
      σ.schubertVariety T N μ) (s : kˣ) :
    σ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint fun i =>
      ((s ^ variableWeight J (fun j p => l ((F j).weight p.down.1)) i : kˣ) : k) * y i) ∈
        σ.schubertVariety T N μ := by
  classical
  have := jacobsonSpace_latticeAmbient σ (N := N)
  have hz : σ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y) ∈
      closedPoints (σ.latticeAmbient N k).left :=
    (σ.frameChart N k hJ (weightSlotFrame F N)).isOpenEmbedding.preimage_closedPoints.superset
      ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
        (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.2 ⟨y, rfl⟩))
  obtain ⟨g, ⟨hg, -⟩, hgz⟩ := (σ.schubertVariety_inter_closedPoints hH T
    (closure_nonempty_iff.1 ⟨_, hy⟩)).subset ⟨hy, hz⟩
  replace hg := fun j => ((σ.isBounded_iff N).1 hg j).1
  let t : Multiplicative Λ →* k := (Units.coeHom k).comp
    ((zpowersHom kˣ s).comp (AddMonoidHom.toMultiplicative l))
  have ht : ∀ x, t (.ofAdd x) = ((s ^ l x : kˣ) : k) := fun _ => rfl
  let h : ArcGroup k H k :=
    pointsMap k H (Algebra.ofId k k⟦X⟧) (torusPoint (T.torus : H →ₐ[k] _) t)
  set y' : ProductVariables J → k := fun i =>
    ((s ^ variableWeight J (fun j p => l ((F j).weight p.down.1)) i : kˣ) : k) * y i with hy'
  have h1 : σ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * g) =
      σ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y') := by
    refine (σ.loopClosedPoint_eq_frameChart_iff hJ _ _ _).2 fun j => ?_
    rw [σ.window_arc_mul N j (hg j) h, (σ.loopClosedPoint_eq_frameChart_iff hJ _ g y).1 hgz j,
      map_jetMatrix_constant, ← range_vecMulLinear, ← range_vecMulLinear, ← LinearMap.range_comp]
    have hM : σ.pointMatrix J y j *
          Matrix.diagonal (fun p : σ.Slots j N => t (.ofAdd ((F j).weight p.down.1))) =
        Matrix.diagonal (fun a => t (.ofAdd ((F j).weight (J j a).down.1))) *
          σ.pointMatrix J y' j := by
      ext a p
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hp : p ∈ Set.range (J j)
      · obtain ⟨b, rfl⟩ := hp
        have e := fun y' => congrFun (congrFun (σ.pointMatrix_submatrix hJ y' j) a) b
        simp only [Matrix.submatrix_apply, id, Matrix.one_apply] at e
        rw [e, e]
        split_ifs with hab
        · rw [hab, mul_comm]
        · simp
      · simp only [MatrixRealisation.pointMatrix, Matrix.map_apply,
          Grassmannian.productNormal_apply J j a hp, MvPolynomial.eval_X, hy', variableWeight]
        rw [ht, ht, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_sub_cancel, mul_comm]
    have hU : IsUnit (Matrix.diagonal fun a => t (.ofAdd ((F j).weight (J j a).down.1))) :=
      Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => ⟨_, (ht _).symm⟩)
    refine Eq.trans (congrArg LinearMap.range (LinearMap.ext fun v => ?_))
      (LinearMap.range_comp_of_range_eq_top (f := Matrix.vecMulLinear _) _
        (LinearMap.range_eq_top.2 (Matrix.vecMul_surjective_iff_isUnit.2 hU)))
    simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul]
    rw [← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg (fun A => Matrix.vecMul v (σ.pointMatrix J y j * A))
      (slotShift_basis_mul_torusPoint F t j)
  rw [← h1, ← σ.jetTranslation_loopClosedPoint N h hg, hgz]
  exact map_mem_closure (σ.jetTranslation N (ArcGroup.jetPoint h (2 * N))).hom.left.continuous hy
    fun z hz => σ.jetTranslation_mem_levelPoints T h hz

end MainEquivalence

end

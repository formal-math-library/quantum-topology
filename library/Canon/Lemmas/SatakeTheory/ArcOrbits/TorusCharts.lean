import Canon.Lemmas.LanglandsStatement.Satake.CellAttractor

/-!
# The torus scales the coordinates of translates of `t^l`

In the chart of `t^l` in weight bases conjugation by a point of the torus multiplies the coordinates
of the loops `u t^l`, for `u` in the unipotent radical, by characters.

## Main results

* `LanglandsStatement.MatrixRealisation.loopClosedPoint_eq_chart_of_diagonal`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra Matrix
open LaurentSeries (windowVec bound degreeGE)
open Grassmannian (ProductVariables)

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ}

/-- The window of a loop that is conjugated by a diagonal matrix. -/
theorem mem_frameWindow_of_diagonal {g g' : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') {j : Fin ρ.count} {s s' : Fin (ρ.size j) → k}
    (hs : ∀ a, s a * s' a = 1)
    (h : (F j).pointMatrix g'⁻¹ = Matrix.diagonal (fun a => HahnSeries.C (s a)) *
      (F j).pointMatrix g⁻¹ * Matrix.diagonal (fun a => HahnSeries.C (s' a)))
    (w : ρ.Slots j N → k) :
    w ∈ frameWindow F N g' j ↔ (fun q => s' q.down.1 * w q) ∈ frameWindow F N g j := by
  rw [mem_frameWindow_iff F hg, mem_frameWindow_iff F hg', h]
  have e : Matrix.diagonal (fun a => HahnSeries.C (s' a)) *ᵥ windowVec N (fun p => w ⟨p⟩) =
      windowVec N fun p => s' p.1 * w ⟨p⟩ := funext fun a => by
    rw [Matrix.mulVec_diagonal]
    simp [windowVec, Finset.mul_sum, HahnSeries.C_apply]
  rw [← Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
  refine forall_congr' fun a => ?_
  rw [Matrix.mulVec_diagonal, HahnSeries.C_mul_eq_smul]
  refine forall₂_congr fun i _ => ?_
  rw [HahnSeries.coeff_smul, smul_eq_zero, or_iff_right (left_ne_zero_of_mul_eq_one (hs a))]

variable {l : X →+ ℤ} {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j))
  (hJl : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot l (F j).weight N p)

include hJl in
/-- **The coordinates of a loop that is conjugated by diagonal matrices.** -/
theorem loopClosedPoint_eq_chart_of_diagonal {g g' : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') {s s' : ∀ j, Fin (ρ.size j) → k} (hs : ∀ j a, s j a * s' j a = 1)
    (h : ∀ j, (F j).pointMatrix g'⁻¹ = Matrix.diagonal (fun a => HahnSeries.C (s j a)) *
      (F j).pointMatrix g⁻¹ * Matrix.diagonal (fun a => HahnSeries.C (s' j a)))
    {B : ∀ j, {p : ρ.Slots j N // InLatticeSlot l (F j).weight N p} → ρ.Slots j N → k}
    (h1 : ∀ j p, B j p p.1 = 1) (h0 : ∀ j p q, p ≠ q → B j p q.1 = 0)
    (hspan : ∀ j, frameWindow F N g j = Submodule.span k (Set.range (B j))) :
    ρ.loopClosedPoint N g' = ρ.frameChart N k hJ (weightSlotFrame F N)
      (MvPolynomial.pointToPoint fun i : ProductVariables J =>
        s' i.1 (J i.1 i.2.1).down.1 * s i.1 i.2.2.1.down.1 *
          B i.1 ⟨J i.1 i.2.1, (hJl _ _).1 ⟨_, rfl⟩⟩ i.2.2.1) := by
  refine loopClosedPoint_eq_chart_of_cellMatrix F hJ hJl
    (fun j p q => s' j p.1.down.1 * s j q.down.1 * B j p q) (fun j p => ?_) (fun j p q hpq => ?_)
      fun j => ?_
  · rw [h1, mul_one, mul_comm, hs]
  · rw [h0 j p q hpq, mul_zero]
  · refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
    · rw [mem_frameWindow_of_diagonal F hg hg' (hs j) (h j), hspan] at hw
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hw
      refine (Submodule.mem_span_range_iff_exists_fun k).2
        ⟨fun p => c p * s j p.1.down.1, funext fun q => ?_⟩
      have hq := congrArg (s j q.down.1 * ·) (congrFun hc q)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc, hs,
        one_mul] at hq ⊢
      rw [← hq]
      exact Finset.sum_congr rfl fun p _ => by
        rw [mul_assoc (c p), hs, mul_one, mul_comm (c p)]
    · rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, mem_frameWindow_of_diagonal F hg hg' (hs j) (h j), hspan]
      convert Submodule.smul_mem _ (s' j p.1.down.1)
        (Submodule.subset_span (Set.mem_range_self (f := B j) p)) using 1
      funext q
      rw [Pi.smul_apply, smul_eq_mul]
      linear_combination s' j p.1.down.1 * B j p q * hs j q.down.1

end LanglandsStatement.MatrixRealisation

end

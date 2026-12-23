import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.LanglandsStatement.Satake.CellWindow
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriOrbit

/-!
# The moving root points of a translation conjugated into the negative loops

Conjugated by `t^l`, the monomial points of the affine roots moving `t^l` have matrices which are
the identity up to terms of negative degree, and so have their products. So the entry from the
weight `χ` to `χ'` of such a product in a weight basis is that of the identity in the degrees from
`l χ' - l χ` on.

## Main definitions

* `LanglandsStatement.MatrixRealisation.negativeLoops`: the loops whose matrices are the identity
  up to terms of negative degree.

## Main results

* `SatakeTheory.conj_movingSubgroup_mem_negativeLoops`: the moving root points.
* `LanglandsStatement.MatrixRealisation.coeff_pointMatrix_eq_one`: their entries in weight bases.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open HopfAlgebra

universe u v

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The loops whose matrices are the identity up to terms of negative degree. -/
def negativeLoops : Submonoid (LoopGroup k H k) where
  carrier := {u | ∀ j p q, ∀ e : ℤ, 0 ≤ e → (ρ.matrix u j p q).coeff e =
    ((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) p q).coeff e}
  one_mem' j p q e _ := by
    rw [show ρ.matrix (1 : LoopGroup k H k) j = 1 from map_comatrix_convOne (ρ.isComatrix j)]
  mul_mem' {u v} hu hv j p q e he := by
    have key : ∀ (f g : LaurentSeries k) (a b : k), (∀ e : ℤ, 0 ≤ e →
        f.coeff e = (HahnSeries.C a : LaurentSeries k).coeff e) → (∀ e : ℤ, 0 ≤ e →
        g.coeff e = (HahnSeries.C b : LaurentSeries k).coeff e) →
        (f * g).coeff e = (HahnSeries.C (a * b) : LaurentSeries k).coeff e := by
      intro f g a b hf hg
      have hsplit : f * g = HahnSeries.C (a * b) + a • (g - HahnSeries.C b) +
          b • (f - HahnSeries.C a) + (f - HahnSeries.C a) * (g - HahnSeries.C b) := by
        simp only [← HahnSeries.C_mul_eq_smul, map_mul]
        ring
      have hz : ((f - HahnSeries.C a) * (g - HahnSeries.C b)).coeff e = 0 := by
        rw [HahnSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [HahnSeries.C_apply, Finset.mem_antidiagonal, HahnSeries.mem_support,
          HahnSeries.coeff_sub', Pi.sub_apply, ne_eq] at hx
        by_cases h1 : 0 ≤ x.1
        · rw [HahnSeries.coeff_sub, hf _ h1, sub_self, zero_mul]
        · rw [HahnSeries.coeff_sub (x := g), hg _ (by omega), sub_self, mul_zero]
      rw [hsplit, HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
        HahnSeries.coeff_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
        hf e he, hg e he, hz]
      simp
    have hC : ∀ a b : Fin (ρ.size j), (1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j))
        (LaurentSeries k)) a b =
          HahnSeries.C ((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k) a b) := fun a b => by
      rcases eq_or_ne a b with rfl | h
      · rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, map_zero]
    rw [matrix_mul, Matrix.mul_apply, HahnSeries.coeff_sum,
      Finset.sum_congr rfl fun c _ => key _ _ _ _
        (fun e h => (hu j p c e h).trans (by rw [hC]))
        (fun e h => (hv j c q e h).trans (by rw [hC])),
      ← HahnSeries.coeff_sum, ← map_sum, ← Matrix.mul_apply, one_mul, hC]

end LanglandsStatement.MatrixRealisation

namespace SatakeTheory

open LanglandsStatement

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι : Type v} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) (ρ : MatrixRealisation k H)

/-- A monomial point of negative degree of a root is the identity up to negative degrees. -/
theorem x_single_mem_negativeLoops (i : ι) {m : ℤ} (hm : m < 0) (c : k) :
    D.x i (HahnSeries.single m c) ∈ ρ.negativeLoops := by
  intro j p q e he
  have key : ∀ P : Polynomial k,
      (Polynomial.aeval (HahnSeries.single m c : LaurentSeries k) P).coeff e =
        (Polynomial.aeval (0 : LaurentSeries k) P).coeff e := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [map_add, map_add, HahnSeries.coeff_add, HahnSeries.coeff_add, hP, hQ]
    | monomial d a =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      rcases d with _ | d
      · simp
      · rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
          HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
          HahnSeries.single_pow, zero_pow (Nat.succ_ne_zero d), HahnSeries.coeff_smul,
          HahnSeries.coeff_smul, HahnSeries.coeff_zero, HahnSeries.coeff_single_of_ne]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        nlinarith
  have h0 : ρ.matrix (D.x i (0 : LaurentSeries k)) j = 1 := by
    rw [D.x_zero]
    exact map_comatrix_convOne (ρ.isComatrix j)
  rw [← h0]
  exact key _

variable {D} {b : D.P.Base} {l : Y}

/-- **The moving root points of a translation are conjugated by it into the negative loops.** -/
theorem conj_movingSubgroup_mem_negativeLoops {u : LoopGroup k H k}
    (hu : u ∈ D.movingSubgroup b l) :
    (D.tpow (ofAdd l))⁻¹ * u * D.tpow (ofAdd l) ∈ ρ.negativeLoops := by
  refine Subgroup.iSup_induction _ (C := fun u =>
    (D.tpow (ofAdd l))⁻¹ * u * D.tpow (ofAdd l) ∈ ρ.negativeLoops) hu ?_ ?_ ?_
  · rintro ⟨⟨i, n⟩, -, hn⟩ _ ⟨c, rfl⟩
    have hneg : n + D.P.root' i (-l) < 0 := by
      simp only at hn
      rw [map_neg]
      omega
    have e : (D.tpow (ofAdd l))⁻¹ * D.x i (HahnSeries.single n c) * D.tpow (ofAdd l) =
        D.x i (HahnSeries.single (n + D.P.root' i (-l)) c) := by
      have h1 : (D.tpow (ofAdd l))⁻¹ = D.tpow (ofAdd (-l)) := by rw [ofAdd_neg, map_inv]
      have h2 : D.tpow (ofAdd l) = (D.tpow (ofAdd (-l)))⁻¹ := by rw [← h1, inv_inv]
      rw [h1, h2]
      refine (D.tor_x (cocharacterPoint (D.P.toLinearMap.flip (-l)) (LaurentSeries.unitT k)) i
        (HahnSeries.single n c)).trans (congrArg (D.x i) ?_)
      change (((LaurentSeries.unitT k) ^ (D.P.root' i (-l)) : (LaurentSeries k)ˣ) :
        LaurentSeries k) * _ = _
      rw [LaurentSeries.coe_unitT_zpow, HahnSeries.single_mul_single, one_mul, add_comm]
    rw [e]
    exact x_single_mem_negativeLoops D ρ i hneg c
  · rw [mul_one, inv_mul_cancel]
    exact one_mem _
  · intro v w hv hw
    have := mul_mem hv hw
    simpa [mul_assoc] using this

end SatakeTheory

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))

/-- **Entries in weight bases of a loop conjugated by `t^l` into the negative loops**: from the
weight `χ` to `χ'` they are those of the identity in the degrees from `l χ' - l χ` on. -/
theorem coeff_pointMatrix_eq_one {l : X →+ ℤ} {u : LoopGroup k H k}
    (hu : (P.loopPoint l)⁻¹ * u * P.loopPoint l ∈ ρ.negativeLoops) (j : Fin ρ.count)
    (a b : Fin (ρ.size j)) {e : ℤ} (he : l ((F j).weight a) - l ((F j).weight b) ≤ e) :
    ((F j).pointMatrix u a b).coeff e =
      ((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) a b).coeff e := by
  set v := (P.loopPoint l)⁻¹ * u * P.loopPoint l with hv
  have hc := ρ.isComatrix j
  have hconst : ∀ e' : ℤ, 0 ≤ e' → ((F j).pointMatrix v a b).coeff e' =
      ((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) a b).coeff e' := by
    intro e' he'
    rw [← (F j).pointMatrix_one hc (R := LaurentSeries k),
      FDComod.WeightFrame.pointMatrix, FDComod.WeightFrame.pointMatrix]
    simp only [Matrix.mul_apply, Matrix.map_apply, HahnSeries.coeff_sum,
      LaurentSeries.algebraMap_apply, mul_comm _ (HahnSeries.C ((F j).basis _ _)),
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
    refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
    refine Finset.sum_congr rfl fun y _ => congrArg _ ?_
    have h1 : ρ.matrix (1 : LoopGroup k H k) j = 1 := map_comatrix_convOne hc
    have h2 := hu j y x e' he'
    rw [← h1] at h2
    exact h2
  have hconj : (F j).pointMatrix v a b =
      HahnSeries.single (-l ((F j).weight a)) 1 * (F j).pointMatrix u a b *
        HahnSeries.single (l ((F j).weight b)) 1 := by
    rw [hv, ← P.loopPoint_neg, (F j).pointMatrix_mul hc, (F j).pointMatrix_mul hc,
      (F j).pointMatrix_loopPoint, (F j).pointMatrix_loopPoint, Matrix.mul_diagonal,
      Matrix.diagonal_mul, AddMonoidHom.neg_apply]
  have h := hconst (e - (l ((F j).weight a) - l ((F j).weight b))) (by omega)
  rw [hconj, mul_comm (HahnSeries.single (-l ((F j).weight a)) (1 : k)),
    mul_assoc, HahnSeries.single_mul_single, one_mul, mul_comm, HahnSeries.coeff_single_mul,
    one_mul] at h
  rw [show e - (l ((F j).weight a) - l ((F j).weight b)) -
    (-l ((F j).weight a) + l ((F j).weight b)) = e by ring] at h
  rw [h]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [Matrix.one_apply_ne hab]

end LanglandsStatement.MatrixRealisation

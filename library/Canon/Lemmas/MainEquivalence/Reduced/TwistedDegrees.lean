import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionUnimodular
import Canon.Lemmas.MainEquivalence.Parabolic.LeviReduction
import Canon.MainEquivalence.BundleDegrees
import Canon.MainEquivalence.DivisorTwist

/-!
# Degrees of a twisted bundle

Let `L` be a subgroup of a reductive group and `ν` a cocharacter that is central in `L`. The twist
of a torsor under `L` on a curve by `ν` along the zeros of the coordinate of the second chart has
the degrees of the torsor plus a multiple of `ν`.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.act_torsorHom`: rational points of a twist.
* `HopfAlgebra.CellDatum.HasDegrees.twist`: the degrees of a twist.
-/

noncomputable section

universe u

open AlgebraicSet CurveField PositiveGradedBialgebra TensorProduct LanglandsSpectral HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- The values of the powers of the coordinate. -/
theorem map_coordinatePowers (n : ℤ) :
    ψ (Algebra.TensorProduct.includeRight (C.coordinatePowers (LaurentPolynomial.T n))) =
      ψ (C.coord k) ^ (-n) := by
  let u : C.Aˣ := ⟨C.i₁ C.s, C.i₀ C.t, (mul_comm _ _).trans C.mul_eq_one, C.mul_eq_one⟩
  let f : C.A →* F := (ψ.comp Algebra.TensorProduct.includeRight : C.A →ₐ[k] F)
  have h1 : f u * ψ (C.coord k) = 1 := by
    show ψ (1 ⊗ₜ[k] C.i₁ C.s) * _ = 1
    rw [show (1 : k) ⊗ₜ[k] C.i₁ C.s = ((C.coord k)⁻¹ : (k ⊗[k] C.A)ˣ) from C.res₁_tmul_s k,
      ← map_mul, Units.inv_mul, map_one]
  have h2 : C.coordinatePowers (LaurentPolynomial.T n) = (u ^ n : C.Aˣ) := by
    refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
    rw [one_smul]
    rfl
  rw [zpow_neg, ← inv_zpow, ← eq_inv_of_mul_eq_one_left h1, h2]
  exact (congrArg Units.val (map_zpow (Units.map f) u n)).trans (Units.val_zpow_eq_zpow_val _ _)

end ClassicalLanglands.Picard.TwoChartCurve

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k L F R : Type u} [Field k] [CommRing L] [HopfAlgebra k L] [Field F] [Algebra k F]
  [CommRing R] [Algebra k R] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
  {W : TwoChartTorsor L C k} (w : W.RationalPoint ψ) {z : Points k L R} (hz : IsCentralPoint z)
  (φ : R →ₐ[k] k ⊗[k] C.A)

/-- A central point moves a rational point. -/
theorem act_torsorHom (g : Points k L F) (a : W.P) :
    W.P.act w.eval g ((hz.torsorHom W.P φ).toAlgHom a) =
      W.P.act w.eval (g * pointsMap k L (ψ.comp φ) z) a := by
  have h : (W.P.act w.eval g).comp ((IsScalarTower.toAlgHom k (k ⊗[k] C.A) W.P).comp φ) =
      ψ.comp φ := AlgHom.ext fun r =>
    (W.P.act_algebraMap _ _ _).trans (w.eval_algebraMap _)
  rw [W.P.act_mul, ← h]
  exact DFunLike.congr_fun (W.P.comp_act (W.P.act w.eval g) (AlgHom.id k W.P) _) a

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

namespace HopfAlgebra.CellDatum

variable {k H L F Λ : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  [CommRing L] [HopfAlgebra k L] [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **The twist by a central cocharacter adds a multiple of it to the degrees.** -/
theorem HasDegrees.twist {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))
    {φ : H →ₐc[k] L} {W : TwoChartTorsor L C k} {μ ν : Λ →+ ℤ} (h : D.HasDegrees b φ ψ W μ)
    {z : Points k L (LaurentPolynomial k)} (hz : IsCentralPoint z)
    (hz' : Points.comap φ z = torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
      (SatakeTheory.Parabolic.cocharacterPoint ν k)) :
    D.HasDegrees b φ ψ (W.twist (hz.torsorHom _
      (Algebra.TensorProduct.includeRight.comp C.coordinatePowers))) (μ + δ • ν) := by
  classical
  obtain ⟨w, β, m, rfl, hm⟩ := h
  let c : F := ψ (C.coord k)
  let q : LaurentPolynomial k →ₐ[k] F :=
    ψ.comp (Algebra.TensorProduct.includeRight.comp C.coordinatePowers)
  let t (l : Λ →+ ℤ) : Multiplicative Λ →* F :=
    (q : LaurentPolynomial k →* F).comp (SatakeTheory.Parabolic.cocharacterPoint l k)
  have hc : c ≠ 0 := ((C.coord k).isUnit.map ψ).ne_zero
  have ht (l : Λ →+ ℤ) (χ : Λ) : t l (ofAdd χ) = c ^ (-l χ) := TwoChartCurve.map_coordinatePowers _
  have hp (x : Place k F) : (if c ∈ x.ring then 0 else ord x c) = -poleDivisor c x := by
    rw [poleDivisor, Finsupp.mapRange_apply, principal_apply]
    have h := mem_ring_iff x hc
    show _ = -max (-ord x c) 0
    split_ifs with h'
    · have := h.1 h'
      omega
    · have := mt h.2 h'
      omega
  have h0 (f : Multiplicative Λ →* F) (χ) : f χ ≠ 0 := (f.toHomUnits χ).ne_zero
  have hfin : {x : Place k F | c ∉ x.ring}.Finite :=
    (poleDivisor c).hasFiniteSupport.subset fun x hx h0 => by
      have h1 := hp x
      rw [if_neg hx, h0, neg_zero] at h1
      exact hx ((mem_ring_iff x hc).2 h1.ge)
  let β' : D.BorelForm F b :=
    { unipotent := β.unipotent
      torus x := if c ∈ x.ring then β.torus x else β.torus x * t (-ν)
      unipotent_mem := β.unipotent_mem
      finite_unipotent := β.finite_unipotent
      finite_torus := (β.finite_torus.union hfin).subset fun x hx => by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        rw [Set.mem_ofPred_eq, if_pos h.2] at hx
        exact hx h.1 }
  let Z : Points k L F := pointsMap k L q z
  have hZ : Points.comap φ Z = D.tor (t ν) := by
    rw [← Points.pointsMap_comap, hz']
    exact D.map_tor q _
  have hZ' : Points.comap φ Z⁻¹ = D.tor (t (-ν)) := by
    rw [map_inv, hZ, inv_eq_iff_mul_eq_one, CellDatum.tor, CellDatum.tor, ← torusPoint_mul]
    refine (congrArg _ (MonoidHom.ext fun χ => ?_)).trans (torusPoint_one _)
    show t ν (ofAdd χ.toAdd) * t (-ν) (ofAdd χ.toAdd) = 1
    rw [ht, ht, ← zpow_add₀ hc, AddMonoidHom.neg_apply, neg_neg, neg_add_cancel, zpow_zero]
  refine ⟨⟨w.eval, w.eval_algebraMap⟩, β', fun x => if c ∈ x.ring then m x else m x * Z⁻¹, ?_,
    fun x => ?_⟩
  · ext χ
    have h1 (x : Place k F) : ord x (β'.torus x (ofAdd χ)) =
        ord x (β.torus x (ofAdd χ)) - ν χ * poleDivisor c x := by
      have h2 := hp x
      show ord x ((if c ∈ x.ring then β.torus x else β.torus x * t (-ν)) (ofAdd χ)) = _
      split_ifs at h2 ⊢ with h
      · rw [neg_eq_zero.1 h2.symm, mul_zero, sub_zero]
      · rw [MonoidHom.mul_apply, ord_mul _ (h0 _ _) (h0 _ _), ht, ord_zpow, h2]
        simp [sub_eq_add_neg]
    have h3 : (Function.support fun x => ord x (β.torus x (ofAdd χ))).Finite :=
      β.finite_torus.subset fun x hx h => hx (by simp [h])
    have h4 : (δ : ℤ) = ∑ᶠ x, poleDivisor (k := k) c x := by
      rw [hδ, finsum_eq_sum_of_support_subset _ (s := (poleDivisor c).support) (by simp)]
      rfl
    show -∑ᶠ x, ord x (β'.torus x (ofAdd χ)) = -∑ᶠ x, ord x (β.torus x (ofAdd χ)) + δ • ν χ
    rw [finsum_congr h1, finsum_sub_distrib h3 ((poleDivisor c).hasFiniteSupport.subset
      fun x => right_ne_zero_of_mul), ← mul_finsum, ← h4, nsmul_eq_mul]
    ring
  · have h1 : Points.comap φ (if c ∈ x.ring then m x else m x * Z⁻¹) = β'.point x := by
      show _ = β.unipotent x * D.tor (if c ∈ x.ring then β.torus x else β.torus x * t (-ν))
      split_ifs
      · exact (hm x).1
      · rw [map_mul, (hm x).1, hZ', BorelForm.point, mul_assoc, CellDatum.tor, CellDatum.tor,
          ← torusPoint_mul]
        rfl
    refine ⟨h1, fun h a => ?_, fun h a => ?_⟩
    · show W.P.act w.eval (if c ∈ x.ring then m x else m x * Z⁻¹) _ ∈ _
      rw [if_pos h]
      exact (hm x).2.1 h a
    · refine Eq.subst (motive := (· ∈ x.ring)) (w.act_torsorHom hz _ _ _).symm ?_
      show W.P.act w.eval ((if c ∈ x.ring then m x else m x * Z⁻¹) * Z) _ ∈ _
      split_ifs with h2
      · have hq (p : LaurentPolynomial k) : q p ∈ x.ring := by
          induction p using LaurentPolynomial.induction_on' with
          | add f g hf hg => exact map_add q f g ▸ add_mem hf hg
          | C_mul_T n r =>
            rw [map_mul]
            refine mul_mem ((q.commutes r).symm ▸ (algebraMap k x.ring r).2) ?_
            rw [show q (LaurentPolynomial.T n) = _ from TwoChartCurve.map_coordinatePowers n]
            obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
            · rw [zpow_neg, zpow_natCast, ← inv_pow]
              exact pow_mem h j
            · rw [neg_neg, zpow_natCast]
              exact pow_mem h2 j
        let q' : LaurentPolynomial k →ₐ[k] x.ring :=
          { q.toRingHom.codRestrict x.ring.toSubring hq with
            commutes' r := Subtype.ext (q.commutes r) }
        have hZ₂ : Z ∈ integralPoints k L x := ⟨pointsMap k L q' z, rfl⟩
        have h3 := ((hm x).2.act hZ₂).2 h a
        rw [W.P.act_mul]
        exact h3
      · rw [inv_mul_cancel_right]
        exact (hm x).2.2 h a

end HopfAlgebra.CellDatum

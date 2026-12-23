/-
The faces inside with the mark, as a constant times the state.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.ClosedClusters
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.FaceSum

/-!
# The faces inside with the mark

When the clusters which are not closed cancel, the faces of clusters of bulk vertices alone with
the mark are the state multiplied by the series of the closed clusters, a constant without term of
degree zero in the vertices.

## Main definitions

* `QuantisationTheory.BVBFV.closedClusterSeries`: the series of the clusters alone.

## Main results

* `QuantisationTheory.BVBFV.constantCoeff_closedClusterSeries`
* `QuantisationTheory.BVBFV.markedInteriorSum_eq_coeff_mul`: **the faces inside are that series
  times the state**, if the open clusters cancel.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {lam : P.PairForm q}

/-- The series of the clusters alone: at `K` vertices their value over `K!`. -/
def closedClusterSeries (V : Interaction n P.M ι) (G : GaugeData n P.M P.N) (lam : P.PairForm q) :
    StateRing :=
  PowerSeries.mk fun K => if 2 ≤ K then (K.factorial : ℂ)⁻¹ • closedClusterSum V G lam (K - 2) else 0

/-- It has no term without vertices. -/
theorem constantCoeff_closedClusterSeries :
    PowerSeries.constantCoeff (closedClusterSeries V G lam) = 0 := by
  simp [closedClusterSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

open Classical in
/-- **The faces inside are the series of the closed clusters times the state**, if the clusters
which are not closed cancel. -/
theorem markedInteriorSum_eq_coeff_mul (hG : IsStokesGaugeData P G)
    (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n) (K : ℕ)
    (l : List (G.variables ι).Point)
    (hopen : ∀ S : InteriorStratum K, ∑ τ : Fin K → V.Monomial,
      ∑ Γ ∈ Finset.univ.filter (fun Γ => IsGraph V G τ l Γ ∧ ¬IsClosedCluster Γ S.1),
        hbarMonomial (graphConstant Γ *
          ∑ i ∈ (edgeSlotSet Γ).filter (fun i => Sum.inr S ∈ markStrata Γ i),
            markedFaceValue lam Γ i (Sum.inr S)) (graphExponent Γ) = 0) :
    markedInteriorSum V G lam K l =
      PowerSeries.coeff K (closedClusterSeries V G lam *
        feynmanState V G P.orientation P.boundaryOrientation l) := by
  set W : ℕ → LaurentPolynomial ℂ := fun o => ∑ τ' : Fin o → V.Monomial,
    ∑ Γ' ∈ Finset.univ.filter (IsGraph V G τ' l),
      graphWeight V G P.orientation P.boundaryOrientation τ' l Γ' with hW
  -- the faces at each stratum
  have hstratum : ∀ S : InteriorStratum K, ∑ τ : Fin K → V.Monomial,
      ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial (graphConstant Γ *
          ∑ i ∈ (edgeSlotSet Γ).filter (fun i => Sum.inr S ∈ markStrata Γ i),
            markedFaceValue lam Γ i (Sum.inr S)) (graphExponent Γ) =
      closedClusterSum V G lam (S.1.card - 2) * W (K - S.1.card) := fun S => by
    have h := congrArg₂ (· + ·) (sum_closedCluster_markedFaceValue V lam hG hlam hq l S) (hopen S)
    simp only [add_zero, ← Finset.sum_add_distrib] at h
    rw [show K - S.1.card = S.1ᶜ.card by rw [Finset.card_compl, Fintype.card_fin], hW]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) h
    rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.sum_filter_add_sum_filter_not]
  have hadd : ∀ {A : Type} (s : Finset A) (c : ℂ) (f : A → ℂ) (e : ℤ),
      hbarMonomial (c * ∑ a ∈ s, f a) e = ∑ a ∈ s, hbarMonomial (c * f a) e := fun s c f e => by
    simp only [hbarMonomial, Finset.mul_sum, map_sum, Finset.sum_mul]
  have hswap : ∀ (τ : Fin K → V.Monomial) (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length),
      ∑ i ∈ edgeSlotSet Γ, ∑ T ∈ (Finset.univ : Finset (InteriorStratum K)).filter
          (fun T => (Sum.inr T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          markedFaceValue lam Γ i (Sum.inr T) =
        ∑ T : InteriorStratum K, ∑ i ∈ (edgeSlotSet Γ).filter
          (fun i => Sum.inr T ∈ markStrata Γ i), markedFaceValue lam Γ i (Sum.inr T) :=
    fun τ Γ => Finset.sum_comm' (fun i T => by simp [and_comm])
  have hall : markedInteriorSum V G lam K l = (K.factorial : ℂ)⁻¹ •
      ∑ m ∈ Finset.range (K + 1), K.choose m •
        (if 2 ≤ m then closedClusterSum V G lam (m - 2) * W (K - m) else 0) := by
    rw [markedInteriorSum]
    refine congrArg _ ?_
    simp only [hswap, hadd Finset.univ]
    rw [Finset.sum_congr rfl fun τ _ => Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun S _ => hstratum S]
    have hpow := Finset.sum_powerset_apply_card
      (fun m => if 2 ≤ m then closedClusterSum V G lam (m - 2) * W (K - m) else 0)
      (x := (Finset.univ : Finset (Fin K)))
    rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ, ← Finset.sum_filter] at hpow
    refine Eq.trans ?_ hpow
    exact (Finset.sum_subtype _ (fun x => by simp)
      fun T : Finset (Fin K) => closedClusterSum V G lam (T.card - 2) * W (K - T.card)).symm
  rw [hall, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [closedClusterSeries, feynmanState, PowerSeries.coeff_mk]
  split_ifs with h2
  · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_mul_smul_comm]
    refine congrArg₂ (· • ·) ?_ rfl
    rw [Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
    have h1 : (K.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.factorial_ne_zero
    field_simp
  · simp

end QuantisationTheory.BVBFV

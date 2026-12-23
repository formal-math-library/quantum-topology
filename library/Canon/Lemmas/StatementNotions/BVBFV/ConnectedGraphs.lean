/-
The vacuum series of a theory and its connected graphs.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.VacuumFactor

/-!
# The vacuum series is an exponential

Every graph without fields is, in exactly one way, a graph without the first vertex side by side
with a graph in which the first vertex lies in every closed cluster.  When all integrals converge,
the derivative of the vacuum series is therefore the vacuum series times the derivative of the sum
over the graphs of the second kind: the vacuum series is the exponential of this sum.

## Main definitions

* `StatementNotions.BVBFV.IsRootedGraph`: the graphs of the second kind.

## Main results

* `StatementNotions.BVBFV.derivative_feynmanState_nil`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.ClusterLimit
open _root_.QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P : PolarisedManifold (n + 1)} {ι : Type} {V : Interaction (n + 1) P.M ι}
  {G : GaugeData (n + 1) P.M P.N}

/-- The first vertex is in every closed cluster. -/
def IsRootedGraph (k : ℕ) (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : Prop :=
  ∀ β : Finset (Fin k), β.Nonempty → IsClosedCluster Γ β → ∃ v ∈ β, (v : ℕ) = 0

/-- Of the points outside a set without the first one, the first one comes first. -/
theorem patternEquiv_inr_eq_zero_iff {K : ℕ} {s : Finset (Fin (K + 1))} (hs : 0 ∉ s)
    (i : Fin sᶜ.card) : patternEquiv s (Sum.inr i) = 0 ↔ (i : ℕ) = 0 := by
  have h0 : (0 : Fin (K + 1)) ∈ sᶜ := Finset.mem_compl.2 hs
  have hpos : 0 < sᶜ.card := Finset.card_pos.2 ⟨0, h0⟩
  have h1 : sᶜ.orderEmbOfFin rfl ⟨0, hpos⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero rfl hpos]
    exact le_antisymm (Finset.min'_le _ _ h0) (Fin.zero_le _)
  rw [finSumEquivOfFinset_inr, ← h1, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]

/-- A coefficient of a derivative. -/
theorem inv_factorial_smul_mul (k : ℕ) (X : LaurentPolynomial ℂ) :
    ((k + 1).factorial : ℂ)⁻¹ • X * ((k : LaurentPolynomial ℂ) + 1) = (k.factorial : ℂ)⁻¹ • X := by
  have h1 : ((k : LaurentPolynomial ℂ) + 1) = algebraMap ℂ _ ((k : ℂ) + 1) := by simp
  have h2 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [h1, smul_mul_assoc, mul_comm X, ← Algebra.smul_def, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

open Classical in
/-- **The vacuum series is the exponential of its connected graphs.** -/
theorem derivative_feynmanState_nil (hdeg : ∀ r, G.deg r ≤ n + 1 + 1)
    (hint : ∀ (k : ℕ) (τ : Fin k → V.Monomial) Γ, IsGraph V G τ [] Γ →
      IsConfigurationIntegrable P.orientation P.boundaryOrientation (graphIntegrand V G τ [] Γ)) :
    PowerSeries.derivative (LaurentPolynomial ℂ)
        (feynmanState V G P.orientation P.boundaryOrientation []) =
      feynmanState V G P.orientation P.boundaryOrientation [] *
        PowerSeries.derivative (LaurentPolynomial ℂ)
          (graphClassState V G IsRootedGraph []) := by
  ext1 K
  set A : ℕ → LaurentPolynomial ℂ := fun m => ∑ τ : Fin m → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
      graphWeight V G P.orientation P.boundaryOrientation τ [] Γ
  set R : ℕ → LaurentPolynomial ℂ := fun m => ∑ τ : Fin m → V.Monomial,
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
      if IsRootedGraph (G := G) m τ [] Γ then
        graphWeight V G P.orientation P.boundaryOrientation τ [] Γ else 0
  have hset : ∀ s : Finset (Fin (K + 1)), 0 ∉ s → ∑ τ : Fin (K + 1) → V.Monomial,
      ∑ Γ ∈ (Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point))).filter
        (fun Γ => maximalClosedCluster Γ {0} = s),
        graphWeight V G P.orientation P.boundaryOrientation τ [] Γ = A s.card * R sᶜ.card :=
    fun s hs => sum_graphWeight_maximalClosedCluster
      (C := fun τ => IsRootedGraph (G := G) sᶜ.card τ []) hdeg hint hint
      (Finset.disjoint_singleton_right.2 hs) fun τ Q => by
        simp only [Finset.mem_singleton, patternEquiv_inr_eq_zero_iff hs, IsRootedGraph]
        exact forall₂_congr fun β _ => ⟨fun h h' hc => by
          obtain ⟨v, hv, hv0⟩ := h hc
          exact h' v hv hv0, fun h hc => by
          by_contra! h'
          exact h h' hc⟩
  have hall : A (K + 1) = ∑ m ∈ Finset.range (K + 1), K.choose m • (A m * R (K + 1 - m)) := by
    have hmaps : ∀ (τ : Fin (K + 1) → V.Monomial),
        ∀ Γ ∈ Finset.univ.filter (IsGraph V G τ ([] : List (G.variables ι).Point)),
          maximalClosedCluster Γ {0} ∈ (Finset.univ.erase (0 : Fin (K + 1))).powerset :=
      fun τ Γ _ => Finset.mem_powerset.2 fun v hv => Finset.mem_erase.2 ⟨fun h =>
        Finset.disjoint_left.1 (disjoint_maximalClosedCluster Γ {0}) hv
          (Finset.mem_singleton.2 h), Finset.mem_univ _⟩
    simp only [A]
    rw [Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise_of_maps_to (hmaps τ) _).symm,
      Finset.sum_comm, Finset.sum_congr rfl fun s hs => hset s fun h =>
        Finset.notMem_erase _ _ (Finset.mem_powerset.1 hs h)]
    have hpow := Finset.sum_powerset_apply_card (fun m => A m * R (K + 1 - m))
      (x := Finset.univ.erase (0 : Fin (K + 1)))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at hpow
    exact (Finset.sum_congr rfl fun s _ => by rw [Finset.card_compl, Fintype.card_fin]).trans hpow
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_derivative, feynmanState, graphClassState, PowerSeries.coeff_mk]
  rw [inv_factorial_smul_mul]
  change (K.factorial : ℂ)⁻¹ • A (K + 1) = _
  rw [hall, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmK := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [inv_factorial_smul_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_mul_smul_comm,
    Nat.cast_choose ℂ hmK, Nat.succ_sub hmK]
  refine congrArg₂ (· • ·) ?_ rfl
  have h1 : (K.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.factorial_ne_zero
  field_simp

end StatementNotions.BVBFV

/-
The exchange arc and the exchange loop of the half-plane over the standard half-disc.
-/
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Skein.Stated

/-!
# The exchange triple over the standard half-disc

The exchange arc and the exchange loop of the thickened half-plane (`Skein.exchangeArc`,
`Skein.exchangeLoop`) have all their heights in `[-3, 3]`.  So what they are inside the standard
half-ball they are over the whole standard half-disc: the two standard strands and the standard
cap, and away from the cylinder over the half-disc they coincide.

## Main statements

* `Skein.exchangeArc_bands_inter_cylinder`, `Skein.exchangeLoop_bands_inter_cylinder`,
  `Skein.exchangeArc_bands_diff_cylinder`: the exchange arc and the exchange loop over the
  standard half-disc and away from it.
-/

open Set

noncomputable section

namespace Skein

variable {L : Type*}

/-- A set of the thickened half-plane all of whose heights lie in `[-3, 3]` meets the cylinder
over a set of the half-plane where it meets the box of heights `[-3, 3]` over it. -/
theorem inter_fst_preimage_eq_of_heights {T : Set (EuclideanHalfSpace 2 × ℝ)}
    (hT : ∀ p ∈ T, p.2 ∈ Icc (-3 : ℝ) 3) (D : Set (EuclideanHalfSpace 2)) :
    T ∩ Prod.fst ⁻¹' D = T ∩ D ×ˢ Icc (-3 : ℝ) 3 := by
  ext p
  exact ⟨fun h => ⟨h.1, h.2, hT p h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩

/-- A set of the thickened half-plane all of whose heights lie in `[-3, 3]` leaves the cylinder
over a set of the half-plane where it leaves the box of heights `[-3, 3]` over it. -/
theorem diff_fst_preimage_eq_of_heights {T : Set (EuclideanHalfSpace 2 × ℝ)}
    (hT : ∀ p ∈ T, p.2 ∈ Icc (-3 : ℝ) 3) (D : Set (EuclideanHalfSpace 2)) :
    T \ Prod.fst ⁻¹' D = T \ D ×ˢ Icc (-3 : ℝ) 3 := by
  ext p
  exact ⟨fun h => ⟨h.1, fun hp => h.2 hp.1⟩, fun h => ⟨h.1, fun hp => h.2 ⟨hp, hT p h.1⟩⟩⟩

/-- The heights of the exchange arc lie in `[-3, 3]`. -/
theorem exchangeArc_heights (μ ν : L) (p : EuclideanHalfSpace 2 × ℝ)
    (hp : p ∈ (exchangeArc μ ν).1.1) : p.2 ∈ Icc (-3 : ℝ) 3 := by
  have h0 := Real.smoothTransition.nonneg (1 - p.1.1 0)
  have h1 := Real.smoothTransition.le_one (1 - p.1.1 0)
  rcases ((mem_exchangeArc_bands μ ν p).1 hp).2 with ⟨-, h⟩ | ⟨-, h⟩ <;>
    rw [abs_le] at h <;> constructor <;> linarith

/-- The heights of the exchange loop lie in `[-3, 3]`. -/
theorem exchangeLoop_heights (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ (exchangeLoop L).1.1) :
    p.2 ∈ Icc (-3 : ℝ) 3 := by
  have h := abs_le.1 ((mem_exchangeLoop_bands p).1 hp).2
  constructor <;> linarith

/-- **The exchange arc over the standard half-disc** consists of the two standard strands. -/
theorem exchangeArc_bands_inter_cylinder (μ ν : L) :
    (exchangeArc μ ν).1.1 ∩ Prod.fst ⁻¹' standardHalfDisc = endStrands ∩ standardHalfBall :=
  (inter_fst_preimage_eq_of_heights (exchangeArc_heights μ ν) _).trans
    (exchangeArc_bands_inter μ ν)

/-- **The exchange loop over the standard half-disc** is the standard cap. -/
theorem exchangeLoop_bands_inter_cylinder :
    (exchangeLoop L).1.1 ∩ Prod.fst ⁻¹' standardHalfDisc = endCap ∩ standardHalfBall :=
  (inter_fst_preimage_eq_of_heights exchangeLoop_heights _).trans exchangeLoop_bands_inter

/-- **Away from the cylinder over the standard half-disc** the exchange arc and the exchange
loop coincide. -/
theorem exchangeArc_bands_diff_cylinder (μ ν : L) :
    (exchangeArc μ ν).1.1 \ Prod.fst ⁻¹' standardHalfDisc =
      (exchangeLoop L).1.1 \ Prod.fst ⁻¹' standardHalfDisc :=
  ((diff_fst_preimage_eq_of_heights (exchangeArc_heights μ ν) _).trans
    (exchangeArc_bands_diff μ ν)).trans
    (diff_fst_preimage_eq_of_heights exchangeLoop_heights _).symm

end Skein

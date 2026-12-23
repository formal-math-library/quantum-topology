/-
The end of the lower wall argument: a map of the linkage relation that keeps the origin in
the closed Weyl alcove fixes the dominant weights that it sends into the alcove.
-/
import Canon.Lemmas.RootSystem.OrbitSums
import Canon.Lemmas.RootSystem.Walls.Basic
import Canon.Lemmas.RootSystem.Walls.ClosedAlcove
import Canon.Lemmas.RootSystem.Walls.Unique

/-!
# Maps of the linkage relation that keep the origin in the closed alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number such that the
Weyl alcove at `ℓ` contains `0`.  A map `v ↦ w v + ∑ i, c i • α_i` of the linkage relation
at `ℓ` that sends the origin into the closed alcove, and the point `x + ρ` of a dominant
weight `x` to the point `z + ρ` of a weight `z` of the alcove, has `x = z`
(`QuantumGroup.CartanDatum.IsSimple.eq_of_toWeight_mem_closedAlcove`).

This ends the search for a lower wall of a regular dominant weight `x` outside the Weyl
alcove: if no wall of the alcove of `x + ρ` lies below `x + ρ` at a positive level, the map
from that alcove to the Weyl alcove keeps the origin in the closed Weyl alcove, and `x` would
lie in the Weyl alcove.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The end of the lower wall argument.**  A dominant weight `x` that a map
`v ↦ w v + ∑ i, c i • α_i` of the linkage relation sends to a weight `z` of the Weyl alcove
is `z`, if the map sends the origin into the closed alcove: the origin lies in the closed
alcove too, and a closed alcove contains one point of each class of the linkage relation; so
the map fixes the origin, and two dominant weights conjugate under the Weyl group are
equal. -/
theorem IsSimple.eq_of_toWeight_mem_closedAlcove (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) {x z : I → ℤ} (hx : C.IsDominant x) (hz : z ∈ C.alcove ℓ)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {c : I → ℤ}
    (hc : ∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) (h : z + C.rho = w (x + C.rho) + C.toWeight c)
    (hq : ∀ i, 0 ≤ C.toWeight c i)
    (hqw : if C.lacingNumber ∣ ℓ then
        C.corootPairing C.highestRoot (C.toWeight c) ≤ (ℓ / C.lacingNumber : ℕ)
      else C.corootPairing C.highestShortRoot (C.toWeight c) ≤ ℓ) : x = z := by
  have hfin : C.IsFiniteType := hC.1
  -- the origin is the point `-ρ + ρ`, its image the point `(toWeight c - ρ) + ρ`
  have hO : (-C.rho : I → ℤ) + C.rho = 0 := neg_add_cancel _
  have hQ : C.toWeight c - C.rho + C.rho = C.toWeight c := sub_add_cancel _ _
  have hzO : C.NotSeparatedAt ℓ z (-C.rho) := by
    refine hC.notSeparatedAt_of_mem_alcove hz (fun i => ?_) ?_
    · have := congrFun hO i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      exact this.ge
    · rw [hO]
      have hz0 : ∀ β : I → ℤ, C.corootPairing β (0 : I → ℤ) = 0 := fun β => by
        simp [corootPairing, form]
      split_ifs
      · rw [hz0]
        exact Int.natCast_nonneg _
      · rw [hz0]
        exact Int.natCast_nonneg _
  have hzQ : C.NotSeparatedAt ℓ z (C.toWeight c - C.rho) := by
    refine hC.notSeparatedAt_of_mem_alcove hz (fun i => ?_) ?_
    · have := congrFun hQ i
      simp only [Pi.add_apply] at this
      rw [show (1 : ℤ) = C.rho i from rfl, this]
      exact hq i
    · rw [hQ]
      exact hqw
  have hlink : C.IsLinkedAt ℓ (-C.rho) (C.toWeight c - C.rho) :=
    ⟨w, hw, c, hc, by rw [hO, hQ, map_zero, zero_add]⟩
  have hc0 : C.toWeight c = 0 := by
    have := hC.eq_of_notSeparatedAt_of_isLinkedAt C h0 (hC.isRegularAt_of_mem_alcove C hz) hzO
      hzQ hlink
    rw [← hQ, this, hO]
  -- so the map is an element of the Weyl group, and preserves the dominant point `x + ρ`
  rw [hc0, add_zero] at h
  have hzd : C.IsDominant z := C.isDominant_of_mem_alcove hz
  have hxρ : C.IsDominant (x + C.rho) := fun i => add_nonneg (hx i) zero_le_one
  have hzρ : C.IsDominant (w (x + C.rho)) := by
    rw [← h]
    exact fun i => add_nonneg (hzd i) zero_le_one
  have hwx := hfin.apply_eq_of_isDominant hw hxρ hzρ
  rw [hwx] at h
  exact (add_right_cancel h).symm

end QuantumGroup.CartanDatum

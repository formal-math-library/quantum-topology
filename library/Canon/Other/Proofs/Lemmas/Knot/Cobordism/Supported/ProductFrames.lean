import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Collar
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks

/-!
# The products of links that agree over a part of the plane

Over an open part of the plane where two links agree, the products of the links with the interval
have the same positive frames.

## Main results

* `Link.AgreesOn.isPositive_iff`.
-/

noncomputable section

open Set

namespace Canon

open LinkCobordism (Product.IsPositive Product.form Product.form_apply)

/-- The vertical cylinder over an open set in space-time is open. -/
theorem isOpen_shadowPoint_preimage {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    IsOpen (shadowPoint ⁻¹' U) :=
  hU.preimage (by unfold shadowPoint; fun_prop)

/-- Where two links agree over an open part, their products have the same points. -/
theorem Link.AgreesOn.inter_shadowPoint_eq {L M : Link} {Ω : Set (ℝ × ℝ)}
    (h : L.AgreesOn M Ω) :
    M.image ×ˢ Icc (0 : ℝ) 1 ∩ shadowPoint ⁻¹' Ω =
      L.image ×ˢ Icc (0 : ℝ) 1 ∩ shadowPoint ⁻¹' Ω := by
  ext p
  simp only [mem_inter_iff, mem_prod, mem_preimage]
  exact and_congr_left fun hp => and_congr_left fun _ => h.mem_iff p.1 hp

/-- Where two links agree over an open part, their products have the same positive frames. -/
theorem Link.AgreesOn.isPositive_iff {L M : Link} {Ω : Set (ℝ × ℝ)} (h : L.AgreesOn M Ω)
    (hΩ : IsOpen Ω) {p : SpaceTime} (hp : shadowPoint p ∈ Ω) (u v : SpaceTime) :
    Product.IsPositive M p u v ↔ Product.IsPositive L p u v := by
  have hspan : tangentSpan (M.image ×ˢ Icc (0 : ℝ) 1) p =
      tangentSpan (L.image ×ˢ Icc (0 : ℝ) 1) p :=
    LinkCobordism.tangentSpan_congr_open (isOpen_shadowPoint_preimage hΩ) hp h.inter_shadowPoint_eq
  have hmem : p ∈ M.image ×ˢ Icc (0 : ℝ) 1 ↔ p ∈ L.image ×ˢ Icc (0 : ℝ) 1 :=
    and_congr_left fun _ => h.mem_iff p.1 hp
  rw [Product.IsPositive, Product.IsPositive, hspan, hmem]
  refine and_congr_right fun hpL => and_congr_right fun _ => and_congr_right fun _ => ?_
  obtain ⟨i, s, hs⟩ := L.exists_eq_curve hpL.1
  obtain ⟨j, t, ht⟩ := M.exists_eq_curve ((h.mem_iff p.1 hp).2 hpL.1)
  obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i s
    (show ((L.curve i s 0, L.curve i s 1) : ℝ × ℝ) ∈ Ω by rw [hs]; exact hp) j t (ht.trans hs.symm)
  have hv : L.velocityAt p.1 = a • M.velocityAt p.1 := by
    rw [← hs, L.velocityAt_curve, hs, ← ht, M.velocityAt_curve, hd]
  simp only [Product.form_apply, hv, real_inner_smul_left]
  rw [show u.2 * (a * inner ℝ (M.velocityAt p.1) v.1) - v.2 * (a * inner ℝ (M.velocityAt p.1) u.1) =
      a * (u.2 * inner ℝ (M.velocityAt p.1) v.1 - v.2 * inner ℝ (M.velocityAt p.1) u.1) by ring]
  exact (mul_pos_iff_of_pos_left ha).symm

end Canon

end

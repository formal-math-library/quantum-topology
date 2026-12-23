import Canon.Other.Proofs.Lemmas.Braid.Braiding.Exists
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Heights
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Segment
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.Bumps

/-!
# Braiding that leaves a box alone

If every strand of a centred link in general position that is seen over a square turns
anticlockwise there, the link is braided by an ambient isotopy that fixes a box over the smaller
square, and no other strand enters that box.

## Main results

* `Canon.Link.exists_isBraided_fixing`
-/

noncomputable section

open Set Filter Function Topology

namespace Canon.Link

open Braiding

/-- The angular momentum has a positive lower bound over a square in which it is positive. -/
theorem exists_lt_turn {L : Link} {P : ℝ × ℝ} {r : ℝ}
    (h : ∀ i t, ‖L.shadow i t - P‖ ≤ r → 0 < L.turn i t) :
    ∃ τ > 0, ∀ i t, ‖L.shadow i t - P‖ ≤ r → τ < L.turn i t := by
  have hS : ∀ i, IsCompact {t ∈ Icc (0 : ℝ) 1 | ‖L.shadow i t - P‖ ≤ r} := fun i =>
    isCompact_Icc.inter_right (isClosed_le
      (((L.contDiff_shadow_infty i).continuous.sub continuous_const).norm) continuous_const)
  have hev : ∀ i, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t ∈ {t ∈ Icc (0 : ℝ) 1 | ‖L.shadow i t - P‖ ≤ r},
      τ ≤ L.turn i t := fun i =>
    eventually_le_of_pos (hS i) (L.continuous_turn i).continuousOn fun t ht => h i t ht.2
  obtain ⟨τ, hτ, hle⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ)).and
    (eventually_all.2 hev)).exists
  refine ⟨τ / 2, half_pos hτ, fun i t ht => ?_⟩
  have hsh : L.shadow i (Int.fract t) = L.shadow i t := by
    rw [← L.shadow_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have htu : L.turn i (Int.fract t) = L.turn i t := by
    rw [← L.turn_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have := hle i (Int.fract t) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by rwa [hsh]⟩
  rw [htu] at this
  linarith [show 0 < τ from hτ]

/-- **Braiding with a box left alone.** -/
theorem exists_isBraided_fixing {L : Link} (hL : L.IsGeneric) (hc : L.IsCentred) {P : ℝ × ℝ}
    {r : ℝ} (hr : 0 < r) (hturn : ∀ i t, ‖L.shadow i t - P‖ ≤ r → 0 < L.turn i t) (R₀ : ℝ) :
    ∃ (M : Link) (e : Fin L.numComponents ≃ Fin M.numComponents) (ψ : AmbientIsotopy),
      M.IsBraided ∧ (∀ i t, ψ.toFun 1 (L.curve i t) = M.curve (e i) t) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), ‖(q 0, q 1) - P‖ ≤ r / 2 → |q 2| ≤ R₀ →
        ψ.toFun 1 q = q) ∧
      ∀ i t, ‖M.shadow (e i) t - P‖ ≤ r / 2 → |M.curve (e i) t 2| ≤ R₀ →
        M.curve (e i) t = L.curve i t := by
  obtain ⟨τ, hτ, hlt⟩ := exists_lt_turn hturn
  obtain ⟨δ, hδ, hδτ⟩ : ∃ δ > 0, ∀ i x y, |x - y| < δ → |L.turn i x - L.turn i y| < τ := by
    choose δ hδ hδτ using fun i =>
      exists_forall_abs_sub_lt_of_periodic (L.continuous_turn i) (L.turn_periodic i) hτ
    obtain ⟨d, hd, hdle⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun i => nhdsWithin_le_nhds (Iio_mem_nhds (hδ i)))).exists
    exact ⟨d, hd, fun i x y hxy => hδτ i x y (hxy.trans (hdle i))⟩
  obtain ⟨ι, _, C, hw⟩ := exists_cutting_of_isCentred hL hc hδ
  have hwin : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
      r ≤ ‖L.shadow (C.comp k) t - P‖ := fun k t ht => le_of_not_ge fun hle =>
    (hlt _ t hle).not_gt (C.turn_lt_of_mem_window hδτ hw ht)
  obtain ⟨ρ, c, R, hM⟩ := C.exists_margins hL.immersed
  have hM' := hM.mono (c' := min c (r / 4)) (R' := max R R₀) (lt_min hM.c_pos (by linarith))
    (min_le_left _ _) (le_max_left _ _)
  obtain ⟨e, ℓ, K, hT⟩ := hM'.exists_tuned
  obtain ⟨ψ, hψ, hfix⟩ := hT.exists_ambientIsotopy_fixing hwin
    ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨hT.link ⟨zero_le_one, le_rfl⟩, Equiv.refl _, ψ, hT.isBraided_link, hψ,
    fun q hq hz => hfix q hq (hz.trans (le_max_right _ _)), fun i t hP hz => ?_⟩
  change ‖(hT.link _).shadow i t - P‖ ≤ r / 2 at hP
  change |(hT.link _).curve i t 2| ≤ R₀ at hz
  change (hT.link _).curve i t = L.curve i t
  refine hT.moved_eq_of_near hwin (s := 1) ⟨zero_le_one, le_rfl⟩ ?_ ?_ 1
  · have hP' : ‖C.movedShadow e ℓ 1 i t - P‖ ≤ r / 2 := by
      have : (hT.link (s := 1) ⟨zero_le_one, le_rfl⟩).shadow i t = C.movedShadow e ℓ 1 i t := by
        simp [Link.shadow, Cutting.Tuned.link, Cutting.moved]
      exact this ▸ hP
    linarith [min_le_right c (r / 4)]
  · have hz' : |C.movedHeight e ℓ K 1 i t| ≤ R₀ := by
      have : (hT.link (s := 1) ⟨zero_le_one, le_rfl⟩).curve i t 2 = C.movedHeight e ℓ K 1 i t := by
        simp [Cutting.Tuned.link, Cutting.moved]
      exact this ▸ hz
    linarith [le_max_right R R₀, hM'.one_le]

end Canon.Link

end

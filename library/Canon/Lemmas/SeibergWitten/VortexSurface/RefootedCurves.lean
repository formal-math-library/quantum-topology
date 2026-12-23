/-
A static curve in changed frames, with another retraction near the zeros off its strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChangedRetraction
import Canon.Lemmas.SeibergWitten.VortexSurface.PartLifts

/-!
# Refooted curves

The zeros of a section that lie over a strip are a part of all its zeros. If the frame of a closed
three-manifold changes, but not near this part, then the curve is still wide in the new frame, with
the same operators and with the same modes of functions on the strip. Near the other zeros it needs
another retraction, and there the projection to the strip gets values outside the strip.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_refooted`
-/

open Manifold MeasureTheory Set SeibergWitten.DiscSurface SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {U : Set Y} {X : WideCurve Y g}

/-- **A static curve with a wide strip** stays wide, with the same modes, if the frames change but
not near the zeros over the strip. Only the retraction and the places off the strip are others. -/
theorem WideCurve.IsWide.exists_refooted {Z : StripSize g} {c : ℝ} (hr : 0 < Z.r)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic c)
    (hXZ : X.Z = ∅) (hU : IsSameOn he he₁ u u₁ 0 0 U)
    (hn : ∀ y, direction he₁ u₁ y = direction he u y)
    (hu₁ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) Y))) (hu₁0 : ∀ x, u₁ x ≠ 0)
    (hσ : closure {y | X.σ 0 y = 0 ∧ X.IsOverStrip Z (0, y)} ⊆ U) :
    ∃ (d : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (π : ℝ × Y → ℂ) (w : ℝ → Y → ℝ),
      let X₁ := { X with Ω := X.Ω ∩ univ ×ˢ U, d := d, foot := foot, R := R, π := π, w := w }
      0 < d ∧ 2 * d ≤ X.d ∧ X₁.IsWide he₁ u₁ Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' ∧
      X₁.IsStatic c ∧ (∀ t y, X.σ t y = 0 → X.IsOverStrip Z (t, y) → π (t, y) = X.π (t, y)) ∧
      (∀ p j, π p ∈ stripPart Z.r ∅ Z.q' j → π p = X.π p) ∧
      ∀ (κ : ℝ) (f : ℂ → ℝ) (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)),
        (∀ j, IsPlaneTest (stripPart Z.r ∅ Z.q' j) fun z => a z j) →
          X₁.mode he₁ u₁ κ f ρ a = mode he u κ f ρ { X with d := d } a ∧
          X₁.comode he₁ u₁ κ f ρ a = comode he u κ f ρ { X with d := d } a ∧
          tsupport (fun p : ℝ × Y => X₁.mode he₁ u₁ κ f ρ a p.1 p.2) ⊆ univ ×ˢ U ∧
          tsupport (fun p : ℝ × Y => X₁.comode he₁ u₁ κ f ρ a p.1 p.2) ⊆ univ ×ˢ U := by
  obtain ⟨V, -, hσV, hVU⟩ := normal_exists_closure_subset isClosed_closure hU.isOpen hσ
  have hG : closure {p : ℝ × Y | X.σ p.1 p.2 = 0 ∧ X.IsOverStrip Z p} ⊆ Prod.snd ⁻¹' V :=
    hs.closure_isOverStrip_subset.trans (preimage_mono hσV)
  obtain ⟨d, hd, foot, R, hT, h1⟩ := hX.exists_isCurveSetting_of_closure hs hU hn hu₁ hu₁0 hVU
  obtain ⟨hdX, hS, hfoot⟩ := h1 d ⟨hd, le_rfl⟩
  replace hfoot (p : ℝ × Y) (hp : ‖X.σ p.1 p.2‖ < d)
      (h : (p.1, foot p.2) ∈ Prod.snd ⁻¹' V ∨ X.foot p ∈ Prod.snd ⁻¹' V) :
      (p.1, foot p.2) = X.foot p ∧ p.2 ∈ U := by
    obtain ⟨h2, h3⟩ := hfoot p.1 p.2 hp h
    exact ⟨h3.symm, h2⟩
  -- a number behind the strip
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j, Z.q' j true + Z.r ≤ M :=
    (finite_range fun j => Z.q' j true + Z.r).bddAbove.imp fun M h j => h (mem_range_self j)
  classical
  set π : ℝ × Y → ℂ := fun p => if p.2 ∈ V then X.π p else ⟨M, p.1 / c⟩ with hπ
  have hπV (p : ℝ × Y) (hp : p.2 ∈ V) : π p = X.π p := if_pos hp
  have hπ' (p : ℝ × Y) (hp : p.2 ∉ V) (j : Fin g) : π p ∉ stripPart Z.r X.Z Z.q' j := fun h => by
    rw [hπ] at h
    simp only [hp, if_false] at h
    exact (h.2.2.trans_le (hM j)).false
  -- a weight
  obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    hU.isOpen.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hVU)
  have hw := (hX.weight.prodMk he (hasBoundedDerivs_const he hχ)).comp he
    (contDiff_fst.mul contDiff_snd)
  refine ⟨d, _, R, π, fun t y => X.w t y * χ y, hd, hdX, { hX with
    isCurveSetting := hS
    isTransverseSection := hT
    isWideLift := hX.isWideLift_part hr hU hn hd hdX hS.isRetraction.eq_zero hfoot hG hπV hπ'
    strength := hX.strength.of_frame he he₁
    exists_strength_sub_le := hX.exists_strength_sub_le.imp fun _ h p hp => h p hp.1
    weight := hw.of_frame he he₁
    mem_of_weight_pos := fun t y h => ?_
    le_weight := fun t y h j hj => ?_ }, { hs with
      foot_eq := fun t y h => rfl
      proj_eq := fun t y h hL => ?_ }, fun t y h0 h => hπV _ (hG (subset_closure ⟨h0, h⟩)),
    fun p j h => hπV p (of_not_not fun hp => hπ' p hp j (hXZ ▸ h)), fun κ f ρ a ha =>
      hX.modes_part hU hd hdX hS.isRetraction.eq_zero hfoot hG hπV hπ'
        (fun j => hXZ ▸ (ha j).tsupport_subset) κ f ρ⟩
  · change 0 < X.w t y * χ y at h
    have h4 : y ∈ U := by
      by_contra h4
      rw [(hχ0 y).1 h4, mul_zero] at h
      exact h.false
    exact ⟨hX.mem_of_weight_pos t y (pos_of_mul_pos_left h (hχr (mem_range_self y)).1), mem_univ t,
      h4⟩
  · have hy : y ∈ V := of_not_not fun hy => hπ' (t, y) hy j hj
    change 5 ≤ X.w t y * χ y
    rw [(hχ1 y).1 (subset_closure hy), mul_one]
    exact hX.le_weight t y h j (hπV (t, y) hy ▸ hj)
  · change π (t, y) = ⟨(π (0, y)).re, t / c⟩
    by_cases hy : y ∈ V
    · rw [hπV (t, y) hy, hπV (0, y) hy]
      exact hs.proj_eq t y h hL
    · simp [hπ, hy]

end SeibergWitten.VortexSurface

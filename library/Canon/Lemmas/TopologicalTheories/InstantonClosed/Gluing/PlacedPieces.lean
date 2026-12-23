/-
Bordered equations with borders in windows, chained along the time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlacedModel

/-!
# Placed pieces

A piece is a bordered equation with a bounded solution operator whose vectors are small outside a
window of the time and whose functions look only inside it.  Pieces move in time, stay pieces for
nearby terms and vectors, and two pieces in windows far apart glue to one in the window spanned by
both, so any fixed number of them glue one after the other.

## Main definitions

* `FarTopology.InstantonClosed.IsPlacedPiece`: a piece in a window.

## Main results

* `FarTopology.InstantonClosed.IsPlacedPiece.exists_shift`: moved in time.
* `FarTopology.InstantonClosed.IsPlacedPiece.exists_near`: nearby terms and vectors.
* `FarTopology.InstantonClosed.exists_gluedPlacedPiece`: two pieces glued.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H P P' Y Y' : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- The bordered equation has a solution operator of norm at most `c`, the vectors are at most `η`
outside the window from `w.1` to `w.2` and the functions look only inside it. -/
structure IsPlacedPiece (i : S →ₗ[ℝ] H) (c η : ℝ) (w : ℝ × ℝ) (A : ℝ → S →ₗ[ℝ] H)
    (B : ℝ → H →L[ℝ] H) (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y) (M : P →L[ℝ] Y)
    (R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P) : Prop where
  /-- The solution operator. -/
  solves : IsSolutionOperator i A B Ψ Q M R
  /-- Its bound. -/
  norm_le : ‖R‖ ≤ c
  /-- The vectors. -/
  small : ∀ p t, t ≤ w.1 ∨ w.2 ≤ t → ‖Ψ p t‖ ≤ η * ‖p‖
  /-- The functions. -/
  localised : ∀ u v : ℝ →ᵇ H, (∀ t ∈ Icc w.1 w.2, u t = v t) → Q u = Q v

variable {i : S →ₗ[ℝ] H} {c η : ℝ} {w : ℝ × ℝ} {A : ℝ → S →ₗ[ℝ] H} {Ψ : P →L[ℝ] (ℝ →ᵇ H)}
  {Q : (ℝ →ᵇ H) →L[ℝ] Y} {M : P →L[ℝ] Y} {R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P}

namespace IsPlacedPiece

/-- A piece moved by `s`. -/
theorem exists_shift {B : ℝ → H →L[ℝ] H} (h : IsPlacedPiece i c η w A B Ψ Q M R) (s : ℝ) :
    ∃ R', IsPlacedPiece i c η (w.1 + s, w.2 + s) (fun t => A (t + -s)) (fun t => B (t + -s))
      ((shiftPath (-s)).comp Ψ) (Q.comp (shiftPath s)) M R' := by
  obtain ⟨R', h', hn, -⟩ := h.solves.translate (-s)
  rw [neg_neg] at h'
  refine ⟨R', h', hn.trans h.norm_le, fun p t ht => ?_, fun u v huv => ?_⟩
  · exact h.small p (t + -s) (ht.imp (fun h => by linarith) fun h => by linarith)
  · refine h.localised _ _ fun t ht => huv _ ?_
    simp only [ContinuousMap.coe_addRight, mem_Icc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A wider window and larger bounds. -/
theorem mono {B : ℝ → H →L[ℝ] H} (h : IsPlacedPiece i c η w A B Ψ Q M R) {c' η' : ℝ}
    {w' : ℝ × ℝ} (hc : c ≤ c') (hη : η ≤ η') (hl : w'.1 ≤ w.1) (hr : w.2 ≤ w'.2) :
    IsPlacedPiece i c' η' w' A B Ψ Q M R :=
  ⟨h.solves, h.norm_le.trans hc, fun p t ht =>
    (h.small p t (ht.imp (fun h => h.trans hl) fun h => hr.trans h)).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg p)),
    fun u v huv => h.localised u v fun t ht => huv t ⟨hl.trans ht.1, ht.2.trans hr⟩⟩

/-- A piece for a nearby term and nearby vectors. -/
theorem exists_near [CompleteSpace H] [CompleteSpace P] {B B' : ℝ →ᵇ (H →L[ℝ] H)}
    {Ψ' : P →L[ℝ] (ℝ →ᵇ H)} (h : IsPlacedPiece i c η w A B Ψ Q M R) {δ : ℝ}
    (hB : ‖B' - B‖ ≤ δ) (hΨ : ‖Ψ' - Ψ‖ ≤ δ) (hs : c * (2 * δ) ≤ 1 / 2) :
    ∃ R', IsPlacedPiece i (2 * c) (η + δ) w A B' Ψ' Q M R' := by
  have hsum : ‖R‖ * (‖B' - B‖ + ‖Ψ' - Ψ‖) ≤ 1 / 2 :=
    le_trans (mul_le_mul h.norm_le (show _ ≤ 2 * δ by linarith)
      (add_nonneg (norm_nonneg (B' - B)) (ContinuousLinearMap.opNorm_nonneg _)) ((norm_nonneg R).trans h.norm_le)) hs
  obtain ⟨R', hR', hn, -⟩ := h.solves.exists_near hsum
  refine ⟨R', hR', hn.trans (by linarith [h.norm_le]), fun p t ht => ?_, h.localised⟩
  have h1 := ((Ψ' - Ψ) p).norm_coe_le_norm t
  rw [sub_apply, BoundedContinuousFunction.sub_apply] at h1
  have h2 : ‖(Ψ' - Ψ) p‖ ≤ δ * ‖p‖ := (Ψ' - Ψ).le_of_opNorm_le hΨ p
  rw [sub_apply] at h2
  rw [add_mul]
  have h3 := h.small p t ht
  have h4 := norm_add_le (Ψ p t) (Ψ' p t - Ψ p t)
  rw [add_sub_cancel] at h4
  linarith

end IsPlacedPiece

/-- **Two pieces glued.**  Where the term has near each window the term of its piece and the
windows are far apart, the two borders together are a piece in the window spanned by both. -/
theorem exists_gluedPlacedPiece [CompleteSpace H] [CompleteSpace P] [CompleteSpace P']
    [CompleteSpace Y] [CompleteSpace Y'] {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε η₀ : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η₀ ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁ (η m : ℝ)
      (w w' : ℝ × ℝ),
      IsPlacedPiece i c η w A₀ B₀ Ψ Q M R₀ → IsPlacedPiece i c η w' A₁ B₁ Ψ' Q' M' R₁ →
      η ≤ η₀ → w.1 ≤ w.2 → w'.1 ≤ w'.2 → w.2 + L ≤ m → m + L ≤ w'.1 →
      (∀ φ, Continuous fun t => A t φ) →
      (∀ t, t ≤ m + L → A t = A₀ t) → (∀ t, m - L ≤ t → A t = A₁ t) →
      (∀ t, t ≤ m + L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, m - L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      ∃ R, IsPlacedPiece i (24 * c) (2 * max η 0) (w.1, w'.2) A B (Ψ.coprod Ψ')
        (Q.prod Q') (M.prodMap M') R := by
  obtain ⟨L, ε, η₀, hL, hε, hη₀, h⟩ := exists_gluedOperator_at (i := i) (S := S) (P := P)
    (P' := P') (Y := Y) (Y' := Y') hc
  refine ⟨L, ε, η₀, hL, hε, hη₀, fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ η m w w' h₀ h₁ hη hw hw'
    hm hm' hA hAl hAr hBl hBr => ?_⟩
  obtain ⟨R₀', hR₀, hn₀, -⟩ := h₀.solves.translate m
  obtain ⟨R₁', hR₁, hn₁, -⟩ := h₁.solves.translate m
  have hη' : ∀ {x : ℝ}, 0 ≤ x → η * x ≤ η₀ * x := fun hx => mul_le_mul_of_nonneg_right hη hx
  obtain ⟨R, hR, hn⟩ := h A (fun t => A₀ (t + m)) (fun t => A₁ (t + m)) B
    (B₀.compContinuous (ContinuousMap.addRight m)) (B₁.compContinuous (ContinuousMap.addRight m))
    _ _ _ _ M M' R₀' R₁' m m hR₀ hR₁ (hn₀.trans h₀.norm_le) (hn₁.trans h₁.norm_le) hA
    (fun t ht => by
      rw [sub_add_cancel]
      exact hAl t (by linarith))
    (fun t ht => by
      rw [sub_add_cancel]
      exact hAr t (by linarith))
    (fun t ht => by simpa using hBl t (by linarith))
    (fun t ht => by simpa using hBr t (by linarith))
    (fun p t ht => (h₀.small p (t + m) (Or.inr (by linarith))).trans (hη' (norm_nonneg p)))
    (fun p t ht => (h₁.small p (t + m) (Or.inl (by linarith))).trans (hη' (norm_nonneg p)))
    (fun u v huv => h₀.localised _ _ fun t ht => huv _ (by
      simp only [ContinuousMap.coe_addRight]
      linarith [ht.2]))
    (fun u v huv => h₁.localised _ _ fun t ht => huv _ (by
      simp only [ContinuousMap.coe_addRight]
      linarith [ht.1]))
  have e₁ : ∀ f : ℝ →ᵇ H, shiftPath (-m) (shiftPath m f) = f := fun f =>
    shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel m) f
  rw [show ((shiftPath (-m)).comp ((shiftPath m).comp Ψ)).coprod
      ((shiftPath (-m)).comp ((shiftPath m).comp Ψ')) = Ψ.coprod Ψ' from
        ContinuousLinearMap.ext fun p => by simp [e₁],
    show ((Q.comp (shiftPath (-m))).comp (shiftPath m)).prod
      ((Q'.comp (shiftPath (-m))).comp (shiftPath m)) = Q.prod Q' from
        ContinuousLinearMap.ext fun v => by simp [e₁]] at hR
  refine ⟨R, hR, hn, fun p t ht => ?_, fun u v huv => ?_⟩
  · have k : ∀ {q : ℝ}, 0 ≤ q → q ≤ ‖p‖ → η * q ≤ max η 0 * ‖p‖ := fun hq hq' =>
      mul_le_mul (le_max_left _ _) hq' hq (le_max_right _ _)
    have k₀ := h₀.small p.1 t (ht.imp id fun h => by linarith)
    have k₁ := h₁.small p.2 t (ht.imp (fun h => by linarith) id)
    simp only [ContinuousLinearMap.coprod_apply, BoundedContinuousFunction.coe_add, Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    linarith [k (norm_nonneg _) (norm_fst_le p), k (norm_nonneg _) (norm_snd_le p)]
  · exact Prod.ext (h₀.localised u v fun t ht => huv t ⟨ht.1, by linarith [ht.2]⟩)
      (h₁.localised u v fun t ht => huv t ⟨by linarith [ht.1], ht.2⟩)

end FarTopology.InstantonClosed

end

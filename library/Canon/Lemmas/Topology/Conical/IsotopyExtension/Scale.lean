/-
Shortening the time of isotopies.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Solves

/-!
# Shortening the time of isotopies

An isotopy run for a shorter time is an isotopy, and a flow of an isotopy, run for a shorter
time, is a flow of the shortened isotopy.

## Main definitions

* `Topology.PartialFamily.scale T H`: the isotopy at `T` times the time.

## Main results

* `Topology.PartialFamily.Solves.congr`, `Topology.PartialFamily.Flows.scale`.
-/

open Set Filter

noncomputable section

namespace Topology.PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

theorem contDiff_scaleTime (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E => (T * p.1, p.2) :=
  (contDiff_const.mul contDiff_fst).prodMk contDiff_snd

/-- The isotopy run at `T` times the speed. -/
def scale (H : PartialFamily (ℝ × E) Y) (T : ℝ) : PartialFamily (ℝ × E) Y :=
  H.pullback (fun p => (T * p.1, p.2)) (contDiff_scaleTime T)

@[simp] theorem scale_fn (H : PartialFamily (ℝ × E) Y) (T : ℝ) (w : (ℝ × E) × Y.carrier) :
    (H.scale T).fn w = H.fn ((T * w.1.1, w.1.2), w.2) := rfl

@[simp] theorem mem_scale_source (H : PartialFamily (ℝ × E) Y) (T : ℝ)
    {w : (ℝ × E) × Y.carrier} :
    w ∈ (H.scale T).source ↔ ((T * w.1.1, w.1.2), w.2) ∈ H.source := Iff.rfl

theorem sourceAtZero_scale (H : PartialFamily (ℝ × E) Y) (T : ℝ) :
    (H.scale T).sourceAtZero = H.sourceAtZero := by
  ext z
  simp

theorem StartsAtId.scale {H : PartialFamily (ℝ × E) Y} (hH : H.StartsAtId) (T : ℝ) :
    (H.scale T).StartsAtId := fun e y hy => by
  simp only [mem_scale_source, scale_fn, mul_zero] at hy ⊢
  exact hH e y hy

theorem FixedNear.scale {H : PartialFamily (ℝ × E) Y} {A : Set (E × Y.carrier)}
    (h : H.FixedNear A) (T : ℝ) : (H.scale T).FixedNear A :=
  fun z hz => (h z hz).mono fun _ hw τ => hw (T * τ)

theorem TrivialAt.scale {H : PartialFamily (ℝ × E) Y} {e : E} (h : H.TrivialAt e) (T : ℝ) :
    (H.scale T).TrivialAt e := fun τ y hy => h (T * τ) y hy

theorem TrivialAt.of_scale {H : PartialFamily (ℝ × E) Y} {T : ℝ} (hT : T ≠ 0) {e : E}
    (h : (H.scale T).TrivialAt e) : H.TrivialAt e := fun τ y hy => by
  have h' := h (τ / T) y (by simpa [mul_div_cancel₀ τ hT] using hy)
  simpa [mul_div_cancel₀ τ hT] using h'

/-- Solving only depends on the values of the isotopy on its domain. -/
theorem Solves.congr {H H' : PartialFamily (ℝ × E) Y} {Ψ : PartialFamily E Y}
    {C W A : Set (E × Y.carrier)} (h : H.Solves Ψ C W A)
    (hs : ∀ w, w ∈ H'.source ↔ w ∈ H.source) (he : ∀ w ∈ H.source, H'.fn w = H.fn w) :
    H'.Solves Ψ C W A :=
  h.of_endTime (fun _ hw => ⟨(hs _).2 hw, he _ hw⟩)
    fun _ ht τ y hy => (he _ hy).symm.trans (ht τ y ((hs _).2 hy))

/-- A flow run for a shorter time is a flow of the shortened isotopy. -/
theorem Flows.scale {H Φ : PartialFamily (ℝ × E) Y} {C W A : Set (E × Y.carrier)}
    (h : H.Flows Φ C W A) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    (H.scale T).Flows (Φ.scale T) C W A where
  isMove := h.isMove.pullback _
  startsAtId := h.startsAtId.scale T
  exact_near z hz := (h.exact_near z hz).mono fun _ hw σ hσ =>
    hw (T * σ) ⟨mul_nonneg hT.le hσ.1, mul_le_one₀ hT1 hσ.1 hσ.2⟩
  eq_self σ z hz := h.eq_self (T * σ) z hz
  fixed σ z hz := ((by fun_prop : Continuous fun p : (ℝ × E) × Y.carrier =>
    ((T * p.1.1, p.1.2), p.2)).tendsto' _ ((T * σ, z.1), z.2) rfl).eventually
      (h.fixed (T * σ) z hz)
  trivial e he τ y _ := h.trivial e (TrivialAt.of_scale hT.ne' he) _ y (h.isMove.mem_source _)

end Topology.PartialFamily

/-
Maps of discs with holes on the axis which commute with the reflection keep the halves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.HoledDisc

/-!
# Halves of planar models

Two spaces have planar models and reflections which are complex conjugation in them.  An
injective map between them which commutes with the reflections carries fixed points to the axis,
and if it keeps one inner point below the axis there, it keeps every inner point of the closed
lower half in the closed lower half.

## Main results

* `im_eq_zero_iff_of_reflection`: the fixed points are the axis.
* `IsHoledDisc.im_map_neg`, `IsHoledDisc.im_map_nonpos`: halves are kept.
-/

open Set Function Topology ComplexConjugate

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {W W' : Type*} {ι : W → ℂ} {τ : W → W}

/-- A point is on the axis exactly when the reflection fixes it. -/
theorem im_eq_zero_iff_of_reflection (hι : Injective ι) (hτ : ∀ w, ι (τ w) = conj (ι w)) (w : W) :
    (ι w).im = 0 ↔ τ w = w := by
  rw [← Complex.conj_eq_iff_im, ← hτ, hι.eq_iff]

variable [TopologicalSpace W] [CompactSpace W] [TopologicalSpace W'] {k : ℕ} {c r : Fin k → ℝ}
  {ι' : W' → ℂ} {τ' : W' → W'} {φ : W → W'}

/-- **Halves are kept**: inner points below the axis go below it. -/
theorem IsHoledDisc.im_map_neg (h : IsHoledDisc ι c r) (hι' : Continuous ι') (hι'i : Injective ι')
    (hφ : Continuous φ) (hφi : Injective φ) (hτ : ∀ w, ι (τ w) = conj (ι w))
    (hτ' : ∀ w, ι' (τ' w) = conj (ι' w)) (hcomm : ∀ w, φ (τ w) = τ' (φ w)) {p : W}
    (hpR : p ∉ rimPoints ι c r) (hp : (ι p).im < 0) (hp' : (ι' (φ p)).im < 0) {w : W}
    (hw : w ∉ rimPoints ι c r) (him : (ι w).im < 0) : (ι' (φ w)).im < 0 := by
  have : Nonempty W := ⟨w⟩
  let f : ℂ → ℂ := fun z => ι' (φ (invFun ι z))
  have hf : ∀ x, f (ι x) = ι' (φ x) := fun x => by
    simp only [f, leftInverse_invFun h.injective x]
  have hemb : IsClosedEmbedding ι := h.continuous.isClosedEmbedding h.injective
  have hinv : ContinuousOn (invFun ι) (range ι) := by
    refine hemb.isInducing.continuousOn_iff.2 (continuousOn_id.congr ?_)
    rintro _ ⟨x, rfl⟩
    exact congrArg ι (leftInverse_invFun h.injective x)
  have hfc : ContinuousOn f (range ι) := (hι'.comp hφ).comp_continuousOn hinv
  have hfi : InjOn f (range ι) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    rw [hf, hf] at e
    rw [hφi (hι'i e)]
  have hsymm : ∀ z ∈ range ι, conj z ∈ range ι ∧ f (conj z) = conj (f z) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨τ x, hτ x⟩, by rw [← hτ, hf, hf, hcomm, hτ']⟩
  obtain ⟨J, hJ, hins, -, -⟩ := exists_isJordanCurve_lowerHalf h.inside h.apart
  have hmem : ∀ {x : W}, x ∉ rimPoints ι c r → (ι x).im < 0 → ι x ∈ holedLowerHalf c r :=
    fun {x} hx hx0 => by
      have hd : ι x ∈ holedDisc c r := not_not.1 hx
      exact ⟨hd.1, hx0, hd.2⟩
  have hsub : closure (holedLowerHalf c r) ⊆ range ι :=
    hemb.isClosed_range.closure_subset_iff.2 fun z hz =>
      h.holedDisc_subset_range ⟨hz.1, hz.2.2⟩
  have hkey := mapsTo_im_neg hfc hfi hsymm hsub
    (hins ▸ hJ.isConnected_inside.isPreconnected) (fun z hz => hz.2.1.ne)
    (subset_closure (hmem hpR hp)) (by rwa [hf]) (hmem hw him)
  rw [← hf]
  exact hkey

/-- **The closed lower half is kept.** -/
theorem IsHoledDisc.im_map_nonpos (h : IsHoledDisc ι c r) (hι' : Continuous ι')
    (hι'i : Injective ι') (hφ : Continuous φ) (hφi : Injective φ)
    (hτ : ∀ w, ι (τ w) = conj (ι w)) (hτ' : ∀ w, ι' (τ' w) = conj (ι' w))
    (hcomm : ∀ w, φ (τ w) = τ' (φ w)) {p : W} (hpR : p ∉ rimPoints ι c r) (hp : (ι p).im < 0)
    (hp' : (ι' (φ p)).im < 0) {w : W} (hw : w ∉ rimPoints ι c r) (him : (ι w).im ≤ 0) :
    (ι' (φ w)).im ≤ 0 := by
  rcases him.lt_or_eq with hlt | heq
  · exact (h.im_map_neg hι' hι'i hφ hφi hτ hτ' hcomm hpR hp hp' hw hlt).le
  · exact ((im_eq_zero_iff_of_reflection hι'i hτ' _).2
      (by rw [← hcomm, (im_eq_zero_iff_of_reflection h.injective hτ w).1 heq])).le

end ShortProofs.TuraevViroExtended

/-
Facts that tell the standard crossings apart up to isotopy, and the image of a tangle under a
linear rescaling of its box.
-/
import Canon.Tangle.Elementary
import Canon.Tangle.Isotopy
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.Linking
import Canon.Lemmas.Tangle.LinkingExamples
import Canon.Lemmas.Tangle.Rescale

namespace TangleB

/-- Two standard crossings that are isotopic, even with moving end points, are the same
crossing: they have the same over-strand and the same directions. Crossings with different
directions have different words on the bottom line, and `X₊` and `X₋` with the same directions
are told apart by the linking integral of their two arcs. -/
theorem crossing_eq_of_freeEndIsotopic {pos up₀ up₁ pos' up₀' up₁' : Bool}
    (h : (crossing pos up₀ up₁).FreeEndIsotopic (crossing pos' up₀' up₁')) :
    pos = pos' ∧ up₀ = up₀' ∧ up₁ = up₁' := by
  have hb := h.botWord_eq
  rw [crossing_botWord, crossing_botWord] at hb
  have hu : up₀ = up₀' ∧ up₁ = up₁' := by
    cases up₀ <;> cases up₁ <;> cases up₀' <;> cases up₁' <;> simp at hb <;> simp
  obtain ⟨rfl, rfl⟩ := hu
  refine ⟨?_, rfl, rfl⟩
  by_contra hne
  obtain ⟨T₁, ⟨f, g, hf, hg, -, -, hg0, -, ha, hc⟩, F, hF, h0, h1⟩ := h
  obtain ⟨σ, τ, hσ, -⟩ :=
    exists_perm_arcLinking_eq_of_rescale hf hg hg0 ha hc h0 hF.2.1 hF.2.2.1 hF.2.2.2 h1
  cases pos <;> cases pos'
  · exact hne rfl
  · have h01 : σ.symm 0 ≠ σ.symm 1 := fun e => absurd (σ.symm.injective e) (by decide)
    have key := hσ (σ.symm 0) (σ.symm 1) h01
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
    exact arcArcLinking_crossing_ne up₀ up₁ σ.symm key.symm
  · exact arcArcLinking_crossing_ne up₀ up₁ σ (hσ 0 1 (by decide))
  · exact hne rfl

/-- The image of the tangle `T` under the linear rescaling `(x, y, z) ↦ (r x, y, s z)` of its
box, for positive factors `r` and `s`. -/
noncomputable def scaleBox {a c : ℕ} (T : TangleB a c) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    TangleB a c :=
  T.rescale (fun x => r * x) (fun z => s * z) (FramedTangleB.isIncrDiffeo_const_mul hr)
    (FramedTangleB.isIncrDiffeo_const_mul hs) (mul_zero r) (mul_zero s)

/-- The width of a stretched tangle. -/
theorem scaleBox_width {a c : ℕ} (T : TangleB a c) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (T.scaleBox r s hr hs).width = r * T.width :=
  rfl

/-- The height of a stretched tangle. -/
theorem scaleBox_height {a c : ℕ} (T : TangleB a c) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (T.scaleBox r s hr hs).height = s * T.height :=
  rfl

/-- A tangle is carried to its stretched image by a rescaling of its box. -/
theorem isRescaling_scaleBox {a c : ℕ} (T : TangleB a c) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    T.IsRescaling (T.scaleBox r s hr hs) :=
  ⟨_, _, isRescalingVia_rescale T (FramedTangleB.isIncrDiffeo_const_mul hr) (FramedTangleB.isIncrDiffeo_const_mul hs)
    (mul_zero r) (mul_zero s)⟩

/-- A stretched tangle is isotopic to the tangle itself. -/
theorem scaleBox_isotopicB {a c : ℕ} (T : TangleB a c) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (T.scaleBox r s hr hs).IsotopicB T :=
  (isRescaling_scaleBox T r s hr hs).isotopic.symm

end TangleB

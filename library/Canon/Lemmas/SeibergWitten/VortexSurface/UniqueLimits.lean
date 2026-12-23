/-
The limits of flow lines are unique.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Counts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RaisedForm
import Canon.Lemmas.EmbeddedContact.WeightedCurve.UniqueLimit
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.LargeField.TimeShift
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugeZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# Limits of flow lines are unique

Flow lines for perturbations that tend to infinity converge to a holomorphic current. Gauge
transforms of them, at other times, converge to a translate of the same current.

## Main result

* `SeibergWitten.VortexSurface.IsReebPath.exists_eq_translate`
-/

open EmbeddedContact Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **Limits are unique**, up to translations. -/
theorem IsReebPath.exists_eq_translate {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
    (hP : IsReebPath P o α v) {r : ℕ → ℝ} {p m : Set Y →₀ ℕ} {𝒞 𝒞' : Set (ℝ × Y) →₀ ℕ}
    {y y' : ℕ → ℝ → MonopoleFloer.Field Y} (hys : ∀ n, IsSmoothFamily (y n))
    (hy : ∀ n, IsSameLine P (r n) (y' n) (y n)) (h : HasCurrentLimit P α v r y p m 𝒞)
    (h' : HasCurrentLimit P α v r y' p m 𝒞') : ∃ a, 𝒞' = translate a 𝒞 := by
  obtain ⟨c, τ, a, hτ, hB⟩ := h
  obtain ⟨c', τ', a', hτ', hB'⟩ := h'
  choose g hg s hgs using hy
  have hdir := SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) _ (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero
  have hn (y : Y) := dotProduct_direction_self (P.isLocalFrameOn 0) _ ((P.datum 0).field_ne_zero y)
  have h0 := hP.isReebFrame
  have h1 (r : ℝ) : gaugeField (P.datum r).isLocalFrameOn (P.datum r).field =
      gaugeField (P.isLocalFrameOn 0) (P.datum 0).field := by
    obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.exists_eq
    rfl
  let z (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((y n t).1, (√(r n))⁻¹ • (y n t).2)
  let z' (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((y' n t).1, (√(r n))⁻¹ • (y' n t).2)
  have hz (n : ℕ) : IsSmoothFamily (z n) := ⟨(hys n).1,
    (contDiff_const_smul (√(r n))⁻¹).contMDiff.comp (hys n).2⟩
  have hz' (n : ℕ) : z' n = fun t =>
      gaugeField (P.isLocalFrameOn 0) (P.datum 0).field (g n) (z n (t + s n)) := by
    funext t
    simp only [z', hgs, h1]
    exact Prod.ext rfl (funext fun y => (spinorSMul_smul _ _ _ _).symm)
  have hτs (n : ℕ) (q : ℝ × Y) : τ' n q = τ n (raise (s n) q) := by
    have h2 := isWindingForm_gaugeField hn (hg n) hdir h0.contMDiff (hz n) (hτ n).1
    have h3 := h2.comp_raise (s n)
    rw [← hz' n] at h3
    exact IsSameOn.eq_of_isWindingForm (U := univ) ⟨isOpen_univ, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩ hdir hn h0.contMDiff h0.dotProduct_self (hτ' n).1 h3 (mem_univ _)
  have hZ (n : ℕ) : smallSet (P.isLocalFrameOn 0) (P.datum 0).field v (z' n) =
      raise (-s n) '' smallSet (P.isLocalFrameOn 0) (P.datum 0).field v (z n) := by
    rw [hz' n, smallSet_gaugeField hn (hg n)]
    ext q
    rw [mem_image_raise_iff, neg_neg]
    rfl
  have h2 := hB.image_raise fun n => -s n
  rw [← funext hZ] at h2
  refine (h2.congr_count fun n D hD hDZ => ?_).exists_eq_translate h0.isContactForm
    (isTamedStructure_leftMul h0) (P.isLocalFrameOn 0) (fun n => (hτ' n).2.1) hB'
  have h3 := ((hτ n).2.2.comp_raise (s n)).eq_integral D hD fun z hz h => hDZ z hz (by
    rw [hZ n, mem_image_raise_iff, neg_neg]
    exact h)
  have h4 := (hτ' n).2.2.eq_integral D hD hDZ
  simp only [hτs] at h4
  simpa using h4.trans h3.symm

end SeibergWitten.VortexSurface

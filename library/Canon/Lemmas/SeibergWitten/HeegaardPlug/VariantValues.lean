/-
The values of reducible monopoles for all variants of the field of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentValues
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle

/-!
# The values of reducible monopoles

Let the first Chern class be torsion. The field of a plug may be changed on the handles. For large
multiples of the changed fields, reducible monopoles have large values. The bound is the same for
all of them: it depends on the field of the plug off the handles only.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.reducibleValue F A`: the factor in this bound.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.integral_density_le`: the one-form along the field
  of a variant of the plug.
* `SeibergWitten.HeegaardPlug.IsMildPath.eventually_reducibleValue_le`: the values of reducible
  monopoles.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

namespace PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}

/-- The values of reducible monopoles are at least this number times `r ^ 2`, for large multiples
`r` of the field of a plug and of its variants, which differ from it on the set `A` only. It is one
sixteenth of the integral of the one-form along the field off this set. -/
def reducibleValue (F : PlugField o ι a b c thin T L) (A : Set M) : ℝ :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  let κ := ∫ x in Aᶜ, F.density x ∂frameVolume F.frame
  if 0 < κ then κ / 16 else 1

theorem reducibleValue_pos (F : PlugField o ι a b c thin T L) (A : Set M) :
    0 < F.reducibleValue A := by
  dsimp only [reducibleValue]
  split_ifs <;> positivity

namespace IsVariant

variable {F : PlugField o ι a b c thin T L} {A : Set M} {G : ExactField o}
  (h : F.IsVariant A G E μ)
include h

/-- Off the set `A` the one-form has the same value on the field as that of the plug. -/
theorem density_eq {x : M} (hx : x ∉ A) : G.density x = F.density x := by
  simp only [ExactField.density_eq_dotProduct, h.field_eq hx, h.form_eq x hx, h.frame_eq x hx]

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The integral of the one-form along the field** of a variant is at least that of the plug off
the set `A`. -/
theorem integral_density_le : ∫ x in Aᶜ, F.density x ∂frameVolume F.frame ≤
    ∫ x, G.density x ∂frameVolume G.frame := by
  have := isFiniteMeasure_frameVolume F.isFrame
  have := isFiniteMeasure_frameVolume G.isFrame
  have hA := h.isClosed.isOpen_compl.measurableSet
  have hc : Continuous G.density := by
    simp only [funext G.density_eq_dotProduct]
    exact G.contMDiff_form.continuous.dotProduct G.contMDiff.continuous
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Aᶜ)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ h.hasMildZeros.density_nonneg))
  rw [← integral_indicator hA, ← integral_indicator hA,
    integral_frameVolume_eq_integral_frameRatio_smul F.isFrame G.isFrame]
  congr 1
  funext x
  by_cases hx : x ∈ Aᶜ
  · have h1 : frameMatrix F.isFrame G.frame x = 1 :=
      (Matrix.ext fun i j => congrArg (F.isFrame.coeff j x) (h.frame_eq x hx i)).trans
        (frameMatrix_self F.isFrame x)
    rw [indicator_of_mem hx, indicator_of_mem hx, frameRatio, h1, Matrix.det_one, abs_one, inv_one,
      one_smul, h.density_eq hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

/-- Off the set `A` the integral of the one-form of the plug along the field is positive. -/
theorem setIntegral_density_pos : 0 < ∫ x in Aᶜ, F.density x ∂frameVolume F.frame := by
  have := isFiniteMeasure_frameVolume F.isFrame
  have := isOpenPosMeasure_frameVolume F.isFrame
  have hA := h.isClosed.isOpen_compl
  have hc : Continuous F.density := by
    simp only [funext F.density_eq_dotProduct]
    exact F.contMDiff_form.continuous.dotProduct F.contMDiff.continuous
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hA.measurableSet).2 (ae_of_all _ fun x hx =>
      h.density_eq hx ▸ h.hasMildZeros.density_nonneg x))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn]
  refine (hc.isOpen_support.inter hA).measure_pos _ ⟨F.short (0, 0), ?_, ?_⟩
  all_goals
    have h1 : F.short (0, 0) ∈ F.middle :=
      .inr ⟨(0, 0), by simpa using (half_pos F.short.radius_pos).le, rfl⟩
    have h2 : F.short (0, 0) ∉ A := fun h2 => disjoint_left.1 h.disjoint h2 h1
  · rw [Function.mem_support, ← h.density_eq h2]
    refine (h.hasMildZeros.density_pos _ fun h3 => ?_).ne'
    have h4 := (h.eventually_eq h1).self_of_nhds.2.2.2
    simp [h3] at h4
  · exact h2

end IsVariant

end PlugField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **Reducible monopoles have large values**, for large multiples of the fields of a path of
variants of the plug, with the same bound for all paths. -/
theorem IsMildPath.eventually_reducibleValue_le {F : PlugField o ι a b c thin T L} {A : Set M}
    {G : ℝ → ExactField o} (hG : IsMildPath G) {E μ : ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) :
    ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (P : DataPath M) t,
      P.frame t = (fun k x => -(G s).frame k x) → P.direction = n →
      HasFlatConnection (P.isLocalFrameOn t) (P.datum t).field →
      ∀ h : IsTame (P.datum t).isLocalFrameOn (P.datum t).field fun _ => (r • (G s).field, 0),
      ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (fun _ => (r • (G s).field, 0)) x → x.2 = 0 →
          F.reducibleValue A * r ^ 2 ≤ ((P.datum t).perturb h).value x 0 := by
  borelize M
  have hκ := (hv 0 ⟨le_rfl, zero_le_one⟩).setIntegral_density_pos
  rw [show F.reducibleValue A = _ / 16 from if_pos hκ]
  exact hG.eventually_le_value_of_spinor_eq_zero hn hn0 hκ fun s hs => (hv s hs).integral_density_le

end SeibergWitten.HeegaardPlug

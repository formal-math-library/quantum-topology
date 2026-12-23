/-
Isometric parts of holomorphic curves as charts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartValues
import Canon.Lemmas.SeibergWitten.VortexSurface.IsometricSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.StripFrames

/-!
# Charts on isometric parts

The linearised equation of a holomorphic curve has coordinates on each part of the curve. Where the
part is isometric the coordinates have the bound four, and the frame of the values can be given
before.

## Main result

* `SeibergWitten.VortexSurface.IsIsometricSheet.exists_isCurveChart`
-/

open Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {K c : ℝ} {U V : Set ℂ} {F : ℂ → ℝ × Y} {E k k' k₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- The fields of the values matter on the chart only. -/
private theorem isCurveChart_congr (h : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hk : ∀ z ∈ U, k₁ z = k' z) : IsCurveChart he u v σ P B d foot K U F k k₁ A A' C where
  exists_field g hg := by
    obtain ⟨η, w, h1, h2, h3, h4, h5, h6⟩ := h.exists_field g hg
    exact ⟨η, w, h1, h2, h3, h4, fun z hz => (hk z hz).symm ▸ h5 z hz, h6⟩
  curveOperator_eq η hη hηs hηv g z hz hg h' :=
    (hk z hz).symm ▸ h.curveOperator_eq η hη hηs hηv g z hz hg h'
  exists_function w hw hc Q hQ hQU h' := by
    obtain ⟨f, hf, h1⟩ := h.exists_function w hw hc Q hQ hQU h'
    exact ⟨f, hf, fun z hz => (hk z hz).symm ▸ h1 z hz⟩
  exists_conormal f hf := by
    obtain ⟨w, h1, h2, h3, h4⟩ := h.exists_conormal f hf
    exact ⟨w, h1, h2, fun z hz => (hk z hz).symm ▸ h3 z hz, h4⟩
  curveIntegral_le φ hφ Q hQ hQU h' g hg :=
    h.curveIntegral_le φ hφ Q hQ hQU h' g (hg.imp_right fun h1 z hz => hk z hz ▸ h1 z hz)

/-- **An isometric part of a surface** has coordinates with the bound four, for the given fields of
values. -/
theorem IsIsometricSheet.exists_isCurveChart [T2Space Y] [CompactSpace Y] {a : ℂ}
    (hF : IsIsometricSheet e c V F fun z => (E z).comp (.mul ℝ ℂ a)) (hc : c ∈ Icc (1 / 2) 1)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hp : ∀ z ∈ V, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0)
    (h : IsSurfaceChart he v K U F E A A' C) (hK : 1 ≤ K) (ha : a ≠ 0) (hV : V ⊆ U)
    (hk' : ∀ z ∈ V, ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
        h * k' z b = -(imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z b))) :
    ∃ A A' C, IsCurveChart he u v σ P B d foot 4 V F
      (fun z => ((derivMap e σ (F z)).comp (E z)).comp (.mul ℝ ℂ a))
      (fun z => (k' z).comp (.mul ℝ ℂ a)) A A' C := by
  have hc0 : 0 < c := one_half_pos.trans_le hc.1
  obtain ⟨k₀, hk, hk₀⟩ := (h.mono hF.isOpen hV le_rfl).exists_isCurveChart hS.contMDiff_field
    hS.field_ne_zero hS.contMDiff hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK hp
  have h1 := hk.comp_mul (by positivity) hF.isOpen (m := fun _ => -1) contDiffOn_const le_rfl
    (fun z _ => by simp) (D := fun z => -A z) (D' := fun z => -A' z) (Q := fun z => -C z)
    fun z _ b => by simp
  have h2 := isCurveChart_congr (k₁ := k') h1 fun z hz => by
    obtain ⟨w, w', h3, -, h4, -⟩ := hF.exists_tangent z hz
    have hw : w ≠ 0 := norm_pos_iff.1 (h4 ▸ hc0)
    refine ContinuousLinearMap.ext fun b => mul_left_cancel₀ hw ((hk' z hz b w h3).trans ?_)
    simp [← hk₀ z hz b w h3]
  have h3 := h2.comp_const (M := max ‖a‖ ‖a‖⁻¹) (by positivity) ha
    ⟨le_max_left _ _, le_max_right _ _⟩
    (A₁ := fun z => .comp (.mul ℝ ℂ a⁻¹) (.comp (-A z) (.mul ℝ ℂ a)))
    (A₁' := fun z => .comp (.mul ℝ ℂ a⁻¹) (.comp (-A' z) (.mul ℝ ℂ a)))
    (C₁ := fun z => .comp (.mul ℝ ℂ a⁻¹) (.comp (-C z) (.mul ℝ ℂ a))) fun z _ b => by simp [ha]
  exact ⟨_, _, _, hF.isCurveChart hc hS hp h3 subset_rfl fun z hz b h hh => hk' z hz (a * b) h hh⟩

end SeibergWitten.VortexSurface

/-
Vortices along a holomorphic curve in the frames to which an isometry carries them.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedNormalFields
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexEquations

/-!
# Carried vortices

An isometry carries a holomorphic curve from one frame of a three-manifold to another one. The
vortices along the carried curve are the carried ones. So pairs near the vortices along a curve are
carried to pairs near those along the carried curve.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.vortexForm_eq`: the connection of the vortices.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.isNear`: **pairs near vortices.**
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y} {κ : ℝ} {f : ℂ → ℝ}

/-- **The vortices along a carried curve** have the carried connection. -/
theorem vortexForm_eq (hT : T.Carries he u he' u') (hf : IsProfile κ f) {v : ℝ → Y → Fin 3 → ℝ}
    {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : IsCurveSetting he u v Ω σ P B d foot R) (ρ : ℝ) :
    vortexForm he' u' (fun t y => T.matrix y *ᵥ v t (T.map y)) f ρ (T.form P) (T.spinor σ) =
      T.form (vortexForm he u v f ρ P σ) := by
  have hσ := h.isNormalSection.contMDiff
  have h1 := contMDiff_profile (ρ := ρ) hf
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
    (fun y => dotProduct_direction_self he u (h.field_ne_zero y)) h.contMDiff h.dotProduct_self hσ
    h.isNormalSection.imQ_mul
  funext t y
  have h2 := hT.pathGradient_comp (f := fun s z => f (ρ * ‖σ s z‖ : ℝ))
    (h1.mdifferentiableAt (x := (t, T.map y)) (by simp))
  have h3 (s : ℝ) (z : Y) : ‖T.spinor σ s z‖ = ‖σ s (T.map z)‖ := hT.norm_turn z _
  simp only [vortexForm, h3, hT.pathDirac_eq hσ]
  rw [h2, ← rotQ_imQ, ← rotQ_mul (hT.mul_transpose y) (hT.det_eq_one y), spinor,
    ← hT.turn_mul_direction, hT.turn_mul_star_turn, form, form, vortexForm, rotQ_sub, rotQ_add,
    rotQ_smul, two_mul, two_mul (_ * _), rotQ_add]
  abel

variable [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {X : WideCurve Y g}

/-- **Pairs near the vortices along a curve** are carried to pairs near those along the carried
curve. -/
theorem isNear {K κ' A r ℓ α β k : ℝ} {p q q' : Fin g → Bool → ℝ} (hT : T.Carries he u he' u')
    (hf : IsProfile κ f) (hX : X.IsWide he u K κ' A r ℓ α β k p q q') {δ ρ : ℝ}
    {a φ : ℝ → Y → ℍ[ℝ]} (h : X.IsNear he u κ f δ ρ a φ) :
    (T.curve X).IsNear he' u' κ f δ ρ (T.form a) (T.spinor φ) where
  contMDiff_form := by
    have h1 := (contMDiff_turnSpinor hT.contMDiff_matrix (contMDiff_const (c := 1))).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    have h2 := h.contMDiff_form.comp (contMDiff_fst.prodMk (T.map.contMDiff.comp contMDiff_snd))
    exact ((h1.clm_apply h2).add ((imQCLM.contMDiff.comp hT.contMDiff_base).comp
      contMDiff_snd)).congr fun p => congrArg (· + _) (mul_one _).symm
  contMDiff_spinor := hT.contMDiff_spinor h.contMDiff_spinor
  norm_sub_le p hp := by
    obtain ⟨h1, h2⟩ := h.norm_sub_le (T.point p) hp
    have h3 : strengthForm e' (T.curve X).v (T.curve X).μ p.1 p.2 =
        rotQ (T.matrix p.2) (strengthForm e X.v X.μ p.1 (T.map p.2)) := by
      rw [strengthForm, strengthForm, rotQ_mul (hT.mul_transpose p.2) (hT.det_eq_one p.2), rotQ_imQ,
        ← hT.pathGradient_comp]
      · rfl
      · obtain ⟨m, hm, h4⟩ := hX.exists_le_strength
        exact (Real.differentiableAt_log (hm.trans_le (h4 _ _)).ne').comp_mdifferentiableAt
          (f := fun p : ℝ × Y => X.μ p.1 p.2) (hX.strength.contMDiff.mdifferentiableAt (by simp))
    have h4 : vortexSpinor κ f ρ (T.curve X).σ (T.curve X).B p.1 p.2 =
        T.turn p.2 (vortexSpinor κ f ρ X.σ X.B p.1 (T.map p.2)) := by
      have h5 : ‖(T.curve X).σ p.1 p.2‖ = ‖X.σ p.1 (T.map p.2)‖ := hT.norm_turn p.2 _
      rw [vortexSpinor, vortexSpinor, h5, map_add, map_smul, map_smul]
      rfl
    constructor
    · refine (congrArg norm ?_).trans_le ((norm_rotQ (hT.mul_transpose p.2) _).trans_le h1)
      have h5 : vortexForm he' u' (T.curve X).v f ρ (T.curve X).P (T.curve X).σ =
        T.form (vortexForm he u X.v f ρ X.P X.σ) := hT.vortexForm_eq hf hX.isCurveSetting ρ
      rw [h3, h5, form, form, rotQ_sub, rotQ_add, point]
      abel
    · refine (congrArg norm ?_).trans_le ((hT.norm_turn p.2 _).trans_le h2)
      rw [h4, map_sub, map_smul]
      rfl

end SeibergWitten.VortexSurface.FrameTurn.Carries

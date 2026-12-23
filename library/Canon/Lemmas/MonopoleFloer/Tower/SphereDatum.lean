/-
A perturbation with a single reducible zero on the round three-sphere.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.QuadraticPerturbation
import Canon.Lemmas.MonopoleFloer.Reducible.SimpleSpectrum
import Canon.Lemmas.MonopoleFloer.Tower.Basic
import Canon.Lemmas.MonopoleFloer.Tower.PositiveScalar
import Canon.Lemmas.MonopoleFloer.Tower.SmallPerturbation
import Canon.Lemmas.MonopoleFloer.Tower.Sphere

/-!
# Perturbations with a single reducible zero

On a closed three-manifold of positive scalar curvature whose flat connections differ by exact forms
a generic small perturbation that is quadratic in the spinor leaves one zero of the gradient up to
gauge, and makes the spectrum of its Dirac operator simple.  The round three-sphere is an example.

## Main results

* `MonopoleFloer.exists_hasOneZero`: positive scalar curvature.
* `MonopoleFloer.exists_hasOneZero_sphere`: the round three-sphere.
-/

open scoped Manifold ContDiff
open Set Manifold Metric

noncomputable section

namespace MonopoleFloer

/-- **Positive scalar curvature.**  If flat connections exist and differ by exact forms, some
perturbation has a single zero up to gauge. -/
theorem exists_hasOneZero {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hs : ∀ x, 0 < SeibergWitten.quarterScalar he x) {a : Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (ha0 : starCurvature he u a = 0)
    (hab : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → starCurvature he u b = 0 →
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ b = fun y k => a y k - 2 * frameDeriv e k f y) :
    ∃ q, HasOneZero he u q a := by
  obtain ⟨Q, hQ0, hQ⟩ := exists_quadratic_tameFamily (he := he) hu hu0
  have h0 : FurtherProofs.MonopoleKnot.exactPerturbation he 0 = 0 := exactPerturbation_zero
  obtain ⟨G, -, hG, hGs⟩ := exists_isGδ_hasSimpleSpectrum hu hu0
    (h0 ▸ FurtherProofs.MonopoleKnot.isTame_exactPerturbation contMDiff_const) ha
    fun φ η => hQ a φ η ha
  obtain ⟨r, hr, hrQ⟩ := exists_forall_spinor_eq_zero hu hu0 Q hQ0
    (fun x hx => spinor_eq_zero_of_quarterScalar_pos hu hu0 hs hx) hab
    fun φ hφ => eq_zero_of_quarterScalar_pos hu hu0 hs ha ha0 hφ
  obtain ⟨ε, hεr, hε⟩ := hG.exists_mem_open isOpen_ball ⟨0, mem_ball_self hr⟩
  exact ⟨Q.map ε, hu, hu0, Q.isTame ε, hQ0 ε, ha, ha0, hab, by simpa using hGs ε hεr,
    hrQ ε (mem_ball_zero_iff.1 hε)⟩

/-- **The round three-sphere** has a perturbation with a single zero up to gauge. -/
theorem exists_hasOneZero_sphere :
    ∃ q a, HasOneZero isLocalFrameOn_quatFrame
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => quatFrame p (EuclideanSpace.single 0 1))
      q a := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  obtain ⟨a, ha, ha0⟩ := exists_starCurvature_sphere_eq_zero
  obtain ⟨q, h⟩ := exists_hasOneZero (contMDiff_quatFrame _)
    (fun p h => by simpa using (quatFrame p).injective (h.trans (map_zero _).symm))
    quarterScalar_sphere_pos ha ha0 fun b hb hb0 => exists_eq_sub_frameDeriv_sphere ha hb ha0 hb0
  exact ⟨q, a, h⟩

end MonopoleFloer

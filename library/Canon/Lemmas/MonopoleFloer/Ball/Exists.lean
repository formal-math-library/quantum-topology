/-
Generic sections over a ball in the cylinder exist.
-/
import Canon.Lemmas.MonopoleFloer.Ball.PullBack
import Canon.Lemmas.MonopoleFloer.Ball.Transport
import Canon.Lemmas.MonopoleFloer.PathSections.Transverse

/-!
# Generic sections over a ball exist

Over a compact piece of the cylinder which contracts to a point the spinors can be carried to the
point by parallel transport.  This gives enough sections of the line bundle of the point to find one
whose pull-backs to all moduli spaces are transverse to zero.

## Main result

* `MonopoleFloer.exists_isGenericOver`: the generic sections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open SeibergWitten (contMDiff_direction direction_sq_add_sq_add_sq)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q)
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {f : Option (Fin 3) → (x : X) → TangentSpace I x} {j : X → ℝ × Y}
  (hj : IsPiece e f j)
  (hX : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ pathsOver j) {x : X}

include hu hu0 hq hj

omit [ConnectedSpace Y] [CompactSpace X] in
/-- The restriction of a smooth path is smooth. -/
theorem IsPiece.contMDiff_restrict_pathField {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) :
    ContMDiff I 𝓘(ℝ, Option (Fin 3) → ℝ) ∞ ((pathField he u q γ).restrict f j).1 ∧
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((pathField he u q γ).restrict f j).2.2 := by
  refine ⟨contMDiff_pi_space.2 fun i => ?_, ?_⟩
  · cases i with
    | none => exact contMDiff_const
    | some k => exact (contMDiff_pi_space.1 hγ.1.1 k).comp hj.contMDiff
  · have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ((pathField he u q γ).fields (j x).1).2 (j x).2 :=
      (((contDiff_radialSolution (contDiff_rate_family hu hu0 hq hγ.1 hγ.2)).contMDiff.comp
        contMDiff_fst).smul hγ.1.2).comp hj.contMDiff
    exact (((pathField he u q γ).normOver f j)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h1

include ha hX

/-- **There are generic sections over the ball**, if it contracts to its centre. -/
theorem exists_isGenericOver {c : ℝ × X → X} (hc : ContMDiff (𝓘(ℝ).prod I) I ∞ c)
    (h0 : ∀ y, c (0, y) = x) (h1 : ∀ y, c (1, y) = y) : ∃ s, IsGenericOver he u q f j x s := by
  obtain ⟨L, hL, hLc⟩ := exists_surjective_transport hj.isLocalFrameOn hc
    ((contMDiff_direction he u hu hu0).comp (contMDiff_snd.comp hj.contMDiff)) h0 h1
    fun y => direction_sq_add_sq_add_sq he u (hu0 (j y).2)
  obtain ⟨κ, -, hκ⟩ := exists_isTransverseFunction (P := C(X × Fin 4, ℂ) →L[ℂ] ℂ) hu hu0 hq ha
    (S := fun _ => 0) (L := fun γ => L ((pathField he u q γ).restrict f j))
    (fun κ => by simpa using hj.isPathSection hu hu0 hq (hL κ)) hX one_pos
  refine ⟨fun c => L c κ, hL κ, fun a b γ hγ => ?_⟩
  have h3 := hκ a b γ hγ (hLc _ (hj.contMDiff_restrict_pathField hu hu0 hq hγ.1) fun h => ?_)
  · simpa using h3
  · obtain ⟨y, hy⟩ := hX a b γ hγ
    exact smul_ne_zero (inv_ne_zero ((hj.normOver_pathField_ne_zero_iff hu hu0 hq hγ.1).2 ⟨y, hy⟩))
      (smul_ne_zero (Real.exp_pos _).ne' hy) (congrFun h y)

end MonopoleFloer

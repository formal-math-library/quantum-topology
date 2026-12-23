/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.SquareCompress
import Canon.Lemmas.Skein.StatedInsertion

/-!
# Shrinking ball and half-disc charts into an open set

An oriented coordinate ball `φ : ℝ³ → M` is controlled only on the standard ball, and an oriented
half-disc chart `ψ` of a surface only on the standard half-disc.  When the image of the standard
part lies in an open set `U`, the chart can be changed outside the standard part so that all its
values lie in `U`: compose it with a compression of the model onto a slightly larger cube.  A
picture of a skein relation that lies off a wall is in this way carried by a chart whose whole
range lies off the wall.

## Main definitions

* `Skein.halfSquareCompress ε`: the compression of the half-plane into the open square of half-side
  `3 + ε`, the identity on the square of half-side `3`.

## Main results

* `Skein.IsOrientedBall.exists_eqOn_range_subset`: shrinking an oriented coordinate ball.
* `Skein.IsOrientedHalfDisc.exists_eqOn_range_subset`: shrinking an oriented half-disc chart.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

/-! ### Coordinate balls -/

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- An oriented coordinate ball can be changed outside the standard ball so that its range lies
in a given open set containing the image of the standard ball. -/
theorem IsOrientedBall.exists_eqOn_range_subset {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) {U : Set M} (hU : IsOpen U) (hsub : φ '' standardBall ⊆ U) :
    ∃ φ' : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ' ∧ EqOn φ' φ standardBall ∧
      range φ' ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := exists_centredCube_subset (hU.preimage hφ.1.continuous)
    fun x hx => hsub ⟨x, hx, rfl⟩
  refine ⟨fun x => φ (ballCompress δ x), ?_, fun x hx => ?_, ?_⟩
  · exact hφ.comp_of_preservesAt (contDiff_ballCompress δ) (preserves_ballCompress hδ)
      (fun x hx => ballCompress_of_mem_standardBall hδ hx) (g := id) contMDiff_id
      (V := univ) (injOn_id _) (fun y _ => Manifold.Orientation.preservesAt_id o y)
      fun x => mem_univ _
  · change φ (ballCompress δ x) = φ x
    rw [ballCompress_of_mem_standardBall hδ hx]
  · rintro _ ⟨x, rfl⟩
    exact hδU fun k => (abs_ballCompress_lt hδ x k).le

end Ball

/-! ### The compression of the half-plane onto a square -/

/-- The derivative of the compression of the plane has positive determinant. -/
theorem det_fderiv_squareCompress_pos {ε : ℝ} (hε : 0 < ε) (z : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (squareCompress ε) z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [HalfPlaneBoundary.det_eq, fderiv_squareCompress_apply, fderiv_squareCompress_apply,
    fderiv_squareCompress_apply, fderiv_squareCompress_apply]
  have h0 := deriv_compressLine_pos hε (z 0)
  have h1 := deriv_compressLine_pos hε (z 1)
  simpa using mul_pos h0 h1

/-- The compression of the line is strictly increasing. -/
theorem strictMono_compressLine {ε : ℝ} (hε : 0 < ε) : StrictMono (compressLine ε) :=
  strictMono_of_deriv_pos (deriv_compressLine_pos hε)

/-- The compression of the half-plane into the square of half-side `3 + ε`: the map
`(x₀, x₁) ↦ (s x₀, s x₁)`, for a smooth increasing function `s` which is the identity on
`[-3, 3]` and has its values in `(-3 - ε, 3 + ε)`.  For `ε ≤ 0` it is the identity. -/
noncomputable def halfSquareCompress (ε : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  if hε : 0 < ε then
    ⟨squareCompress ε x.1, by
      rw [squareCompress_apply]
      have h0 : compressLine ε 0 = 0 := compressLine_of_abs_le hε (by norm_num)
      have h := (strictMono_compressLine hε).monotone x.2
      rwa [h0] at h⟩
  else x

/-- The coordinates of the image of a point under the compression of the half-plane. -/
theorem halfSquareCompress_val {ε : ℝ} (hε : 0 < ε) (x : EuclideanHalfSpace 2) (k : Fin 2) :
    (halfSquareCompress ε x).val k = compressLine ε (x.val k) := by
  rw [halfSquareCompress, dif_pos hε]
  rfl

/-- Read through the model, the compression of the half-plane is the compression of the
plane. -/
theorem model_halfSquareCompress {ε : ℝ} (hε : 0 < ε) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (halfSquareCompress ε ((𝓡∂ 2).symm y)) = squareCompress ε y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv, halfSquareCompress, dif_pos hε]
  rfl

/-- The compression of the half-plane is continuous. -/
theorem continuous_halfSquareCompress {ε : ℝ} (hε : 0 < ε) :
    Continuous (halfSquareCompress ε) := by
  have h : halfSquareCompress ε = fun x : EuclideanHalfSpace 2 =>
      (⟨squareCompress ε x.1, by
        rw [squareCompress_apply]
        have h0 : compressLine ε 0 = 0 := compressLine_of_abs_le hε (by norm_num)
        have h := (strictMono_compressLine hε).monotone x.2
        rwa [h0] at h⟩ : EuclideanHalfSpace 2) := by
    funext x
    rw [halfSquareCompress, dif_pos hε]
  rw [h]
  exact ((contDiff_squareCompress ε).continuous.comp continuous_subtype_val).subtype_mk _

/-- The compression of the half-plane is smooth. -/
theorem contMDiff_halfSquareCompress {ε : ℝ} (hε : 0 < ε) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (halfSquareCompress ε) := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact (contDiff_squareCompress ε).contDiffOn.congr fun y hy => model_halfSquareCompress hε hy

/-- The compression of the half-plane preserves the standard orientation. -/
theorem preserves_halfSquareCompress {ε : ℝ} (hε : 0 < ε) :
    halfPlaneOrientation.Preserves halfPlaneOrientation (halfSquareCompress ε) :=
  (Manifold.Orientation.preserves_ofModel_iff _ (continuous_halfSquareCompress hε)
    ((contDiff_squareCompress ε).differentiable (by simp))
    fun _ hy => model_halfSquareCompress hε hy).2
    fun _ => det_fderiv_squareCompress_pos hε _

/-- The compression of the half-plane fixes the standard half-disc. -/
theorem halfSquareCompress_of_mem {ε : ℝ} (hε : 0 < ε) {x : EuclideanHalfSpace 2}
    (hx : x ∈ standardHalfDisc) : halfSquareCompress ε x = x := by
  have key : ∀ k, (halfSquareCompress ε x).val k = x.val k := fun k => by
    rw [halfSquareCompress_val hε]
    exact compressLine_of_abs_le hε (hx k)
  exact PuncturedHalfPlane.ext_val (key 0) (key 1)

/-- The compression of the half-plane takes its values in the open square of half-side
`3 + ε`. -/
theorem abs_halfSquareCompress_lt {ε : ℝ} (hε : 0 < ε) (x : EuclideanHalfSpace 2) (k : Fin 2) :
    |(halfSquareCompress ε x).val k| < 3 + ε := by
  rw [halfSquareCompress_val hε]
  exact abs_compressLine_lt hε _

/-- The compression of the half-plane sends exactly the boundary points to boundary points. -/
theorem halfSquareCompress_val_zero_eq_zero_iff {ε : ℝ} (hε : 0 < ε) (x : EuclideanHalfSpace 2) :
    (halfSquareCompress ε x).val 0 = 0 ↔ x.val 0 = 0 := by
  have h0 : compressLine ε 0 = 0 := compressLine_of_abs_le hε (by norm_num)
  rw [halfSquareCompress_val hε]
  constructor
  · intro h
    exact (strictMono_compressLine hε).injective (h.trans h0.symm)
  · intro h
    rw [h, h0]

/-- The half-squares of the half-plane are compact. -/
theorem isCompact_halfSquare (r : ℝ) :
    IsCompact {x : EuclideanHalfSpace 2 | ∀ k, |x.val k| ≤ r} := by
  have hcl : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
    Topology.IsClosedEmbedding.subtypeVal
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous)
  have hK : IsCompact {z : EuclideanSpace ℝ (Fin 2) | ∀ k, |z k| ≤ r} := by
    have h1 : IsCompact (Set.pi univ fun _ : Fin 2 => Icc (-r) r) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have h2 := h1.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
    have e : {z : EuclideanSpace ℝ (Fin 2) | ∀ k, |z k| ≤ r} =
        WithLp.toLp 2 '' Set.pi univ fun _ : Fin 2 => Icc (-r) r := by
      ext z
      constructor
      · intro h
        exact ⟨z.ofLp, fun k _ => abs_le.1 (h k), rfl⟩
      · rintro ⟨w, hw, rfl⟩ k
        exact abs_le.2 (hw k (mem_univ k))
    rw [e]
    exact h2
  exact hcl.isCompact_preimage hK

/-- An open set of the half-plane containing the standard half-disc contains a larger
half-square. -/
theorem exists_halfSquare_subset {T : Set (EuclideanHalfSpace 2)} (hT : IsOpen T)
    (h : standardHalfDisc ⊆ T) :
    ∃ δ : ℝ, 0 < δ ∧ {x : EuclideanHalfSpace 2 | ∀ k, |x.val k| ≤ 3 + δ} ⊆ T := by
  set C : Set (EuclideanHalfSpace 2) := {x | ∀ k, |x.val k| ≤ 4} \ T with hC
  have hCc : IsCompact C := (isCompact_halfSquare 4).diff hT
  set m : EuclideanHalfSpace 2 → ℝ := fun x => max |x.val 0| |x.val 1| with hm
  have hmc : Continuous m := by
    have h0 : Continuous fun x : EuclideanHalfSpace 2 => x.val 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
    have h1 : Continuous fun x : EuclideanHalfSpace 2 => x.val 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    exact h0.abs.max h1.abs
  have hle : ∀ (x : EuclideanHalfSpace 2) (r : ℝ), m x ≤ r → ∀ k, |x.val k| ≤ r := by
    intro x r hx k
    fin_cases k
    · exact (le_max_left _ _).trans hx
    · exact (le_max_right _ _).trans hx
  rcases C.eq_empty_or_nonempty with hem | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_contra hxT
    have hxC : x ∈ C := ⟨fun k => (hx k).trans (by norm_num), hxT⟩
    rw [hem] at hxC
    exact hxC
  · obtain ⟨x₀, hx₀, hmin⟩ := hCc.exists_isMinOn hne hmc.continuousOn
    have h3 : 3 < m x₀ := by
      by_contra hcon
      exact hx₀.2 (h (hle x₀ 3 (not_lt.1 hcon)))
    refine ⟨min 1 ((m x₀ - 3) / 2), lt_min one_pos (by linarith), fun x hx => ?_⟩
    by_contra hxT
    have hxC : x ∈ C :=
      ⟨fun k => (hx k).trans (by linarith [min_le_left (1 : ℝ) ((m x₀ - 3) / 2)]), hxT⟩
    have h1 : m x₀ ≤ m x := hmin hxC
    have h2 : m x ≤ 3 + min 1 ((m x₀ - 3) / 2) := max_le (hx 0) (hx 1)
    linarith [min_le_right (1 : ℝ) ((m x₀ - 3) / 2)]

/-! ### Half-disc charts -/

section HalfDisc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- An oriented half-disc chart can be changed outside the standard half-disc so that its range
lies in a given open set containing the image of the standard half-disc. -/
theorem IsOrientedHalfDisc.exists_eqOn_range_subset {ψ : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) {U : Set S} (hU : IsOpen U)
    (hsub : ψ '' standardHalfDisc ⊆ U) :
    ∃ ψ' : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ' ∧ EqOn ψ' ψ standardHalfDisc ∧
      range ψ' ⊆ U := by
  obtain ⟨hψs, hψo, hψi, hψb⟩ := hψ
  obtain ⟨δ, hδ, hδU⟩ := exists_halfSquare_subset (hU.preimage hψs.continuous)
    fun x hx => hsub ⟨x, hx, rfl⟩
  have hcs := contMDiff_halfSquareCompress hδ
  refine ⟨fun x => ψ (halfSquareCompress δ x), ⟨hψs.comp hcs, fun x => ?_, fun x hx y hy hxy => ?_,
    fun x => ?_⟩, fun x hx => ?_, ?_⟩
  · exact (hψo (halfSquareCompress δ x)).comp (preserves_halfSquareCompress hδ x)
      (hψs.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))
  · simp only [halfSquareCompress_of_mem hδ hx, halfSquareCompress_of_mem hδ hy] at hxy
    exact hψi hx hy hxy
  · rw [hψb, halfSquareCompress_val_zero_eq_zero_iff hδ]
  · change ψ (halfSquareCompress δ x) = ψ x
    rw [halfSquareCompress_of_mem hδ hx]
  · rintro _ ⟨x, rfl⟩
    exact hδU fun k => (abs_halfSquareCompress_lt hδ x k).le

end HalfDisc

end Skein

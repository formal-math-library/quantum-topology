/-
The relation of a trivial circle for links in a placed manifold.
-/
import Canon.Lemmas.Homfly.PlaneValue.Circle
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.LinkingSign.Spectator0
import Canon.Lemmas.SkeinStructure.PlacedSkein.Cores
import Canon.Lemmas.SkeinStructure.PlacedSkein.Squeeze

/-!
# The circle relation in a placed manifold

A link over a plane region with a trivial circle in a cube is given by thin bands of the link
without the circle and by the circle of a smaller cube in the manifold.  So the relation of a
trivial circle holds in the skein of the manifold.

## Main results

* `SkeinStructure.PlacedSkein.exists_smallBall`: the smaller cube.
* `SkeinStructure.PlacedSkein.ofClass_linkClass_circle`: the circle relation.
-/

open Set Function Homfly Homfly.Writhe Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}
  {R : Type*} [CommRing R]

/-- **A cube over the region contains the cube of a ball of the manifold** such that the standard
circle of the ball is the unit circle of the cube. -/
theorem exists_smallBall [FiniteDimensional ℝ E] [I.Boundaryless] (hj : IsPlacement F o j)
    (hF : thickening F ⊆ range j) {φ : R3 → R3} (hφ : IsChartIn (thickening F) φ) :
    ∃ ψ : R3 → M, IsOrientedBall o ψ ∧ j '' (ψ '' standardBall) ⊆ φ '' standardBall ∧
      ∀ i t, j (circleBand ψ i (t, 0)) = φ (circleCurve t) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => 2 / 3 * compressLine 1 t :=
    contDiff_const.mul (contDiff_compressLine 1)
  have hd (t : ℝ) : 0 < deriv (fun t : ℝ => 2 / 3 * compressLine 1 t) t := by
    rw [deriv_const_mul_field]
    exact mul_pos (by norm_num) (deriv_compressLine_pos one_pos t)
  have hmem (q : R3) : coordMap (fun t => 2 / 3 * compressLine 1 t) q ∈ standardBall := fun k => by
    have h := abs_compressLine_lt one_pos (q k)
    rw [coordMap_apply, abs_mul, abs_of_pos (by norm_num)]
    linarith
  obtain ⟨ψ, hψs, hψi, hψo, hψ⟩ := exists_placedChart hj hF hφ (contDiff_coordMap hs)
    (injective_coordMap (strictMono_of_deriv_pos hd).injective) (preserves_coordMap hs hd) hmem
  refine ⟨ψ, ⟨hψs, hψo, hψi.injOn⟩, ?_, fun i t => ?_⟩
  · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact ⟨_, hmem x, (hψ x).symm⟩
  · have h0 : |(0 : ℝ)| ≤ 3 := by simp
    have h1 (w : ℝ) (hw : |w| ≤ 1) : 2 / 3 * compressLine 1 ((3 / 2 + 0 / 2) * w) = w := by
      rw [compressLine_of_abs_le one_pos]
      · ring
      · rw [zero_div, add_zero, abs_mul, abs_of_pos (by norm_num)]
        linarith
    refine (hψ _).trans (congrArg φ ?_)
    rw [flatRing, coordMap_vec, h1 _ (Real.abs_cos_le_one _), h1 _ (Real.abs_sin_le_one _),
      compressLine_of_abs_le one_pos h0, mul_zero, circleCurve_eq]

/-- **The circle relation** for links in a placed manifold. -/
theorem ofClass_linkClass_circle [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    (v : Rˣ) {z δ : R} (hδ : δ * z = (↑v⁻¹ : R) - v) {φ : R3 → R3}
    (hφ : IsChartIn (thickening F) φ) {T T' : ClosedLink F} (h : ShowsPicture φ ∅ T.1)
    (h' : ShowsPicture φ trivialCircle T'.1) (ha : AgreeOff φ T.1 T'.1) :
    z • FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ T')) =
      ((↑v⁻¹ : R) - v) •
        FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ T)) := by
  obtain ⟨n, b, hb, hbT⟩ := exists_isBandsOf hj hF T
  obtain ⟨ψ, hψ, hball, hcirc⟩ := exists_smallBall hj hF hφ
  -- the framed points of the curves without the circle lie outside the cube
  have hout {q : R3 × R3 × R3} (hq : q ∈ T.1.points) : q.1 ∉ φ '' standardBall := fun hm => by
    have h1 : q ∈ T.1.points ∩ Prod.fst ⁻¹' (φ '' standardBall) := ⟨hq, hm⟩
    rw [h, empty_inter, image_empty] at h1
    exact h1
  have hpt (i t) : (level (fun i p => j (b i p)) 0 i t, deriv (level (fun i p => j (b i p)) 0 i) t,
      side (fun i p => j (b i p)) 0 i t) ∈ T.1.points :=
    hbT ▸ mem_points_closedCurves.2 ⟨i, t, 1, 1, 0, one_pos, one_pos, by simp⟩
  -- thin bands miss the smaller cube
  obtain ⟨w, hw, hw1, hwd⟩ := exists_pos_forall_disjoint_thinBand hb
    ((isCompact_standardBall.image hψ.1.continuous).isClosed) fun i s hm =>
      hout (hpt i s) (hball (mem_image_of_mem j hm))
  have hd := hwd w hw le_rfl
  have hc := hb.thinBand hw hw1
  have e : OrientedLinkClass.mk b hb = OrientedLinkClass.mk (thinBand w b) hc :=
    Quotient.sound (OrientedFramedLink.isotopic_thinBand hb hw hw1)
  have hO : IsBandFamily I (circleBand ψ) := by
    have e1 : circleBand ψ = fun _ : Fin 1 => fun p => ψ (tiltedBand 0 p) := by
      funext i p
      simp [circleBand, tiltedBand, flatRing]
    exact e1 ▸ SkeinModule.isBandFamily_comp_tiltedBand hψ 0
  have hcO : IsBandFamily I (Fin.append (thinBand w b) (circleBand ψ)) :=
    hc.append hO (hd.mono_left (bandSet_circleBand_subset ψ)).symm
  have hwr : placedWrithe j (Fin.append (thinBand w b) (circleBand ψ)) = T'.1.writhe := by
    rw [placedWrithe_circle hj hc hcO hψ hd, ← placedWrithe_eq hj e,
      placedWrithe_of_isBandsOf hj hb hbT, writhe_eq_of_trivialCircle hφ.1 h h' ha]
  -- the points of the bands and of the circle are those of the link with the circle
  have hthin (i t) : thinBand w b i (t, 0) = b i (t, 0) := by rw [thinBand_apply, mul_zero]
  have key (i t) : (j (Fin.append (thinBand w b) (circleBand ψ) i (t, 0)),
      deriv (fun t => j (Fin.append (thinBand w b) (circleBand ψ) i (t, 0))) t) ∈
        corePoints T'.1 := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, hthin]
      exact ⟨_, (ha.le ⟨hpt i t, hout (hpt i t)⟩).1, rfl⟩
    | right i =>
      simp only [Fin.append_right, hcirc]
      refine ⟨_, (h'.ge ⟨(circleCurve t, deriv circleCurve t, vertical),
        ⟨⟨2 * Real.pi * t, mem_univ _, 2 * Real.pi, 1, 0, by positivity, one_pos, by
          simp [circleCurve, deriv_circleCurve]⟩, circleCurve_mem t⟩, rfl⟩).1,
        Prod.ext rfl (fderiv_comp_deriv (l := φ) (f := circleCurve) t
          ((contMDiff_iff_contDiff.1 hφ.1.1).differentiable (by simp) _)
          (((Knot.unknot.contDiff 0).comp (contDiff_const.mul contDiff_id)).differentiable
            (by simp) t)).symm⟩
  rw [ofClass_linkClass_eq hj hF hE v z δ hcO (fun x => ⟨?_, ?_⟩) fun i => ⟨0, key i 0⟩,
    hwr, sub_self, zpow_zero, one_smul, FramedSkein.mk_circle hc hcO hψ hd, smul_smul, mul_comm, hδ,
    linkClass_mk hj hF hE hb hbT, e]
  · rfl
  · rintro ⟨q, hq, rfl⟩
    by_cases hm : q.1 ∈ φ '' standardBall
    · obtain ⟨_, ⟨⟨θ, -, a, y, d, -, -, rfl⟩, -⟩, rfl⟩ := h'.le ⟨hq, hm⟩
      refine ⟨Fin.natAdd n 0, θ / (2 * Real.pi), ?_⟩
      rw [Fin.append_right, hcirc, circleCurve, mul_div_cancel₀ θ Real.two_pi_pos.ne']
    · obtain ⟨i, t, a, y, d, -, -, rfl⟩ := mem_points_closedCurves.1 (hbT.ge (ha.ge ⟨hq, hm⟩).1)
      exact ⟨Fin.castAdd 1 i, t, by rw [Fin.append_left, hthin]; rfl⟩
  · rintro ⟨i, t, rfl⟩
    obtain ⟨q, hq, e⟩ := key i t
    exact ⟨q, hq, congrArg Prod.fst e⟩

end SkeinStructure.PlacedSkein

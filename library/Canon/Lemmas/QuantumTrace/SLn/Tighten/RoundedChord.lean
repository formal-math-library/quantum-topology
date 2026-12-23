/-
Rounded chords of the triangle near their crossings, and velocities in the surface.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.ChordPosition
import Canon.Lemmas.Surface.NormalRealisation.Arc
import Canon.Lemmas.Surface.NormalCurve.UTurn.Smooth

/-!
# Rounded chords near their crossings

A rounded chord leaves the chord only near its two ends.  So where it is away from them its
velocity is along the chord, and two rounded chords which cross do so transversally, in the
triangle and, for a smooth triangulation, in the surface.

## Main statements

* `Surface.fullArc_near_or_on`: near an end, or on the chord.
* `Surface.exists_deriv_eq_smul`: the velocity along the chord.
* `Surface.IdealTriangulation.IsSmooth.linearIndependent_velocity`: independent velocities in
  the triangle are independent in the surface.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

open HalfArc in
/-- A rounded chord is near one of its ends or on the chord. -/
theorem fullArc_near_or_on {k l : Fin 3} {P Q : Fin 3 → ℝ} {y z : ℝ → Fin 3 → ℝ} {ε r s : ℝ}
    (hk : IsData k P Q y ε) (hl : IsData l Q P z ε)
    (hy : ∀ u ∈ Icc (0 : ℝ) ε, dist (y u) P < r ∧
      dist (P + (y u (k + 2) / Q (k + 2)) • (Q - P)) P < r)
    (hz : ∀ u ∈ Icc (0 : ℝ) ε, dist (z u) Q < r ∧
      dist (Q + (z u (l + 2) / P (l + 2)) • (P - Q)) Q < r)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (fullArc k l P Q y z ε s) P < r ∨ dist (fullArc k l P Q y z ε s) Q < r ∨
      ∃ θ ∈ Icc (0 : ℝ) 1, fullArc k l P Q y z ε s = chordSpot P Q θ := by
  have hε := hk.eps_pos
  have hε' := hk.eps_le
  rcases le_or_gt s (ε / 2) with h1 | h1
  · left
    have hu : s ∈ Icc (0 : ℝ) ε := ⟨hs.1, by linarith⟩
    rw [fullArc_of_le hε hε' (by linarith)]
    exact hk.dist_arc_lt h1 (hy s hu).1 (hy s hu).2
  rcases le_or_gt (1 - ε / 2) s with h2 | h2
  · right; left
    have hu : 1 - s ∈ Icc (0 : ℝ) ε := ⟨by linarith [hs.2], by linarith⟩
    rw [fullArc_of_ge hε hε' (by linarith)]
    exact hl.dist_arc_lt (by linarith) (hz _ hu).1 (hz _ hu).2
  right; right
  rcases le_or_gt s (1 - ε) with h3 | h3
  · refine ⟨param k Q y ε s, ⟨(hk.param_pos ⟨by linarith, hs.2⟩).le,
      by linarith [hk.param_le hs]⟩, ?_⟩
    rw [fullArc_of_le hε hε' h3, arc_of_ge hε h1.le, chordSpot]
  · have hu : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨1 - param l P z ε (1 - s), ⟨by linarith [hl.param_le hu],
      by linarith [(hl.param_pos ⟨by linarith, hu.2⟩).le]⟩, ?_⟩
    rw [fullArc_of_ge hε hε' (by linarith), arc_of_ge hε (by linarith), chordSpot]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- A path which near a time runs on a chord has its velocity along the chord. -/
theorem exists_deriv_eq_smul {k l : Fin 3} {P Q : Fin 3 → ℝ} (h : IsChordEnds k l P Q)
    {L : ℝ → Fin 3 → ℝ} {s : ℝ} (hL : DifferentiableAt ℝ L s)
    (hon : ∀ᶠ x in 𝓝 s, ∃ θ, L x = chordSpot P Q θ) : ∃ c : ℝ, deriv L s = c • (Q - P) := by
  have hev : L =ᶠ[𝓝 s] fun x => P + (L x (k + 2) / Q (k + 2)) • (Q - P) := by
    filter_upwards [hon] with x ⟨θ, hθ⟩
    have h1 : L x (k + 2) = θ * Q (k + 2) := by
      rw [hθ]
      simp [chordSpot, h.left_side]
    rw [h1, mul_div_assoc, div_self h.right_pos.ne', mul_one, hθ, chordSpot]
  refine ⟨deriv L s (k + 2) / Q (k + 2), ?_⟩
  rw [hev.deriv_eq]
  have hd := ((((hasDerivAt_pi.1 hL.hasDerivAt) (k + 2)).div_const (Q (k + 2))).smul_const
    (Q - P)).const_add P
  rw [hd.deriv]
  congr 2
  rw [← hd.deriv, ← hev.deriv_eq]

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **Independent velocities in a triangle are independent in the surface.**  Two paths of the
surface are near the times `s` and `s'` the images of paths of the triangle of the face `g` through
the same point of the open triangle; if these have independent velocities there, so have they. -/
theorem IsSmooth.linearIndependent_velocity {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) (g : F) {N N' : ℝ → Fin 3 → ℝ} {ν ν' : ℝ → S} {s s' : ℝ}
    (hN : ContDiffAt ℝ ∞ N s) (hN' : ContDiffAt ℝ ∞ N' s') (hpos : ∀ i, 0 < N s i)
    (heq : N' s' = N s)
    (hν : ∀ᶠ x in 𝓝 s, ∃ h : N x ∈ idealTriangle, ν x = lam.faceMap g ⟨N x, h⟩)
    (hν' : ∀ᶠ x in 𝓝 s', ∃ h : N' x ∈ idealTriangle, ν' x = lam.faceMap g ⟨N' x, h⟩)
    (hind : LinearIndependent ℝ ![deriv N s, deriv N' s']) :
    LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν' s' (1 : ℝ) : EuclideanSpace ℝ (Fin 2))] := by
  obtain ⟨_, hG⟩ := h
  obtain ⟨G, hG1, hG2, hG3⟩ := hG g
  set T : Set (EuclideanSpace ℝ (Fin 2)) := planeToTriangle ⁻¹' idealTriangle
  obtain ⟨hNs, -⟩ := hν.self_of_nhds
  have hPs : planeToTriangle (triangleToPlane (N s)) = N s := planeToTriangle_triangleToPlane hNs
  have hPpos : ∀ i, 0 < planeToTriangle (triangleToPlane (N s)) i := by
    rw [hPs]
    exact hpos
  have hnhds : T ∈ 𝓝 (triangleToPlane (N s)) :=
    Filter.mem_of_superset (isOpen_planeToTriangle_pos.mem_nhds hPpos)
      fun _ hp => planeToTriangle_mem_of_pos hp
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G (triangleToPlane (N s))
  obtain ⟨b, hb, -⟩ := hG3 (triangleToPlane (N s)) (mem_of_mem_nhds hnhds)
  rw [mfderivWithin_of_mem_nhds hnhds] at hb
  have hinj : Function.Injective D := injective_of_single_eq_basis D.toLinearMap b hb
  have hGat : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ G (triangleToPlane (N s)) :=
    (hG2 _ (mem_of_mem_nhds hnhds)).contMDiffAt hnhds
  -- the velocity in the surface and the sum of the velocities in the triangle
  have key : ∀ {M : ℝ → Fin 3 → ℝ} {μ : ℝ → S} {x : ℝ}, ContDiffAt ℝ ∞ M x → M x = N s →
      (∀ᶠ z in 𝓝 x, ∃ h : M z ∈ idealTriangle, μ z = lam.faceMap g ⟨M z, h⟩) →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) μ x (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
          D (triangleToPlane (deriv M x)) ∧
        deriv M x 0 + deriv M x 1 + deriv M x 2 = 0 := by
    intro M μ x hM hMx hμ
    have hPd : ContDiffAt ℝ ∞ (fun z => triangleToPlane (M z)) x :=
      contDiffAt_triangleToPlane_comp hM
    have hev : μ =ᶠ[𝓝 x] G ∘ fun z => triangleToPlane (M z) := by
      filter_upwards [hμ] with z ⟨hz, hμz⟩
      have hpl : planeToTriangle (triangleToPlane (M z)) = M z :=
        planeToTriangle_triangleToPlane hz
      rw [hμz, Function.comp_apply, hG1 _ (by rw [hpl]; exact hz)]
      exact congrArg (lam.faceMap g) (Subtype.ext hpl.symm)
    constructor
    · have hG' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G
          ((fun z => triangleToPlane (M z)) x) := by
        show MDifferentiableAt _ _ G (triangleToPlane (M x))
        rw [hMx]
        exact hGat.mdifferentiableAt (by simp)
      rw [hev.mfderiv_eq, mfderiv_comp x hG' (hPd.differentiableAt (by simp)).mdifferentiableAt]
      show (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) G (triangleToPlane (M x)))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun z => triangleToPlane (M z)) x
          (1 : ℝ)) = _
      rw [hMx, mfderiv_eq_fderiv]
      congr 1
      rw [← deriv_triangleToPlane_comp (hM.differentiableAt (by simp))]
      show fderiv ℝ (fun z => triangleToPlane (M z)) x (1 : ℝ) = _
      exact fderiv_apply_one_eq_deriv
    · have hMi : ∀ i : Fin 3, HasDerivAt (fun z => M z i) (deriv M x i) x :=
        hasDerivAt_pi.1 (hM.differentiableAt (by simp)).hasDerivAt
      refine (((hMi 0).add (hMi 1)).add (hMi 2)).unique
        ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hμ] with z hz'
      obtain ⟨hz, -⟩ := hz'
      simpa [Fin.sum_univ_three] using hz.1.2
  obtain ⟨e, hsum⟩ := key hN rfl hν
  obtain ⟨e', hsum'⟩ := key hN' heq hν'
  rw [LinearIndependent.pair_iff] at hind
  refine (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))).2 fun c c' hc => ?_
  apply hind
  have h2 : c • triangleToPlane (deriv N s) + c' • triangleToPlane (deriv N' s') = 0 := by
    apply hinj
    rw [map_zero, map_add, map_smul, map_smul]
    exact (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 2) => c • v + c' • w) e e').symm.trans hc
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
  have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h2
  simp at h3 h4
  funext i
  fin_cases i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.zero_eta]
    linear_combination c * hsum + c' * hsum' - h3 - h4
  · simpa using h3
  · simpa using h4

end IdealTriangulation

end Surface

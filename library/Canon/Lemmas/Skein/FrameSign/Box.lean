/-
The potential of the flat bands of a coordinate ball of a parallelized manifold.
-/
import Canon.Lemmas.Skein.FrameSign.Chart

/-!
# The potential of the flat bands of a chart

Let `τ` be a parallelization of a manifold `M` and `φ` a smooth map of `ℝ³` into `M` whose
differential is injective on a convex set `K` containing the origin, for instance a coordinate
ball.  A *flat band* at a point `p` of `K` in the direction at the angle `θ` of the plane `z = 0`
has the frame `Skein.FrameSign.planarFrame J τ φ (p, θ)` of the pair of horizontal unit vectors at
the angles `θ` and `θ + π / 2`.  The pairs `(p, θ)` form a convex set, so the sign of a curve of
such frames depends on its two ends only, and it is the product of the values at the two ends of
the *potential* `Skein.FrameSign.boxPotential J τ φ`, the sign of the straight curve from the
origin.  The potential changes sign under a full turn of the direction.

## Main definitions and results

* `Skein.FrameSign.planarFrame`, `Skein.FrameSign.boxPotential`: the frame of a flat band and the
  potential.
* `Skein.FrameSign.seg_planarFrame`: the sign of a curve of flat bands is the product of the
  values of the potential at its ends.
* `Skein.FrameSign.boxPotential_add_two_pi`: the potential changes sign under a full turn.
* `Skein.FrameSign.seg_rot_planarFrame`: the half turn of the frame of a flat band.
-/

open scoped Manifold ContDiff
open Matrix Set Real

noncomputable section

namespace Skein.FrameSign

/-! ### Horizontal unit vectors -/

/-- The horizontal unit vector a quarter turn after the one at the angle `θ`. -/
theorem planeDir_add_pi_div_two (θ : ℝ) : planeDir (θ + π / 2) = !₂[-sin θ, cos θ, 0] := by
  simp [planeDir, cos_add_pi_div_two, sin_add_pi_div_two]

/-- The horizontal unit vectors at the angles `θ` and `θ + π / 2` are independent. -/
theorem linearIndependent_planeDir (θ : ℝ) :
    LinearIndependent ℝ ![planeDir θ, planeDir (θ + π / 2)] := by
  have h := linearIndependent_planeDir_add (α := π / 2) (by simp) θ 0
  rwa [sub_zero, one_smul, zero_smul, add_zero] at h

/-- The horizontal unit vector at the angle `θ + ψ` in terms of those at the angles `θ` and
`θ + π / 2`. -/
theorem planeDir_add (θ ψ : ℝ) :
    planeDir (θ + ψ) = cos ψ • planeDir θ + sin ψ • planeDir (θ + π / 2) := by
  rw [planeDir_add_pi_div_two]
  ext i
  fin_cases i
  · simp [planeDir, cos_add]
    ring
  · simp [planeDir, sin_add]
    ring
  · simp [planeDir]

/-- The horizontal unit vector at the angle `θ + ψ + π / 2` in terms of those at the angles `θ`
and `θ + π / 2`. -/
theorem planeDir_add_add_pi_div_two (θ ψ : ℝ) :
    planeDir (θ + ψ + π / 2) = -sin ψ • planeDir θ + cos ψ • planeDir (θ + π / 2) := by
  rw [planeDir_add_pi_div_two, planeDir_add_pi_div_two]
  ext i
  fin_cases i
  · simp [planeDir, sin_add]
    ring
  · simp [planeDir, cos_add]
    ring
  · simp [planeDir]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (τ : TangentBundle J M → Fin 3 → ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M)

/-! ### Flat bands and their potential -/

/-- The frame of the flat band through the point `q.1` of `ℝ³` in the direction at the angle
`q.2` of the plane `z = 0`, face up, carried by `φ`: the frame that `τ` gives to the horizontal
unit vectors at the angles `q.2` and `q.2 + π / 2`. -/
def planarFrame (q : EuclideanSpace ℝ (Fin 3) × ℝ) : Frame :=
  chartFrame J τ φ q.1 (planeDir q.2) (planeDir (q.2 + π / 2))

/-- The potential of the flat bands: the sign of the curve of the frames of the flat bands
through the points `t • q.1` in the directions at the angles `t * q.2`, for `0 ≤ t ≤ 1`. -/
def boxPotential (q : EuclideanSpace ℝ (Fin 3) × ℝ) : ℤˣ :=
  seg (fun t : ℝ => planarFrame J τ φ (t • q)) 0 1

variable {J τ φ} [IsManifold J ∞ M]

/-- The frame of a flat band depends continuously on its point and its direction, where the
differential of `φ` is injective. -/
theorem continuousOn_planarFrame (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hder : ∀ p ∈ K, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p)) :
    ContinuousOn (planarFrame J τ φ) (K ×ˢ univ) :=
  hτ.continuousOn_chartFrame hφ continuousOn_fst
    (continuous_planeDir.comp continuous_snd).continuousOn
    (continuous_planeDir.comp (continuous_snd.add continuous_const)).continuousOn
    (fun _ hq => hder _ hq.1) fun q _ => linearIndependent_planeDir q.2

/-- **The potential of the flat bands.**  Along a curve of flat bands whose points stay in a
convex set `K` containing the origin on which the differential of `φ` is injective, the sign of
the frames is the product of the values of the potential at the two ends. -/
theorem seg_planarFrame (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K)
    (hder : ∀ p ∈ K, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    {c : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {a b : ℝ} (hc : ContinuousOn c (uIcc a b))
    (hm : ∀ t ∈ uIcc a b, (c t).1 ∈ K) :
    seg (fun t => planarFrame J τ φ (c t)) a b =
      boxPotential J τ φ (c a) * boxPotential J τ φ (c b) := by
  have hKq : Convex ℝ (K ×ˢ (univ : Set ℝ)) := hK.prod convex_univ
  have hg := continuousOn_planarFrame hτ hφ hder
  have hstar : ∀ q ∈ K ×ˢ (univ : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1, t • q ∈ K ×ˢ (univ : Set ℝ) := by
    intro q hq t ht
    have h := hKq (x := q) hq (y := 0) ⟨h0, mem_univ _⟩ ht.1 (sub_nonneg.2 ht.2)
      (by ring : t + (1 - t) = 1)
    simpa using h
  have hca : c a ∈ K ×ˢ (univ : Set ℝ) := ⟨hm a left_mem_uIcc, mem_univ _⟩
  have hcb : c b ∈ K ×ˢ (univ : Set ℝ) := ⟨hm b right_mem_uIcc, mem_univ _⟩
  -- the broken line from `c a` to the origin and on to `c b`
  let c₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun t => max (-t) 0 • c a + max t 0 • c b
  have hc₂ : Continuous c₂ := by fun_prop
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 0, c₂ t = (-t) • c a := by
    intro t ht
    simp only [c₂]
    rw [max_eq_left (by linarith [ht.2]), max_eq_right ht.2, zero_smul, add_zero]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, c₂ t = t • c b := by
    intro t ht
    simp only [c₂]
    rw [max_eq_right (by linarith [ht.1]), max_eq_left ht.1, zero_smul, zero_add]
  have hu : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hm₂ : MapsTo c₂ (Icc (-1 : ℝ) 1) (K ×ˢ (univ : Set ℝ)) := by
    intro t ht
    rcases le_total t 0 with h | h
    · rw [hneg t ⟨ht.1, h⟩]
      exact hstar _ hca _ ⟨by linarith, by linarith [ht.1]⟩
    · rw [hpos t ⟨h, ht.2⟩]
      exact hstar _ hcb _ ⟨h, ht.2⟩
  have h1 : seg (planarFrame J τ φ ∘ c) a b = seg (planarFrame J τ φ ∘ c₂) (-1) 1 :=
    FundamentalGroup.segValue_comp_eq_of_convex hKq hg hc hc₂.continuousOn
      (fun t ht => ⟨hm t ht, mem_univ _⟩) (by rw [hu]; exact hm₂)
      (by rw [hneg (-1) ⟨le_rfl, by norm_num⟩]; simp)
      (by rw [hpos 1 ⟨by norm_num, le_rfl⟩]; simp)
  have hcont : ContinuousOn (planarFrame J τ φ ∘ c₂) (Icc (-1 : ℝ) 1) :=
    hg.comp hc₂.continuousOn hm₂
  have h2 : seg (planarFrame J τ φ ∘ c₂) (-1) 0 * seg (planarFrame J τ φ ∘ c₂) 0 1 =
      seg (planarFrame J τ φ ∘ c₂) (-1) 1 :=
    FundamentalGroup.segValue_mul_segValue (ordConnected_Icc (a := (-1 : ℝ)) (b := 1)) hcont
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  have h3 : seg (planarFrame J τ φ ∘ c₂) 0 1 = boxPotential J τ φ (c b) := by
    refine FundamentalGroup.segValue_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [Function.comp_apply, hpos t ht]
  have h4 : seg (planarFrame J τ φ ∘ c₂) (-1) 0 = boxPotential J τ φ (c a) := by
    have hF : ContinuousOn (fun t : ℝ => planarFrame J τ φ (t • c a)) (Icc (0 : ℝ) 1) :=
      hg.comp (by fun_prop) fun t ht => hstar _ hca t ht
    have h5 : seg ((fun t : ℝ => planarFrame J τ φ (t • c a)) ∘ fun t => -t) (-1) 0 =
        seg (fun t : ℝ => planarFrame J τ φ (t • c a)) (-(-1)) (-0) :=
      FundamentalGroup.segValue_comp (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) hF
        (θ := fun t => -t) (by fun_prop) (fun t ht => by
          rw [uIcc_of_le (by norm_num)] at ht
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have h6 : seg (planarFrame J τ φ ∘ c₂) (-1) 0 =
        seg ((fun t : ℝ => planarFrame J τ φ (t • c a)) ∘ fun t => -t) (-1) 0 := by
      refine FundamentalGroup.segValue_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [Function.comp_apply, hneg t ht]
    rw [h6, h5, neg_neg, neg_zero, seg_symm]
    rfl
  change seg (planarFrame J τ φ ∘ c) a b = _
  rw [h1, ← h2, h3, h4]

/-- The potential of the flat bands changes sign when the direction makes a full turn. -/
theorem boxPotential_add_two_pi (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K)
    (hder : ∀ p ∈ K, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ K)
    (θ : ℝ) : boxPotential J τ φ (p, θ + 2 * π) = -boxPotential J τ φ (p, θ) := by
  have h1 := seg_planarFrame hτ hφ hK h0 hder (c := fun t => (p, t)) (a := θ)
    (b := θ + 2 * π) (by fun_prop) (fun t _ => hp)
  have h3 : seg (fun t => planarFrame J τ φ (p, t)) θ (θ + 2 * π) = -1 :=
    hτ.seg_chartFrame_planeDir hφ (hder p hp) (α := π / 2) (by simp) θ
  rw [h3] at h1
  have h2 := Int.units_mul_self (boxPotential J τ φ (p, θ))
  calc boxPotential J τ φ (p, θ + 2 * π)
      = boxPotential J τ φ (p, θ) * boxPotential J τ φ (p, θ + 2 * π) *
          boxPotential J τ φ (p, θ) := by
        rw [mul_comm (boxPotential J τ φ (p, θ)), mul_assoc, h2, mul_one]
    _ = -boxPotential J τ φ (p, θ) := by rw [← h1, neg_one_mul]

/-- **The half turn of a flat band.**  Turning the frame of a flat band by a half turn in the
plane of its first two vectors gives a curve of frames whose sign is the product of the values
of the potential at the band and at the band run through backwards. -/
theorem seg_rot_planarFrame (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : Convex ℝ K) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K)
    (hder : ∀ p ∈ K, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ K)
    (θ : ℝ) :
    seg (rot (planarFrame J τ φ (p, θ)) 0 1 (by decide)) 0 π =
      boxPotential J τ φ (p, θ) * boxPotential J τ φ (p, θ + π) := by
  have h := hτ.cross_chartVec_ne_zero (hder p hp) (linearIndependent_planeDir θ)
  have h1 := seg_flagFrame_halfTurn h
  have e : (fun ψ => flagFrame
      (cos ψ • chartVec J τ φ p (planeDir θ) + sin ψ • chartVec J τ φ p (planeDir (θ + π / 2)))
      (-sin ψ • chartVec J τ φ p (planeDir θ) +
        cos ψ • chartVec J τ φ p (planeDir (θ + π / 2)))) =
      fun ψ => planarFrame J τ φ (p, θ + ψ) := by
    funext ψ
    rw [planarFrame, chartFrame]
    simp only
    rw [planeDir_add θ ψ, planeDir_add_add_pi_div_two θ ψ, hτ.chartVec_add, hτ.chartVec_smul,
      hτ.chartVec_smul, hτ.chartVec_add, hτ.chartVec_smul, hτ.chartVec_smul]
  rw [e] at h1
  have h2 := seg_planarFrame hτ hφ hK h0 hder (c := fun ψ => (p, θ + ψ)) (a := 0) (b := π)
    (by fun_prop) (fun t _ => hp)
  rw [add_zero] at h2
  rw [← h2, h1]
  rfl

end Skein.FrameSign

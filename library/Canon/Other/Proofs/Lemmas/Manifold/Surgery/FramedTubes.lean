import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Tubes with the framings of a framed link

Every framed link has open tubes around its components whose transversal velocities at the cores
are one positive multiple of its framings, so that the tubes realise the framing numbers. Squeezing
the tubes stretches these velocities by positive factors.

## Main results

* `Canon.SpatialFramedLink.exists_hasTubeFramings_along`
* `Canon.SpatialFramedLink.exists_hasTubeFramings`
* `Canon.Link.IsOpenTubeFamily.tubeVector_shrink`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

/-- Squeezing stretches the real line at the centre by the radius. -/
lemma hasDerivAt_squeeze_ofReal {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun x : ℝ => squeeze δ (x : ℂ)) (δ : ℂ) 0 := by
  have e : (fun x : ℝ => squeeze δ (x : ℂ)) =
      fun x => ((δ * (√(1 + x ^ 2))⁻¹ * x : ℝ) : ℂ) := funext fun x => by
    rw [squeeze_eq hδ, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.real_smul]
    push_cast
    ring
  have hd : DifferentiableAt ℝ (fun x : ℝ => δ * (√(1 + x ^ 2))⁻¹) 0 :=
    ((((differentiableAt_id.pow 2).const_add 1).sqrt (by norm_num)).inv (by norm_num)).const_mul δ
  rw [e]
  convert (hd.hasDerivAt.mul (hasDerivAt_id (0 : ℝ))).ofReal_comp using 1
  all_goals norm_num

/-- A shift along a positive multiple links as the shift along the field does. -/
lemma HasPushOffLinking.smul_pos {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} {k : ℤ}
    (h : HasPushOffLinking γ v k) {c : ℝ} (hc : 0 < c) :
    HasPushOffLinking γ (fun t => c • v t) k := by
  have ht : Tendsto (fun ε : ℝ => ε * c) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds))
      (eventually_nhdsWithin_of_forall fun ε hε => mul_pos hε hc)
  filter_upwards [ht.eventually h] with ε hε
  simpa [smul_smul] using hε

/-- Squeezing tubes stretches their transversal velocities. -/
theorem Link.IsOpenTubeFamily.tubeVector_shrink {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)
    {δ : Fin L.numComponents → ℝ} (hδ : ∀ i, 0 < δ i) (i : Fin L.numComponents) (t : ℝ) :
    Link.tubeVector (fun i p => τ i (p.1, squeeze (δ i) p.2)) i t =
      δ i • Link.tubeVector τ i t := by
  have hin : HasDerivAt (fun x : ℝ => (t, (x : ℂ))) ((0 : ℝ), (1 : ℂ)) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h1 : HasDerivAt (fun x : ℝ => τ i (t, squeeze (δ i) (x : ℂ)))
      (Link.tubeVector (fun i p => τ i (p.1, squeeze (δ i) p.2)) i t) 0 :=
    (((h.shrink hδ).smooth i).differentiable (by simp)
      (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hin (by simp)
  have h2 : HasDerivAt (fun x : ℝ => τ i (t, squeeze (δ i) (x : ℂ)))
      (fderiv ℝ (τ i) (t, 0) (0, (δ i : ℂ))) 0 :=
    ((h.smooth i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_squeeze_ofReal (hδ i)))
      (by simp [squeeze_zero])
  rw [h1.unique h2, Link.tubeVector, ← map_smul, Prod.smul_mk, smul_zero]
  simp [Complex.real_smul]

namespace SpatialFramedLink

/-- Every framed link has open tubes along its framings, which realise its framing numbers. -/
theorem exists_hasTubeFramings_along (L : SpatialFramedLink) :
    ∃ τ, ∃ c > (0 : ℝ), L.toLink.HasTubeFramings τ L.framingNumber ∧
      ∀ i t, Link.tubeVector τ i t = c • L.framing i t := by
  obtain ⟨δ, f, hδ, -, hf, hfv, -, hg⟩ := L.toLink.exists_tubeMaps_along
    (v := L.framing) (fun i => (L.isFraming i).smooth) (fun i => (L.isFraming i).periodic)
    (fun i => (L.isFraming i).ne_smul_deriv) one_pos
  let τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    f i (Circle.exp (2 * π * p.1), p.2)
  have hτ : L.toLink.IsOpenTubeFamily τ :=
    { smooth := fun i => by
        obtain ⟨g, hg₁, hg₂, -⟩ := hg i
        rwa [show τ i = g from funext hg₂]
      periodic := fun i t z => by simp [τ, mul_add, Circle.exp_add]
      deriv_bijective := fun i p => by
        obtain ⟨g, -, hg₂, hg₃⟩ := hg i
        rw [show τ i = g from funext hg₂]
        exact hg₃ p
      eq_imp := fun i j p q h => by
        have hpq := hf.injective (a₁ := (i, Circle.exp (2 * π * p.1), p.2))
          (a₂ := (j, Circle.exp (2 * π * q.1), q.2)) h
        simp only [Prod.mk.injEq] at hpq
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hpq.2.1.symm
        exact ⟨hpq.1, hpq.2.2, k, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)⟩
      core := fun i t => by
        simp [τ, hfv i (t, 0), tubeCoordinates, OpenPartialHomeomorph.univBall_apply_zero] }
  have hvec : ∀ i t, Link.tubeVector τ i t = δ • L.framing i t := fun i t => by
    have h1 : HasDerivAt (fun x : ℝ => τ i (t, (x : ℂ))) (Link.tubeVector τ i t) 0 :=
      ((hτ.smooth i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    have hre : HasDerivAt (fun x : ℝ => (squeeze δ (x : ℂ)).re) δ 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_squeeze_ofReal hδ)
    have e : (fun x : ℝ => τ i (t, (x : ℂ))) =
        fun x : ℝ => L.curve i t + (squeeze δ (x : ℂ)).re • L.framing i t := funext fun x => by
      show f i (Circle.exp (2 * π * (t, (x : ℂ)).1), _) = _
      rw [hfv i (t, (x : ℂ)), tubeCoordinates,
        show OpenPartialHomeomorph.univBall (0 : ℂ) δ (x : ℂ) = squeeze δ x from rfl,
        squeeze_eq hδ]
      simp
    rw [e] at h1
    exact h1.unique ((hre.smul_const (L.framing i t)).const_add (L.curve i t))
  refine ⟨τ, δ, hδ, Link.hasTubeFramings_of_hasPushOffLinking hτ fun i => ?_, hvec⟩
  rw [show Link.tubeVector τ i = _ from funext (hvec i)]
  exact (L.hasPushOffLinking_framingNumber i).smul_pos hδ

/-- Every framed link has open tubes realising its framing numbers. -/
theorem exists_hasTubeFramings (L : SpatialFramedLink) :
    ∃ τ, L.toLink.HasTubeFramings τ L.framingNumber :=
  let ⟨τ, _, _, hτ, _⟩ := L.exists_hasTubeFramings_along
  ⟨τ, hτ⟩

end SpatialFramedLink

end Canon

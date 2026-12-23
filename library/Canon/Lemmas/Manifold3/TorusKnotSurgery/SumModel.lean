/-
Models of a surgery on a torus knot along the fibre slope and of surgeries on the unknot.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumAxis
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumPsi
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumTube
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Spheres inside the surgered manifolds

Write `ω` for the plane coordinate.  Surgery on `T(s, r)` along the slope of its fibres contains a
copy of the 3-sphere minus the circles `ω = 1` and `ω = -1`, off the two exceptional fibres: the
point of plane coordinate `ω` goes to the point of orbit coordinate `(ω - 1) / (ω + 1)`, and the
axis to the new core.  Surgery on the great circle of coefficient `r / s` contains in the same way
a copy of the 3-sphere minus the circle `ω = 1`, off its exceptional fibre, by the diffeomorphism
`ψ` of `Manifold3.TorusKnotSum.exists_mobius_extension`.

## Main results

* `Manifold3.TorusKnotSum.exists_knotModel`, `Manifold3.TorusKnotSum.exists_axisModel`.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Knot

noncomputable section

namespace Manifold3.TorusKnotSum

variable {u v r s : ℤ}

/-- The sphere minus the circles of plane coordinate `1` and `-1`. -/
def knotDomain : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | fstCoord x ≠ (‖sndCoord x‖ : ℂ) ∧ fstCoord x ≠ -(‖sndCoord x‖ : ℂ)}

/-- The sphere minus the circle of plane coordinate `1`. -/
def axisDomain : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | fstCoord x ≠ (‖sndCoord x‖ : ℂ)}

/-- The modulus of the second coordinate is continuous. -/
theorem continuous_norm_sndCoord :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (‖sndCoord x‖ : ℂ) :=
  Complex.continuous_ofReal.comp continuous_sndCoord.norm

/-- The knot domain is open. -/
theorem isOpen_knotDomain : IsOpen knotDomain :=
  (isOpen_ne_fun continuous_fstCoord continuous_norm_sndCoord).inter
    (isOpen_ne_fun continuous_fstCoord continuous_norm_sndCoord.neg)

/-- The axis domain is open. -/
theorem isOpen_axisDomain : IsOpen axisDomain :=
  isOpen_ne_fun continuous_fstCoord continuous_norm_sndCoord

variable {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- On the axis the first coordinate is not `0`. -/
theorem fstCoord_ne_zero_of_sndCoord (hx : sndCoord x = 0) : fstCoord x ≠ 0 :=
  (coord_ne_zero x).resolve_right (not_not.2 hx)

/-- The axis lies in the knot domain. -/
theorem mem_knotDomain_of_axis (hx : sndCoord x = 0) : x ∈ knotDomain := by
  simpa [knotDomain, hx] using fstCoord_ne_zero_of_sndCoord hx

/-- The axis lies in the axis domain. -/
theorem mem_axisDomain_of_axis (hx : sndCoord x = 0) : x ∈ axisDomain := by
  simpa [axisDomain, hx] using fstCoord_ne_zero_of_sndCoord hx

/-- Off the axis the plane coordinate is `c` iff `a = c ‖b‖`. -/
theorem planeCoord_eq_iff (hx : sndCoord x ≠ 0) (c : ℂ) :
    planeCoord x = c ↔ fstCoord x = c * (‖sndCoord x‖ : ℂ) :=
  div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))

/-- Off the axis the knot domain omits the plane coordinates `1` and `-1`. -/
theorem mem_knotDomain_iff (hx : sndCoord x ≠ 0) :
    x ∈ knotDomain ↔ planeCoord x ≠ 1 ∧ planeCoord x ≠ -1 := by
  simp [knotDomain, planeCoord_eq_iff hx]

/-- Off the axis the axis domain omits the plane coordinate `1`. -/
theorem mem_axisDomain_iff (hx : sndCoord x ≠ 0) : x ∈ axisDomain ↔ planeCoord x ≠ 1 := by
  simp [axisDomain, planeCoord_eq_iff hx]

/-- The points off the axis whose plane coordinate avoids a countable set are connected. -/
theorem isPreconnected_planeCoord_notMem {S : Set ℂ} (hS : S.Countable) :
    IsPreconnected {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      sndCoord x ≠ 0 ∧ planeCoord x ∉ S} := by
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have h : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | sndCoord x ≠ 0 ∧ planeCoord x ∉ S} =
      (fun q : ℂ × ℂ => planePoint q.1 q.2) '' (Sᶜ ×ˢ {0}ᶜ) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(planeCoord x, sndCoord x), ⟨h2, h1⟩, planePoint_coord h1⟩
    · rintro ⟨⟨w, f⟩, ⟨hw, hf⟩, rfl⟩
      exact ⟨planePoint_snd_ne_zero hf, by rwa [(planeCoord_planePoint hf).1]⟩
  rw [h]
  refine ((hS.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected.prod
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected).image _ ?_
  intro q hq
  exact ((contMDiffAt_planePoint (I := 𝓘(ℝ, ℂ × ℂ)) contDiffAt_fst.contMDiffAt
    contDiffAt_snd.contMDiffAt hq.2).continuousAt).continuousWithinAt

/-! ### Changing the orbit coordinate -/

/-- The point depends on `f` only through its direction. -/
theorem point_congr {f f' ζ : ℂ} (h : dir f = dir f') :
    point u v r s f ζ = point u v r s f' ζ := by
  rw [point, point, h]

/-- The point of given plane coordinate depends on `f` only through its direction. -/
theorem planePoint_congr {f f' w : ℂ} (h : dir f = dir f') :
    planePoint w f = planePoint w f' := by
  rw [planePoint, planePoint, h]

/-- Taking the direction twice changes nothing. -/
theorem dir_dir {f : ℂ} (hf : f ≠ 0) : dir (dir f) = dir f :=
  dir_of_norm_eq_one (norm_dir hf)

/-- The map which reads the plane coordinate as an orbit coordinate by `φ` is smooth with
bijective differential where `φ` has a smooth left inverse. -/
theorem regular_changeOrbit (huv : u * r + v * s = 1) {φ φ' : ℂ → ℂ}
    (hx : sndCoord x ≠ 0) (hφ : ContDiffAt ℝ ∞ φ (planeCoord x)) (hφ0 : φ (planeCoord x) ≠ 0)
    (hφ' : ContDiffAt ℝ ∞ φ' (φ (planeCoord x)))
    (hinv : ∀ᶠ w in 𝓝 (planeCoord x), φ' (φ w) = w) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (fun y => point u v r s (sndCoord y) (φ (planeCoord y))) x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3)
        (fun y => point u v r s (sndCoord y) (φ (planeCoord y))) x) := by
  have hp := contMDiffAt_planeCoord hx
  have hsm : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun y => point u v r s (sndCoord y) (φ (planeCoord y))) x :=
    contMDiffAt_point u v r s (contMDiff_sndCoord x) (hφ.comp_contMDiffAt hp) hx hφ0
  refine ⟨hsm, Manifold.bijective_mfderiv_of_leftInverse
    (g := fun y => planePoint (φ' (orbitCoord r s y)) (fibreCoord u v y))
    (hsm.mdifferentiableAt (by simp)) ?_ ?_ rfl⟩
  · have ha := point_fst_ne_zero (u := u) (v := v) (r := r) (s := s) hx hφ0
    have hb := point_snd_ne_zero (u := u) (v := v) (r := r) (s := s) hx hφ0
    refine (contMDiffAt_planePoint (ContDiffAt.comp_contMDiffAt ?_
      (contMDiffAt_orbitCoord r s ha hb)) (contMDiffAt_fibreCoord u v ha hb)
      (fibreCoord_ne_zero ha hb)).mdifferentiableAt (by simp)
    rwa [orbitCoord_point huv hx hφ0]
  · filter_upwards [(isOpen_ne_fun continuous_sndCoord continuous_const).mem_nhds hx,
      hp.continuousAt.eventually hinv,
      (hφ.continuousAt.comp hp.continuousAt).eventually_ne hφ0] with y h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [orbitCoord_point huv h1 h3, fibreCoord_point huv h1 h3, h2,
      planePoint_congr (dir_dir h1), planePoint_coord h1]

/-- The map which reads the plane coordinate as an orbit coordinate by `φ` is injective where `φ`
has a left inverse. -/
theorem eq_of_changeOrbit_eq (huv : u * r + v * s = 1) {φ φ' : ℂ → ℂ}
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : sndCoord x ≠ 0) (hy : sndCoord y ≠ 0)
    (hφx : φ (planeCoord x) ≠ 0) (hφy : φ (planeCoord y) ≠ 0)
    (hix : φ' (φ (planeCoord x)) = planeCoord x) (hiy : φ' (φ (planeCoord y)) = planeCoord y)
    (h : point u v r s (sndCoord x) (φ (planeCoord x)) =
      point u v r s (sndCoord y) (φ (planeCoord y))) : x = y := by
  have h1 := congrArg (orbitCoord r s) h
  rw [orbitCoord_point huv hx hφx, orbitCoord_point huv hy hφy] at h1
  have h2 := congrArg (fibreCoord u v) h
  rw [fibreCoord_point huv hx hφx, fibreCoord_point huv hy hφy] at h2
  rw [← planePoint_coord hx, ← planePoint_coord hy, ← hix, ← hiy, h1, planePoint_congr h2]

/-- The direction of `exp (a + i b)` is `exp (i b)`. -/
theorem dir_exp_add_mul_I (a b : ℝ) :
    dir (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)) = Complex.exp ((b : ℂ) * Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, dir_ofReal_mul (Real.exp_pos a),
    dir_of_norm_eq_one (norm_exp_mul_I b)]

/-- A rescaling of the discs of `ℝ × ℂ` preserves orientation along the core. -/
theorem preservesAt_scale {c : ℂ → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hc0 : 0 < c 0) (t : ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (fun z : ℝ × ℂ => (z.1, (c z.2 : ℂ) * z.2)) (t, 0) := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h2 : HasFDerivAt (fun z : ℝ × ℂ => c z.2 • z.2)
      (c 0 • ContinuousLinearMap.snd ℝ ℝ ℂ) (t, 0) := by
    have h0 : HasFDerivAt (Prod.snd : ℝ × ℂ → ℂ) (ContinuousLinearMap.snd ℝ ℝ ℂ) (t, 0) :=
      hasFDerivAt_snd
    have h1 := (hc.differentiableAt (by simp)).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) h0
    have h := h1.fun_smul h0
    refine h.congr_fderiv ?_
    ext z <;> simp
  have h3 : HasFDerivAt (fun z : ℝ × ℂ => (z.1, (c z.2 : ℂ) * z.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c 0 • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) := by
    simpa [Complex.real_smul] using hasFDerivAt_fst.prodMk h2
  rw [h3.fderiv]
  have h4 : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (c 0 • ContinuousLinearMap.snd ℝ ℝ ℂ)) :
      ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = LinearMap.prodMap LinearMap.id (c 0 • LinearMap.id) := by
    ext <;> simp
  change 0 < LinearMap.det (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (c 0 • ContinuousLinearMap.snd ℝ ℝ ℂ)) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
  rw [h4, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
  simp [Complex.finrank_real_complex, hc0]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k : ℝ × ℂ → M}

/-! ### The surgered torus knot -/

/-- The exceptional fibres, and the points of orbit coordinate other than `1`, are off the
knot. -/
theorem mem_complement_torusKnot (h : Int.gcd s r = 1) (huv : u * r + v * s = 1)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : fstCoord y = 0 ∨ sndCoord y = 0 ∨ orbitCoord r s y ≠ 1) :
    y ∈ (Knot.torusKnot s r h).complement := by
  rw [Knot.Link.mem_complement]
  intro i t ht
  have e : sumTubeFun u v r s (t, 0) = y := by
    rw [← sumTube_apply h huv i, (sumTube h huv).core]
    exact ht
  have h1 : sumTubeFun u v r s (t, 0) = point u v r s (Complex.exp (t * Complex.I)) 1 := by
    simp [sumTubeFun, bendDisc_zero]
  rw [h1] at e
  subst e
  rcases hy with h2 | h2 | h2
  · exact point_fst_ne_zero (Complex.exp_ne_zero _) one_ne_zero h2
  · exact point_snd_ne_zero (Complex.exp_ne_zero _) one_ne_zero h2
  · exact h2 (orbitCoord_point huv (Complex.exp_ne_zero _) one_ne_zero)

/-- **The surgery on the torus knot along the slope of its fibres, as a sphere.** -/
theorem exists_knotModel (h : Int.gcd s r = 1) (huv : u * r + v * s = 1)
    (hg : ∀ y ∈ (Knot.torusKnot s r h).complement,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ (Manifold.sphereOrientation 3).PreservesAt oM g y)
    (hinj : InjOn g ((Knot.torusKnot s r h).complement : Set _))
    (hks : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k)
    (hko : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM k)
    (hcov : ∀ m, (∃ y ∈ (Knot.torusKnot s r h).complement, g y = m) ∨ ∃ t, k (t, 0) = m)
    (hglue : ∀ t a θ : ℝ, g (sumTubeFun u v r s (θ,
      Complex.exp ((a : ℂ) + ((-t : ℝ) : ℂ) * Complex.I))) =
        k (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)))
    (hkinj : ∀ t t' : ℝ, k (t, 0) = k (t', 0) → ∃ m : ℤ, t - t' = m * (2 * Real.pi))
    (havoid : ∀ t, ∀ y ∈ (Knot.torusKnot s r h).complement, g y ≠ k (t, 0)) :
    ∃ L : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      (∀ x ∈ knotDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ L x ∧
        (Manifold.sphereOrientation 3).PreservesAt oM L x) ∧
      InjOn L knotDomain ∧
      (∀ x ∈ knotDomain, sndCoord x ≠ 0 →
        L x = g (point u v r s (sndCoord x) ((planeCoord x - 1) / (planeCoord x + 1)))) ∧
      (∀ x ∈ knotDomain, ∀ y, fstCoord y = 0 ∨ sndCoord y = 0 → L x ≠ g y) ∧
      ∀ m, (∃ x ∈ knotDomain, L x = m) ∨ ∃ y, (fstCoord y = 0 ∨ sndCoord y = 0) ∧ g y = m := by
  set φ : ℂ → ℂ := fun w => (w - 1) / (w + 1)
  set φ' : ℂ → ℂ := fun z => (1 + z) / (1 - z)
  set F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M := fun x =>
    g (point u v r s (sndCoord x) (φ (planeCoord x)))
  have hφ : ∀ w : ℂ, w ≠ 1 → w ≠ -1 → φ w ≠ 0 ∧ φ w ≠ 1 ∧ φ' (φ w) = w := by
    intro w h1 h2
    have e1 : w - 1 ≠ 0 := sub_ne_zero.2 h1
    have e2 : w + 1 ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
    refine ⟨div_ne_zero e1 e2, fun h3 => ?_, ?_⟩
    · rw [div_eq_one_iff_eq e2] at h3
      exact two_ne_zero (α := ℂ) (by linear_combination -h3)
    · simp only [φ, φ']
      field_simp
      ring
  have hx' : ∀ x ∈ knotDomain, sndCoord x ≠ 0 → φ (planeCoord x) ≠ 0 ∧
      φ' (φ (planeCoord x)) = planeCoord x ∧
      point u v r s (sndCoord x) (φ (planeCoord x)) ∈ (Knot.torusKnot s r h).complement := by
    intro x hx hx0
    obtain ⟨e1, e2, e3⟩ := hφ _ ((mem_knotDomain_iff hx0).1 hx).1 ((mem_knotDomain_iff hx0).1 hx).2
    refine ⟨e1, e3, mem_complement_torusKnot h huv (Or.inr (Or.inr ?_))⟩
    rwa [orbitCoord_point huv hx0 e1]
  have hF : ∀ x ∈ knotDomain, sndCoord x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) F x) := by
    intro x hx hx0
    obtain ⟨w1, w2⟩ := (mem_knotDomain_iff hx0).1 hx
    obtain ⟨e1, -, e3⟩ := hx' x hx hx0
    have d2 : planeCoord x + 1 ≠ 0 := fun h0 => w2 (eq_neg_of_add_eq_zero_left h0)
    have d1 : 1 - φ (planeCoord x) ≠ 0 := sub_ne_zero.2 (hφ _ w1 w2).2.1.symm
    obtain ⟨p1, p2⟩ := regular_changeOrbit (φ := φ) (φ' := φ') huv hx0
      ((contDiffAt_id.sub contDiffAt_const).mul ((contDiffAt_id.add contDiffAt_const).inv d2)) e1
      ((contDiffAt_const.add contDiffAt_id).mul ((contDiffAt_const.sub contDiffAt_id).inv d1))
      (by
        filter_upwards [eventually_ne_nhds w1, eventually_ne_nhds w2] with w h1 h2
        exact (hφ w h1 h2).2.2)
    obtain ⟨g1, g2⟩ := hg _ e3
    refine ⟨g1.comp x p1, ?_⟩
    have hd : mfderiv (𝓡 3) (𝓡 3) F x = (mfderiv (𝓡 3) (𝓡 3) g _).comp
        (mfderiv (𝓡 3) (𝓡 3) (fun y => point u v r s (sndCoord y) (φ (planeCoord y))) x) :=
      mfderiv_comp x (g1.mdifferentiableAt (by simp)) (p1.mdifferentiableAt (by simp))
    rw [hd]
    exact (SurgeryData.bijective_mfderiv_of_preservesAt g2).comp p2
  have hax : ∀ x, sndCoord x = 0 → x ∈ knotDomain := fun x => mem_knotDomain_of_axis
  have hconn : IsPreconnected {x ∈ knotDomain | sndCoord x ≠ 0} := by
    have e : {x ∈ knotDomain | sndCoord x ≠ 0} =
        {x | sndCoord x ≠ 0 ∧ planeCoord x ∉ ({1, -1} : Set ℂ)} := by
      ext x
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun hx => ⟨hx.2, (mem_knotDomain_iff hx.2).1 hx.1⟩,
        fun hx => ⟨(mem_knotDomain_iff hx.1).2 hx.2, hx.1⟩⟩
    rw [e]
    exact isPreconnected_planeCoord_notMem (by simp)
  have hκ := sumRadius_pos r s
  set R : ℝ × ℂ → ℝ × ℂ := fun z => (z.1, unbendDisc (sumRadius r s) z.2)
  have heq : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < sumRadius r s →
      F (Knot.SphereTube.tubeMap 0 (t, w)) = k (R (t, w)) := by
    intro t w hw hwκ
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hsq : 0 < sumRadius r s ^ 2 - ‖w‖ ^ 2 := by nlinarith
    set c := (Real.sqrt (sumRadius r s ^ 2 - ‖w‖ ^ 2))⁻¹ with hc_def
    have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hsq)
    have hρ : 0 < (Knot.SphereTube.rho (t, w))⁻¹ := inv_pos.2 (Knot.SphereTube.rho_pos _)
    have hω : planeCoord (Knot.SphereTube.tubeMap 0 (t, w)) =
        Complex.exp (t * Complex.I) / (‖w‖ : ℂ) := by
      rw [planeCoord, fstCoord_tubeMap, sndCoord_tubeMap, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
    set d : ℂ := (‖w‖ : ℂ) * Complex.exp (-(t * Complex.I)) with hd_def
    have hζ : φ (Complex.exp (t * Complex.I) / (‖w‖ : ℂ)) = (1 - d) / (1 + d) := by
      simp only [φ, hd_def, Complex.exp_neg]
      have := Complex.exp_ne_zero ((t : ℂ) * Complex.I)
      have := Complex.ofReal_ne_zero.2 hn.ne'
      field_simp
    have hdn : ‖d‖ < sumRadius r s := by
      rw [hd_def, norm_mul, Complex.norm_real, norm_norm, Complex.exp_neg, norm_inv, norm_exp_mul_I,
        inv_one, mul_one]
      exact hwκ
    have hun : unbendDisc (sumRadius r s) d =
        Complex.exp ((Real.log (c * ‖w‖) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
      have hdn' : ‖d‖ = ‖w‖ := by
        rw [hd_def, norm_mul, Complex.norm_real, norm_norm, Complex.exp_neg, norm_inv,
          norm_exp_mul_I, inv_one, mul_one]
      rw [unbendDisc, hdn', ← hc_def, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (mul_pos hc hn), hd_def, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.ofReal_neg, neg_mul]
    have hw2 : R (t, w) = (t, Complex.exp ((Real.log (c * ‖w‖) : ℂ) +
        (Complex.arg w : ℂ) * Complex.I)) := by
      simp only [R, unbendDisc, ← hc_def, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (mul_pos hc hn), Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I]
    rw [hw2, ← hglue]
    simp only [F, hω, hζ, sndCoord_tubeMap]
    refine congrArg g ?_
    rw [sumTubeFun, ← hun, bendDisc_unbendDisc hκ hdn]
    refine point_congr ?_
    rw [dir_ofReal_mul hρ]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, dir_ofReal_mul hn]
  have hR : ∀ t, ContDiffAt ℝ ∞ R (t, 0) := fun t =>
    contDiffAt_fst.prodMk ((contDiffAt_unbendDisc (by simpa using hκ)).comp _ contDiffAt_snd)
  have hR0 : ∀ t, R (t, 0) = (t, 0) := fun t => by simp [R, unbendDisc]
  have hRo : ∀ t, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) R (t, 0) := fun t => by
    refine preservesAt_scale (c := fun w => (Real.sqrt (sumRadius r s ^ 2 - ‖w‖ ^ 2))⁻¹)
      (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt ?_).inv ?_) ?_ t <;>
      simp [hκ.ne', hκ, Real.sqrt_sq hκ.le]
  have haxF : ∀ y, fstCoord y = 0 ∨ sndCoord y = 0 →
      y ∈ (Knot.torusKnot s r h).complement := fun y hy =>
    mem_complement_torusKnot h huv (by tauto)
  refine ⟨extendAxis F k, fun x hx => isLocalDiffeomorphAt_extendAxis isOpen_knotDomain hax hconn
    hF hks hko hκ heq hR hR0 hRo hx, ?_, fun x _ hx0 => extendAxis_of_ne hx0,
    fun x hx y hy hxy => ?_, fun m => ?_⟩
  · refine injOn_extendAxis ?_ hkinj fun x hx hx0 t => havoid t _ (hx' x hx hx0).2.2
    rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ hxy
    obtain ⟨a1, a2, a3⟩ := hx' x hx hx0
    obtain ⟨b1, b2, b3⟩ := hx' y hy hy0
    exact eq_of_changeOrbit_eq huv hx0 hy0 a1 b1 a2 b2 (hinj a3 b3 hxy)
  · by_cases hx0 : sndCoord x = 0
    · rw [extendAxis, if_pos hx0] at hxy
      exact havoid _ y (haxF y hy) hxy.symm
    · rw [extendAxis_of_ne hx0] at hxy
      obtain ⟨a1, -, a3⟩ := hx' x hx hx0
      have e := hinj a3 (haxF y hy) hxy
      rcases hy with hy | hy <;> rw [← e] at hy
      · exact point_fst_ne_zero hx0 a1 hy
      · exact point_snd_ne_zero hx0 a1 hy
  · rcases hcov m with ⟨y, hy, rfl⟩ | ⟨t, rfl⟩
    · by_cases ha : fstCoord y = 0
      · exact Or.inr ⟨y, Or.inl ha, rfl⟩
      by_cases hb : sndCoord y = 0
      · exact Or.inr ⟨y, Or.inr hb, rfl⟩
      refine Or.inl ?_
      set ζ := orbitCoord r s y with hζ_def
      have hζ0 : ζ ≠ 0 := orbitCoord_ne_zero ha hb
      have hf0 := fibreCoord_ne_zero (u := u) (v := v) ha hb
      have hζ1 : ζ ≠ 1 := by
        intro h1
        have hyk : point u v r s (fibreCoord u v y) 1 = y := h1 ▸ point_coord huv ha hb
        obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 (norm_fibreCoord (u := u) (v := v) ha hb)
        refine (Knot.Link.mem_complement _ _).1 hy 0 θ ?_
        rw [← (sumTube h huv).core 0 θ, sumTube_apply, ← hyk, ← hθ]
        simp [sumTubeFun, bendDisc_zero]
      have d : 1 - ζ ≠ 0 := sub_ne_zero.2 hζ1.symm
      have hμ1 : φ' ζ ≠ 1 := fun h1 => by
        rw [div_eq_one_iff_eq d] at h1
        exact hζ0 (by linear_combination h1 / 2)
      have hμ2 : φ' ζ ≠ -1 := fun h1 => by
        rw [div_eq_iff d] at h1
        exact two_ne_zero (α := ℂ) (by linear_combination h1)
      have hx0 := planePoint_snd_ne_zero (w := φ' ζ) hf0
      obtain ⟨e1, e2⟩ := planeCoord_planePoint (w := φ' ζ) hf0
      have hmem : planePoint (φ' ζ) (fibreCoord u v y) ∈ knotDomain :=
        (mem_knotDomain_iff hx0).2 (by rw [e1]; exact ⟨hμ1, hμ2⟩)
      refine ⟨_, hmem, ?_⟩
      rw [extendAxis_of_ne hx0]
      simp only [F, e1]
      rw [point_congr e2, show φ (φ' ζ) = ζ by simp only [φ, φ']; field_simp; ring, hζ_def,
        point_coord huv ha hb]
    · refine Or.inl ⟨Knot.SphereTube.tubeMap 0 (t, 0), hax _ ((sndCoord_tubeMap_eq_zero_iff t 0).2
        rfl), ?_⟩
      rw [extendAxis_tubeMap hks.continuous hκ heq (fun τ => (hR τ).continuousAt) hR0
        (by simpa using hκ), hR0]

/-! ### The surgered great circle -/

/-- **The surgery on the great circle, as a sphere.** -/
theorem exists_axisModel (huv : u * r + v * s = 1)
    (hg : ∀ y, fstCoord y ≠ 0 →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ g y ∧ (Manifold.sphereOrientation 3).PreservesAt oM g y)
    (hinj : InjOn g {y | fstCoord y ≠ 0})
    (hks : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ k)
    (hko : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM k)
    (hcov : ∀ m, (∃ y, fstCoord y ≠ 0 ∧ g y = m) ∨ ∃ t, k (t, 0) = m)
    (hglue : ∀ t a θ : ℝ, g (point u v r s (Complex.exp (θ * Complex.I))
      (Complex.exp (((-a : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
        k (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)))
    (hkinj : ∀ t t' : ℝ, k (t, 0) = k (t', 0) → ∃ m : ℤ, t - t' = m * (2 * Real.pi))
    (havoid : ∀ t, ∀ y, fstCoord y ≠ 0 → g y ≠ k (t, 0)) :
    ∃ L : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      (∀ x ∈ axisDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ L x ∧
        (Manifold.sphereOrientation 3).PreservesAt oM L x) ∧
      InjOn L axisDomain ∧
      (∀ y₀, sndCoord y₀ = 0 → ∀ᶠ y in 𝓝 y₀, sndCoord y ≠ 0 →
        L (planePoint ((1 + orbitCoord r s y) / (1 - orbitCoord r s y)) (fibreCoord u v y)) =
          g y) ∧
      (∀ x ∈ axisDomain, ∀ y, sndCoord y = 0 → L x ≠ g y) ∧
      ∀ m, (∃ x ∈ axisDomain, L x = m) ∨ ∃ y, sndCoord y = 0 ∧ g y = m := by
  obtain ⟨ψ, φ, hψ, hφs, hl, hr, hgerm, R₀, hR₀⟩ := exists_mobius_extension
  set F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M := fun x =>
    g (point u v r s (sndCoord x) (φ (planeCoord x)))
  have hψ0 : ψ 0 = 1 := by simpa using hgerm.self_of_nhds
  have hx' : ∀ x ∈ axisDomain, sndCoord x ≠ 0 → φ (planeCoord x) ≠ 0 := by
    intro x hx hx0 h0
    refine (mem_axisDomain_iff hx0).1 hx ?_
    rw [← hr (planeCoord x), h0, hψ0]
  have hF : ∀ x ∈ axisDomain, sndCoord x ≠ 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) F x) := by
    intro x hx hx0
    have e1 := hx' x hx hx0
    obtain ⟨p1, p2⟩ := regular_changeOrbit (φ := φ) (φ' := ψ) huv hx0 hφs.contDiffAt e1
      hψ.contDiffAt (Eventually.of_forall hr)
    obtain ⟨g1, g2⟩ := hg _ (point_fst_ne_zero (u := u) (v := v) (r := r) (s := s) hx0 e1)
    refine ⟨g1.comp x p1, ?_⟩
    have hd : mfderiv (𝓡 3) (𝓡 3) F x = (mfderiv (𝓡 3) (𝓡 3) g _).comp
        (mfderiv (𝓡 3) (𝓡 3) (fun y => point u v r s (sndCoord y) (φ (planeCoord y))) x) :=
      mfderiv_comp x (g1.mdifferentiableAt (by simp)) (p1.mdifferentiableAt (by simp))
    rw [hd]
    exact (SurgeryData.bijective_mfderiv_of_preservesAt g2).comp p2
  have hax : ∀ x, sndCoord x = 0 → x ∈ axisDomain := fun x => mem_axisDomain_of_axis
  have hconn : IsPreconnected {x ∈ axisDomain | sndCoord x ≠ 0} := by
    have e : {x ∈ axisDomain | sndCoord x ≠ 0} =
        {x | sndCoord x ≠ 0 ∧ planeCoord x ∉ ({1} : Set ℂ)} := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun hx => ⟨hx.2, (mem_axisDomain_iff hx.2).1 hx.1⟩,
        fun hx => ⟨(mem_axisDomain_iff hx.1).2 hx.2, hx.1⟩⟩
    rw [e]
    exact isPreconnected_planeCoord_notMem (by simp)
  set R : ℝ × ℂ → ℝ × ℂ := fun z => (z.1, ((2 : ℝ) : ℂ) * z.2)
  set δ : ℝ := 1 / max R₀ 1
  have hδ : 0 < δ := by positivity
  have heq : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ < δ →
      F (Knot.SphereTube.tubeMap 0 (t, w)) = k (R (t, w)) := by
    intro t w hw hwδ
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hρ : 0 < (Knot.SphereTube.rho (t, w))⁻¹ := inv_pos.2 (Knot.SphereTube.rho_pos _)
    have hω : planeCoord (Knot.SphereTube.tubeMap 0 (t, w)) =
        Complex.exp (t * Complex.I) / (‖w‖ : ℂ) := by
      rw [planeCoord, fstCoord_tubeMap, sndCoord_tubeMap, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
    have hlarge : R₀ ≤ ‖Complex.exp (t * Complex.I) / (‖w‖ : ℂ)‖ := by
      rw [norm_div, norm_exp_mul_I, Complex.norm_real, norm_norm, le_div_iff₀ hn]
      rw [lt_div_iff₀ (by positivity)] at hwδ
      nlinarith [le_max_left R₀ 1]
    have h2 : φ (Complex.exp (t * Complex.I) / (‖w‖ : ℂ)) =
        Complex.exp (((-Real.log (2 * ‖w‖) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      rw [hR₀ _ hlarge, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg,
        Real.exp_log (by positivity), Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      field_simp
    have hw2 : R (t, w) = (t, Complex.exp ((Real.log (2 * ‖w‖) : ℂ) +
        (Complex.arg w : ℂ) * Complex.I)) := by
      simp only [R, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (mul_pos two_pos hn), Complex.ofReal_mul, mul_assoc,
        Complex.norm_mul_exp_arg_mul_I]
    rw [hw2, ← hglue]
    simp only [F, hω, h2, sndCoord_tubeMap]
    refine congrArg g (point_congr ?_)
    rw [dir_ofReal_mul hρ]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, dir_ofReal_mul hn]
  have hR : ∀ t, ContDiffAt ℝ ∞ R (t, 0) := fun t =>
    contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have hR0 : ∀ t, R (t, 0) = (t, 0) := fun t => by simp [R]
  refine ⟨extendAxis F k, fun x hx => isLocalDiffeomorphAt_extendAxis isOpen_axisDomain hax hconn
    hF hks hko hδ heq hR hR0 (fun t => preservesAt_scale contDiffAt_const two_pos t) hx,
    ?_, fun y₀ hy₀ => ?_, fun x hx y hy hxy => ?_, fun m => ?_⟩
  · refine injOn_extendAxis ?_ hkinj
      fun x hx hx0 t => havoid t _ (point_fst_ne_zero hx0 (hx' x hx hx0))
    rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ hxy
    have a1 := hx' x hx hx0
    have b1 := hx' y hy hy0
    exact eq_of_changeOrbit_eq huv hx0 hy0 a1 b1 (hr _) (hr _)
      (hinj (point_fst_ne_zero hx0 a1) (point_fst_ne_zero hy0 b1) hxy)
  · have hfst := fstCoord_ne_zero_of_sndCoord hy₀
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hgerm
    have hc : ContinuousAt (fun y => ‖sndCoord y‖ / ‖fstCoord y‖) y₀ :=
      continuous_sndCoord.norm.continuousAt.div continuous_fstCoord.norm.continuousAt
        (norm_ne_zero_iff.2 hfst)
    filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds (show ‖sndCoord y₀‖ / ‖fstCoord y₀‖ < ε by
      simp [hy₀, hε])), (isOpen_ne_fun continuous_fstCoord continuous_const).mem_nhds hfst]
      with y hy ha hb
    have hf0 := fibreCoord_ne_zero (u := u) (v := v) ha hb
    obtain ⟨e1, e2⟩ := planeCoord_planePoint
      (w := (1 + orbitCoord r s y) / (1 - orbitCoord r s y)) hf0
    rw [extendAxis_of_ne (planePoint_snd_ne_zero hf0)]
    simp only [F, e1]
    rw [point_congr e2, ← hball (y := orbitCoord r s y)
      (by rw [dist_zero_right, norm_orbitCoord ha hb]; exact hy), hl, point_coord huv ha hb]
  · by_cases hx0 : sndCoord x = 0
    · rw [extendAxis, if_pos hx0] at hxy
      exact havoid _ y (fstCoord_ne_zero_of_sndCoord hy) hxy.symm
    · rw [extendAxis_of_ne hx0] at hxy
      have e := hinj (point_fst_ne_zero hx0 (hx' x hx hx0)) (fstCoord_ne_zero_of_sndCoord hy) hxy
      rw [← e] at hy
      exact point_snd_ne_zero hx0 (hx' x hx hx0) hy
  · rcases hcov m with ⟨y, ha, rfl⟩ | ⟨t, rfl⟩
    · by_cases hb : sndCoord y = 0
      · exact Or.inr ⟨y, hb, rfl⟩
      refine Or.inl ?_
      have hζ0 := orbitCoord_ne_zero (r := r) (s := s) ha hb
      have hf0 := fibreCoord_ne_zero (u := u) (v := v) ha hb
      have hx0 := planePoint_snd_ne_zero (w := ψ (orbitCoord r s y)) hf0
      obtain ⟨e1, e2⟩ := planeCoord_planePoint (w := ψ (orbitCoord r s y)) hf0
      refine ⟨planePoint (ψ (orbitCoord r s y)) (fibreCoord u v y),
        (mem_axisDomain_iff hx0).2 ?_, ?_⟩
      · rw [e1, ← hψ0]
        exact hl.injective.ne hζ0
      · rw [extendAxis_of_ne hx0]
        simp only [F, e1]
        rw [point_congr e2, hl, point_coord huv ha hb]
    · refine Or.inl ⟨Knot.SphereTube.tubeMap 0 (t, 0), hax _ ((sndCoord_tubeMap_eq_zero_iff t 0).2
        rfl), ?_⟩
      rw [extendAxis_tubeMap hks.continuous hδ heq (fun τ => (hR τ).continuousAt) hR0
        (by simpa using hδ), hR0]

end Manifold3.TorusKnotSum

import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureForm
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleBox
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.EmbeddingOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger

/-!
# The orientation of the boxes in the handles of a Kirby diagram

A sphere in four-space bounds the ball outward normal first and the radius of the collar decreases
in the handle coordinate, so a handle reverses or keeps the product orientation as its tube keeps
or reverses that of space. Hence a fundamental cycle has degree one at the centre of each box.

## Main results

* `Canon.det_sphereVelocity`: inverse stereographic projection bounds the ball positively;
* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.isPositiveFrame_handle`
* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.isNullAway_handleBox`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open BoxCochain

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The velocity in `ℝ⁴` of inverse stereographic projection at `p` in the direction `a`. -/
def sphereVelocity (p a : E3) : E4 :=
  !₂[2 * a 0 / (sqLength p + 1) -
      2 * p 0 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2,
    2 * a 1 / (sqLength p + 1) -
      2 * p 1 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2,
    2 * a 2 / (sqLength p + 1) -
      2 * p 2 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2,
    2 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2]

theorem hasDerivAt_toSphereThree_line (p a : E3) :
    HasDerivAt (fun u : ℝ => (toSphereThree (p + u • a)).1) (sphereVelocity p a) 0 := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
    (f := fun (u : ℝ) (j : Fin 4) => (toSphereThree (p + u • a)).1 j) 0
    (hasDerivAt_pi.2 fun j => ?_)
  have hx : ∀ k : Fin 3, HasDerivAt (fun u : ℝ => (p + u • a) k) (a k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a k)).const_add (p k)
  have hq : HasDerivAt (fun u : ℝ => sqLength (p + u • a))
      (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) 0 := by
    refine ((((hx 0).pow 2).add ((hx 1).pow 2)).add ((hx 2).pow 2)).congr_deriv ?_
    simp
    ring
  have hd : sqLength p + 1 ≠ 0 := by unfold sqLength; positivity
  have hd' : sqLength (p + (0 : ℝ) • a) + 1 ≠ 0 := by simpa using hd
  fin_cases j
  · refine (((hx 0).const_mul 2).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp
  · refine (((hx 1).const_mul 2).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp
  · refine (((hx 2).const_mul 2).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp
  · refine ((hq.sub_const 1).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp; ring

/-- The outward normal followed by the velocities in three directions: the sphere bounds the ball
positively at every point of space. -/
theorem det_sphereVelocity (p a b c : E3) :
    Matrix.det (Matrix.of ![(toSphereThree p).1.ofLp, (sphereVelocity p a).ofLp,
      (sphereVelocity p b).ofLp, (sphereVelocity p c).ofLp]) =
      8 / (sqLength p + 1) ^ 3 * tripleProduct a b c := by
  have hd : sqLength p + 1 ≠ 0 := by unfold sqLength; positivity
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, tripleProduct, sphereVelocity,
    toSphereThree, SphereThree.mk']
  field_simp
  simp only [sqLength]
  ring

theorem fderiv_coe_toSphereThree (p a : E3) :
    fderiv ℝ (fun q => (toSphereThree q).1) p a = sphereVelocity p a := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hS : ContDiff ℝ ∞ fun q : E3 => (toSphereThree q).1 :=
    (contMDiff_coe_sphere.comp contMDiff_toSphereThree).contDiff
  refine HasDerivAt.unique ?_ (hasDerivAt_toSphereThree_line p a)
  have hline : HasDerivAt (fun u : ℝ => p + u • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
  exact ((hS.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

/-- The directions in a handle of the coordinate axes of a box, for a tube of sign `s`. -/
def boxFrame (s : ℝ) : Fin 4 → ℂ × ℂ :=
  ![(0, 1), (0, -s • Complex.I), (1, 0), (Complex.I, 0)]

/-- The linear map of four-space into a handle with these directions. -/
def boxLinear (s : ℝ) : E4 →L[ℝ] ℂ × ℂ :=
  ∑ k, (EuclideanSpace.proj k : E4 →L[ℝ] ℝ).smulRight (boxFrame s k)

theorem boxLinear_apply (s : ℝ) (u : E4) :
    boxLinear s u = (⟨u 2, u 3⟩, ⟨u 0, -s * u 1⟩) := by
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
    simp [boxLinear, boxFrame, Fin.sum_univ_four]
  ring

theorem bijective_boxLinear {s : ℝ} (hs : s ≠ 0) : Bijective (boxLinear s) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun p => !₂[p.2.re, -p.2.im / s, p.1.re, p.1.im], fun u => ?_, fun p => ?_⟩
  · ext i
    fin_cases i <;> simp [boxLinear_apply, hs]
  · refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [boxLinear_apply, mul_div_cancel₀ _ hs]

/-- A tube whose derivative at the origin is bijective has coordinates of non-zero triple
product there. -/
theorem tripleProduct_fderiv_ne_zero {t : ℝ × ℂ → E3} (ht : Bijective (fderiv ℝ t (0, 0))) :
    tripleProduct (fderiv ℝ t (0, 0) (1, 0)) (fderiv ℝ t (0, 0) (0, 1))
      (fderiv ℝ t (0, 0) (0, Complex.I)) ≠ 0 := by
  set a := fderiv ℝ t (0, 0)
  have h : LinearIndependent ℝ
      ![((1 : ℝ), (0 : ℂ)), ((0 : ℝ), (1 : ℂ)), ((0 : ℝ), Complex.I)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp [Fin.sum_univ_three, Prod.ext_iff, Complex.ext_iff] at hg
    intro i
    fin_cases i <;> simp [hg]
  have h' := (h.map' a.toLinearMap (LinearMap.ker_eq_bot.2 ht.1)).map'
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
  rw [show ⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ (⇑a.toLinearMap ∘
      ![((1 : ℝ), (0 : ℂ)), ((0 : ℝ), (1 : ℂ)), ((0 : ℝ), Complex.I)]) =
    (Matrix.of ![(a (1, 0)).ofLp, (a (0, 1)).ofLp, (a (0, Complex.I)).ofLp]).row from
    funext fun i => by fin_cases i <;> rfl] at h'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h')).ne_zero

namespace SpatialFramedLink.IsHandlebodyEmbedding

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [IsManifold (𝓡 4) ∞ W] {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {o : ManifoldOrientation (𝓡 4) W}
  {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {Δ : Fin F.numComponents → ℂ → E3}
  {ψ : E4 → W} {σ : {i // i ∉ S} → ℂ × ℂ → W}

variable (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ)

include h in
/-- The sign of a tube times the orientation of its coordinates is positive. -/
theorem tubeSign_mul_tripleProduct_pos (j : {i // i ∉ S}) :
    0 < h.tubeSign j * tripleProduct (fderiv ℝ (τ j) (0, 0) (1, 0))
      (fderiv ℝ (τ j) (0, 0) (0, 1)) (fderiv ℝ (τ j) (0, 0) (0, Complex.I)) := by
  set t := τ j
  set v : Fin (finrank ℝ (ℝ × ℂ)) → ℝ × ℂ := fun k =>
    SolidTorus.coverBasis (Fin.cast SolidTorus.finrank_cover k)
  have hv : IsPositiveFrame SolidTorus.coverOrientation v := by
    have := isPositiveFrame_orientation_self
      (SolidTorus.coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm))
    rw [show v = ⇑(SolidTorus.coverBasis.reindex (finCongr SolidTorus.finrank_cover.symm)) from
      funext fun k => by simp [v]]
    exact this
  have key : ∀ {o' : Orientation ℝ E3 (Fin (finrank ℝ E3))},
      PreservesOrientation (fderiv ℝ t (0, 0)).toLinearMap SolidTorus.coverOrientation o' →
      IsPositiveFrame o' fun k => ![fderiv ℝ t (0, 0) (1, 0), fderiv ℝ t (0, 0) (0, 1),
        fderiv ℝ t (0, 0) (0, Complex.I)] (Fin.cast finrank_euclideanSpace_fin k) := by
    rintro o' ⟨hh, hiff⟩
    refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun k => ?_)) ((hiff v).1 hv)
    show fderiv ℝ t (0, 0) (v _) = _
    have e : Fin.cast SolidTorus.finrank_cover (Fin.cast hh k) =
        Fin.cast finrank_euclideanSpace_fin k := rfl
    simp only [v, e]
    generalize Fin.cast finrank_euclideanSpace_fin k = m
    fin_cases m <;> simp [SolidTorus.coverBasis, Module.Basis.coe_ofEquivFun] <;> rfl
  have hdet : IsPositiveFrame (euclideanOrientation 3) (fun k => ![fderiv ℝ t (0, 0) (1, 0),
        fderiv ℝ t (0, 0) (0, 1), fderiv ℝ t (0, 0) (0, Complex.I)]
          (Fin.cast finrank_euclideanSpace_fin k)) ↔
      0 < tripleProduct (fderiv ℝ t (0, 0) (1, 0)) (fderiv ℝ t (0, 0) (0, 1))
        (fderiv ℝ t (0, 0) (0, Complex.I)) := by
    rw [isPositiveFrame_euclidean_det, tripleProduct, ← Matrix.det_transpose]
    refine iff_of_eq (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => 0 < M.det) ?_)
    ext i k
    fin_cases i <;> rfl
  rcases preservesOrientationAt_or_neg (o := SolidTorus.coverManifoldOrientation)
    (o' := standardOrientation 3) (f := t) (x := 0)
    (by rw [differential, mfderiv_eq_fderiv]; exact h.tubes.1.deriv_bijective j 0) with hp | hp
  · have hp' := hp
    rw [PreservesOrientationAt, differential, mfderiv_eq_fderiv] at hp'
    rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_positive hp, if_pos rfl, Int.cast_one,
      one_mul]
    exact hdet.1 (key hp')
  · have hp' := hp
    rw [PreservesOrientationAt, differential, mfderiv_eq_fderiv] at hp'
    rw [tubeSign, h.tubes.1.linkingNumber_tubeMeridian_of_negative hp, if_pos rfl, Int.cast_neg,
      Int.cast_one, neg_one_mul, neg_pos]
    exact lt_of_le_of_ne (not_lt.1 fun h' => (hdet.2 h').not_neg (key hp'))
      (tripleProduct_fderiv_ne_zero (h.tubes.1.deriv_bijective j _))

include h in
/-- The handle carries its box directions to a positive frame. -/
theorem isPositiveFrame_handle (i : {i // i ∉ S}) (p : ℂ × ℂ) :
    IsPositiveFrame (o.orient (σ i p)) fun k => differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) p
      (boxFrame (h.tubeSign i) (Fin.cast finrank_euclideanSpace_fin k)) := by
  set s := h.tubeSign i
  have hs : s ≠ 0 := left_ne_zero_of_mul (h.tubeSign_mul_tripleProduct_pos i).ne'
  have hE : finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  let f : E4 → W := σ i ∘ boxLinear s
  have hσd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) q := fun q =>
    (h.handle_localDiffeomorph i q).contMDiffAt.mdifferentiableAt (by simp)
  have hd : ∀ x v, differential (𝓡 4) (𝓡 4) f x v =
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) (boxLinear s x) (boxLinear s v) := fun x v => by
    show mfderiv (𝓡 4) (𝓡 4) f x v = _
    rw [((hσd _).hasMFDerivAt.comp x (boxLinear s).hasFDerivAt.hasMFDerivAt).mfderiv]
    rfl
  have hb : ∀ x, Bijective (differential (𝓡 4) (𝓡 4) f x) := fun x => by
    rw [show (differential (𝓡 4) (𝓡 4) f x : E4 → E4) =
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) (boxLinear s x) ∘ boxLinear s from funext (hd x)]
    exact (bijective_differential (h.handle_localDiffeomorph i _) (by simp)).comp
      (bijective_boxLinear hs)
  have hc : ∀ x, ContMDiffAt (𝓡 4) (𝓡 4) 1 f x := fun x =>
    ((h.handle_localDiffeomorph i _).contMDiffAt.comp x
      (boxLinear s).contDiff.contMDiff.contMDiffAt).of_le (by simp)
  have hstd : IsPositiveFrame (euclideanOrientation 4)
      fun k => EuclideanSpace.single (Fin.cast hE k) (1 : ℝ) := by
    rw [isPositiveFrame_euclidean_det]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hbase : ∀ k, boxLinear s (EuclideanSpace.single k 1) = boxFrame s k := fun k => by
    rw [boxLinear_apply]
    fin_cases k <;> simp [boxFrame, Prod.ext_iff, Complex.ext_iff]
  -- the point `(2, 0)` of the collar
  set A := fderiv ℝ (τ i) ((0 : ℝ), (0 : ℂ))
  set q₀ := τ i ((0 : ℝ), (0 : ℂ))
  set x₀ : E4 := EuclideanSpace.single 2 2
  have hx₀ : boxLinear s x₀ = ((2 : ℂ), 0) := by
    rw [boxLinear_apply]
    simp [x₀, Prod.ext_iff, Complex.ext_iff]
  set ρ := Link.collarRadius 2 with hρ
  have hρpos : 0 < ρ := Real.sqrt_pos.2 (by norm_num)
  set x := ρ • (toSphereThree q₀).1
  have hx : x ∈ F.toLink.dottedBall S Δ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, mem_sphere_zero_iff_norm.1
        (toSphereThree q₀).2, mul_one, Real.norm_of_nonneg hρpos.le, hρ, Link.collarRadius,
        Real.sqrt_lt' one_pos]
      norm_num
    · rintro (⟨j, hj, t, r, hr, e⟩ | ⟨j, hj, z, hz, e⟩)
      · have := congrArg (fun y : E4 => ‖y‖) e
        simp only [x, norm_smul, mem_sphere_zero_iff_norm.1 (Subtype.prop _), mul_one,
          Real.norm_of_nonneg hρpos.le, Real.norm_of_nonneg (le_trans (by norm_num) hr.1)] at this
        rw [this] at hρpos
        have e' : (toSphereThree q₀).1 = (toSphereThree (F.curve j t)).1 :=
          smul_right_injective E4 hρpos.ne' (by simpa [x, this] using e)
        have e'' : τ i (0, 0) = τ j (t, 0) :=
          (toSphereThree_injective (Subtype.ext e')).trans (h.tubes.1.core j t).symm
        exact i.2 ((h.tubes.1.eq_imp i j _ _ e'').1 ▸ hj)
      · have := congrArg (fun y : E4 => ‖y‖) e
        simp only [x, norm_smul, mem_sphere_zero_iff_norm.1 (Subtype.prop _), mul_one,
          Real.norm_of_nonneg hρpos.le] at this
        have h2 : ρ ^ 2 = 5 / 8 := by
          rw [hρ, Link.collarRadius, Real.sq_sqrt (by norm_num)]; norm_num
        rw [this] at h2
        norm_num at h2
  have hψd : MDifferentiableAt (𝓡 4) (𝓡 4) ψ x :=
    (h.ball_localDiffeomorph x hx).contMDiffAt.mdifferentiableAt (by simp)
  -- curves in the collar
  have hcurve : ∀ {c : ℝ → ℂ × ℂ} {γ : ℝ → E4} {v : ℂ × ℂ} {w : E4},
      HasDerivAt c v 0 → HasDerivAt γ w 0 → c 0 = ((2 : ℂ), 0) → γ 0 = x →
      (∀ᶠ u in 𝓝 (0 : ℝ), σ i (c u) = ψ (γ u)) →
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) ((2 : ℂ), 0) v = differential (𝓡 4) (𝓡 4) ψ x w := by
    intro c γ v w hc hγ hc0 hγ0 he
    rw [← hc0, ← hγ0]
    rw [← hγ0] at hψd
    have h1 := (hψd.hasMFDerivAt.comp 0 hγ.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := σ i ∘ c) he
    have h2 := hasMFDerivAt_unique ((hσd _).hasMFDerivAt.comp 0 hc.hasFDerivAt.hasMFDerivAt) h1
    have h3 : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) (c 0) ((1 : ℝ) • v) =
        mfderiv (𝓡 4) (𝓡 4) ψ (γ 0) ((1 : ℝ) • w) := congrArg (fun D => D (1 : ℝ)) h2
    simp only [one_smul] at h3
    exact h3
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hS : ContDiff ℝ ∞ fun q : E3 => (toSphereThree q).1 :=
    (contMDiff_coe_sphere.comp contMDiff_toSphereThree).contDiff
  have htube : ∀ {k : ℝ → ℝ × ℂ} {v : ℝ × ℂ}, HasDerivAt k v 0 → k 0 = (0, 0) →
      HasDerivAt (fun u => ρ • (toSphereThree (τ i (k u))).1)
        (ρ • sphereVelocity q₀ (A v)) 0 := fun {k v} hk hk0 => by
    rw [← fderiv_coe_toSphereThree]
    exact ((hS.differentiable (by simp) q₀).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((((h.tubes.1.smooth i).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hk hk0.symm) (by simp [q₀, hk0])).const_smul ρ
  obtain ⟨d, hd0, hdρ⟩ : ∃ d < 0, HasDerivAt (fun u : ℝ => Link.collarRadius (2 + u)) d 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add 2).pow 2).inv
      (by norm_num)).const_add 1 |>.div_const 2 |>.sqrt (by norm_num)
    refine ⟨_, ?_, h1⟩
    simp
    norm_num
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  let U : Fin 4 → E4 := ![ρ • sphereVelocity q₀ (A (0, 1)),
    ρ • sphereVelocity q₀ (A (0, -s • Complex.I)), d • (toSphereThree q₀).1,
    ρ • sphereVelocity q₀ (A ((4 * Real.pi)⁻¹, 0))]
  have hu0 : unitPoint 0 = 1 := by simp [unitPoint]
  have hatt : ∀ (t : ℝ) (z : ℂ) (r : ℝ), 1 < r →
      σ i ((r : ℂ) * unitPoint t, z) = ψ (Link.collarRadius r • (toSphereThree (τ i (t, z))).1) :=
    fun t z r hr => h.attach i t z r hr
  have hvel : ∀ k, differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) ((2 : ℂ), 0) (boxFrame s k) =
      differential (𝓡 4) (𝓡 4) ψ x (U k) := by
    intro k
    fin_cases k
    · refine hcurve (c := fun u => ((2 : ℂ), (u : ℂ)))
        ((hasDerivAt_const 0 (2 : ℂ)).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp)
        (htube (k := fun u => (0, (u : ℂ))) ((hasDerivAt_const 0 (0 : ℝ)).prodMk
          (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)) (by simp) (by simp [x, q₀]) ?_
      exact Eventually.of_forall fun u => by
        simpa [hu0] using hatt 0 (u : ℂ) 2 one_lt_two
    · refine hcurve (c := fun u => ((2 : ℂ), u • (-s • Complex.I)))
        ((hasDerivAt_const 0 (2 : ℂ)).prodMk
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (-s • Complex.I)))
        (htube (k := fun u => (0, u • (-s • Complex.I))) ((hasDerivAt_const 0 (0 : ℝ)).prodMk
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (-s • Complex.I))) (by simp))
        (by simp) (by simp [x, q₀]) ?_
      exact Eventually.of_forall fun u => by
        simpa [hu0] using hatt 0 (u • (-s • Complex.I)) 2 one_lt_two
    · refine hcurve (c := fun u => (((2 + u : ℝ) : ℂ), (0 : ℂ)))
        ((((hasDerivAt_id (0 : ℝ)).const_add 2).ofReal_comp).prodMk (hasDerivAt_const 0 _))
        (hdρ.smul_const _) (by simp) (by simp [x, q₀, hρ]) ?_
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
      simpa [hu0] using hatt 0 0 (2 + u) (by linarith [mem_Ioi.1 hu])
    · refine hcurve (c := fun u => (2 * unitPoint ((4 * Real.pi)⁻¹ * u), (0 : ℂ))) ?_
        (htube (k := fun u => ((4 * Real.pi)⁻¹ * u, 0))
          ((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((4 * Real.pi)⁻¹) :
            HasDerivAt (fun u => (4 * Real.pi)⁻¹ * u) ((4 * Real.pi)⁻¹) 0).prodMk
            (hasDerivAt_const 0 _)) (by simp)) (by simp [hu0]) (by simp [x, q₀]) ?_
      · refine (((hasDerivAt_unitPoint 0).scomp_of_eq (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_mul ((4 * Real.pi)⁻¹)) (by simp)).const_mul
            (2 : ℂ)).prodMk (hasDerivAt_const 0 _) |>.congr_deriv ?_
        have := Real.pi_pos.ne'
        simp [boxFrame, hu0, Complex.ext_iff]
        field_simp
        ring
      · exact Eventually.of_forall fun u => by
          simpa using hatt ((4 * Real.pi)⁻¹ * u) 0 2 one_lt_two
  have hdet : 0 < (Matrix.of fun a b : Fin 4 => U b a).det := by
    have e : A ((4 * Real.pi)⁻¹, 0) = ((4 * Real.pi)⁻¹) • A (1, 0) := by
      rw [← map_smul]; simp
    have e' : A (0, -s • Complex.I) = -s • A (0, Complex.I) := by rw [← map_smul]; simp
    have hl : ∀ (c : ℝ) (v : E3), sphereVelocity q₀ (c • v) = c • sphereVelocity q₀ v :=
      fun c v => by rw [← fderiv_coe_toSphereThree, ← fderiv_coe_toSphereThree, map_smul]
    have key : (Matrix.of fun a b : Fin 4 => U b a).det =
        (-d) * (4 * Real.pi)⁻¹ * ρ ^ 3 * (8 / (sqLength q₀ + 1) ^ 3) *
          (s * tripleProduct (A (1, 0)) (A (0, 1)) (A (0, Complex.I))) := by
      rw [mul_assoc _ (8 / _) _, ← mul_left_comm s, ← det_sphereVelocity]
      simp only [U, e, e', hl]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [key]
    have hpi := Real.pi_pos
    have hq : 0 < sqLength q₀ + 1 := by unfold sqLength; positivity
    exact mul_pos (by have := neg_pos.2 hd0; positivity)
      (h.tubeSign_mul_tripleProduct_pos i)
  have hpos0 : PreservesOrientationAt (standardOrientation 4) o f x₀ := by
    refine preservesOrientation_of_isPositiveFrame (hb x₀) hstd rfl ?_
    have hψp : PreservesOrientation (differential (𝓡 4) (𝓡 4) ψ x).toLinearMap
        (euclideanOrientation 4) (o.orient (ψ x)) :=
      preservesOrientation_of_isPositiveFrame
        (bijective_differential (h.ball_localDiffeomorph x hx) (by simp)) hstd rfl
        (h.ball_oriented x hx)
    obtain ⟨_, hψp⟩ := hψp
    have hU := (hψp fun k => U (Fin.cast hE k)).1 (by
      rw [isPositiveFrame_euclidean_det]
      simpa using hdet)
    have hpt : f x₀ = ψ x := by
      show σ i (boxLinear s x₀) = _
      rw [hx₀]
      simpa [hu0, x, q₀, hρ] using hatt 0 0 2 one_lt_two
    rw [hpt]
    refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun k => ?_)) hU
    symm
    show differential (𝓡 4) (𝓡 4) f x₀ (EuclideanSpace.single _ 1) = _
    rw [hd, hx₀, hbase, hvel]
    rfl
  obtain ⟨y, rfl⟩ := (bijective_boxLinear hs).2 p
  have hy := isPositiveFrame_of_preservesOrientationAt_standard
    (hpos0.of_isPreconnected isPreconnected_univ (fun y _ => hc y) (fun y _ => hb y)
      (mem_univ x₀) (mem_univ y))
  refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun k => ?_)) hy
  rw [hd, hbase]

/-- A fundamental cycle has degree one at the centre of each box. -/
theorem isNullAway_handleBox [T2Space W] {c : singularChains W 4} (hc : IsFundamentalCycle o c)
    (i : {i // i ∉ S}) :
    IsNullAway {h.handleBox h.tubeSign i (cubeCenter 4)}
      (c - pushChain (h.handleBox h.tubeSign i) 4 (cubeChain 4)) := by
  set s := h.tubeSign i
  have hs : s ≠ 0 := left_ne_zero_of_mul (h.tubeSign_mul_tripleProduct_pos i).ne'
  let Φ : E4 ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ
  let T : C(Fin 4 → ℝ, E4) := ⟨Φ.symm, Φ.symm.continuous⟩
  obtain ⟨v, t₀, ht₀, hvt, hdet, hnull⟩ := exists_isNullAway_cubeChain_four_sub T fun x i => rfl
  set p := T (cubeCenter 4)
  let g : C(E4, W) := (h.handleBox h.tubeSign i).comp ⟨Φ, Φ.continuous⟩
  have hE : finrank ℝ E4 = 3 + 1 := finrank_euclideanSpace_fin
  set o₀ : ManifoldOrientation (𝓡 4) E4 := standardOrientation 4
  have hσ : HasLocalOrientationClass o₀ p (straightSimplex v).toChain := by
    refine hasLocalOrientationClass_chartSimplex (x := p) (v := v) hE (mem_extChartAt_source p)
      BoundarylessManifold.isInteriorPoint ?_ (by simp [chartAt_self_eq])
      (fun t => by simp [chartAt_self_eq]) ?_ ht₀ (by simpa [chartAt_self_eq] using hvt)
    · rw [show tangentCoordChange (𝓡 4) p p p = ContinuousLinearMap.id ℝ E4 from
        ContinuousLinearMap.ext fun e => tangentCoordChange_self (mem_extChartAt_source p)]
      exact preservesOrientation_id _
    · show IsPositiveFrame (euclideanOrientation 4) _
      rw [isPositiveFrame_euclidean_det]
      exact hdet
  have hp : ∀ k, p k = 1 / 2 := fun k => rfl
  have hF : HasFDerivAt (fun x : E4 => Link.boxMap s (Φ x)) (boxLinear s) p := by
    let Lξ : E4 →L[ℝ] ℂ := (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).smulRight Complex.I
    let Lη : E4 →L[ℝ] ℂ := (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ).smulRight (-s • Complex.I)
    have hξ : HasFDerivAt (fun x : E4 => offCocorePair (Φ x)) Lξ p := by
      rw [show (fun x : E4 => offCocorePair (Φ x)) = fun x => Lξ x - Lξ p from funext fun x => by
        apply Complex.ext <;> simp [centredPair, Lξ, Φ, hp]]
      exact Lξ.hasFDerivAt.sub_const _
    have hη : HasFDerivAt (fun x : E4 => (Link.boxMap s (Φ x)).2) Lη p := by
      rw [show (fun x : E4 => (Link.boxMap s (Φ x)).2) = fun x => Lη x - Lη p from
          funext fun x => by
        apply Complex.ext <;> simp [Link.boxMap, Lη, Φ, hp]
        ring]
      exact Lη.hasFDerivAt.sub_const _
    have h0 : offCocorePair (Φ p) = 0 := by
      apply Complex.ext <;> simp [centredPair, Φ, hp]
    have hsq : HasFDerivAt (fun x : E4 => (Link.boxMap s (Φ x)).1) Lξ p := by
      have h1 := ((h0.symm ▸ hasFDerivAt_squeeze_zero one_pos :
        HasFDerivAt (squeeze 1) _ (offCocorePair (Φ p))).comp p hξ)
      rw [one_smul, ContinuousLinearMap.id_comp] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      show (Link.boxMap s (Φ x)).1 = squeeze 1 (offCocorePair (Φ x))
      rw [Link.boxMap_fst, squeeze_eq one_pos, one_mul]
    refine (hsq.prodMk hη).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => Prod.ext ?_ ?_ <;> apply Complex.ext <;>
      simp [boxLinear_apply, Lξ, Lη]
    ring
  set q : ℂ × ℂ := Link.boxMap s (Φ p)
  have hd : HasMFDerivAt (𝓡 4) (𝓡 4) g p
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) q).comp (boxLinear s)) :=
    HasMFDerivAt.comp (g := σ i) (f := fun x : E4 => Link.boxMap s (Φ x)) p
      ((h.handle_localDiffeomorph i q).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      hF.hasMFDerivAt
  have hgp : g p = σ i q := rfl
  have ho : PreservesOrientation (differential (𝓡 4) (𝓡 4) g p).toLinearMap
      (o₀.orient p) (o.orient (g p)) := by
    have hA : ∀ x, differential (𝓡 4) (𝓡 4) g p x =
        differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) q (boxLinear s x) := fun x => by
      show mfderiv (𝓡 4) (𝓡 4) g p x = _
      rw [hd.mfderiv]
      rfl
    have hbij : Bijective (differential (𝓡 4) (𝓡 4) g p) := by
      rw [show (differential (𝓡 4) (𝓡 4) g p : E4 → E4) =
        differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (σ i) q ∘ boxLinear s from funext hA]
      exact (bijective_differential (h.handle_localDiffeomorph i q) (by simp)).comp
        (bijective_boxLinear hs)
    have hstd : IsPositiveFrame (euclideanOrientation 4)
        fun k => EuclideanSpace.single (Fin.cast hE k : Fin 4) (1 : ℝ) := by
      rw [isPositiveFrame_euclidean_det]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    refine preservesOrientation_of_isPositiveFrame hbij hstd rfl ?_
    rw [hgp]
    refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun k => ?_))
      (h.isPositiveFrame_handle i q)
    symm
    show differential (𝓡 4) (𝓡 4) g p (EuclideanSpace.single (Fin.cast hE k : Fin 4) 1) = _
    rw [hA]
    congr 1
    show _ = boxFrame s (Fin.cast hE k : Fin 4)
    generalize (Fin.cast hE k : Fin 4) = m
    fin_cases m <;> simp [boxFrame, boxLinear_apply, Prod.ext_iff, Complex.ext_iff]
  have hinj : ∀ x, g x = g p → x = p := fun x hx =>
    Φ.injective ((h.isOpenEmbedding_handleBox i hs).injective hx)
  have hclass := hσ.pushChain (o' := o) (f := g) hE BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint hd.mdifferentiableAt ho hinj
  have hmaps : MapsTo g ({p} : Set E4)ᶜ ({g p} : Set W)ᶜ := fun x hx e => hx (hinj x e)
  have hpush := hnull.pushChain g hmaps
  rw [map_sub, ← pushChain_comp, show g.comp T = h.handleBox h.tubeSign i from
    ContinuousMap.ext fun x => congrArg (h.handleBox h.tubeSign i) (Φ.apply_symm_apply x)] at hpush
  obtain ⟨τ', s', b', hτ', hb'⟩ := hc.2 (g p) BoundarylessManifold.isInteriorPoint
  have hcp : HasLocalOrientationClass o (g p) c := ⟨τ', s', hτ', b', hb'⟩
  have := (hcp.isNullAway_sub BoundarylessManifold.isInteriorPoint hclass).sub hpush
  rw [sub_sub_sub_cancel_right] at this
  rwa [show g p = h.handleBox h.tubeSign i (cubeCenter 4) from congrArg (h.handleBox h.tubeSign i)
      (Φ.apply_symm_apply _)] at this

end SpatialFramedLink.IsHandlebodyEmbedding

end Canon

end

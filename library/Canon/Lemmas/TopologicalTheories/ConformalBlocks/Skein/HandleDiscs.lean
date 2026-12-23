/-
The discs and the seam coordinates of a glueing.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Canon.Lemmas.LinearAlgebra.RayMapRigidity
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The discs of a glueing

Every glueing of a marked surface has discs: about each of the two points an embedded plane, so
that the map of rays is conjugation.  They are chosen inside the polar coordinates of the glueing,
so that they come with coordinates about the whole seam of the glued surface: `ρ + θ i` is the
point `ρ exp (θ i)` of the first disc for `ρ > 0`, the point `-ρ exp (-θ i)` of the second for
`ρ < 0`, and a point of the seam for `ρ = 0`.

## Main definitions

* `FarTopology.ConformalBlocks.seamTurn`: the point `ρ exp (θ i)` of `ρ + θ i`.
* `FarTopology.ConformalBlocks.SeamDiscs G`: the discs with the coordinates about the seam.

## Main results

* `FarTopology.ConformalBlocks.nonempty_seamDiscs`.
* `FarTopology.ConformalBlocks.exists_isGlueingDiscs`.
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The point `ρ exp (θ i)` of the plane with signed radius `ρ` and angle `θ`. -/
def seamTurn (ζ : ℂ) : ℂ :=
  ζ.re * Complex.exp (ζ.im * Complex.I)

/-- The signed radius and the angle give a smooth map. -/
theorem contDiff_seamTurn : ContDiff ℝ ∞ seamTurn :=
  (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const).cexp

/-- The length of the point is the absolute radius. -/
theorem norm_seamTurn (ζ : ℂ) : ‖seamTurn ζ‖ = |ζ.re| := by
  rw [seamTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
    Real.norm_eq_abs]

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Discs of the glueing `G` with coordinates about its seam. -/
structure SeamDiscs (G : S.Glueing p q c S') where
  /-- The disc about the first point. -/
  P : ℂ → S.surface.carrier
  /-- The disc about the second point. -/
  Q : ℂ → S.surface.carrier
  /-- The coordinates about the seam. -/
  coord : ℂ → S'.surface.carrier
  /-- The two discs are discs of the glueing. -/
  isGlueingDiscs : IsGlueingDiscs c P Q
  /-- The coordinates are local diffeomorphisms. -/
  regular_coord : ∀ ζ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ coord ζ
  /-- They preserve orientation. -/
  preserves_coord : ∀ ζ, planeOrientation.PreservesAt S'.surface.orientation coord ζ
  /-- The imaginary axis goes to the seam. -/
  coord_mem_seam : ∀ ζ : ℂ, ζ.re = 0 → coord ζ ∈ range G.seam
  /-- Every point of the seam has coordinates. -/
  exists_coord_eq : ∀ u, ∃ θ : ℝ, coord (θ * Complex.I) = G.seam u
  /-- On the right is the first disc. -/
  collapse_pos : ∀ ζ : ℂ, 0 < ζ.re → G.collapse (coord ζ) = P (seamTurn ζ)
  /-- On the left is the second disc, conjugated. -/
  collapse_neg : ∀ ζ : ℂ, ζ.re < 0 → G.collapse (coord ζ) = Q (-starRingEnd ℂ (seamTurn ζ))
  /-- On the seam the coordinates determine the direction. -/
  exp_eq_of_coord_eq : ∀ ζ ζ' : ℂ, ζ.re = 0 → ζ'.re = 0 → coord ζ = coord ζ' →
    Complex.exp (ζ.im * Complex.I) = Complex.exp (ζ'.im * Complex.I)

namespace SeamDiscsExist

/-- The plane as the Euclidean plane. -/
abbrev toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- A point given by radius and angle, in the Euclidean plane. -/
theorem toPlane_polar (r θ : ℝ) :
    toPlane (r * Complex.exp (θ * Complex.I)) = polar r θ := by
  ext i
  fin_cases i <;> simp [toPlane, polar, Complex.exp_re, Complex.exp_im]

/-- The odd squeeze of the line into `(-1, 1)`. -/
def squeeze (ρ : ℝ) : ℝ :=
  (√(1 + ρ ^ 2))⁻¹ * ρ

/-- The squeeze keeps the open interval `(-1, 1)`. -/
theorem abs_squeeze_lt (ρ : ℝ) : |squeeze ρ| < 1 := by
  have h : |ρ| < √(1 + ρ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ρ) (by linarith)
  have h0 : 0 < √(1 + ρ ^ 2) := (abs_nonneg ρ).trans_lt h
  rw [squeeze, abs_mul, abs_inv, abs_of_pos h0, inv_mul_lt_iff₀ h0, mul_one]
  exact h

/-- The squeeze keeps the sign. -/
theorem squeeze_pos {ρ : ℝ} (h : 0 < ρ) : 0 < squeeze ρ :=
  mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) h

/-- The squeeze keeps the sign. -/
theorem squeeze_neg {ρ : ℝ} (h : ρ < 0) : squeeze ρ < 0 :=
  mul_neg_of_pos_of_neg (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) h

/-- The squeeze is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by
    simp only [id_eq]; positivity).inv fun x => (Real.sqrt_pos.2 (by
      simp only [id_eq]; positivity)).ne').mul contDiff_id

/-- The squeeze has positive derivative. -/
theorem exists_hasDerivAt_squeeze (ρ : ℝ) : ∃ d > (0 : ℝ), HasDerivAt squeeze d ρ := by
  have h0 : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have h1 := (((hasDerivAt_id ρ).pow 2).const_add (1 : ℝ)).sqrt (by simpa using h0.ne')
  have h2 := (h1.inv (by simpa using hs.ne')).mul (hasDerivAt_id ρ)
  refine ⟨_, ?_, h2⟩
  simp only [id_eq, Pi.inv_apply, Pi.pow_apply, Nat.cast_ofNat, mul_one,
    show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  have h3 : √(1 + ρ ^ 2) * √(1 + ρ ^ 2) = 1 + ρ ^ 2 := Real.mul_self_sqrt h0.le
  field_simp
  nlinarith

/-- The squeeze of a point on a line through the centre. -/
theorem univUnitBall_mul {e : ℂ} (he : ‖e‖ = 1) (ρ : ℝ) :
    (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) (ρ * e) = squeeze ρ * e := by
  simp only [OpenPartialHomeomorph.univUnitBall_apply, norm_mul, he, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.real_smul, squeeze]
  push_cast
  ring

/-- The shrinking of the plane commutes with isometries. -/
theorem univUnitBall_map (L : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) :
    (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) (L z) =
      L ((OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z) := by
  simp only [OpenPartialHomeomorph.univUnitBall_apply, LinearIsometryEquiv.norm_map, map_smul]

/-- The shrinking of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_univUnitBall (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z :=
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).toPartialEquiv with
      open_source := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).open_source
      open_target := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        rw [OpenPartialHomeomorph.univUnitBall_target]
        exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }
  Φ.isLocalDiffeomorphAt _ _ _ (mem_univ z)

/-- The shrinking has the identity as differential at the centre. -/
theorem hasFDerivAt_univUnitBall :
    HasFDerivAt (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun z : ℂ => (√(1 + ‖z‖ ^ 2))⁻¹) 0 :=
    ((contDiff_const (c := (1 : ℝ))).add (contDiff_norm_sq ℝ) |>.sqrt
      (fun z : ℂ => by positivity) |>.inv fun z => by positivity).differentiable
        (n := ∞) (by simp) 0
  refine ((hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))).congr_fderiv
    ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · ext v
    simp
  · simp [OpenPartialHomeomorph.univUnitBall_apply]

variable {M : Type}

/-- The plane read through `f`, shrunk to the radius `k` and turned by `L`. -/
def turnedDisc (f : EuclideanSpace ℝ (Fin 2) → M) (k : ℝ) (L : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) : M :=
  f (toPlane (k • L ((OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z)))

/-- The point of the plane which is read. -/
theorem norm_lt {k : ℝ} (hk : 0 < k) (L : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) :
    ‖toPlane (k • L ((OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z))‖ < k := by
  rw [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg hk.le]
  have h := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at h
  exact mul_lt_of_lt_one_right hk h

/-- The linear part of a disc. -/
def linearPart {k : ℝ} (hk : k ≠ 0) (L : ℂ ≃ₗᵢ[ℝ] ℂ) : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (L.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 k hk))).trans
    toPlane.toContinuousLinearEquiv

variable {f : EuclideanSpace ℝ (Fin 2) → M} {k : ℝ} {L : ℂ ≃ₗᵢ[ℝ] ℂ}

/-- A disc is injective. -/
theorem injective_turnedDisc (hk : 0 < k)
    (hf : InjOn f (ball (0 : EuclideanSpace ℝ (Fin 2)) k)) : Injective (turnedDisc f k L) := by
  intro z w h
  have h1 := hf (mem_ball_zero_iff.2 (norm_lt hk L z)) (mem_ball_zero_iff.2 (norm_lt hk L w)) h
  exact OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
    (L.injective (smul_right_injective ℂ hk.ne' (toPlane.injective h1)))

/-- A disc lies in the image of the ball. -/
theorem range_turnedDisc_subset (hk : 0 < k) : range (turnedDisc f k L) ⊆ f '' ball 0 k := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, mem_ball_zero_iff.2 (norm_lt hk L z), rfl⟩

/-- The centre of a disc. -/
theorem turnedDisc_zero : turnedDisc f k L 0 = f 0 := by
  simp [turnedDisc]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A disc read inside the domain of regularity is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_turnedDisc (hk : 0 < k)
    (hf : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) k,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (turnedDisc f k L) z :=
  IsLocalDiffeomorphAt.comp (𝓡 2) M
    (IsLocalDiffeomorphAt.comp (𝓡 2) _ (isLocalDiffeomorphAt_univUnitBall z)
      ((linearPart hk.ne' L).toDiffeomorph.isLocalDiffeomorph _))
    (hf _ (mem_ball_zero_iff.2 (norm_lt hk L z)))

/-- The differential of a disc at its centre. -/
theorem mfderiv_turnedDisc (hk : 0 < k) (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f 0) (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (turnedDisc f k L) 0 z : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡 2) f 0 (toPlane (k • L z)) := by
  have hg : HasFDerivAt
      (fun w => toPlane (k • L ((OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) w)))
      (((linearPart hk.ne' L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))).comp
        (ContinuousLinearMap.id ℝ ℂ)) 0 :=
    (linearPart hk.ne' L).hasFDerivAt.comp 0 hasFDerivAt_univUnitBall
  have h0 : toPlane (k • L ((OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) 0)) = 0 := by simp
  show (mfderiv 𝓘(ℝ, ℂ) (𝓡 2)
    (f ∘ fun w => toPlane (k • L ((OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) w))) 0 z :
      EuclideanSpace ℝ (Fin 2)) = _
  rw [mfderiv_comp 0 (show MDifferentiableAt (𝓡 2) (𝓡 2) f _ by rwa [h0])
    hg.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hg.fderiv, h0]
  rfl

/-- A smooth map of the plane with invertible differential at the origin is a coordinate map of
a small ball into a given neighbourhood. -/
theorem exists_radius [IsManifold (𝓡 2) ∞ M] (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f)
    (hb : Bijective (mfderiv (𝓡 2) (𝓡 2) f 0)) {U : Set M} (hU : U ∈ 𝓝 (f 0)) :
    ∃ r > (0 : ℝ), (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f x) ∧ InjOn f (ball 0 r) ∧ f '' ball 0 r ⊆ U := by
  obtain ⟨Φ, h0, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun x => hf x) hb
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds h0)
    (hf.continuous.continuousAt.preimage_mem_nhds hU))
  refine ⟨r, hr, fun x hx => ⟨Φ, (hsub hx).1, hΦ⟩, fun x hx y hy h => ?_,
    image_subset_iff.2 fun x hx => (hsub hx).2⟩
  refine Φ.injOn (hsub hx).1 (hsub hy).1 ?_
  rw [hΦ (hsub hx).1, hΦ (hsub hy).1] at h
  exact h

/-- Conjugation reverses the orientation of the plane. -/
theorem preservesAt_neg_conj (z : ℂ) :
    planeOrientation.PreservesAt (-planeOrientation) (starRingEnd ℂ) z := by
  let A : ℂ ≃ₗ[ℝ] ℂ := Complex.conjAe.toLinearEquiv
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T v)
      (Complex.conjCLE.hasFDerivAt (x := z)).fderiv).symm
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans
      ((_root_.Orientation.map_eq_neg_iff_det_neg _ A (by simp)).2 ?_)
    show (Complex.conjAe.toLinearMap).det < 0
    rw [Complex.det_conjAe]
    norm_num

/-- A real multiple of the identity, not zero, preserves the orientation of the plane. -/
theorem preservesAt_of_hasFDerivAt_smul {g : ℂ → ℂ} {z : ℂ} {a : ℝ} (ha : a ≠ 0)
    (hg : HasFDerivAt g (a • ContinuousLinearMap.id ℝ ℂ) z) :
    planeOrientation.PreservesAt planeOrientation g z := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hg.fderiv]
  show 0 < ((a • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det
  rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
    LinearMap.det_id, Complex.finrank_real_complex, mul_one]
  positivity

/-- The signed radius and the angle have the identity as differential at `1`. -/
theorem hasFDerivAt_seamTurn (ζ : ℂ) :
    HasFDerivAt seamTurn (Complex.exp (ζ.im * Complex.I) •
      (Complex.ofRealCLM.comp Complex.reCLM +
        (ζ.re * Complex.I) • Complex.ofRealCLM.comp Complex.imCLM)) ζ := by
  have h1 : HasFDerivAt (fun z : ℂ => (z.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => (z.im : ℂ) * Complex.I)
      (Complex.I • Complex.ofRealCLM.comp Complex.imCLM) ζ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp ζ
      Complex.imCLM.hasFDerivAt).mul_const Complex.I
  refine (h1.mul h2.cexp).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

/-- Right of the seam the signed radius and angle keep the orientation. -/
theorem preservesAt_seamTurn_one :
    planeOrientation.PreservesAt planeOrientation seamTurn 1 := by
  refine preservesAt_of_hasFDerivAt_smul one_ne_zero ((hasFDerivAt_seamTurn 1).congr_fderiv ?_)
  ext v
  simp [Complex.re_add_im, mul_comm Complex.I]

/-- Left of the seam the opposite of the conjugate keeps the orientation. -/
theorem preservesAt_seamTurn_neg_one :
    planeOrientation.PreservesAt planeOrientation (fun ζ => -starRingEnd ℂ (seamTurn ζ))
      (-1) := by
  refine preservesAt_of_hasFDerivAt_smul (a := -1) (by norm_num)
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp (-1 : ℂ)
      (hasFDerivAt_seamTurn (-1))).neg.congr_fderiv ?_)
  ext v
  simp [Complex.conj_ofReal, mul_comm Complex.I]
  linear_combination (-1 : ℂ) * Complex.re_add_im v

end SeamDiscsExist

open SeamDiscsExist in
/-- **Every glueing has discs with coordinates about the seam.** -/
theorem nonempty_seamDiscs (G : S.Glueing p q c S') : Nonempty (SeamDiscs G) := by
  obtain ⟨P₀, Q₀, A, B, Ψ, ε, hε, hP₀, hP0, hA, hQ₀, hQ0, hB, hc, hΨd, hΨ0, hΨP, hΨQ⟩ :=
    G.exists_polar
  have hne : (p : S.surface.carrier) ≠ q := fun h => G.isGlueingMap.1 (Subtype.ext h)
  obtain ⟨Up, Uq, hUp, hUq, hpU, hqU, hUd⟩ := t2_separation hne
  have havoid : ∀ x : S.points, {y : S.surface.carrier |
      ∀ z : S.points, (z : S.surface.carrier) = y → z = x} ∈ 𝓝 (x : S.surface.carrier) := by
    intro x
    have hfin : (((↑) : S.points → S.surface.carrier) '' {z | z ≠ x}).Finite :=
      (toFinite _).image _
    refine mem_of_superset (hfin.isClosed.isOpen_compl.mem_nhds ?_) fun y hy z hz => ?_
    · rintro ⟨z, hz, he⟩
      exact hz (Subtype.ext he)
    · by_contra h
      exact hy ⟨z, h, hz⟩
  obtain ⟨r₁, hr₁, hd₁, hi₁, hs₁⟩ := exists_radius hP₀
    (by rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) P₀ 0) = A from funext fun v => (hA v).symm]
        exact A.bijective)
    (U := Up ∩ {y | ∀ z : S.points, (z : S.surface.carrier) = y → z = p})
    (by rw [hP0]; exact inter_mem (hUp.mem_nhds hpU) (havoid p))
  obtain ⟨r₂, hr₂, hd₂, hi₂, hs₂⟩ := exists_radius hQ₀
    (by rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) Q₀ 0) = B from funext fun v => (hB v).symm]
        exact B.bijective)
    (U := Uq ∩ {y | ∀ z : S.points, (z : S.surface.carrier) = y → z = q})
    (by rw [hQ0]; exact inter_mem (hUq.mem_nhds hqU) (havoid q))
  -- the width on which the polar coordinates go round
  set w₀ := min ε (min r₁ r₂) with hw₀
  have hw₀0 : 0 < w₀ := lt_min hε (lt_min hr₁ hr₂)
  have hwε : w₀ ≤ ε := min_le_left _ _
  have hw₁ : w₀ ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hw₂ : w₀ ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hpol : ∀ {r : ℝ} (θ : ℝ), 0 < r → polar r θ ≠ 0 ∧ ‖polar r θ‖ = r := fun {r} θ hr => by
    have : ‖polar r θ‖ = r := by
      rw [← toPlane_polar, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, mul_one, Real.norm_of_nonneg hr.le]
    exact ⟨fun h => by rw [h, norm_zero] at this; linarith, this⟩
  have hoff : ∀ r θ, r ≠ 0 → |r| < w₀ → Ψ (r, θ) ∉ range G.seam := by
    intro r θ hr hlt ⟨u, hu⟩
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
    rcases lt_or_gt_of_ne hr with h | h
    · have h1 := hΨQ r θ (by linarith) h
      rw [← hu, G.collapse_seam] at h1
      have h2 := (hs₂ ⟨_, mem_ball_zero_iff.2 (by rw [(hpol _ (neg_pos.2 h)).2]; linarith),
        h1.symm⟩).1
      exact disjoint_left.1 hUd hpU h2
    · have h1 := hΨP r θ h (by linarith)
      rw [← hu, G.collapse_seam, ← hP0] at h1
      exact (hpol θ h).1 (hi₁ (mem_ball_self hr₁)
        (mem_ball_zero_iff.2 (by rw [(hpol θ h).2]; linarith)) h1).symm
  have hper : ∀ r θ θ', |r| < w₀ → polar 1 θ = polar 1 θ' → Ψ (r, θ) = Ψ (r, θ') := by
    intro r θ θ' hlt he
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
    rcases eq_or_ne r 0 with rfl | hr
    · rw [hΨ0, hΨ0, SphereTorus.planeRay_eq_of_polar_eq he]
    refine G.bijOn_collapse.injOn (hoff r θ hr hlt) (hoff r θ' hr hlt) ?_
    rcases lt_or_gt_of_ne hr with h | h
    · rw [hΨQ r θ (by linarith) h, hΨQ r θ' (by linarith) h]
      congr 1
      obtain ⟨n, hn⟩ := (planeRay_eq_iff θ θ').1 (SphereTorus.planeRay_eq_of_polar_eq he)
      rw [show -θ' = -θ + ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith, polar, polar,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rw [hΨP r θ h (by linarith), hΨP r θ' h (by linarith), polar_eq_smul r θ, he,
        ← polar_eq_smul]
  obtain ⟨U, hU0, hUo, hU⟩ : ∃ U : Set (ℝ × ℝ), ({0} ×ˢ Icc (-(4 * Real.pi)) (4 * Real.pi)) ⊆ U ∧
      IsOpen U ∧ ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ x := by
    refine ⟨{x | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ x}, ?_, ?_, fun x hx => hx⟩
    · rintro ⟨r, θ⟩ ⟨hr, -⟩
      rw [mem_singleton_iff] at hr
      subst hr
      exact hΨd θ
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      obtain ⟨Φ, hxΦ, hΦ⟩ := hx
      exact mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨u₀, v₀, hu₀, -, hu0, hv0, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hUo hU0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu₀ 0 (hu0 rfl)
  set k := min w₀ δ with hk
  have hk0 : 0 < k := lt_min hw₀0 hδ
  have hkw : k ≤ w₀ := min_le_left _ _
  have hΨreg : ∀ r θ, |r| < k → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (r, θ) := by
    intro r θ hr
    set n : ℤ := ⌊θ / (2 * Real.pi)⌋
    set θ₁ := θ - n * (2 * Real.pi)
    have hπ := Real.two_pi_pos
    have hθ₁ : θ₁ ∈ Icc (-(4 * Real.pi)) (4 * Real.pi) := by
      have h1 := (le_div_iff₀ hπ).1 (Int.floor_le (θ / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      simp only [n, θ₁]
      constructor <;> nlinarith
    have hmem : ((r, θ₁) : ℝ × ℝ) ∈ U := huv ⟨hball (by
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact hr.trans_le (min_le_right _ _)), hv0 hθ₁⟩
    let T : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun x => (x.1, x.2 - n * (2 * Real.pi))
        invFun := fun x => (x.1, x.2 + n * (2 * Real.pi))
        left_inv := fun x => by simp
        right_inv := fun x => by simp
        contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff }
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp (𝓡 2)
      S'.surface.carrier (T.isLocalDiffeomorph (r, θ)) (hU _ hmem)) ?_
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
      (show (abs ∘ Prod.fst) ((r, θ) : ℝ × ℝ) < w₀ from hr.trans_le hkw)] with x hx
    refine hper _ _ _ hx ?_
    rw [polar, polar, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  -- the direction of the first ray
  obtain ⟨θ₀, hθ₀⟩ := exists_planeRay_eq (Module.Ray.map A.symm (S.ray p))
  have hrayp : Module.Ray.map A (planeRay θ₀) = S.ray p := by
    rw [hθ₀, ← Module.Ray.map_symm]
    exact (Module.Ray.map A).apply_symm_apply _
  let R : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp θ₀)
  have hR : ∀ θ : ℝ, R (Complex.exp (θ * Complex.I)) = Complex.exp ((θ₀ + θ : ℝ) * Complex.I) :=
    fun θ => by simp [R, rotation_apply, ← Complex.exp_add, add_mul]
  have hR' : ∀ θ : ℝ, (Complex.conjLIE.trans R) (Complex.exp (θ * Complex.I)) =
      Complex.exp ((θ₀ + -θ : ℝ) * Complex.I) := fun θ => by
    rw [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, ← Complex.exp_conj, ← hR]
    simp
  have hd₁' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) k,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P₀ x := fun x hx =>
    hd₁ x (ball_subset_ball (hkw.trans hw₁) hx)
  obtain ⟨σ, L, hσ, hL, hor⟩ : ∃ (σ : ℝ) (L : ℂ ≃ₗᵢ[ℝ] ℂ), (σ = 1 ∨ σ = -1) ∧
      (∀ θ : ℝ, L (Complex.exp (θ * Complex.I)) = Complex.exp ((θ₀ + σ * θ : ℝ) * Complex.I)) ∧
      planeOrientation.PreservesAt S.surface.orientation (turnedDisc P₀ k L) 0 := by
    rcases Manifold.Orientation.preservesAt_or_neg planeOrientation S.surface.orientation
      ((isLocalDiffeomorphAt_turnedDisc (L := R) hk0 hd₁' 0).mfderivToContinuousLinearEquiv
        (by simp)).bijective with h | h
    · exact ⟨1, R, Or.inl rfl, fun θ => by rw [one_mul]; exact hR θ, h⟩
    · refine ⟨-1, Complex.conjLIE.trans R, Or.inr rfl, fun θ => by
        rw [neg_one_mul]; exact hR' θ, ?_⟩
      have he : turnedDisc P₀ k (Complex.conjLIE.trans R) = turnedDisc P₀ k R ∘ starRingEnd ℂ :=
        funext fun z => by
          simp only [turnedDisc, comp_apply, LinearIsometryEquiv.trans_apply]
          rw [← univUnitBall_map Complex.conjLIE z]
          rfl
      rw [he]
      refine Manifold.Orientation.PreservesAt.comp (o' := -planeOrientation) ?_
        (preservesAt_neg_conj 0)
        (by rw [map_zero]
            exact (isLocalDiffeomorphAt_turnedDisc hk0 hd₁' 0).mdifferentiableAt (by simp))
        Complex.conjCLE.differentiableAt.mdifferentiableAt
      rw [map_zero]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 h
  let L' : ℂ ≃ₗᵢ[ℝ] ℂ := (Complex.conjLIE.trans L).trans Complex.conjLIE
  set P := turnedDisc P₀ k L with hPdef
  set Q := turnedDisc Q₀ k L' with hQdef
  have hLline : ∀ (a θ : ℝ), L (a * Complex.exp (θ * Complex.I)) =
      a * Complex.exp ((θ₀ + σ * θ : ℝ) * Complex.I) := fun a θ => by
    rw [← Complex.real_smul, map_smul, hL, Complex.real_smul]
  have hL'line : ∀ (a θ : ℝ), L' (a * Complex.exp (-θ * Complex.I)) =
      a * Complex.exp ((-(θ₀ + σ * θ) : ℝ) * Complex.I) := fun a θ => by
    simp only [L', LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_neg, neg_mul_neg]
    rw [hLline, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
    exact Or.inl (by ring_nf)
  let κ : ℂ → ℝ × ℝ := fun ζ => (k * squeeze ζ.re, θ₀ + σ * ζ.im)
  have hκr : ∀ ζ : ℂ, |k * squeeze ζ.re| < k := fun ζ => by
    rw [abs_mul, abs_of_pos hk0]
    exact mul_lt_of_lt_one_right hk0 (abs_squeeze_lt _)
  let coord : ℂ → S'.surface.carrier := Ψ ∘ κ
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hκd : ∀ ζ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ κ ζ := fun ζ => by
    obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_squeeze ζ.re
    have hsm : ContDiff ℝ ∞ κ := (contDiff_const.mul (contDiff_squeeze.comp
      Complex.reCLM.contDiff)).prodMk (contDiff_const.add (contDiff_const.mul
        Complex.imCLM.contDiff))
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun y => hsm.contDiffAt)
      (((hdd.const_mul k).comp_hasFDerivAt ζ Complex.reCLM.hasFDerivAt).prodMk
        ((Complex.imCLM.hasFDerivAt.const_mul σ).const_add θ₀))
      ⟨fun v w h => ?_, fun x => ⟨⟨x.1 / (k * d), x.2 / σ⟩, ?_⟩⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [hk0.ne', hd.ne', hσ0] at h1 h2
      exact Complex.ext h1 h2
    · refine Prod.ext ?_ ?_ <;> simp <;> field_simp
  have hcoordd : ∀ ζ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ coord ζ := fun ζ =>
    IsLocalDiffeomorphAt.comp (𝓡 2) S'.surface.carrier (hκd ζ) (hΨreg _ _ (hκr ζ))
  have hcpos : ∀ ζ : ℂ, 0 < ζ.re → G.collapse (coord ζ) = P (seamTurn ζ) := fun ζ hζ => by
    show G.collapse (Ψ (k * squeeze ζ.re, _)) = _
    rw [hΨP _ _ (mul_pos hk0 (squeeze_pos hζ)) ((lt_of_abs_lt (hκr ζ)).trans_le
      (hkw.trans hwε)), ← toPlane_polar]
    simp only [hPdef, turnedDisc, seamTurn]
    rw [univUnitBall_mul (Complex.norm_exp_ofReal_mul_I _), hLline, Complex.real_smul,
      Complex.ofReal_mul, mul_assoc]
  have hcneg : ∀ ζ : ℂ, ζ.re < 0 →
      G.collapse (coord ζ) = Q (-starRingEnd ℂ (seamTurn ζ)) := fun ζ hζ => by
    show G.collapse (Ψ (k * squeeze ζ.re, _)) = _
    have hlo := neg_lt_of_abs_lt (hκr ζ)
    rw [hΨQ _ _ (by linarith [hkw.trans hwε]) (mul_neg_of_pos_of_neg hk0 (squeeze_neg hζ)),
      ← toPlane_polar]
    have he : -starRingEnd ℂ (seamTurn ζ) =
        ((-ζ.re : ℝ) : ℂ) * Complex.exp (-(ζ.im : ℂ) * Complex.I) := by
      simp [seamTurn, ← Complex.exp_conj]
    simp only [hQdef, turnedDisc, he]
    rw [univUnitBall_mul (by rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _),
      hL'line, Complex.real_smul, show squeeze (-ζ.re) = -squeeze ζ.re by
        simp [squeeze, mul_neg]]
    push_cast
    ring_nf
  have hcmem : ∀ ζ : ℂ, coord ζ ∈ range G.seam ↔ ζ.re = 0 := fun ζ => by
    refine ⟨fun h => by_contra fun hne0 => hoff _ _ ?_ ((hκr ζ).trans_le hkw) h, fun h => ?_⟩
    · rcases lt_or_gt_of_ne hne0 with h | h
      · exact (mul_neg_of_pos_of_neg hk0 (squeeze_neg h)).ne
      · exact (mul_pos hk0 (squeeze_pos h)).ne'
    · refine ⟨Module.Ray.map A (planeRay (θ₀ + σ * ζ.im)), ?_⟩
      rw [← hΨ0]
      simp [coord, κ, h, squeeze]
  have hd₂' : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) k,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Q₀ x := fun x hx =>
    hd₂ x (ball_subset_ball (hkw.trans hw₂) hx)
  have hPd := isLocalDiffeomorphAt_turnedDisc (L := L) hk0 hd₁'
  have hQd := isLocalDiffeomorphAt_turnedDisc (L := L') hk0 hd₂'
  have hPall : ∀ z, planeOrientation.PreservesAt S.surface.orientation P z := fun z =>
    hor.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => hPd x) (mem_univ 0) (mem_univ z)
  have hcol : ∀ ζ : ℂ, ζ.re ≠ 0 →
      S'.surface.orientation.PreservesAt S.surface.orientation G.collapse (coord ζ) ∧
      MDifferentiableAt (𝓡 2) (𝓡 2) G.collapse (coord ζ) := fun ζ hζ => by
    have hn : coord ζ ∉ range G.seam := fun h => hζ ((hcmem ζ).1 h)
    refine ⟨G.preservesAt_collapse _ hn, ?_⟩
    have hcl : IsClosed (range G.seam) := by
      have : CompactSpace S'.surface.carrier := inferInstance
      have he : range G.seam = (fun θ => Ψ (0, θ)) '' Icc (-(4 * Real.pi)) (4 * Real.pi) := by
        refine Subset.antisymm ?_ (fun y ⟨θ, _, hy⟩ => ⟨_, (hΨ0 θ).symm.trans hy⟩)
        rintro _ ⟨u, rfl⟩
        obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
        have hu : Module.Ray.map A (planeRay θ) = u := by
          rw [hθ, ← Module.Ray.map_symm]
          exact (Module.Ray.map A).apply_symm_apply _
        refine ⟨θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi), ?_, ?_⟩
        · have hπ := Real.two_pi_pos
          have h1 := (le_div_iff₀ hπ).1 (Int.floor_le (θ / (2 * Real.pi)))
          have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          constructor <;> nlinarith
        · show Ψ (0, _) = _
          rw [hΨ0, ← hu]
          congr 2
          exact (planeRay_eq_iff _ _).2 ⟨⌊θ / (2 * Real.pi)⌋, by ring⟩
      rw [he]
      refine (isCompact_Icc.image_of_continuousOn ?_).isClosed
      exact fun θ _ => (ContinuousAt.comp (hΨd θ).contMDiffAt.continuousAt
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact ((G.contMDiffOn_collapse (coord ζ) hn).contMDiffAt
      (hcl.isOpen_compl.mem_nhds hn)).mdifferentiableAt (by simp)
  have hcpres : ∀ ζ, planeOrientation.PreservesAt S'.surface.orientation coord ζ := by
    have h1 : planeOrientation.PreservesAt S'.surface.orientation coord 1 := by
      obtain ⟨hco, hcd⟩ := hcol 1 (by simp)
      refine Manifold.Orientation.PreservesAt.of_comp_left hco ?_ hcd
        ((hcoordd 1).mdifferentiableAt (by simp))
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := P ∘ seamTurn) ?_ ?_
      · exact (hPall _).comp preservesAt_seamTurn_one ((hPd _).mdifferentiableAt (by simp))
          (contDiff_seamTurn.differentiable (by simp) _).mdifferentiableAt
      · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (0 : ℝ) < (1 : ℂ).re by simp)] with z hz
        exact (hcpos z hz).symm
    exact fun ζ => h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => hcoordd x) (mem_univ 1) (mem_univ ζ)
  have hQor : planeOrientation.PreservesAt S.surface.orientation Q 0 := by
    let g : ℂ → ℂ := fun ζ => -starRingEnd ℂ (seamTurn ζ)
    have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (-1 : ℂ) :=
      ((Complex.conjCLE.contDiff.comp contDiff_seamTurn).neg.differentiable (by simp)
        _).mdifferentiableAt
    obtain ⟨hco, hcd⟩ := hcol (-1) (by simp)
    have hcomp : planeOrientation.PreservesAt S.surface.orientation (Q ∘ g) (-1) := by
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (hco.comp (hcpres (-1)) hcd ((hcoordd _).mdifferentiableAt (by simp))) ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show (-1 : ℂ).re < (0 : ℝ) by simp)] with z hz
      exact hcneg z hz
    have h1 : planeOrientation.PreservesAt S.surface.orientation Q (g (-1)) :=
      Manifold.Orientation.PreservesAt.of_comp_right preservesAt_seamTurn_neg_one hcomp
        ((hQd _).mdifferentiableAt (by simp)) hgd
    exact h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun x _ => hQd x) (mem_univ _) (mem_univ 0)
  have hrange₁ : range P ⊆ Up ∩ {y | ∀ z : S.points, (z : S.surface.carrier) = y → z = p} :=
    (range_turnedDisc_subset hk0).trans ((image_mono (ball_subset_ball (hkw.trans hw₁))).trans hs₁)
  have hrange₂ : range Q ⊆ Uq ∩ {y | ∀ z : S.points, (z : S.surface.carrier) = y → z = q} :=
    (range_turnedDisc_subset hk0).trans ((image_mono (ball_subset_ball (hkw.trans hw₂))).trans hs₂)
  have hdP : ∀ z : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z : EuclideanSpace ℝ (Fin 2)) =
      A (toPlane (k • L z)) := fun z =>
    (mfderiv_turnedDisc hk0 (hP₀.mdifferentiableAt (by simp)) z).trans (hA _).symm
  have hdQ : ∀ z : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 z : EuclideanSpace ℝ (Fin 2)) =
      B (toPlane (k • L' z)) := fun z =>
    (mfderiv_turnedDisc hk0 (hQ₀.mdifferentiableAt (by simp)) z).trans (hB _).symm
  have hrays : ∀ (z : ℂ)
      (hP : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0)
      (hQ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ z) : EuclideanSpace ℝ (Fin 2)) ≠ 0),
      c (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z) hP) =
        rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ z)) hQ := by
    intro z hP hQ
    have hz : z ≠ 0 := fun h => hP (by simp only [hdP, h, map_zero, smul_zero]; rfl)
    set φ := Complex.arg (L z)
    have ha : 0 < k * ‖z‖ := mul_pos hk0 (norm_pos_iff.2 hz)
    have hLz : k • L z = ((k * ‖z‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_mul, mul_assoc, ← Complex.real_smul (x := k), ← L.norm_map z,
        Complex.norm_mul_exp_arg_mul_I]
    have e₁ : toPlane (k • L z) = (k * ‖z‖) • polar 1 φ := by
      rw [hLz, toPlane_polar, ← polar_eq_smul]
    have e₂ : toPlane (k • L' (starRingEnd ℂ z)) = (k * ‖z‖) • polar 1 (-φ) := by
      rw [show k • L' (starRingEnd ℂ z) = starRingEnd ℂ (k • L z) by simp [L'], hLz,
        map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← Complex.exp_conj, map_mul (starRingEnd ℂ),
        Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← neg_mul, ← Complex.ofReal_neg, toPlane_polar, ← polar_eq_smul]
    have hr₁ : rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z) hP =
        Module.Ray.map A (planeRay φ) := by
      rw [planeRay, Module.Ray.map_apply]
      refine (ray_eq_iff _ _).2 ?_
      simp only [hdP, e₁, map_smul]
      exact SameRay.sameRay_pos_smul_left (R := ℝ) (S := ℝ) _ ha
    have hr₂ : rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ z)) hQ =
          Module.Ray.map B (planeRay (-φ)) := by
      rw [planeRay, Module.Ray.map_apply]
      refine (ray_eq_iff _ _).2 ?_
      simp only [hdQ, e₂, map_smul]
      exact SameRay.sameRay_pos_smul_left (R := ℝ) (S := ℝ) _ ha
    exact (congrArg c hr₁).trans ((hc φ).trans hr₂.symm)
  have hn : ∀ z : ℂ, z ≠ 0 → (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun z hz => by
    rw [hdP, hdQ]
    refine ⟨fun h => hz ?_, fun h => hz ?_⟩
    · exact L.map_eq_zero_iff.1 ((smul_eq_zero.1 (toPlane.map_eq_zero_iff.1
        (A.map_eq_zero_iff.1 h))).resolve_left hk0.ne')
    · exact L'.map_eq_zero_iff.1 ((smul_eq_zero.1 (toPlane.map_eq_zero_iff.1
        (B.map_eq_zero_iff.1 h))).resolve_left hk0.ne')
  have hray₁ : rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 (1 : ℂ)) (hn 1 one_ne_zero).1 = S.ray p := by
    rw [← hrayp, planeRay, Module.Ray.map_apply]
    refine (ray_eq_iff _ _).2 ?_
    have h1 : toPlane (k • L 1) = k • polar 1 θ₀ := by
      have := hL 0
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_zero, add_zero] at this
      rw [this, Complex.real_smul, toPlane_polar, ← polar_eq_smul]
    simp only [hdP, h1, map_smul]
    exact SameRay.sameRay_pos_smul_left (R := ℝ) (S := ℝ) _ hk0
  refine ⟨{
    P := P
    Q := Q
    coord := coord
    isGlueingDiscs := ⟨⟨turnedDisc_zero.trans hP0, hPd,
        injective_turnedDisc hk0 (hi₁.mono (ball_subset_ball (hkw.trans hw₁))), hor, ⟨_, hray₁⟩,
        fun y hy => (hrange₁ hy).2 y rfl⟩,
      ⟨turnedDisc_zero.trans hQ0, hQd, injective_turnedDisc hk0 (hi₂.mono (ball_subset_ball (hkw.trans hw₂))),
        hQor, ⟨(hn 1 one_ne_zero).2, ?_⟩, fun y hy => (hrange₂ hy).2 y rfl⟩,
      hUd.mono (hrange₁.trans inter_subset_left) (hrange₂.trans inter_subset_left), hrays⟩
    regular_coord := hcoordd
    preserves_coord := hcpres
    coord_mem_seam := fun ζ h => (hcmem ζ).2 h
    exists_coord_eq := fun u => ?_
    collapse_pos := hcpos
    collapse_neg := hcneg
    exp_eq_of_coord_eq := fun ζ ζ' h h' he => ?_ }⟩
  · obtain ⟨-, -, -, -, hcq⟩ := G.isGlueingMap
    have h := hrays 1 (hn 1 one_ne_zero).1 (by rw [map_one]; exact (hn 1 one_ne_zero).2)
    rw [hray₁, hcq] at h
    simp only [map_one] at h
    exact h.symm
  · obtain ⟨φ, hφ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
    refine ⟨σ * (φ - θ₀), ?_⟩
    show Ψ (κ _) = _
    have hσ2 : σ * (σ * (φ - θ₀)) = φ - θ₀ := by rcases hσ with rfl | rfl <;> ring
    simp only [κ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, squeeze,
      add_zero, hσ2, add_sub_cancel, hΨ0, hφ]
    rw [← Module.Ray.map_symm]
    exact congrArg G.seam ((Module.Ray.map A).apply_symm_apply u)
  · simp only [coord, κ, comp_apply, h, h', squeeze, mul_zero, hΨ0] at he
    have h1 := (Module.Ray.map A).injective (G.injective_seam he)
    obtain ⟨n, hn⟩ := (planeRay_eq_iff _ _).1 h1
    refine (Complex.exp_eq_exp_iff_exists_int.2 ?_).symm
    rcases hσ with rfl | rfl
    · refine ⟨n, ?_⟩
      rw [show ζ'.im = ζ.im + n * (2 * Real.pi) by linarith]
      push_cast
      ring
    · refine ⟨-n, ?_⟩
      rw [show ζ'.im = ζ.im - n * (2 * Real.pi) by linarith]
      push_cast
      ring

/-- **Every glueing has discs.** -/
theorem exists_isGlueingDiscs (G : S.Glueing p q c S') :
    ∃ P Q : ℂ → S.surface.carrier, IsGlueingDiscs c P Q := by
  obtain ⟨K⟩ := nonempty_seamDiscs G
  exact ⟨K.P, K.Q, K.isGlueingDiscs⟩

end FarTopology.ConformalBlocks

end

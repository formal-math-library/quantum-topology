import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.OrientationLinear
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Twist

/-!
# The twist of the sphere along the unknot

The twist of the sphere off the unit circle preserves orientation, carries the punctured twisted
tube of the circle onto a solid torus around the opposite circle, and misses that circle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Complex Real Module Canon.SphereThree

namespace Canon.CircleSurgery

/-- The linear map to which the twist is tangent at `(0, 1)`: `(z, w) ↦ (w, z)`, with
conjugations. -/
def twistLinear (b : Bool) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := !₂[v 2, (if b then -1 else 1) * v 3, v 0, (if b then -1 else 1) * v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_left_comm]

lemma det_twistLinear_pos (b : Bool) : 0 < LinearMap.det (twistLinear b) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, twistLinear]
  cases b <;> norm_num

/-- The point `(0, 1)` of the sphere. -/
def twistBase : SphereThree := mk' !₂[0, 0, 1, 0] (by simp)

lemma coords_twistBase : (twistBase.zCoord, twistBase.wCoord) = (0, 1) := by
  simp [twistBase, zCoord, wCoord, mk', Complex.ext_iff]

lemma hasFDerivAt_twist (b : Bool) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => ofPair (twist b (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)))
      (LinearMap.toContinuousLinearMap (twistLinear b)) twistBase.1 := by
  set s : ℝ := if b then -1 else 1 with hs
  have hv : twistBase.1 = !₂[0, 0, 1, 0] := rfl
  have hp : ∀ j, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) => p j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) twistBase.1 :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  obtain ⟨R, hR⟩ : DifferentiableAt ℝ
      (fun v : EuclideanSpace ℝ (Fin 4) => (√(v 2 * v 2 + v 3 * v 3))⁻¹) twistBase.1 :=
    (DifferentiableAt.sqrt (by fun_prop) (by simp [hv])).inv (by simp [hv])
  have e : ∀ v : EuclideanSpace ℝ (Fin 4), ofPair (twist b (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)) =
      !₂[v 2, s * v 3, (v 0 * v 2 + -s * (v 1 * v 3)) * (√(v 2 * v 2 + v 3 * v 3))⁻¹,
        (v 0 * v 3 + s * (v 1 * v 2)) * (√(v 2 * v 2 + v 3 * v 3))⁻¹] := by
    intro v
    ext i
    fin_cases i <;> cases b <;>
      simp [ofPair, twist, conjIf, s, Complex.norm_def, normSq_apply, Complex.div_ofReal_re,
        Complex.div_ofReal_im] <;> ring
  simp only [e]
  rw [← hasFDerivWithinAt_univ]
  refine hasFDerivWithinAt_euclidean.2 fun i => ?_
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · exact (hp 2).congr_fderiv (by ext x; simp [twistLinear])
  · exact ((hp 3).const_mul s).congr_fderiv (by ext x; cases b <;> simp [twistLinear, hs])
  · exact ((((hp 0).fun_mul (hp 2)).fun_add (((hp 1).fun_mul (hp 3)).const_mul (-s))).fun_mul
      hR).congr_fderiv (by ext x; cases b <;> simp [twistLinear, hv, hs])
  · exact ((((hp 0).fun_mul (hp 3)).fun_add (((hp 1).fun_mul (hp 2)).const_mul s)).fun_mul
      hR).congr_fderiv (by ext x; cases b <;> simp [twistLinear, hv, hs])

lemma isLocalDiffeomorphAt_twist (b : Bool) {q : SphereThree}
    (hq : q ∈ (twistDiffeomorph b).source) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ofCoordMap (twist b)) q :=
  ⟨twistDiffeomorph b, hq, Set.eqOn_refl _ _⟩

lemma preservesOrientationAt_twist_base (b : Bool) :
    PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (ofCoordMap (twist b)) twistBase := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
  have hmem : twistBase ∈ (twistDiffeomorph b).source := by
    show twistBase.wCoord ≠ 0
    rw [show twistBase.wCoord = _ from congrArg Prod.snd coords_twistBase]
    exact one_ne_zero
  have hloc := isLocalDiffeomorphAt_twist b hmem
  refine preservesOrientationAt_sphere_of_linear (bijective_differential hloc (by simp))
    (twistLinear b) (det_twistLinear_pos b) ?_ fun v => ?_
  · rw [← ofPair_coords (ofCoordMap (twist b) twistBase),
      coords_ofCoordMap (by rw [coords_twistBase]; cases b <;> simp [twist, conjIf]),
      coords_twistBase]
    ext i
    fin_cases i <;> cases b <;> simp [twist, conjIf, ofPair, twistLinear, twistBase, mk']
  · have hev : (fun v : EuclideanSpace ℝ (Fin 4) => ofPair (twist b (⟨v 0, v 1⟩, ⟨v 2, v 3⟩))) ∘
        Subtype.val =ᶠ[𝓝 twistBase] Subtype.val ∘ ofCoordMap (twist b) := by
      filter_upwards [(twistDiffeomorph b).open_source.mem_nhds hmem] with q hq
      exact ((ofPair_coords (ofCoordMap (twist b) q)).symm.trans
        (congrArg ofPair (coords_ofCoordMap ((normSq_twist b (p := (q.zCoord, q.wCoord)) hq).trans
          q.normSq_coords)))).symm
    have hι : ∀ q : SphereThree, MDifferentiableAt (𝓡 3) (𝓡 4)
        (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) q := fun q =>
      (contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).mdifferentiableAt
        (by simp)
    have hG := (hasFDerivAt_twist b).hasMFDerivAt
    have h1 := (hG.comp twistBase (hι _).hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have h2 := ((hι _).hasMFDerivAt.comp twistBase
      ((hloc.contMDiffAt).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) v

lemma setOf_wCoord_ne_zero_eq_range (b : Bool) :
    {q : SphereThree | q.wCoord ≠ 0} = range (twistSolid b) := by
  ext q
  refine ⟨fun hq => ⟨_, twistSolid_recover b q _ (norm_pos_iff.2 hq) (eq_norm_mul_exp 0 hq)⟩, ?_⟩
  rintro ⟨p, rfl⟩
  show (twistSolid b p).wCoord ≠ 0
  rw [show (twistSolid b p).wCoord = _ from congrArg Prod.snd (coords_twistSolid b p)]
  exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by linarith [normSq_nonneg p.2])).ne')
    (Complex.exp_ne_zero _)

/-- The twist preserves the standard orientation off the circle `w = 0`. -/
theorem preservesOrientationAt_twist (b : Bool) {q : SphereThree} (hq : q.wCoord ≠ 0) :
    PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (ofCoordMap (twist b)) q := by
  refine PreservesOrientationAt.of_isPreconnected (s := {q : SphereThree | q.wCoord ≠ 0})
    ?_ (fun y hy => ((isLocalDiffeomorphAt_twist b hy).contMDiffAt).of_le (by simp))
    (fun y hy => bijective_differential (isLocalDiffeomorphAt_twist b hy) (by simp))
    ?_ (preservesOrientationAt_twist_base b) hq
  · rw [setOf_wCoord_ne_zero_eq_range b]
    exact isPreconnected_range (contMDiff_twistSolid b).continuous
  · show twistBase.wCoord ≠ 0
    rw [show twistBase.wCoord = _ from congrArg Prod.snd coords_twistBase]
    exact one_ne_zero

lemma coords_toSphereThree_circleTube (f : ℤ) (p : ℝ × ℂ) :
    ((toSphereThree (circleTube f p)).zCoord, (toSphereThree (circleTube f p)).wCoord) =
      ((√(1 + normSq p.2))⁻¹ • (twistCoord f p).1, (√(1 + normSq p.2))⁻¹ • (twistCoord f p).2) := by
  have hz := normSq_twistCoord_fst f p
  have hw : normSq (twistCoord f p).2 = normSq p.2 := by
    simp [twistCoord, normSq_eq_norm_sq, Complex.norm_exp]
  have hn : √(1 + normSq p.2) ^ 2 = 1 + normSq p.2 :=
    Real.sq_sqrt (by linarith [normSq_nonneg p.2])
  have hd := circleTube_denom_pos (twistCoord f p).2
  have hpos : 0 < √(1 + normSq p.2) := Real.sqrt_pos.2 (by linarith [normSq_nonneg p.2])
  rw [hw] at hd
  simp only [circleTube, pairChart, hz, hw]
  set n := √(1 + normSq p.2)
  set z := (twistCoord f p).1
  set w := (twistCoord f p).2
  set d := n - w.im with hd'
  rw [normSq_apply] at hz
  have hnw : n ^ 2 = 1 + (w.re * w.re + w.im * w.im) := by rw [hn, ← hw, normSq_apply]
  have hs : sqLength (d⁻¹ • !₂[z.re, z.im, w.re]) = (n + w.im) * d⁻¹ := by
    simp only [sqLength, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
    field_simp
    rw [hd']
    linear_combination hz - hnw
  have hs1 : (n + w.im) * d⁻¹ + 1 = 2 * n * d⁻¹ := by
    field_simp
    rw [hd']; ring
  have hs2 : (n + w.im) * d⁻¹ - 1 = 2 * w.im * d⁻¹ := by
    field_simp
    rw [hd']; ring
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp only [zCoord, wCoord, toSphereThree, mk', PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val, hs, hs1, hs2, Complex.smul_re, Complex.smul_im] <;>
    field_simp

lemma sphereImage_unlink_one :
    (Link.unlink 1).sphereImage = {q : SphereThree | q.wCoord = 0} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Link.image, mem_iUnion, mem_range] at hx
    obtain ⟨i, t, rfl⟩ := hx
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    rw [← circleTube_zero 0]
    have h := congrArg Prod.snd (coords_toSphereThree_circleTube 0 (t, 0))
    simpa [twistCoord] using h
  · intro hq
    have hn : ‖q.zCoord‖ = 1 := by
      have h := q.normSq_coords
      rw [show q.wCoord = 0 from hq, map_zero, add_zero, normSq_eq_norm_sq,
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
      exact h
    refine ⟨_, mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, q.zCoord.arg / (2 * π), rfl⟩, ?_⟩
    rw [← circleTube_zero 0]
    apply Subtype.ext
    rw [← ofPair_coords q, ← ofPair_coords (toSphereThree _), coords_toSphereThree_circleTube]
    have hz : Complex.exp ((2 * π * (q.zCoord.arg / (2 * π)) : ℝ) * I) = q.zCoord := by
      rw [mul_div_cancel₀ _ (by positivity)]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I q.zCoord, hn]
      simp
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [twistCoord]; rw [hz]; simp
    · simp [twistCoord, show q.wCoord = 0 from hq]

/-- The twist after the inclusion of `ℝ³` carries the standard frame to positive frames. -/
theorem isPositiveFrame_twist (b : Bool) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (toSphereThree x).wCoord ≠ 0) :
    IsPositiveFrame ((ManifoldOrientation.sphere 3).orient (ofCoordMap (twist b) (toSphereThree x)))
      fun i => differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
        (ofCoordMap (twist b) ∘ toSphereThree) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) :=
  isPositiveFrame_differential_single ((preservesOrientationAt_twist b hx).comp
    (preservesOrientationAt_toSphereThree x)
    (((isLocalDiffeomorphAt_twist b hx).contMDiffAt).mdifferentiableAt (by simp))
    ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))

/-- The twisted solid torus has period one. -/
theorem twistSolid_add_one (b : Bool) (t : ℝ) (z : ℂ) :
    twistSolid b (t + 1, z) = twistSolid b (t, z) := by
  apply Subtype.ext
  rw [← ofPair_coords (twistSolid b (t + 1, z)), ← ofPair_coords (twistSolid b (t, z)),
    coords_twistSolid, coords_twistSolid]
  have : Complex.exp ((2 * π * (t + 1) : ℝ) * I) = Complex.exp ((2 * π * t : ℝ) * I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by push_cast; ring⟩
  simp only [twistCore, this]

/-- The twist carries the punctured tube to the punctured solid torus, exchanging the angles. -/
theorem twistSolid_eq_twist_circleTube (b : Bool) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    twistSolid b (t, r * Circle.exp (2 * π * u)) = ofCoordMap (twist b)
      (toSphereThree (circleTube (twistFraming b) (u, r * Circle.exp (2 * π * t)))) := by
  set k := (√(1 + normSq ((r : ℂ) * (Circle.exp (2 * π * t) : ℂ))))⁻¹ with hk
  have hk' : (√(1 + normSq ((r : ℂ) * (Circle.exp (2 * π * u) : ℂ))))⁻¹ = k := by
    simp only [hk, map_mul, Circle.normSq_coe]
  have hks : 0 < k :=
    inv_pos.2 (Real.sqrt_pos.2 (by
      linarith [normSq_nonneg ((r : ℂ) * (Circle.exp (2 * π * t) : ℂ))]))
  have hc := coords_toSphereThree_circleTube (twistFraming b)
    (u, r * (Circle.exp (2 * π * t) : ℂ))
  have hn : ‖((√(1 + normSq ((r : ℂ) * (Circle.exp (2 * π * t) : ℂ))))⁻¹ •
      (twistCoord (twistFraming b) (u, r * (Circle.exp (2 * π * t) : ℂ))).2)‖ = k * r := by
    rw [← hk, norm_smul, Real.norm_of_nonneg hks.le]
    simp [twistCoord, Complex.norm_exp, abs_of_pos hr]
  set q := toSphereThree (circleTube (twistFraming b) (u, r * (Circle.exp (2 * π * t) : ℂ)))
  have hq : q.wCoord ≠ 0 := by
    rw [show q.wCoord = _ from congrArg Prod.snd hc, ← norm_pos_iff]
    simp only
    rw [hn]; positivity
  apply Subtype.ext
  rw [← ofPair_coords (twistSolid b _), ← ofPair_coords (ofCoordMap _ q), coords_twistSolid,
    coords_ofCoordMap ((normSq_twist b (p := (q.zCoord, q.wCoord)) hq).trans q.normSq_coords), hc]
  congr 1
  simp only [twistCore, twist, hk']
  rw [hn]
  simp only [← hk]
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hks.ne'
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hu : conjIf b (Complex.exp ((2 * π * (twistFraming b : ℤ) * u : ℝ) * I)) =
      starRingEnd ℂ (Complex.exp ((2 * π * u : ℝ) * I)) := by
    cases b <;> simp [twistFraming, conjIf, ← Complex.exp_conj, Complex.conj_ofNat]
  have hcancel : conjIf b (Complex.exp ((2 * π * u : ℝ) * I)) *
      Complex.exp ((2 * π * (twistFraming b : ℤ) * u : ℝ) * I) = 1 := by
    cases b <;> simp [twistFraming, conjIf, ← Complex.exp_conj, ← Complex.exp_add,
      Complex.conj_ofNat]
  simp only [twistCoord, Complex.real_smul, conjIf_mul, conjIf_ofReal,
    Circle.coe_exp, map_mul, Complex.conj_ofReal, hu]
  refine Prod.ext (by ring) ?_
  simp only [Complex.ofReal_mul] at hcancel ⊢
  rw [eq_div_iff (mul_ne_zero hk0 hr0)]
  push_cast at hcancel ⊢
  linear_combination (-((k : ℂ) * k * r * Complex.exp (2 * π * t * I))) * hcancel

lemma coords_twistSolid_core (b : Bool) (t : ℝ) : (twistSolid b (t, 0)).zCoord = 0 ∧
    (twistSolid b (t, 0)).wCoord = Complex.exp ((2 * π * t : ℝ) * I) :=
  ⟨(congrArg Prod.fst (coords_twistSolid b (t, 0))).trans (by simp [twistCore]),
    (congrArg Prod.snd (coords_twistSolid b (t, 0))).trans (by simp [twistCore])⟩

/-- The core of the twisted solid torus is embedded modulo the period. -/
theorem exists_int_of_twistSolid_core_eq {b : Bool} {s t : ℝ}
    (h : twistSolid b (s, 0) = twistSolid b (t, 0)) : ∃ k : ℤ, t = s + k := by
  have e := congrArg wCoord h
  simp only [(coords_twistSolid_core b _).2] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  have : 2 * π * s = 2 * π * (t + n) := by linarith
  have hst := mul_left_cancel₀ (by positivity) this
  push_cast
  linarith

/-- The twist misses the core of the twisted solid torus. -/
theorem twist_ne_twistSolid_core (b : Bool) {q : SphereThree} (hq : q.wCoord ≠ 0) (t : ℝ) :
    ofCoordMap (twist b) q ≠ twistSolid b (t, 0) := fun h =>
  (twistDiffeomorph b).map_source' (x := q) hq
    ((congrArg zCoord h).trans (coords_twistSolid_core b t).1)

/-- The twist and the core of the twisted solid torus fill the sphere. -/
theorem exists_twist_eq_or_twistSolid_core_eq (b : Bool) (x : SphereThree) :
    (∃ q : SphereThree, q.wCoord ≠ 0 ∧ ofCoordMap (twist b) q = x) ∨
      ∃ t, twistSolid b (t, 0) = x := by
  by_cases hx : (SphereThree.zCoord x) = 0
  · refine Or.inr ⟨(SphereThree.wCoord x).arg / (2 * π), ?_⟩
    have hn : ‖(SphereThree.wCoord x)‖ = 1 := by
      have h := SphereThree.normSq_coords x
      rw [hx, map_zero, zero_add, normSq_eq_norm_sq,
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
      exact h
    apply Subtype.ext
    rw [← ofPair_coords x, ← ofPair_coords (twistSolid b _)]
    simp only [(coords_twistSolid_core b _).1, (coords_twistSolid_core b _).2, hx]
    rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (SphereThree.wCoord x), hn]
    simp
  · have hmem := (twistDiffeomorph b).map_target' (x := x) hx
    exact Or.inl ⟨_, hmem, (twistDiffeomorph b).right_inv' hx⟩

end Canon.CircleSurgery

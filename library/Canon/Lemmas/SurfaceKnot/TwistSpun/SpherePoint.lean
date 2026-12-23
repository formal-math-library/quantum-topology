/-
The polar coordinates of the sphere at the knotted part of the model.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.Model
import Canon.Lemmas.SurfaceKnot.Parametrisation
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The parameters of the model on the sphere

`sheetPoint` is a smooth map of the plane to the sphere; where the polar angle is between `0` and
`π` it is a positively oriented local diffeomorphism, injective up to the period `4π` in the angle.

## Main results

* `SurfaceKnot.TwistSpun.sheetPoint_eq_iff`: its fibres;
* `SurfaceKnot.TwistSpun.injective_chartDeriv_sheetPoint`: it is a local diffeomorphism;
* `SurfaceKnot.TwistSpun.exists_normal_sheetPoint`: the normal of a surface-knot read in it.
-/

noncomputable section

open Real Set Filter
open scoped Manifold ContDiff Topology

namespace SurfaceKnot.TwistSpun

/-- The unit sphere of three-space. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem contMDiff_sheetPoint : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ sheetPoint := by
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => (sheetPoint q : EuclideanSpace ℝ (Fin 3)) := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i <;> simp [sheetPoint, spherePoint, polarAngle] <;> fun_prop
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact hf.contMDiff.codRestrict_sphere (n := 2) (fun q => (sheetPoint q).2)

theorem polarAngle_mem {t : ℝ} (ht : |t| < 64 / 3) : polarAngle t ∈ Ioo 0 π := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  simp only [polarAngle]
  constructor <;> nlinarith [pi_pos]

theorem sin_polarAngle_pos {t : ℝ} (ht : |t| < 64 / 3) : 0 < sin (polarAngle t) :=
  sin_pos_of_pos_of_lt_pi (polarAngle_mem ht).1 (polarAngle_mem ht).2

/-- Two pairs of parameters give one point when they differ by turns of `4π` in the angle. -/
theorem sheetPoint_eq_iff {p q : ℝ × ℝ} (hp : |p.2| < 64 / 3) (hq : |q.2| < 64 / 3) :
    sheetPoint p = sheetPoint q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 = q.1 + k * (4 * π) := by
  constructor
  · intro h
    have h0 := congrArg (fun u : S2 => (u : EuclideanSpace ℝ (Fin 3)) 0) h
    have h1 := congrArg (fun u : S2 => (u : EuclideanSpace ℝ (Fin 3)) 1) h
    have h2 := congrArg (fun u : S2 => (u : EuclideanSpace ℝ (Fin 3)) 2) h
    simp [sheetPoint, spherePoint] at h0 h1 h2
    have ht : p.2 = q.2 := by
      have := injOn_cos (Ioo_subset_Icc_self (polarAngle_mem hp))
        (Ioo_subset_Icc_self (polarAngle_mem hq)) h0
      simp only [polarAngle] at this
      nlinarith [pi_pos]
    refine ⟨ht, ?_⟩
    rw [ht, mul_right_inj' (sin_polarAngle_pos hq).ne'] at h1 h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h1 h2)
    exact ⟨k, by linarith⟩
  · rintro ⟨ht, k, hk⟩
    have e : p.1 / 2 = q.1 / 2 + k * (2 * π) := by rw [hk]; ring
    refine Subtype.ext ?_
    simp [sheetPoint, spherePoint, ht, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The value of a derivative on the first basis vector of the plane. -/
theorem fderiv_apply_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) {d : E}
    (hd : HasDerivAt (fun s => f (s, q.2)) d q.1) : fderiv ℝ f q (1, 0) = d := by
  have h := (hf.hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)))
  exact h.unique hd

/-- The value of a derivative on the second basis vector of the plane. -/
theorem fderiv_apply_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) {d : E}
    (hd : HasDerivAt (fun s => f (q.1, s)) d q.2) : fderiv ℝ f q (0, 1) = d := by
  have h := (hf.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)))
  exact h.unique hd

/-- A curve in three-space from its coordinates. -/
theorem hasDerivAt_vec3 {a b c : ℝ → ℝ} {a' b' c' x : ℝ} (ha : HasDerivAt a a' x)
    (hb : HasDerivAt b b' x) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun s => (!₂[a s, b s, c s] : EuclideanSpace ℝ (Fin 3))) !₂[a', b', c'] x := by
  have h : HasDerivAt (fun s => ![a s, b s, c s]) ![a', b', c'] x := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i <;> simpa
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt x h

/-- The two partial derivatives of `sheetPoint` with the point make a positive basis. -/
theorem det_sheetPoint_pos {q : ℝ × ℝ} (hq : |q.2| < 64 / 3) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![(sheetPoint q : EuclideanSpace ℝ (Fin 3)),
        fderiv ℝ (fun p => (sheetPoint p : EuclideanSpace ℝ (Fin 3))) q (1, 0),
        fderiv ℝ (fun p => (sheetPoint p : EuclideanSpace ℝ (Fin 3))) q (0, 1)] := by
  obtain ⟨φ, t⟩ := q
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => (sheetPoint p : EuclideanSpace ℝ (Fin 3))
  have hf : DifferentiableAt ℝ f (φ, t) := by
    refine ContDiffAt.differentiableAt (n := (1 : ℕ∞)) ?_ (by simp)
    refine (contDiff_euclidean (𝕜 := ℝ)).2 (fun i => ?_) |>.contDiffAt
    fin_cases i <;> simp [f, sheetPoint, spherePoint, polarAngle] <;> fun_prop
  set v := polarAngle t
  set θ := φ / 2
  have h1 : HasDerivAt (fun s : ℝ => f (s, t))
      !₂[0, sin v * (-sin θ * (1 / 2)), sin v * (cos θ * (1 / 2))] φ := by
    have hh : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) φ := (hasDerivAt_id' φ).div_const 2
    refine hasDerivAt_vec3 (a := fun _ => -cos v) (b := fun s => sin v * cos (s / 2))
      (c := fun s => sin v * sin (s / 2)) (hasDerivAt_const φ _) ?_ ?_
    · exact hh.cos.const_mul _
    · exact hh.sin.const_mul _
  have h2 : HasDerivAt (fun s : ℝ => f (φ, s))
      !₂[sin v * (3 / 128 * π), cos v * (3 / 128 * π) * cos θ,
        cos v * (3 / 128 * π) * sin θ] t := by
    have hv : HasDerivAt polarAngle (3 / 128 * π) t :=
      (((((hasDerivAt_id' t).const_mul 9).div_const 64).add_const 3).mul_const π
        |>.div_const 6).congr_deriv (by ring)
    refine (hasDerivAt_vec3 (a := fun s => -cos (polarAngle s))
      (b := fun s => sin (polarAngle s) * cos θ) (c := fun s => sin (polarAngle s) * sin θ)
      hv.cos.neg (hv.sin.mul_const _) (hv.sin.mul_const _)).congr_deriv ?_
    ext i; fin_cases i <;> simp [v]
  rw [fderiv_apply_fst hf h1, fderiv_apply_snd hf h2, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, sheetPoint, spherePoint, ← show polarAngle t = v from rfl]
  have hs := sin_polarAngle_pos (t := t) hq
  have e1 := sin_sq_add_cos_sq (φ / 2)
  have e2 := sin_sq_add_cos_sq (polarAngle t)
  have key : 0 < sin (polarAngle t) * π := mul_pos hs pi_pos
  simp only [θ]
  refine lt_of_lt_of_eq (mul_pos key (show (0 : ℝ) < 3 / 256 by norm_num)) ?_
  linear_combination (-(3 / 256) * sin (polarAngle t) * π * (sin (polarAngle t) ^ 2 +
    cos (polarAngle t) ^ 2)) * e1 - (3 / 256) * sin (polarAngle t) * π * e2

/-- Where the polar angle is between `0` and `π` the parameters are coordinates. -/
theorem injective_chartDeriv_sheetPoint {q : ℝ × ℝ} (hq : |q.2| < 64 / 3) :
    Function.Injective (chartDeriv sheetPoint q) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => (sheetPoint p : EuclideanSpace ℝ (Fin 3))
  have hfx : fderiv ℝ f q x = 0 := by
    rw [Manifold.fderiv_coe_sphere_comp_apply 2
      ((contMDiff_sheetPoint q).mdifferentiableAt (by simp))]
    have e : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) sheetPoint q x = 0 :=
      (DFunLike.congr_fun (mfderiv_eq_chartDeriv (contMDiff_sheetPoint q)) x).trans hx
    rw [e]
    exact map_zero _
  have hd := det_sheetPoint_pos hq
  have key : x.1 • fderiv ℝ f q (1, 0) + x.2 • fderiv ℝ f q (0, 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← hfx]
    congr 1
    simp
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set u : EuclideanSpace ℝ (Fin 3) := (sheetPoint q : EuclideanSpace ℝ (Fin 3))
  have hli : LinearIndependent ℝ ![u, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1)] :=
    (Module.Basis.is_basis_iff_det b).2 (Ne.isUnit hd.ne') |>.1
  have := Fintype.linearIndependent_iff.1 hli ![0, x.1, x.2]
    (by simpa [Fin.sum_univ_three] using key)
  exact Prod.ext (by simpa using this 1) (by simpa using this 2)

theorem planeDet_mul_det (w : EuclideanSpace ℝ (Fin 3))
    (D : E2 →L[ℝ] EuclideanSpace ℝ (Fin 3)) (T : ℝ × ℝ →L[ℝ] E2) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![w, D (T (1, 0)), D (T (0, 1))] =
      planeDet T * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![w, D (EuclideanSpace.single 0 1), D (EuclideanSpace.single 1 1)] := by
  have e : ∀ z, D z = z 0 • D (EuclideanSpace.single 0 1) + z 1 • D (EuclideanSpace.single 1 1) :=
    fun z => by rw [← map_smul, ← map_smul, ← map_add, ← E2.eq_sum_single]
  rw [e (T (1, 0)), e (T (0, 1))]
  simp only [planeDet, Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  ring

/-- The chart at a point is positive exactly when its coordinate vectors and the point make a
positive basis. -/
theorem chartSign_of_sphereOrientation {K : SurfaceKnot S2} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hK : K.orientation = signedOrientation ε) (a : S2)
    (hne : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![(a : EuclideanSpace ℝ (Fin 3)),
        mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) a (EuclideanSpace.single 0 1),
        mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) a
          (EuclideanSpace.single 1 1)] ≠ 0) :
    0 < ε * K.chartSign a * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![(a : EuclideanSpace ℝ (Fin 3)),
        mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) a (EuclideanSpace.single 0 1),
        mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) a
          (EuclideanSpace.single 1 1)] := by
  set D := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![(a : EuclideanSpace ℝ (Fin 3)),
      mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) a (EuclideanSpace.single 0 1),
      mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3)) a (EuclideanSpace.single 1 1)]
  set σ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation with hσ
  let b : Module.Basis (Fin (Module.finrank ℝ E2)) ℝ (TangentSpace (𝓡 2) a) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin).symm
  set reidx := _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a)
    (finCongr finrank_euclideanSpace_fin : Fin (Module.finrank ℝ E2) ≃ Fin 2)
  have hb : reidx b.orientation = σ := by
    rw [show reidx b.orientation = (b.reindex (finCongr finrank_euclideanSpace_fin)).orientation
      from (Module.Basis.orientation_reindex b _).symm]
    congr 1
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp [b]
    rfl
  have hiff : reidx ((Manifold.sphereOrientation 2).toFun a) = σ ↔ 0 < D := by
    rw [← hb, reidx.injective.eq_iff, eq_comm,
      Manifold.basis_orientation_eq_sphereOrientation_iff]
    refine iff_of_eq (congrArg (0 < ·) (congrArg _ ?_))
    funext i
    have hbi : ∀ j : Fin 2, b (finCongr finrank_euclideanSpace_fin.symm j) =
        (EuclideanSpace.single j (1 : ℝ) : E2) := fun j => by
      refine (Module.Basis.reindex_apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (finCongr finrank_euclideanSpace_fin).symm _).trans ?_
      simp
    fin_cases i
    · rfl
    · exact congrArg _ (hbi 0)
    · exact congrArg _ (hbi 1)
  rcases hε with rfl | rfl
  · rw [signedOrientation, if_pos one_pos] at hK
    unfold chartSign
    rw [hK]
    by_cases h : 0 < D
    · rw [if_pos (hiff.2 h)]; linarith
    · rw [if_neg fun h' => h (hiff.1 h')]
      linarith [lt_of_le_of_ne (not_lt.1 h) hne]
  · rw [signedOrientation, if_neg (by norm_num)] at hK
    unfold chartSign
    rw [hK]
    have hneg : reidx ((-Manifold.sphereOrientation 2).toFun a) =
        -reidx ((Manifold.sphereOrientation 2).toFun a) :=
      _root_.Orientation.reindex_neg _ _
    by_cases h : 0 < D
    · rw [if_neg fun h' => ?_]
      · linarith
      · have := hneg.symm.trans h'
        rw [hiff.2 h] at this
        exact Module.Ray.ne_neg_self σ this.symm
    · have h' : reidx ((Manifold.sphereOrientation 2).toFun a) = -σ :=
        ((show _root_.Orientation ℝ E2 (Fin 2) from reidx _).eq_or_eq_neg σ (by simp)).resolve_left
          fun h' => h (hiff.1 h')
      rw [if_pos (hneg.trans ((congrArg (fun o => -o) h').trans (neg_neg σ)))]
      linarith [lt_of_le_of_ne (not_lt.1 h) hne]

/-- The normal of a surface-knot on the sphere at a point of the parameters is a positive multiple
of the sign of its orientation times the cross product of the partial derivatives. -/
theorem exists_normal_sheetPoint {K : SurfaceKnot S2} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hK : K.orientation = signedOrientation ε) {q : ℝ × ℝ} (hq : |q.2| < 64 / 3) :
    ∃ c > 0, K.normal (sheetPoint q) = (c * ε) •
      cross₃ (fderiv ℝ (K.shadow ∘ sheetPoint) q (1, 0))
        (fderiv ℝ (K.shadow ∘ sheetPoint) q (0, 1)) := by
  have hT := injective_chartDeriv_sheetPoint hq
  have hne := planeDet_ne_zero hT
  have hd := det_sheetPoint_pos hq
  rw [Manifold.fderiv_coe_sphere_comp_apply 2
      ((contMDiff_sheetPoint q).mdifferentiableAt (by simp)),
    Manifold.fderiv_coe_sphere_comp_apply 2
      ((contMDiff_sheetPoint q).mdifferentiableAt (by simp)),
    mfderiv_eq_chartDeriv (contMDiff_sheetPoint q)] at hd
  have hd' : 0 < planeDet (chartDeriv sheetPoint q) * _ :=
    (planeDet_mul_det _ (mvfderiv (𝓡 2) (Subtype.val : S2 → EuclideanSpace ℝ (Fin 3))
      (sheetPoint q)) (chartDeriv sheetPoint q)).symm ▸ hd
  have hs := chartSign_of_sphereOrientation hε hK (sheetPoint q) (right_ne_zero_of_mul hd'.ne')
  refine ⟨ε * K.chartSign (sheetPoint q) / planeDet (chartDeriv sheetPoint q), ?_, ?_⟩
  · rw [gt_iff_lt, div_pos_iff]
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inr ⟨by
        rcases mul_pos_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
        · rcases mul_pos_iff.1 hd' with ⟨c, d⟩ | ⟨c, d⟩
          · linarith
          · exact absurd b (not_lt.2 d.le)
        · exact a, h⟩
    · exact Or.inl ⟨by
        rcases mul_pos_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
        · exact a
        · rcases mul_pos_iff.1 hd' with ⟨c, d⟩ | ⟨c, d⟩
          · exact absurd d (not_lt.2 b.le)
          · linarith, h⟩
  · rw [K.normal_eq_smul_cross₃ (contMDiff_sheetPoint q) hT]
    congr 1
    rcases hε with rfl | rfl <;> ring

end SurfaceKnot.TwistSpun

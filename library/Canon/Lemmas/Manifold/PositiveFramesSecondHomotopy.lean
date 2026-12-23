/-
The second homotopy group of the positive frames of three-space is trivial.
-/
import Canon.Lemmas.HomotopyGroup.SphereConnectivity
import Canon.Lemmas.Manifold.QuaternionPairFrame
import Canon.Lemmas.Quaternion.KleinTwist

/-!
# The second homotopy group of the positive frames of three-space

A positive frame of `ℝ³` is deformed by the Gram–Schmidt process to an orthonormal one, which is
the triple `(a, b, a b)` of a pair `(a, b)` of anticommuting imaginary unit quaternions.  The pairs
are covered by the unit quaternions, so their second homotopy group is that of the three-sphere,
which is trivial.  Hence so is that of the positive frames, a copy of the group of matrices of
positive determinant.

## Main definitions and results

* `Manifold.ClosedBall.PositiveFrames.imPairFrame`: the triple `(a, b, a b)` of a pair `(a, b)`.
* `Quaternion.subsingleton_homotopyGroup_imPairs`: `π₂` of the space of pairs is trivial.
* `Manifold.ClosedBall.PositiveFrames.subsingleton_homotopyGroup_two`: `π₂` of the positive frames
  of three-space is trivial.
-/

open Metric InnerProductSpace Module
open scoped Quaternion unitInterval Topology Topology.Homotopy

noncomputable section

namespace Quaternion

/-- The space of pairs of anticommuting square roots of `-1` in the quaternions has trivial second
homotopy group, being covered by the three-sphere. -/
theorem subsingleton_homotopyGroup_imPairs (r : ImPairs) :
    Subsingleton (HomotopyGroup (Fin 2) ImPairs r) := by
  obtain ⟨p, hp⟩ := exists_adPair_eq r.2
  have hr : adPairCover p = r := Subtype.ext hp
  let e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : ℍ[ℝ]) 1 :=
    linearIsometryEquivTuple.symm.toHomeomorph.subtype fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      exact (iff_of_eq (congrArg (· = 1) (linearIsometryEquivTuple.symm.norm_map x))).symm
  have hS : Subsingleton (HomotopyGroup (Fin 2) (sphere (0 : ℍ[ℝ]) 1) p) := by
    have h := HomotopyGroup.subsingleton_of_homeomorph (N := Fin 2) e
      (EuclideanSpace.subsingleton_homotopyGroup_sphere_of_lt (a := 2) (b := 3) (by norm_num)
        (by norm_num) (e.symm p))
    rwa [Homeomorph.apply_symm_apply] at h
  rw [← hr]
  exact (isCoveringMap_adPairCover.subsingleton_homotopyGroup_iff p).2 hS

/-- A square root of `-1` in the quaternions is imaginary of norm one. -/
theorem re_eq_zero_and_normSq_of_mul_self_eq_neg_one {a : ℍ[ℝ]} (h : a * a = -1) :
    a.re = 0 ∧ a.imI * a.imI + a.imJ * a.imJ + a.imK * a.imK = 1 := by
  have h0 := congrArg (fun q : ℍ[ℝ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp at h0 h1 h2 h3
  have hre : a.re = 0 := by
    by_contra hne
    have e1 : a.imI = 0 := by
      by_contra hI
      exact mul_ne_zero hne hI (by linarith)
    have e2 : a.imJ = 0 := by
      by_contra hI
      exact mul_ne_zero hne hI (by linarith)
    have e3 : a.imK = 0 := by
      by_contra hI
      exact mul_ne_zero hne hI (by linarith)
    rw [e1, e2, e3] at h0
    nlinarith [mul_self_nonneg a.re]
  rw [hre] at h0
  exact ⟨hre, by linarith⟩

/-- Orthogonal imaginary quaternions of norm one form a pair of anticommuting square roots of
`-1`. -/
theorem mem_imPairs_of_imaginary {a b : ℍ[ℝ]} (hx : a.re = 0) (hy : b.re = 0)
    (ha : a.imI * a.imI + a.imJ * a.imJ + a.imK * a.imK = 1)
    (hb : b.imI * b.imI + b.imJ * b.imJ + b.imK * b.imK = 1)
    (hab : a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK = 0) : (a, b) ∈ ImPairs := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [hx, hy] <;> linarith

end Quaternion

namespace Manifold

namespace ClosedBall

namespace PositiveFrames

/-- The vector of the imaginary coordinates of a quaternion. -/
def imVector (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q.imI, q.imJ, q.imK]

/-- The imaginary quaternion with the coordinates of a vector. -/
def vectorQuat (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

theorem continuous_imVector : Continuous imVector := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp' (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Quaternion.continuous_imI, Quaternion.continuous_imJ, Quaternion.continuous_imK]

theorem continuous_vectorQuat : Continuous vectorQuat := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      (WithLp.toLp 2 ![0, v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 4)) := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp' (continuous_pi fun i => ?_)
    have hc : ∀ i : Fin 3, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℝ)
    fin_cases i
    exacts [continuous_const, hc 0, hc 1, hc 2]
  exact (Quaternion.linearIsometryEquivTuple.symm.continuous.comp h).congr fun v => rfl

/-- The scalar product of two vectors of three-space in coordinates. -/
theorem inner_eq_three (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The triple `(a, b, a b)` of vectors of three-space of a pair `(a, b)` of quaternions. -/
def imPairFrame (r : ℍ[ℝ] × ℍ[ℝ]) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![imVector r.1, imVector r.2, imVector (r.1 * r.2)]

theorem continuous_imPairFrame : Continuous imPairFrame := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [continuous_imVector.comp continuous_fst, continuous_imVector.comp continuous_snd,
    continuous_imVector.comp (continuous_fst.mul continuous_snd)]

/-- The triple of a pair of anticommuting square roots of `-1` is orthonormal. -/
theorem orthonormal_imPairFrame {r : ℍ[ℝ] × ℍ[ℝ]} (hr : r ∈ Quaternion.ImPairs) :
    Orthonormal ℝ (imPairFrame r) := by
  obtain ⟨hx, ha⟩ := Quaternion.re_eq_zero_and_normSq_of_mul_self_eq_neg_one hr.1
  obtain ⟨hy, hb⟩ := Quaternion.re_eq_zero_and_normSq_of_mul_self_eq_neg_one hr.2.1
  have hab := congrArg (fun q : ℍ[ℝ] => q.re) hr.2.2
  simp [hx, hy] at hab
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_eq_three]
  fin_cases i <;> fin_cases j <;> simp [imPairFrame, imVector, hx, hy]
  all_goals
    first
    | linarith [ha, hb, hab]
    | ring1
    | linear_combination (r.2.imI * r.2.imI + r.2.imJ * r.2.imJ + r.2.imK * r.2.imK) * ha + hb -
        (r.1.imI * r.2.imI + r.1.imJ * r.2.imJ + r.1.imK * r.2.imK) *
          (r.1.imI * r.2.imI + r.1.imJ * r.2.imJ + r.1.imK * r.2.imK)
    | nlinarith [ha, hb, hab]

/-- The triple of a pair of anticommuting square roots of `-1` is a positive frame. -/
theorem imPairFrame_mem {r : ℍ[ℝ] × ℍ[ℝ]} (hr : r ∈ Quaternion.ImPairs) :
    imPairFrame r ∈ PositiveFrames 3 := by
  obtain ⟨hx, ha⟩ := Quaternion.re_eq_zero_and_normSq_of_mul_self_eq_neg_one hr.1
  obtain ⟨hy, hb⟩ := Quaternion.re_eq_zero_and_normSq_of_mul_self_eq_neg_one hr.2.1
  have hc : imPairFrame r 2 0 * imPairFrame r 2 0 + imPairFrame r 2 1 * imPairFrame r 2 1 +
      imPairFrame r 2 2 * imPairFrame r 2 2 = 1 := by
    rw [← inner_eq_three]
    exact ((orthonormal_iff_ite.1 (orthonormal_imPairFrame hr)) 2 2).trans (if_pos rfl)
  change 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (imPairFrame r)
  rw [Basis.det_apply, Matrix.det_fin_three]
  refine lt_of_lt_of_eq one_pos (hc.symm.trans ?_)
  simp [Basis.toMatrix_apply, imPairFrame, imVector, hx, hy]
  ring

/-- The pair of the first two vectors of an orthonormal triple, as quaternions. -/
theorem vectorQuat_mem_imPairs {w : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hw : Orthonormal ℝ w) :
    (vectorQuat (w 0), vectorQuat (w 1)) ∈ Quaternion.ImPairs := by
  have h := orthonormal_iff_ite.1 hw
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  rw [inner_eq_three] at h00 h11 h01
  simp at h00 h11 h01
  exact Quaternion.mem_imPairs_of_imaginary rfl rfl h00 h11 h01

/-- A positive orthonormal triple is the triple of the pair of its first two vectors. -/
theorem imPairFrame_vectorQuat {w : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hw : Orthonormal ℝ w)
    (hw' : w ∈ PositiveFrames 3) : imPairFrame (vectorQuat (w 0), vectorQuat (w 1)) = w := by
  refine eq_of_orthonormal_of_eq_off hw (orthonormal_imPairFrame (vectorQuat_mem_imPairs hw)) hw'
    (imPairFrame_mem (vectorQuat_mem_imPairs hw)) 2 fun i hi => ?_
  fin_cases i
  · ext k
    fin_cases k <;> simp [imPairFrame, imVector, vectorQuat]
  · ext k
    fin_cases k <;> simp [imPairFrame, imVector, vectorQuat]
  · exact absurd rfl hi

/-- The map from the pairs of anticommuting square roots of `-1` to the positive frames. -/
def ofImPairs : C(Quaternion.ImPairs, PositiveFrames 3) :=
  ⟨fun r => ⟨imPairFrame r.1, imPairFrame_mem r.2⟩,
    (continuous_imPairFrame.comp continuous_subtype_val).subtype_mk _⟩

/-- The pair of quaternions of the orthonormalisation of a positive frame. -/
def toImPairs : C(PositiveFrames 3, Quaternion.ImPairs) :=
  ⟨fun w => ⟨_, vectorQuat_mem_imPairs (orthonormal_orthonormalize w)⟩,
    (((continuous_vectorQuat.comp ((continuous_apply 0).comp
      (continuous_subtype_val.comp (orthonormalize 3).continuous))).prodMk
      (continuous_vectorQuat.comp ((continuous_apply 1).comp
        (continuous_subtype_val.comp (orthonormalize 3).continuous)))).subtype_mk _)⟩

/-- The composite of the two maps is the orthonormalisation. -/
theorem ofImPairs_toImPairs (w : PositiveFrames 3) :
    ofImPairs (toImPairs w) = orthonormalize 3 w :=
  Subtype.ext (imPairFrame_vectorQuat (orthonormal_orthonormalize w) (orthonormalize 3 w).2)

/-- **The second homotopy group of the positive frames of three-space is trivial.** -/
theorem subsingleton_homotopyGroup_two (w : PositiveFrames 3) :
    Subsingleton (HomotopyGroup (Fin 2) (PositiveFrames 3) w) := by
  rw [HomotopyGroup.subsingleton_iff]
  intro g
  obtain ⟨G⟩ := HomotopyGroup.subsingleton_iff.1
    (Quaternion.subsingleton_homotopyGroup_imPairs (toImPairs w)) (GenLoop.map toImPairs g)
  let G₀ : ContinuousMap.Homotopy (GenLoop.map toImPairs g).1
      (GenLoop.const : Ω^ (Fin 2) _ (toImPairs w)).1 := G.toHomotopy
  let L : ContinuousMap.Homotopy (ContinuousMap.id (PositiveFrames 3)) (orthonormalize 3) :=
    { toFun := fun p => ⟨_, lineMap_gramSchmidtNormed_mem p.2.2 p.1.2.1 p.1.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp ((orthonormalize 3).continuous.comp continuous_snd)))
      map_zero_left := fun v => Subtype.ext (by simp)
      map_one_left := fun v => Subtype.ext (by simp [coe_orthonormalize]) }
  have h01 : ((orthonormalize 3).comp g.1 : C(Fin 2 → I, PositiveFrames 3)) =
      ofImPairs.comp (GenLoop.map toImPairs g).1 :=
    ContinuousMap.ext fun t => (ofImPairs_toImPairs _).symm
  let K₁ : ContinuousMap.Homotopy g.1 (ofImPairs.comp (GenLoop.map toImPairs g).1) :=
    { toFun := fun p => L (p.1, g.1 p.2)
      continuous_toFun := L.continuous.comp
        (continuous_fst.prodMk (g.1.continuous.comp continuous_snd))
      map_zero_left := fun t => L.apply_zero _
      map_one_left := fun t => (L.apply_one _).trans (DFunLike.congr_fun h01 t) }
  let K₂ : ContinuousMap.Homotopy (ofImPairs.comp (GenLoop.map toImPairs g).1)
      (ContinuousMap.const (Fin 2 → I) (ofImPairs (toImPairs w))) :=
    { toFun := fun p => ofImPairs (G₀ p)
      continuous_toFun := ofImPairs.continuous.comp G₀.continuous
      map_zero_left := fun t => congrArg ofImPairs (G₀.apply_zero t)
      map_one_left := fun t => congrArg ofImPairs (G₀.apply_one t) }
  let K : ContinuousMap.Homotopy g.1
      (ContinuousMap.const (Fin 2 → I) (ofImPairs (toImPairs w))) :=
    K₁.trans K₂
  refine GenLoop.homotopic_const_of_homotopy g K fun s t ht t' ht' => ?_
  simp only [K]
  have hg : g.1 t = g.1 t' := (g.2 t ht).trans (g.2 t' ht').symm
  have hG : ∀ u, G₀ (u, t) = G₀ (u, t') := fun u =>
    (G.prop' u t ht).trans ((congrArg toImPairs hg).trans (G.prop' u t' ht').symm)
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · rw [ContinuousMap.Homotopy.trans_apply, dif_pos hs,
      ContinuousMap.Homotopy.trans_apply, dif_pos hs]
    exact congrArg (fun v => L (_, v)) hg
  · rw [ContinuousMap.Homotopy.trans_apply, dif_neg hs,
      ContinuousMap.Homotopy.trans_apply, dif_neg hs]
    exact congrArg ofImPairs (hG _)

end PositiveFrames

end ClosedBall

end Manifold

import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing
import Canon.Other.Proofs.Lemmas.Manifold.Circle.SphereTorus
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SphereInversion
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Determinant

/-!
# The product of circle and sphere from one pair of discs

The quotient of space less the origin by the dilation of ratio `exp (2π)` is the shell between the
radii `1` and `exp (2π)` with its two boundary spheres identified along rays. In the three-sphere
these bound two disjoint discs, about the origin and about the pole at infinity, so one pair of
discs in the sphere glues to `S¹ × S²`.

## Main results

* `Canon.exists_isometry_quotientMapAll`
* `Canon.exists_isGlued_circleTimesSphere`
-/

noncomputable section

open Set Function Metric Topology Filter Module Real
open scoped Manifold ContDiff

namespace Canon

open CircleSurgery SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev S := EuclideanSpace ℝ (Fin 4)

/-- The chart of the three-sphere is a local diffeomorphism. -/
private lemma isLocalDiffeomorphAt_chart (x : E) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
    toSphereThree_injective.injOn
    (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)

/-- Off the origin the quotient map is a local diffeomorphism. -/
private lemma isLocalDiffeomorphAt_quotientMapAll {x : E} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ quotientMapAll x :=
  (puncturedSpace.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) ⟨x, hx⟩).of_comp_right
    (isLocalDiffeomorph_dilationProj ⟨x, hx⟩)

/-- After a linear isometry the quotient map preserves orientation off the origin. -/
theorem exists_isometry_quotientMapAll : ∃ A : E ≃ₗᵢ[ℝ] E, ∀ x : E, x ≠ 0 →
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (quotientMapAll ∘ A) x ∧
      PreservesOrientationAt (standardOrientation 3) flatOrientation (quotientMapAll ∘ A) x := by
  have hl : ∀ (A : E ≃ₗᵢ[ℝ] E) (x : E), x ≠ 0 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (quotientMapAll ∘ A) x := fun A x hx =>
    (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x).comp (g := quotientMapAll)
      (hg := isLocalDiffeomorphAt_quotientMapAll ((map_ne_zero_iff _ A.injective).2 hx))
  have hconn : IsPreconnected ({0}ᶜ : Set E) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
  set u : E := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := by simp [u]
  have hall : ∀ A : E ≃ₗᵢ[ℝ] E,
      PreservesOrientationAt (standardOrientation 3) flatOrientation (quotientMapAll ∘ A) u →
      ∀ x : E, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (quotientMapAll ∘ A) x ∧
        PreservesOrientationAt (standardOrientation 3) flatOrientation (quotientMapAll ∘ A) x :=
    fun A hA x hx => ⟨hl A x hx, hA.of_isPreconnected hconn
      (fun y hy => (hl A y hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (hl A y hy) (by simp)) hu hx⟩
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := flatOrientation)
    (bijective_differential (hl (.refl ℝ E) u hu) (by simp)) with h | h
  · exact ⟨.refl ℝ E, hall _ h⟩
  refine ⟨PuncturedSum.reflect 2, hall _ ?_⟩
  set R := PuncturedSum.reflect 2
  have hR : IsOrientationPreserving (standardOrientation 3) (-standardOrientation 3) R :=
    isOrientationPreserving_reflect 2
  have hRu : R u ≠ 0 := (map_ne_zero_iff _ R.injective).2 hu
  have hneg : PreservesOrientationAt (standardOrientation 3) (-flatOrientation) quotientMapAll
      (R u) :=
    PreservesOrientationAt.of_isPreconnected hconn
      (fun y hy => (isLocalDiffeomorphAt_quotientMapAll hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (isLocalDiffeomorphAt_quotientMapAll hy) (by simp))
      hu h hRu
  exact PreservesOrientationAt.comp (preservesOrientationAt_neg_left_iff.2 hneg) (hR u)
    ((isLocalDiffeomorphAt_quotientMapAll hRu).mdifferentiableAt (by simp))
    ((R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph u).mdifferentiableAt (by simp))

/-- The map of the three-sphere to the product: space, turned by an isometry, is divided by the
dilation. -/
private def shellMap (A : E ≃ₗᵢ[ℝ] E) (q : SphereThree) : CircleTimesSphere :=
  quotientMapAll (A (ofSphereThree q))

/-- The piece map in the chart. -/
private lemma shellMap_toSphereThree (A : E ≃ₗᵢ[ℝ] E) (x : E) :
    shellMap A (toSphereThree x) = quotientMapAll (A x) := by
  rw [shellMap, ofSphereThree_toSphereThree]

/-- At the points of space over which the quotient map is a local diffeomorphism preserving
orientation, so is the piece map. -/
private lemma shellMap_regular {A : E ≃ₗᵢ[ℝ] E} {x : E}
    (hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (quotientMapAll ∘ A) x)
    (ho : PreservesOrientationAt (standardOrientation 3) flatOrientation (quotientMapAll ∘ A) x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (shellMap A) (toSphereThree x) ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) flatOrientation (shellMap A)
        (toSphereThree x) := by
  have : Fact (finrank ℝ S = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have he : shellMap A ∘ toSphereThree = quotientMapAll ∘ A := funext (shellMap_toSphereThree A)
  have hld := (isLocalDiffeomorphAt_chart x).of_comp_right (h := shellMap A) (he.symm ▸ hl)
  exact ⟨hld, (preservesOrientationAt_toSphereThree x).of_comp_right (he.symm ▸ ho)
    (hld.mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_chart x).mdifferentiableAt (by simp))⟩

/-- Two points of the closed shell with one image are equal or correspond on the two boundary
spheres. -/
private lemma eq_or_of_quotientMapAll_eq {A : E ≃ₗᵢ[ℝ] E} {x y : E}
    (hx : ‖x‖ ∈ Icc 1 (exp (2 * π))) (hy : ‖y‖ ∈ Icc 1 (exp (2 * π)))
    (h : quotientMapAll (A x) = quotientMapAll (A y)) :
    x = y ∨ (‖y‖ = 1 ∧ x = exp (2 * π) • y) ∨ (‖x‖ = 1 ∧ y = exp (2 * π) • x) := by
  have hxp : 0 < ‖x‖ := one_pos.trans_le hx.1
  have hyp : 0 < ‖y‖ := one_pos.trans_le hy.1
  obtain ⟨k, hk, hkx⟩ := CircleProdSphere.exists_int_smul
    ((map_ne_zero_iff _ A.injective).2 (norm_pos_iff.1 hxp))
    ((map_ne_zero_iff _ A.injective).2 (norm_pos_iff.1 hyp)) h
  rw [← map_smul] at hkx
  have hkx' : x = exp (k * (2 * π)) • y := A.injective hkx
  rw [A.norm_map, A.norm_map] at hk
  have hlx : log ‖x‖ ≤ 2 * π := (log_le_iff_le_exp hxp).2 hx.2
  have hly : log ‖y‖ ≤ 2 * π := (log_le_iff_le_exp hyp).2 hy.2
  have hk1 : (k : ℝ) ≤ 1 := by nlinarith [log_nonneg hy.1, two_pi_pos]
  have hk2 : (-1 : ℝ) ≤ k := by nlinarith [log_nonneg hx.1, two_pi_pos]
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by
    norm_cast at hk1 hk2
    omega
  · push_cast at hk hkx'
    refine .inr (.inr ⟨eq_one_of_pos_of_log_eq_zero hxp (by linarith [log_nonneg hx.1]), ?_⟩)
    rw [hkx', smul_smul, ← exp_add]
    simp
  · exact .inl (by simpa using hkx')
  · push_cast at hk hkx'
    exact .inr (.inl ⟨eq_one_of_pos_of_log_eq_zero hyp (by linarith [log_nonneg hy.1]),
      by simpa using hkx'⟩)

/-- One pair of discs in the three-sphere glues to the product of circle and sphere. -/
theorem exists_isGlued_circleTimesSphere :
    ∃ D : SphereGluingData Unit Unit,
      AreOrientedHomeomorphic (D.part ()).orientation (ManifoldOrientation.sphere 3) ∧
        D.IsGlued circleTimesSphereManifold := by
  have : Fact (finrank ℝ S = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A, hA⟩ := exists_isometry_quotientMapAll
  set c : ℝ := exp (2 * π)
  have hc : 0 < c := exp_pos _
  have hc1 : 1 < c := one_lt_exp_iff.2 two_pi_pos
  let J : E → SphereThree := inversionDisc c
  have hJe : IsOpenEmbedding J := isOpenEmbedding_inversionDisc hc.ne'
  have hJ : ∀ v : E, v ≠ 0 → J v = toSphereThree ((c / ‖v‖ ^ 2) • v) := fun v hv =>
    inversionDisc_apply hc.ne' hv
  have hJ0 : J 0 = northPole := inversionDisc_zero c
  have hdisj : ∀ v w : E, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → toSphereThree v ≠ J w := fun v w hv hw e => by
    by_cases hw0 : w = 0
    · exact toSphereThree_ne_northPole v (e.trans (by rw [hw0, hJ0]))
    have h := congrArg norm (toSphereThree_injective (e.trans (hJ w hw0)))
    have hwp := norm_pos_iff.2 hw0
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero 2 hwp.ne')] at h
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg ‖w‖),
      mul_lt_mul_of_pos_right hc1 hwp, mul_le_mul_of_nonneg_right hw hwp.le]
  -- orientations of the two discs
  have hIo : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) toSphereThree :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun x => (isLocalDiffeomorphAt_chart x).mdifferentiableAt (by simp))
      fun x => preservesOrientationAt_toSphereThree x
  have hJo : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (-ManifoldOrientation.sphere 3) J :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun v => (isLocalDiffeomorph_inversionDisc hc.ne' v).mdifferentiableAt (by simp))
      fun v => preservesOrientationAt_inversionDisc hc v
  let D : SphereGluingData Unit Unit :=
    { part := fun _ => orientedSphereThree
      piece := fun _ _ => ()
      disc := fun _ b => match b with
        | true => toSphereThree
        | false => J
      isOpenEmbedding := fun _ b => match b with
        | true => isOpenEmbedding_toSphereThree
        | false => hJe
      orientation_true := fun _ => hIo
      orientation_false := fun _ => hJo
      disjoint := fun u v huv => disjoint_left.2 fun z hu hv => by
        obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hu
        obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hv
        obtain ⟨⟨⟩, b⟩ := u
        obtain ⟨⟨⟩, b'⟩ := v
        have e' := eq_of_heq (Sigma.mk.inj e).2
        cases b <;> cases b'
        · exact huv rfl
        · exact hdisj x w (mem_closedBall_zero_iff.1 hx) (mem_closedBall_zero_iff.1 hw) e'
        · exact hdisj w x (mem_closedBall_zero_iff.1 hw) (mem_closedBall_zero_iff.1 hx) e'.symm
        · exact huv rfl }
  -- the shell
  have hext : ∀ z ∈ D.exterior,
      ∃ x : E, ‖x‖ ∈ Icc 1 c ∧ z = ⟨(), toSphereThree x⟩ := by
    rintro ⟨⟨⟩, q⟩ hz
    rw [SphereGluingData.mem_exterior_iff] at hz
    obtain ⟨x, rfl⟩ : ∃ x, toSphereThree x = q := ⟨ofSphereThree q, toSphereThree_ofSphereThree
      fun h => hz () false 0 (by simp) (congrArg (Sigma.mk ()) (h.trans hJ0.symm))⟩
    have h1 : 1 ≤ ‖x‖ := not_lt.1 fun h => hz () true x h rfl
    refine ⟨x, ⟨h1, not_lt.1 fun h => ?_⟩, rfl⟩
    have hx0 : 0 < ‖x‖ := one_pos.trans_le h1
    have hne : (c / ‖x‖ ^ 2) • x ≠ 0 := smul_ne_zero (by positivity) (norm_pos_iff.1 hx0)
    refine hz () false ((c / ‖x‖ ^ 2) • x) ?_ (congrArg (Sigma.mk ()) ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_one (by positivity)]
      nlinarith
    · show toSphereThree x = J _
      rw [hJ _ hne, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      congr 1
      field_simp
      simp
  have hmem : ∀ x : E, ‖x‖ ∈ Icc 1 c → (⟨(), toSphereThree x⟩ : D.Parts) ∈ D.exterior := by
    rintro x ⟨h1, h2⟩
    rw [SphereGluingData.mem_exterior_iff]
    rintro ⟨⟩ b v hv e
    have e' := eq_of_heq (Sigma.mk.inj e).2
    cases b
    · by_cases hv0 : v = 0
      · exact toSphereThree_ne_northPole x (e'.trans (hv0 ▸ hJ0))
      have h := toSphereThree_injective (e'.trans (hJ v hv0))
      rw [h, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)] at h2
      nlinarith [mul_pos hc (norm_pos_iff.2 hv0)]
    · rw [toSphereThree_injective e'] at h1
      linarith
  have hJv : ∀ v : E, ‖v‖ = 1 → J v = toSphereThree (c • v) := fun v hv => by
    rw [hJ v (norm_ne_zero_iff.1 (by simp [hv])), hv, one_pow, div_one]
  have hper : ∀ v : E, v ≠ 0 → quotientMapAll (A (c • v)) = quotientMapAll (A v) := fun v hv => by
    have h := dilationProj_dilate 1 ⟨A v, (map_ne_zero_iff _ A.injective).2 hv⟩
    rw [map_smul]
    simpa [dilationProj, dilate, quotientMapAll, c] using h
  refine ⟨D, AreOrientedHomeomorphic.refl _, fun _ => shellMap A, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- continuity
    intro z hz
    obtain ⟨x, ⟨h1, -⟩, rfl⟩ := hext z hz
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hl, ho⟩ := hA x (norm_pos_iff.1 (one_pos.trans_le h1))
    refine (IsOpenEmbedding.sigmaMk (σ := fun a => (D.part a).carrier) (i := ())).continuousAt_iff.1
      ((IsOpenEmbedding.sigmaMk (σ := fun _ : Unit => circleTimesSphereManifold.carrier)
        (i := ())).continuous.continuousAt.comp (f := shellMap A) ?_)
    exact (shellMap_regular hl ho).1.contMDiffAt.continuousAt
  · -- surjectivity
    rintro ⟨⟨⟩, p⟩ -
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    set t' := toIcoMod two_pi_pos 0 t
    have ht' : t' ∈ Ico 0 (2 * π) := by simpa using toIcoMod_mem_Ico two_pi_pos 0 t
    have het : Circle.exp t' = p.1 := by
      rw [← ht, Circle.exp_eq_exp]
      exact ⟨-toIcoDiv two_pi_pos 0 t, by
        simp only [t', toIcoMod, zsmul_eq_mul]
        push_cast
        ring⟩
    set x := A.symm (CircleProdSphere.polar (t', p.2))
    have hn : ‖x‖ = exp t' := by
      rw [A.symm.norm_map, CircleProdSphere.polar, norm_smul, Real.norm_of_nonneg (exp_pos _).le,
        mem_sphere_zero_iff_norm.1 p.2.2, mul_one]
    refine ⟨⟨(), toSphereThree x⟩, hmem x ⟨hn ▸ one_le_exp ht'.1, hn ▸ exp_le_exp.2 ht'.2.le⟩,
      congrArg (Sigma.mk ()) ?_⟩
    refine (shellMap_toSphereThree A x).trans ?_
    rw [A.apply_symm_apply, quotientMapAll, CircleProdSphere.quotientMap_polar, het]
    rfl
  · -- the identified points
    intro z hz w hw
    obtain ⟨x, hx, rfl⟩ := hext z hz
    obtain ⟨y, hy, rfl⟩ := hext w hw
    constructor
    · intro h
      have h' : quotientMapAll (A x) = quotientMapAll (A y) :=
        (shellMap_toSphereThree A x).symm.trans
        ((eq_of_heq (Sigma.mk.inj h).2).trans (shellMap_toSphereThree A y))
      rcases eq_or_of_quotientMapAll_eq hx hy h' with rfl | ⟨hn, rfl⟩ | ⟨hn, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨(), false, y, mem_sphere_zero_iff_norm.2 hn,
          congrArg (Sigma.mk ()) (hJv y hn).symm, rfl⟩
      · exact .inr ⟨(), true, x, mem_sphere_zero_iff_norm.2 hn, rfl,
          congrArg (Sigma.mk ()) (hJv x hn).symm⟩
    · rintro (h | ⟨⟨⟩, b, v, hv, h₁, h₂⟩)
      · rw [h]
      have hv1 := mem_sphere_zero_iff_norm.1 hv
      have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [hv1])
      have hJI : shellMap A (J v) = shellMap A (toSphereThree v) := by
        rw [hJv v hv1, shellMap_toSphereThree, shellMap_toSphereThree, hper v hv0]
      rw [h₁, h₂]
      refine congrArg (Sigma.mk ()) ?_
      cases b
      exacts [hJI, hJI.symm]
  · -- orientation
    rintro ⟨⟩
    have key : ∀ q ∈ D.interior (), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (shellMap A) q ∧
        PreservesOrientationAt (D.part ()).orientation flatOrientation (shellMap A) q := by
      intro q hq
      obtain ⟨x, ⟨h1, -⟩, e⟩ := hext _ (SphereGluingData.mk_mem_exterior_of_mem_interior hq)
      obtain rfl : q = toSphereThree x := eq_of_heq (Sigma.mk.inj e).2
      obtain ⟨hl, ho⟩ := hA x (norm_pos_iff.1 (one_pos.trans_le h1))
      exact shellMap_regular hl ho
    have hval : ∀ q : D.interior (),
        MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : D.interior () → (D.part ()).carrier) q :=
      fun q => (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
    refine isTopologicallyOrientationPreserving_of_mdifferentiable
      (fun q : D.interior () => ((key q q.2).1.mdifferentiableAt (by simp)).comp q (hval q))
      fun q => ?_
    have hr : PreservesOrientationAt ((D.part ()).orientation.restrict (D.interior ()))
        (D.part ()).orientation (Subtype.val : D.interior () → (D.part ()).carrier) q :=
      ManifoldOrientation.isOrientationPreserving_restrict _ _ q
    exact PreservesOrientationAt.comp (o' := (D.part ()).orientation) (o'' := flatOrientation)
      (g := shellMap A) (f := Subtype.val) (key q q.2).2 hr
      ((key q q.2).1.mdifferentiableAt (by simp))
      (hval q)

end Canon

end

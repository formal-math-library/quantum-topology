/-
The product of the oriented sphere with the line as Euclidean space without the origin.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.Bordism.StableInvariance.RadialAll
import Canon.Lemmas.DefectTQFT.SmoothBord.SmallCollars
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.OrientedStratified.ManifoldProduct

/-!
# The product of the sphere with the line

The map `(x, t) ↦ exp t • x` identifies the product of the unit sphere with the line with Euclidean
space without the origin. It preserves the orientations if a frame of the sphere is positive when it
makes a positive frame of Euclidean space together with the outward direction in the last place.
Other functions of `t` than `exp` give collars of spheres.

## Main definition

* `MaximalAtlas.roundSphere`: the smooth sphere with this orientation.

## Main results

* `MaximalAtlas.isLocalDiffeomorphAt_smul_sphere`, `MaximalAtlas.preservesAt_smul_sphere`,
  `MaximalAtlas.preservesAt_neg_smul_sphere`: the map `(x, t) ↦ g t • x`.
* `MaximalAtlas.isIsoAt_prodLine_roundSphere`: the product with the line.
-/

open Set Manifold SignedModel OrientedStratified Topology
open scoped ContDiff Manifold

noncomputable section

namespace MaximalAtlas

/-- The smooth unit sphere, where a frame is positive if it makes a positive frame of Euclidean
space when the outward direction follows it. -/
def roundSphere (n : ℕ) : MaximalAtlas (smoothGroupoid (fullSpace n)) (UnitSphere n) :=
  ofOrientation (endOrientation (sphereOrientation n))

section Smul

variable {n : ℕ} {g : ℝ → ℝ} {q : UnitSphere n × ℝ}

theorem smul_sphere_eq_radial : (fun r : UnitSphere n × ℝ => g r.2 • (r.1 : Euc (n + 1))) =
    radial ∘ Prod.map (fun t => g t - 1) id ∘ Prod.swap := by
  funext r
  simp [radial]

/-- A positive function with a derivative other than zero as a radius. -/
theorem isLocalDiffeomorphAt_smul_sphere (hg : ∀ᶠ t in 𝓝 q.2, ContDiffAt ℝ ∞ g t)
    (h0 : 0 < g q.2) (hd : deriv g q.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞
      (fun r : UnitSphere n × ℝ => g r.2 • (r.1 : Euc (n + 1))) q := by
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => g t - 1) q.2 :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective (hg.mono fun t ht => ht.sub contDiffAt_const)
      (((hg.self_of_nhds.differentiableAt (by simp)).hasDerivAt.sub_const 1).hasFDerivAt)
      ⟨fun a b h => mul_right_cancel₀ hd (by simpa using h),
        fun a => ⟨a / deriv g q.2, by simp [hd]⟩⟩
  rw [smul_sphere_eq_radial]
  exact (((Diffeomorph.prodComm (𝓡 n) 𝓘(ℝ, ℝ) (UnitSphere n) ℝ ∞).isLocalDiffeomorph q).comp _ _
    (hl.prodMap (g := id) ((Diffeomorph.refl (𝓡 n) (UnitSphere n) ∞).isLocalDiffeomorph q.1))).comp
      _ _ (isLocalDiffeomorphAt_radial (by simpa using h0))

theorem preservesAt_smul_sphere_of {l : Orientation 𝓘(ℝ, ℝ) ℝ}
    {o : Orientation (𝓡 (n + 1)) (Euc (n + 1))} (h0 : 0 < g q.2) (hg : DifferentiableAt ℝ g q.2)
    (h : lineOrientation.PreservesAt l (fun t => g t - 1) q.2)
    (ho : (l.prod (sphereOrientation n)).PreservesAt o radial (g q.2 - 1, q.1)) :
    ((endOrientation (sphereOrientation n)).prod lineOrientation).PreservesAt o
      (fun r => g r.2 • (r.1 : Euc (n + 1))) q := by
  have hs : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 n)) Prod.swap q :=
    mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n))
      (Prod.map (fun t => g t - 1) id) q.swap :=
    (hg.sub_const 1).mdifferentiableAt.prodMap mdifferentiableAt_id
  rw [smul_sphere_eq_radial]
  exact Orientation.PreservesAt.comp (f := Prod.map (fun t => g t - 1) id ∘ Prod.swap) ho
    (Orientation.PreservesAt.comp (f := Prod.swap)
      (h.prodMap (p := q.swap) (Orientation.preservesAt_id (sphereOrientation n) q.1)
        (hg.sub_const 1).mdifferentiableAt mdifferentiableAt_id)
      (preserves_swap_endOrientation _ q) hm hs)
    ((isLocalDiffeomorphAt_radial (by simpa using h0)).mdifferentiableAt (by simp)) (hm.comp q hs)

/-- An increasing radius preserves the orientation. -/
theorem preservesAt_smul_sphere (h0 : 0 < g q.2) (hd : 0 < deriv g q.2) :
    ((endOrientation (sphereOrientation n)).prod lineOrientation).PreservesAt
      (Orientation.euclidean (n + 1)) (fun r => g r.2 • (r.1 : Euc (n + 1))) q :=
  preservesAt_smul_sphere_of h0 (differentiableAt_of_deriv_ne_zero hd.ne')
    (Orientation.preservesAt_real_of_deriv_pos rfl rfl (by rwa [deriv_sub_const]))
    (preservesAt_radial_all (by simpa using h0))

/-- A decreasing radius reverses the orientation. -/
theorem preservesAt_neg_smul_sphere (h0 : 0 < g q.2) (hd : deriv g q.2 < 0) :
    ((endOrientation (sphereOrientation n)).prod lineOrientation).PreservesAt
      (-Orientation.euclidean (n + 1)) (fun r => g r.2 • (r.1 : Euc (n + 1))) q := by
  have h := (preservesAt_radial_all (p := (g q.2 - 1, q.1)) (by simpa using h0)).neg_neg
  rw [← Orientation.neg_prod] at h
  exact preservesAt_smul_sphere_of h0 (differentiableAt_of_deriv_ne_zero hd.ne)
    (Orientation.preservesAt_neg_real_of_deriv_neg rfl rfl (by rwa [deriv_sub_const])) h

end Smul

theorem isIsoAt_prodLine_roundSphere {n : ℕ} (q : UnitSphere n × (univ : Set ℝ)) :
    (roundSphere n).prodLine.IsIsoAt (ofOrientation (Orientation.euclidean (n + 1)))
      (fun q => Real.exp q.2 • (q.1 : Euc (n + 1))) q :=
  isIsoAt_prodLine_ofOrientation
    (isLocalDiffeomorphAt_smul_sphere (q := (q.1, (q.2 : ℝ)))
      (.of_forall fun _ => Real.contDiff_exp.contDiffAt) (Real.exp_pos _)
      (by simp [Real.exp_ne_zero]))
    (preservesAt_smul_sphere (q := (q.1, (q.2 : ℝ))) (Real.exp_pos _) (by simp [Real.exp_pos]))

end MaximalAtlas

end

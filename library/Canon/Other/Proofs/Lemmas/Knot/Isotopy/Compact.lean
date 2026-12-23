import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Ambient isotopies that end with compact support

An ambient isotopy whose last map is the identity outside a compact set extends to a
diffeomorphism of the three-sphere. Near a compact set the last map of any ambient isotopy
agrees with the last map of one of this kind.

## Main results

* `Canon.AmbientIsotopy.exists_compactEnd_eqOn`
* `Canon.AmbientIsotopy.exists_sphereDiffeomorph`
-/

noncomputable section

open scoped Manifold ContDiff NNReal Topology
open Set Filter Function Module

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A vector field of compact support with derivative of norm at most `1/2` gives an ambient
isotopy whose last map is `x ↦ x + X x`, the identity outside a compact set. -/
theorem exists_compactEnd_of_small {X : E → E} (hX : ContDiff ℝ ∞ X) (hs : HasCompactSupport X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ ψ : AmbientIsotopy, (∀ x, ψ.toFun 1 x = x + X x) ∧
      ψ.toFun 1 =ᶠ[cocompact E] id := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_small hX hsmall
  refine ⟨ψ, hψ, mem_cocompact.2 ⟨tsupport X, hs, fun x hx => ?_⟩⟩
  simp [hψ x, image_eq_zero_of_notMem_tsupport hx]

namespace AmbientIsotopy

/-- Composites of isotopies with compactly supported ends have compactly supported ends. -/
theorem compactEnd_trans {φ ψ : AmbientIsotopy} (hφ : φ.toFun 1 =ᶠ[cocompact E] id)
    (hψ : ψ.toFun 1 =ᶠ[cocompact E] id) : (φ.trans ψ).toFun 1 =ᶠ[cocompact E] id := by
  filter_upwards [hφ, hψ] with x h h'
  show ψ.toFun 1 (φ.toFun 1 x) = x
  rw [h, id_eq, h', id_eq]

/-- The inverse of an isotopy with compactly supported end has compactly supported end. -/
theorem compactEnd_symm {φ : AmbientIsotopy} (hφ : φ.toFun 1 =ᶠ[cocompact E] id) :
    φ.symm.toFun 1 =ᶠ[cocompact E] id := by
  filter_upwards [hφ] with x h
  show φ.invFun 1 x = x
  conv_lhs => rw [← show φ.toFun 1 x = x from h]
  exact φ.left_inv 1 x

/-- The cut-off displacement that leads from time `a` to time `b` of an ambient isotopy. -/
def stepField (ψ : AmbientIsotopy) (χ : ContDiffBump (0 : E)) (q : (ℝ × ℝ) × E) : E :=
  χ q.2 • (ψ.toFun q.1.2 (ψ.invFun q.1.1 q.2) - q.2)

/-- The cut-off displacement is smooth in the times and the point. -/
lemma contDiff_stepField (ψ : AmbientIsotopy) (χ : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (ψ.stepField χ) :=
  (χ.contDiff.comp contDiff_snd).smul
    ((ψ.smooth.comp ((contDiff_snd.comp contDiff_fst).prodMk
      (ψ.smooth_inv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))).sub
      contDiff_snd)

/-- The cut-off displacement has small derivative between close times. -/
lemma eventually_stepField_small (ψ : AmbientIsotopy) (χ : ContDiffBump (0 : E)) (a : ℝ) :
    ∀ᶠ b in 𝓝 a, ∀ y, ‖fderiv ℝ (fun z => ψ.stepField χ ((a, b), z)) y‖₊ ≤ 1 / 2 := by
  have hX := ψ.contDiff_stepField χ
  have hfd : ∀ b y, fderiv ℝ (fun z => ψ.stepField χ ((a, b), z)) y =
      (fderiv ℝ (ψ.stepField χ) ((a, b), y)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E) :=
    fun b y => ((hX.differentiable (by simp) ((a, b), y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (a, b) y)).fderiv
  have hc : Continuous fun p : ℝ × E =>
      ‖fderiv ℝ (fun z => ψ.stepField χ ((a, p.1), z)) p.2‖₊ := by
    simp_rw [hfd]
    exact (((hX.continuous_fderiv (by simp)).comp
      (((continuous_const (y := a)).prodMk continuous_fst).prodMk continuous_snd)).clm_comp
      continuous_const).nnnorm
  have hev : ∀ᶠ b in 𝓝 a, ∀ y ∈ Metric.closedBall (0 : E) χ.rOut,
      ‖fderiv ℝ (fun z => ψ.stepField χ ((a, b), z)) y‖₊ < 1 / 2 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    have h0 : fderiv ℝ (fun z => ψ.stepField χ ((a, a), z)) y = 0 := by
      rw [show (fun z => ψ.stepField χ ((a, a), z)) = fun _ => (0 : E) from
        funext fun z => by simp [stepField, ψ.right_inv]]
      simp
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [h0]))
  filter_upwards [hev] with b hb y
  by_cases hy : y ∈ Metric.closedBall (0 : E) χ.rOut
  · exact (hb y hy).le
  · have : (fun z => ψ.stepField χ ((a, b), z)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      simp [stepField, χ.zero_of_le_dist (x := z) (le_of_lt (by simpa using hz))]
    simp [this.fderiv_eq]

/-- Near a compact set the last map of an ambient isotopy is the last map of an isotopy whose
last map is the identity outside a compact set. -/
theorem exists_compactEnd_eqOn (ψ : AmbientIsotopy) {K : Set E} (hK : IsCompact K) :
    ∃ φ : AmbientIsotopy, φ.toFun 1 =ᶠ[cocompact E] id ∧
      φ.toFun 1 =ᶠ[𝓝ˢ K] ψ.toFun 1 := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK |>.image
    ψ.smooth.continuous).isBounded.subset_ball 0
  have hmem : ∀ (s : Icc (0 : ℝ) 1) x, x ∈ K → ψ.toFun s x ∈ Metric.ball (0 : E) (max R 1) :=
    fun s x hx => Metric.ball_subset_ball (le_max_left R 1)
      (hR (mem_image_of_mem (uncurry ψ.toFun) (mk_mem_prod s.2 hx)))
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump (0 : E), χ.rIn = max R 1 :=
    ⟨⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩, rfl⟩
  let P : Icc (0 : ℝ) 1 → Prop := fun a => ∃ φ : AmbientIsotopy,
    φ.toFun 1 =ᶠ[cocompact E] id ∧ φ.toFun 1 =ᶠ[𝓝ˢ K] ψ.toFun a
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun a => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (ψ.eventually_stepField_small χ a)] with b hb
    obtain ⟨θ, hθ, hθc⟩ := exists_compactEnd_of_small
      (X := fun z => ψ.stepField χ (((a : ℝ), (b : ℝ)), z))
      ((ψ.contDiff_stepField χ).comp (contDiff_const.prodMk contDiff_id))
      (χ.hasCompactSupport.smul_right) hb
    have hkey : ∀ᶠ x in 𝓝ˢ K, θ.toFun 1 (ψ.toFun a x) = ψ.toFun b x := by
      have hin : ∀ᶠ x in 𝓝ˢ K, ψ.toFun a x ∈ Metric.ball (0 : E) (max R 1) :=
        (Metric.isOpen_ball.preimage (ψ.smooth_at a).continuous).mem_nhdsSet.2
          (hmem a)
      filter_upwards [hin] with x hx
      rw [hθ, stepField, ψ.left_inv,
        χ.one_of_mem_closedBall (hχ.symm ▸ Metric.ball_subset_closedBall hx), one_smul, add_sub_cancel]
    refine propext ⟨fun ⟨φ, hφc, hφ⟩ => ⟨φ.trans θ.symm, compactEnd_trans hφc
      (compactEnd_symm hθc), ?_⟩, fun ⟨φ, hφc, hφ⟩ => ⟨φ.trans θ, compactEnd_trans hφc hθc, ?_⟩⟩
    · filter_upwards [hφ, hkey] with x hx hx'
      show θ.invFun 1 (φ.toFun 1 x) = _
      rw [hx, ← hx', θ.left_inv]
    · filter_upwards [hφ, hkey] with x hx hx'
      show θ.toFun 1 (φ.toFun 1 x) = _
      rw [hx, hx']
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h0 : P ⟨0, left_mem_Icc.2 zero_le_one⟩ := ⟨.refl, Eventually.of_forall fun _ => rfl,
    Eventually.of_forall fun x => (ψ.map_zero x).symm⟩
  exact (hP.apply_eq_of_preconnectedSpace ⟨1, right_mem_Icc.2 zero_le_one⟩
    ⟨0, left_mem_Icc.2 zero_le_one⟩).mpr h0

/-- The extension to the sphere of a compactly supported last map is smooth. -/
theorem contMDiff_sphereHomeomorph {ψ : AmbientIsotopy}
    (hψ : ψ.toFun 1 =ᶠ[cocompact E] id) : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ.sphereHomeomorph := by
  intro q
  by_cases hq : q = SphereThree.northPole
  · obtain ⟨C, hC, hCψ⟩ := mem_cocompact.1 hψ
    have hnot : q ∈ (toSphereThree '' C)ᶜ := fun ⟨p, _, hp⟩ =>
      toSphereThree_ne_northPole p (hp.trans hq)
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(hC.image continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds hnot] with y hy
    by_cases hyN : y = SphereThree.northPole
    · subst hyN
      exact congrArg Prod.snd (sphereExtension_apply_northPole ψ.toFun 1)
    · obtain ⟨p, rfl⟩ : ∃ p, toSphereThree p = y := ⟨_, toSphereThree_ofSphereThree hyN⟩
      rw [sphereHomeomorph_toSphereThree,
        show ψ.toFun 1 p = p from hCψ fun hp => hy ⟨p, hp, rfl⟩]
      rfl
  · obtain ⟨p, rfl⟩ : ∃ p, toSphereThree p = q := ⟨_, toSphereThree_ofSphereThree hq⟩
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree p :=
      isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
        toSphereThree_injective.injOn
        (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ p)
    refine ((contMDiff_toSphereThree.comp (ψ.smooth_at 1).contMDiff).contMDiffAt.comp
      (toSphereThree p) hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
    rw [id_eq, comp_apply] at hy
    conv_lhs => rw [← hy]
    exact sphereHomeomorph_toSphereThree ψ _

/-- An isotopy with compactly supported end gives an orientation-preserving diffeomorphism of
the three-sphere. -/
theorem exists_sphereDiffeomorph {ψ : AmbientIsotopy} (hψ : ψ.toFun 1 =ᶠ[cocompact E] id) :
    ∃ g : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree,
      (∀ p, g (toSphereThree p) = toSphereThree (ψ.toFun 1 p)) ∧
      ∀ p, g.symm (toSphereThree p) = toSphereThree (ψ.invFun 1 p) := by
  have hinv : ∀ y, ψ.sphereHomeomorph.symm y = ψ.symm.sphereHomeomorph y := fun y => rfl
  exact ⟨{ toEquiv := ψ.sphereHomeomorph.toEquiv
           contMDiff_toFun := contMDiff_sphereHomeomorph hψ
           contMDiff_invFun := (contMDiff_sphereHomeomorph (compactEnd_symm hψ)).congr hinv },
    sphereHomeomorph_toSphereThree ψ, sphereHomeomorph_toSphereThree ψ.symm⟩

/-- The last map of an ambient isotopy preserves the standard orientation of space. -/
theorem preservesOrientationAt_toFun (ψ : AmbientIsotopy) (t : ℝ) (x : E) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (ψ.toFun t) x := by
  have hd : differential (𝓡 3) (𝓡 3) (ψ.toFun t) x = fderiv ℝ (ψ.toFun t) x := mfderiv_eq_fderiv
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) (ψ.toFun t) x).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  rw [hd]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (ψ.det_fderiv_pos t x)

end AmbientIsotopy

end Canon

end

/-
A disc for the meridian of a good sheet.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Push
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.BoundingDisc
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.SpinNear

/-!
# Discs bounded by the meridian circle of a Clifford torus

In coordinates `(p, q)` with two sheets `p = 0` and `q = 0` the circle `p = -1, |q| = 1` links the
second sheet.  If the set left by the sheets is simply connected and, when spin, stays spin near
the point `(-1, 0)`, the circle bounds in it a model of the whole disc which agrees with the
coordinates near the circle.

## Main results

* `SimplyConnectedFour.exists_planesTube`: the tubes.
* `SimplyConnectedFour.apply_frameLoop_planes`: a class odd on turns does not see a positive
  embedding of the planes into the planes.
* `SimplyConnectedFour.exists_meridianDisc`: the disc.
-/

open Set Function Filter Topology Metric Module Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {X : ClosedFour} {S : Set X.carrier}

/-- The second factor with the first factor reflected. -/
private def reflectFirst : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  ((Complex.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The reflection reverses every orientation. -/
private theorem preserves_neg_reflectFirst
    (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) (z : ℂ × ℂ) :
    (planesOrientation o).PreservesAt (-planesOrientation o) reflectFirst z := by
  refine Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg o ?_
  rw [reflectFirst.fderiv]
  show LinearMap.det (LinearMap.prodMap Complex.conjAe.toLinearMap LinearMap.id :
    ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one, Complex.det_conjAe]
  norm_num

/-- The reflection carries the reversed orientation to the orientation. -/
private theorem preserves_reflectFirst_neg
    (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) (z : ℂ × ℂ) :
    (-planesOrientation o).PreservesAt (planesOrientation o) reflectFirst z := by
  have h := Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_neg_reflectFirst o z)
  rwa [Manifold.Orientation.neg_neg] at h

/-- The normal coordinate of the first factor squeezed into a disc about `-1`. -/
private def nearMinusOne (z : ℂ × ℂ) : ℂ × ℂ := (-1 + squash (1 / 2) z.1, z.2)

/-- It is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_nearMinusOne :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ nearMinusOne := fun z => by
  let τ : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ :=
    { toEquiv := Equiv.addLeft ((-1 : ℂ), (0 : ℂ))
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have h := (isLocalDiffeomorph_squash (E := ℂ) (show (0 : ℝ) < 1 / 2 by norm_num) z.1).prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph z.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have h' : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
    (Prod.map (squash (1 / 2)) (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞)) z := h
  have hτ : τ ∘ Prod.map (squash (1 / 2)) (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) = nearMinusOne :=
    funext fun y => Prod.ext rfl (zero_add _)
  rw [← hτ]
  exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) h' (τ.isLocalDiffeomorph _)

/-- Its first coordinate does not vanish. -/
private theorem nearMinusOne_fst_ne_zero (z : ℂ × ℂ) : (nearMinusOne z).1 ≠ 0 := fun h => by
  have hn := norm_squash_lt (show (0 : ℝ) < 1 / 2 by norm_num) z.1
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_neg, norm_one] at hn
  norm_num at hn

/-- It is injective. -/
private theorem injective_nearMinusOne : Injective nearMinusOne := fun z z' h => by
  have h' := Prod.ext_iff.1 h
  exact Prod.ext (injective_squash (by norm_num) (add_left_cancel h'.1)) h'.2

/-- It preserves every orientation. -/
private theorem preserves_nearMinusOne
    (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) :
    (planesOrientation o).Preserves (planesOrientation o) nearMinusOne := by
  refine Manifold.Orientation.preserves_of_connected isLocalDiffeomorph_nearMinusOne (x₀ := 0)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos o ?_)
  have hd : HasFDerivAt nearMinusOne (((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    have h := (hasFDerivAt_squash_zero (E := ℂ) (1 / 2)).comp (0 : ℂ × ℂ)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℂ × ℂ)))
    exact (h.const_add (-1 : ℂ)).congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
  rw [hd.fderiv]
  show 0 < LinearMap.det (LinearMap.prodMap ((1 / 2 : ℝ) • LinearMap.id) LinearMap.id :
    ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
  norm_num

/-- A tube about the circle `|q| = 1` of the plane `p = 0`, positive for a given orientation of
the planes. -/
theorem exists_planesTube (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) :
    ∃ P : CircleModel → ℂ × ℂ, IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ P ∧
      Injective P ∧ (∀ x, modelOrientation.PreservesAt (planesOrientation o) P x) ∧
      ∀ θ : Circle, P (0, θ) = (0, (θ : ℂ)) := by
  set τ : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.refl ℝ ℂ with hτ
  have hP : IsPushed (fun _ => (1 / 4 : ℝ)) (1 / 16) τ univ := by
    have him : ∀ θ : Circle, |(θ : ℂ).im| ≤ 1 ∧ |(θ : ℂ).re| ≤ 1 := fun θ =>
      ⟨(Complex.abs_im_le_norm _).trans (Circle.norm_coe θ).le,
        (Complex.abs_re_le_norm _).trans (Circle.norm_coe θ).le⟩
    have hin : ∀ (θ : Circle) (t : ℝ), |t| ≤ 3 / 8 →
        0 < (radialPoint θ t).im ∧ (radialPoint θ t).im < 1 - (radialPoint θ t).re ^ 2 := by
      intro θ t ht
      obtain ⟨h1, h2⟩ := him θ
      have a1 : |t * (θ : ℂ).im| ≤ 3 / 8 := by
        rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (θ : ℂ).im]
      rw [abs_le] at a1
      simp only [radialPoint, whitneyCentre, Complex.add_im, Complex.add_re, Complex.div_ofNat_im,
        Complex.div_ofNat_re, Complex.I_im, Complex.I_re, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, zero_div, zero_add]
      refine ⟨by linarith, ?_⟩
      have hs : (t * (θ : ℂ).im) ^ 2 + (t * (θ : ℂ).re) ^ 2 ≤ (3 / 8) ^ 2 := by
        have h1 : (θ : ℂ).re * (θ : ℂ).re + (θ : ℂ).im * (θ : ℂ).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        nlinarith [sq_abs t, abs_nonneg t]
      nlinarith [mul_nonneg (sub_nonneg.2 a1.2) (sub_nonneg.2 a1.2)]
    refine ⟨contMDiff_const, by norm_num, fun _ => by norm_num, fun θ t h0 h1 => hin θ t
      (by rw [abs_of_nonneg h0]; linarith), ?_, fun _ _ _ _ => trivial⟩
    rintro _ ⟨⟨a, θ⟩, rfl⟩
    have hs : |squash (1 / 16) a 0| ≤ 1 / 16 := (Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le (squash (1 / 16) a) 0).trans (norm_squash_lt (by norm_num) a).le)
    have h := hin θ (1 / 4 + squash (1 / 16) a 0) (by
      rw [abs_le] at hs ⊢; constructor <;> linarith)
    refine ⟨trivial, ?_⟩
    rintro (hh | hh)
    · exact h.1.ne' hh.1
    · exact h.2.ne hh.1
  let A : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ :=
    { toFun := fun z => (z.2, 4 * (z.1 - whitneyCentre))
      invFun := fun z => (whitneyCentre + z.2 / 4, z.1)
      left_inv := fun z => Prod.ext (by ring) rfl
      right_inv := fun z => Prod.ext rfl (by ring)
      contMDiff_toFun :=
        (contDiff_snd.prodMk (contDiff_const.mul (contDiff_fst.sub contDiff_const))).contMDiff
      contMDiff_invFun :=
        ((contDiff_const.add (contDiff_snd.div_const 4)).prodMk contDiff_fst).contMDiff }
  let P₀ : CircleModel → ℂ × ℂ := A ∘ pushedTube (fun _ => 1 / 4) (1 / 16) τ
  have hl : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ P₀ := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (hP.isLocalDiffeomorph_pushedTube x) (A.isLocalDiffeomorph _)
  have hcore : ∀ θ : Circle, P₀ (0, θ) = (0, (θ : ℂ)) := fun θ => by
    show A (pushedTube (fun _ => 1 / 4) (1 / 16) τ (0, θ)) = _
    show ((pushedTube (fun _ => 1 / 4) (1 / 16) τ (0, θ)).2,
      4 * ((pushedTube (fun _ => 1 / 4) (1 / 16) τ (0, θ)).1 - whitneyCentre)) = _
    simp [pushedTube, radialPoint, squash, hτ]
    exact Complex.ext rfl rfl
  have hinj : Injective P₀ := A.injective.comp hP.injective_pushedTube
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg modelOrientation
    (planesOrientation o) (n := ∞) (by simp) isPreconnected_univ (fun x _ => hl x) with h | h
  · exact ⟨P₀, hl, hinj, fun x => h x trivial, hcore⟩
  · refine ⟨reflectFirst ∘ P₀, fun x => IsLocalDiffeomorphAt.comp _ _ (hl x)
      (reflectFirst.toDiffeomorph.isLocalDiffeomorph _), reflectFirst.injective.comp hinj,
      fun x => ?_, fun θ => ?_⟩
    · exact Manifold.Orientation.PreservesAt.comp (preserves_reflectFirst_neg o (P₀ x))
        (h x trivial) (reflectFirst.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
        (hl.contMDiff.mdifferentiableAt (by simp))
    · rw [comp_apply, hcore]
      simp [reflectFirst]

/-- **A class odd on turns does not see a positive embedding of the planes in the planes**: a
positive chart `c` into a set with such a class gives equal values on the tubes `c ∘ P` and
`c ∘ κ ∘ P`. -/
theorem apply_frameLoop_planes {o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    {T : Set X.carrier} {v : singularHomology 1 ↥(framesOn X.orientation T) →+ ZMod 2}
    (hv : IsTurnOdd v) {c : ℂ × ℂ → X.carrier}
    (hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c)
    (hco : (planesOrientation o).Preserves X.orientation c) (hcT : ∀ z, c z ∈ T)
    {κ : ℂ × ℂ → ℂ × ℂ} (hκ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ κ)
    (hκo : (planesOrientation o).Preserves (planesOrientation o) κ) {P : CircleModel → ℂ × ℂ}
    (hP : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ P)
    (hPo : modelOrientation.Preserves (planesOrientation o) P)
    (hU : IsCircleTube X (c ∘ P)) (hV : IsCircleTube X (c ∘ κ ∘ P)) :
    v (closedCurveClass (hU.frameLoop fun θ => hcT (P (0, θ)))) =
      v (closedCurveClass (hV.frameLoop fun θ => hcT (κ (P (0, θ))))) := by
  have hd : ContMDiff ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ P := hP.contMDiff
  let L : C(Circle, ↥(framesOn (planesOrientation o) univ)) :=
    (pushOn P isOpen_univ (hd.of_le (by simp)).contMDiffOn (fun x _ => hPo x)
      (mapsTo_univ P univ)).comp coreLoop
  let Pc := pushOn c isOpen_univ (hc.contMDiff.of_le (by simp)).contMDiffOn (fun z _ => hco z)
    (fun z _ => hcT z)
  let Pk := pushOn κ isOpen_univ (hκ.contMDiff.of_le (by simp)).contMDiffOn (fun z _ => hκo z)
    (mapsTo_univ κ univ)
  have : ContractibleSpace ↥(univ : Set (ℂ × ℂ)) :=
    (convex_univ (𝕜 := ℝ)).contractibleSpace univ_nonempty
  set w := v.comp (singularHomologyMap 1 Pc) with hwdef
  have hw : IsTurnOdd w := hv.pull isOpen_univ _ _ _
  have heq : w.comp (singularHomologyMap 1 Pk) = w :=
    (hw.pull isOpen_univ _ _ _).eq_of_subsingleton finrank_complexPlanes (L 1)
      (fun δ => addMonoidHom_ext_closedCurveClass fun γ => by
        rw [closedCurveClass_eq_zero, map_zero, map_zero]) hw
  have e1 : hU.frameLoop (fun θ => hcT (P (0, θ))) = Pc.comp L := by
    refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
    exact tangentMap_comp_at ((coreLoop θ).1.1 i) (hc.contMDiff.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
  have e2 : hV.frameLoop (fun θ => hcT (κ (P (0, θ)))) = Pc.comp (Pk.comp L) := by
    refine ContinuousMap.ext fun θ => Subtype.ext (Subtype.ext (funext fun i => ?_))
    show tangentMap _ _ (c ∘ (κ ∘ P)) ((coreLoop θ).1.1 i) =
      tangentMap _ _ c (tangentMap _ _ κ (tangentMap _ _ P ((coreLoop θ).1.1 i)))
    rw [tangentMap_comp_at _ (hc.contMDiff.mdifferentiableAt (by simp))
      ((hκ.contMDiff.comp hd).mdifferentiableAt (by simp)),
      tangentMap_comp_at _ (hκ.contMDiff.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))]
  rw [e1, e2]
  have key : ∀ γ : C(Circle, ↥(framesOn (planesOrientation o) univ)),
      v (closedCurveClass (Pc.comp γ)) = w (closedCurveClass γ) := fun γ => by
    rw [hwdef, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
  rw [key, key]
  conv_lhs => rw [← heq]
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

/-- A positive embedding of the planes in a small set missing both axes. -/
private theorem exists_small_embedding
    (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) :
    ∃ κ : ℂ × ℂ → ℂ × ℂ, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ κ ∧ Injective κ ∧
      (planesOrientation o).Preserves (planesOrientation o) κ ∧ ∀ z, (κ z).2 ≠ 0 := by
  let κ₀ : ℂ × ℂ → ℂ × ℂ := fun z => (squash (1 / 4) z.1, 1 + squash (1 / 4) z.2)
  let τ : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ :=
    { toEquiv := Equiv.addLeft ((0 : ℂ), (1 : ℂ))
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have hs := isLocalDiffeomorph_squash (E := ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ κ₀ := fun z => by
    have h := (hs z.1).prodMap (hs z.2)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have h' : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Prod.map (squash (1 / 4)) (squash (1 / 4))) z := h
    have hτ : τ ∘ Prod.map (squash (1 / 4)) (squash (1 / 4)) = κ₀ :=
      funext fun y => Prod.ext (zero_add _) rfl
    rw [← hτ]
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) h' (τ.isLocalDiffeomorph _)
  have hi : Injective κ₀ := fun z z' h => by
    have h' := Prod.ext_iff.1 h
    exact Prod.ext (injective_squash (by norm_num) h'.1)
      (injective_squash (by norm_num) (add_left_cancel h'.2))
  have h2 : ∀ z, (κ₀ z).2 ≠ 0 := fun z h => by
    have hn := norm_squash_lt (show (0 : ℝ) < 1 / 4 by norm_num) z.2
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hn
    norm_num at hn
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (planesOrientation o)
    (planesOrientation o) (n := ∞) (by simp) isPreconnected_univ (fun x _ => hl x) with h | h
  · exact ⟨κ₀, hl, hi, fun x => h x trivial, h2⟩
  · refine ⟨κ₀ ∘ reflectFirst, fun x => IsLocalDiffeomorphAt.comp _ _
      (reflectFirst.toDiffeomorph.isLocalDiffeomorph x) (hl _), hi.comp reflectFirst.injective,
      fun x => ?_, fun z => h2 _⟩
    have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (reflectFirst x) trivial)
    rw [Manifold.Orientation.neg_neg] at h'
    exact Manifold.Orientation.PreservesAt.comp h' (preserves_neg_reflectFirst o x)
      (hl.contMDiff.mdifferentiableAt (by simp))
      (reflectFirst.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))

/-- A positive tube in the planes under a positive chart is a circle tube. -/
private theorem isCircleTube_comp {o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    {c : ℂ × ℂ → X.carrier} (hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c) (hci : Injective c)
    (ho : (planesOrientation o).Preserves X.orientation c) {P : CircleModel → ℂ × ℂ}
    (hP : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ P) (hPi : Injective P)
    (hPo : modelOrientation.Preserves (planesOrientation o) P) : IsCircleTube X (c ∘ P) :=
  ⟨fun x => IsLocalDiffeomorphAt.comp _ _ (hP x) (hc _), hci.comp hPi, fun x =>
    Manifold.Orientation.PreservesAt.comp (ho _) (hPo x)
      (hc.contMDiff.mdifferentiableAt (by simp)) (hP.contMDiff.mdifferentiableAt (by simp))⟩

/-- **A disc for the meridian.** -/
theorem exists_meridianDisc (hS : IsOpen S) [SimplyConnectedSpace ↥S] {e : ℂ × ℂ → X.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hei : Injective e)
    (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hgood : IsSpinOn X.orientation S → IsSpinNear X S (e (-1, 0))) :
    ∃ (E : ℂ × ℂ → X.carrier) (W : Set (ℂ × ℂ)),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ E ∧ Injective E ∧ range E ⊆ S ∧
      IsOpen W ∧ (∀ θ : Circle, ((-1 : ℂ), (θ : ℂ)) ∈ W) ∧ EqOn E e W := by
  let ν := nearMinusOne
  have hνl := isLocalDiffeomorph_nearMinusOne
  have hν1 := nearMinusOne_fst_ne_zero
  have hνi := injective_nearMinusOne
  let c : ℂ × ℂ → X.carrier := e ∘ ν
  have hc : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hνl z) (he _)
  have hci : Injective c := hei.comp hνi
  have hcS : ∀ z, c z ∈ S ↔ z.2 ≠ 0 := fun z => (hmem _).trans (and_iff_right (hν1 z))
  obtain ⟨o, ho⟩ := exists_orientation_preserves hc
  obtain ⟨P, hP, hPi, hPo, hP0⟩ := exists_planesTube o
  obtain ⟨κ, hκ, hκi, hκo, hκ2⟩ := exists_small_embedding o
  -- the small model, in the coordinates of the chart
  let j : ℂ × ℂ → X.carrier := c ∘ κ
  have hj : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ j := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hκ z) (hc _)
  have hjS : range j ⊆ S := range_subset_iff.2 fun z => (hcS _).2 (hκ2 z)
  let Q : CircleModel → ℂ × ℂ := ν ∘ P
  have hQ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ Q := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (hP x) (hνl _)
  have hQ0 : ∀ θ : Circle, Q (0, θ) = ((-1 : ℂ), (θ : ℂ)) := fun θ => by
    simp [Q, ν, nearMinusOne, hP0, squash]
  have hU : IsCircleTube X (c ∘ P) :=
    isCircleTube_comp hc hci ho hP hPi hPo
  -- the embedding of the planes between the two
  have hκν : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (κ ∘ ν) := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (hνl z) (hκ _)
  have hνo := preserves_nearMinusOne o
  have hκνo : (planesOrientation o).Preserves (planesOrientation o) (κ ∘ ν) := fun z =>
    Manifold.Orientation.PreservesAt.comp (hκo _) (hνo z)
      (hκ.contMDiff.mdifferentiableAt (by simp)) (hνl.contMDiff.mdifferentiableAt (by simp))
  have hjo : (planesOrientation o).Preserves X.orientation j := fun z =>
    Manifold.Orientation.PreservesAt.comp (ho _) (hκo z)
      (hc.contMDiff.mdifferentiableAt (by simp)) (hκ.contMDiff.mdifferentiableAt (by simp))
  have hUS : ∀ θ, (c ∘ P) (0, θ) ∈ S := fun θ => (hcS _).2 (by simp [hP0])
  have hV : IsCircleTube X (j ∘ Q) := isCircleTube_comp (P := (κ ∘ ν) ∘ P) hc hci ho
    (fun x => IsLocalDiffeomorphAt.comp _ _ (hP x) (hκν _)) ((hκi.comp hνi).comp hPi) fun x =>
      Manifold.Orientation.PreservesAt.comp (hκνo _) (hPo x)
        (hκν.contMDiff.mdifferentiableAt (by simp)) (hP.contMDiff.mdifferentiableAt (by simp))
  obtain ⟨E, W, hE, hEi, -, hES, hW, hQW, hEW⟩ := exists_bounding_extension (o := o) (Θ := e) hS
    hQ hj (hci.comp hκi) hjo hjS hU hUS hV fun u hu => by
      have hsp := hgood ⟨u, hu⟩
      obtain ⟨v, hv⟩ := isSpinOn_union_range hS
        (e := c ∘ Prod.swap) (fun z => IsLocalDiffeomorphAt.comp _ _
          ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph z) (hc _))
        (hci.comp Prod.swap_injective) (fun z => hcS _) (w := 0)
        (by simpa [c, ν, nearMinusOne, squash] using hsp)
      have hsub : ∀ z, c z ∈ S ∪ range (c ∘ Prod.swap) := fun z =>
        Or.inr ⟨z.swap, congrArg c z.swap_swap⟩
      have hures : u = restrictHom (preimage_mono (subset_union_left (s := S)
          (t := range (c ∘ Prod.swap)))) v :=
        eq_of_simplyConnected hu (hv.restrictHom subset_union_left)
      rw [hures, restrictHom_closedCurveClass, restrictHom_closedCurveClass]
      exact apply_frameLoop_planes hv hc ho hsub hκν hκνo hP hPo hU hV
  exact ⟨E, W, hE, hEi, hES, hW, fun θ => hQ0 θ ▸ hQW θ, hEW⟩

end SimplyConnectedFour

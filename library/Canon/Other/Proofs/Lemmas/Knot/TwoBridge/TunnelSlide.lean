import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TunnelHandlebody
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapCongr
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.MeridianExtension
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot

/-!
# The slide relation of a plat

A loop just above the plane around the feet of the circle in `y = -1`, moved by the plane
diffeomorphism of the plat, slides down past that circle and bounds a disc below it. So beside
every link higher up it is the scalar `-(A² + A⁻²)` in the skein module of the complement.

## Main definitions

* `Canon.PlatModel.slideLoop`

## Main results

* `Canon.PlatModel.mk_union_slideLoop`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Module
open Canon.Skein (IsPositiveEmbedding IsSpaceKnot spaceKnot spaceFramedPoint vertical boxMap
  unknotModel modelBox localPiece)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A plane diffeomorphism that is the identity near one point preserves orientation everywhere. -/
lemma det_fderiv_pos {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {x : ℝ × ℝ} (hx : f =ᶠ[𝓝 x] id) (p : ℝ × ℝ) :
    0 < LinearMap.det (fderiv ℝ f p).toLinearMap := by
  set d : ℝ × ℝ → ℝ := fun q => LinearMap.det (fderiv ℝ f q).toLinearMap with hd
  have hcont : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (f.contDiff.continuous_fderiv (by simp))
  have hne : ∀ q, d q ≠ 0 := fun q h => by
    refine (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 ?_)
    refine Injective.of_comp (f := fderiv ℝ f.symm (f q)) ?_
    show Injective ((fderiv ℝ f.symm (f q)).comp (fderiv ℝ f q))
    rw [← fderiv_comp q (f.symm.contDiff.differentiable (by simp) _)
      (f.contDiff.differentiable (by simp) _),
      show (f.symm : ℝ × ℝ → ℝ × ℝ) ∘ f = id from funext f.symm_apply_apply, fderiv_id]
    exact injective_id
  have h1 : d x = 1 := by
    rw [hd]
    dsimp only
    rw [hx.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra! hle
  obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ x)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc (d p) (d x) from ⟨hle, by rw [h1]; norm_num⟩)
  exact hne y hy

lemma det_fderiv_planeTwist_pos (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) :
    0 < LinearMap.det (fderiv ℝ (planeTwist c k) p).toLinearMap := by
  refine det_fderiv_pos (x := (c.1 + 2, c.2)) ?_ p
  filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun q : ℝ × ℝ =>
    (q.1 - c.1) ^ 2 + (q.2 - c.2) ^ 2)).mem_nhds
    (show (2 : ℝ) < (c.1 + 2 - c.1) ^ 2 + (c.2 - c.2) ^ 2 by norm_num)] with q hq
  exact planeTwist_of_two_le k hq.le

variable (f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) (A B z : ℝ)

/-- Space mapped so that the circle of radius `1/2` about the origin goes to the image under the
lower diffeomorphism of an ellipse around `(± 1, -1)` at height `z`. -/
def slideMap (u : E) : E :=
  planeLift f !₂[2 * A * u 0, -1 + 2 * B * u 1, z + u 2]

lemma slideMap_apply (u : E) : slideMap f A B z u =
    !₂[(f (2 * A * u 0, -1 + 2 * B * u 1)).1, (f (2 * A * u 0, -1 + 2 * B * u 1)).2, z + u 2] :=
  rfl

lemma contDiff_slideMap : ContDiff ℝ ∞ fun x : ℝ × E => slideMap f A B x.1 x.2 :=
  (planeLift f).contDiff.comp (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)

lemma contDiff_slideMap_at : ContDiff ℝ ∞ (slideMap f A B z) :=
  (contDiff_slideMap f A B).comp (contDiff_const.prodMk contDiff_id)

/-- The inverse of the slide map. -/
def slideInv (q : E) : E :=
  !₂[(planeLift f).symm q 0 / (2 * A), ((planeLift f).symm q 1 + 1) / (2 * B),
    (planeLift f).symm q 2 - z]

lemma contDiff_slideInv : ContDiff ℝ ∞ (slideInv f A B z) := by
  have h := contDiff_euclidean.1 (planeLift f).symm.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [slideInv]
  exacts [(h 0).div_const _, ((h 1).add contDiff_const).div_const _, (h 2).sub contDiff_const]

variable {f A B}

lemma leftInverse_slideInv (hA : A ≠ 0) (hB : B ≠ 0) (z : ℝ) :
    LeftInverse (slideInv f A B z) (slideMap f A B z) := fun u => by
  ext i
  fin_cases i <;> simp [slideInv, slideMap] <;> field_simp

/-- The Jacobian of the slide map. -/
lemma det_fderiv_slideMap (z : ℝ) (u : E) :
    LinearMap.det (fderiv ℝ (slideMap f A B z) u).toLinearMap = 4 * A * B *
      LinearMap.det (fderiv ℝ f (2 * A * u 0, -1 + 2 * B * u 1)).toLinearMap := by
  set a : ℝ × ℝ := (2 * A * u 0, -1 + 2 * B * u 1)
  have hu : ∀ j : Fin 3, HasFDerivAt (fun q : E => q j) (EuclideanSpace.proj (𝕜 := ℝ) j) u :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hin : HasFDerivAt (fun q : E => ((2 * A * q 0, -1 + 2 * B * q 1) : ℝ × ℝ))
      (((2 * A) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
        ((2 * B) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) u :=
    ((hu 0).const_mul (2 * A)).prodMk (((hu 1).const_mul (2 * B)).const_add (-1))
  have hxy := (f.contDiff.differentiable (by simp) a).hasFDerivAt.comp u hin
  have hv : ∀ v, fderiv ℝ (slideMap f A B z) u v =
      !₂[(fderiv ℝ f a (2 * A * v 0, 2 * B * v 1)).1,
        (fderiv ℝ f a (2 * A * v 0, 2 * B * v 1)).2, v 2] := fun v => by
    ext i
    have hi : fderiv ℝ (slideMap f A B z) u v i = fderiv ℝ (fun q => slideMap f A B z q i) u v :=
      (DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u
        ((contDiff_slideMap_at f A B z).differentiable (by simp) u).hasFDerivAt).fderiv) v).symm
    rw [hi]
    fin_cases i
    · exact (DFunLike.congr_fun (hxy.fst).fderiv v).trans (by simp)
    · exact (DFunLike.congr_fun (hxy.snd).fderiv v).trans (by simp)
    · exact (DFunLike.congr_fun ((hu 2).const_add z).fderiv v).trans (by simp)
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_three, Matrix.det_fin_two]
  have e1 : fderiv ℝ f a (2 * A, 0) = (2 * A) • fderiv ℝ f a (1, 0) := by
    rw [← map_smul]; congr 1; simp
  have e2 : fderiv ℝ f a (0, 2 * B) = (2 * B) • fderiv ℝ f a (0, 1) := by
    rw [← map_smul]; congr 1; simp
  simp [LinearMap.toMatrix_apply, hv, e1, e2]
  ring

variable (f A B)

/-- The points that stay off the plat at all heights of the slide. -/
def slideDomain : TopologicalSpace.Opens E :=
  ⟨{u | ∀ z ∈ Icc (-5 : ℝ) (1 / 8), slideMap f A B z u ∉ platSet f},
    isOpen_iff_eventually.2 fun u hu => isCompact_Icc.eventually_forall_of_forall_eventually
      fun z hz => by
        have hc : Continuous fun x : E × ℝ => slideMap f A B x.2 x.1 :=
          (contDiff_slideMap f A B).continuous.comp (continuous_snd.prodMk continuous_fst)
        exact (hc.tendsto (u, z)).eventually
          ((isClosed_platSet f).isOpen_compl.eventually_mem (hu z hz))⟩

/-- The circle of radius `1/2` in the horizontal plane, as a curve. -/
def halfCircle (t : ℝ) : E := !₂[cos (2 * π * t) / 2, sin (2 * π * t) / 2, 0]

lemma isSpaceKnot_halfCircle : IsSpaceKnot halfCircle fun _ => vertical where
  smooth := contDiff_euclidean.2 fun i => by fin_cases i <;> simp [halfCircle] <;> fun_prop
  smooth_framing := contDiff_const
  periodic t := ⟨by simp [halfCircle, mul_add], rfl⟩
  injective s t h := by
    have hc : cos (2 * π * s) = cos (2 * π * t) := by
      simpa [halfCircle] using congrArg (fun p : E => p 0) h
    have hs : sin (2 * π * s) = sin (2 * π * t) := by
      simpa [halfCircle] using congrArg (fun p : E => p 1) h
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc hs : ((2 * π * s : ℝ) : Real.Angle) = (2 * π * t : ℝ))
    exact ⟨-n, by push_cast; nlinarith [pi_pos]⟩
  independent t := by
    have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hs : DifferentiableAt ℝ halfCircle t :=
      (show ContDiff ℝ 1 halfCircle from contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp [halfCircle] <;> fun_prop).differentiable one_ne_zero t
    have hc : ∀ j : Fin 3, deriv halfCircle t j = deriv (fun u => halfCircle u j) t := fun j =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt).deriv.symm
    have e0 := hc 0
    have e1 := hc 1
    have e2 := hc 2
    simp [halfCircle, (ha.cos).deriv, (ha.sin).deriv] at e0 e1 e2
    rcases eq_or_ne (sin (2 * π * t)) 0 with h | h
    · refine Skein.linearIndependent_pair_of_minor 1 2 ?_
      have hne : cos (2 * π * t) ≠ 0 := fun h' => by
        simpa [h, h'] using sin_sq_add_cos_sq (2 * π * t)
      simp [vertical, e1, e2, hne, pi_ne_zero]
    · refine Skein.linearIndependent_pair_of_minor 0 2 ?_
      simp [vertical, e0, e2, h, pi_ne_zero]

variable {f A B}

/-- The ellipses of the slide miss the plat. -/
lemma halfCircle_mem_slideDomain (hf : f '' endPoints = endPoints) (hA : 1 < A) (hB0 : 0 < B)
    (hB : B < 2) (t : ℝ) : halfCircle t ∈ slideDomain f A B := by
  intro z hz hmem
  have hz2 : slideMap f A B z (halfCircle t) 2 ≤ 1 / 4 := by
    simp [slideMap_apply, halfCircle]
    linarith [hz.2]
  obtain ⟨a, ha, he⟩ := (mem_platSet_iff_of_le hf hz2).1 hmem
  have hS : straighten a = !₂[A * cos (2 * π * t), -1 + B * sin (2 * π * t), z] := by
    refine (planeLift f).injective (he.trans ?_)
    simp only [slideMap, halfCircle]
    refine congrArg _ ?_
    ext i; fin_cases i <;> simp <;> ring
  have h0 : verticalStretch (a 2) * a 0 = A * cos (2 * π * t) := by
    simpa [straighten_apply] using congrArg (fun p : E => p 0) hS
  have h1 : a 1 = -1 + B * sin (2 * π * t) := by
    simpa [straighten_apply] using congrArg (fun p : E => p 1) hS
  obtain ⟨hc, hy⟩ := ha
  have hsin : sin (2 * π * t) = 0 := by
    rcases sq_eq_one_iff.1 (h1 ▸ hy) with e | e
    · exfalso; nlinarith [sin_le_one (2 * π * t)]
    · exact (mul_eq_zero.1 (show B * sin (2 * π * t) = 0 by linarith)).resolve_left hB0.ne'
  have hcos : cos (2 * π * t) ^ 2 = 1 := by
    simpa [hsin] using sin_sq_add_cos_sq (2 * π * t)
  have hle : (verticalStretch (a 2) * a 0) ^ 2 ≤ 1 := by
    rw [verticalStretch, mul_pow, inv_pow, Real.sq_sqrt (one_sub_heightCutoff_pos _).le,
      inv_mul_le_iff₀ (one_sub_heightCutoff_pos _), mul_one]
    have : heightCutoff (a 2 ^ 2) ≤ a 2 ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (smoothTransition.le_one _)
    linarith
  rw [h0, mul_pow, hcos, mul_one] at hle
  nlinarith

variable {K : Knot} (hf : f '' endPoints = endPoints) (hK : K.1.image = platSet f)
  (hA : 1 < A) (hB0 : 0 < B) (hB : B < 2) {h : ℝ} (hh : h ∈ Icc (-5 : ℝ) (1 / 8))

include hf hA hB0 hB in
lemma exists_modelLoop : ∃ L : FramedLink (𝓡 3) (slideDomain f A B),
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : slideDomain f A B → E) '' L.support =
      range fun t => spaceFramedPoint (halfCircle t) vertical := by
  have hb : ∀ x : slideDomain f A B, Bijective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val) x) := fun x => by
    rw [mfderiv_opens_val]; exact bijective_id
  obtain ⟨L, hL⟩ := FramedLink.exists_map_eq contMDiff_subtype_val Subtype.val_injective hb
    (spaceKnot isSpaceKnot_halfCircle) (by
      rw [Skein.image_spaceKnot]
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨_, halfCircle_mem_slideDomain hf hA hB0 hB t⟩, rfl⟩)
  exact ⟨L, by rw [← FramedLink.support_map L contMDiff_subtype_val Subtype.val_injective
    (fun x => (hb x).1), hL, Skein.support_spaceKnot]⟩

/-- The circle of radius `1/2` with the vertical framing, in the domain of the slide. -/
def modelLoop : FramedLink (𝓡 3) (slideDomain f A B) := (exists_modelLoop hf hA hB0 hB).choose

lemma mapsTo_slideMap (z : Icc (-5 : ℝ) (1 / 8)) :
    MapsTo (slideMap f A B z) (slideDomain f A B : Set E) (platSet f)ᶜ := fun _ hu => hu z z.2

/-- The ellipse around the feet of the circle in `y = -1`, moved by the plane diffeomorphism to the
height `h` and framed vertically. -/
def slideLoop : FramedLink (𝓡 3) K.sphereComplement :=
  (modelLoop hf hA hB0 hB).map
    (contMDiff_complementMap hK (mapsTo_slideMap ⟨h, hh⟩) (contDiff_slideMap_at f A B h))
    (injective_complementMap hK _ (leftInverse_slideInv (zero_lt_one.trans hA).ne' hB0.ne' h))
    fun x => (bijective_mfderiv_complementMap hK _ (contDiff_slideMap_at f A B h)
      (contDiff_slideInv f A B h) (leftInverse_slideInv (zero_lt_one.trans hA).ne' hB0.ne' h) x).1

/-- A framed point of the domain, pushed into the sphere through a map of space. -/
lemma tangentMap_val_complementMap {U : TopologicalSpace.Opens E} {g : E → E}
    (hg : ContDiff ℝ ∞ g) (hm : MapsTo g U (platSet f)ᶜ) (v : TangentBundle (𝓡 3) U) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap (𝓡 3) (𝓡 3) (complementMap hK g hm) v) =
      tangentMap (𝓡 3) (𝓡 3) (toSphereThree ∘ g)
        (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → E) v) := by
  rw [← tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_complementMap hK hm hg).mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v ((contMDiff_toSphereThree.comp hg.contMDiff).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
  rfl

/-- The framed points of the loop: the image of the vertically framed circle. -/
theorem tangentMap_val_support_slideLoop :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (slideLoop hf hK hA hB0 hB hh).support =
      range fun t => tangentMap (𝓡 3) (𝓡 3) (toSphereThree ∘ slideMap f A B h)
        (spaceFramedPoint (halfCircle t) vertical) := by
  rw [slideLoop, FramedLink.support_map, image_image]
  simp only [tangentMap_val_complementMap hK (contDiff_slideMap_at f A B h)]
  rw [← image_image (tangentMap (𝓡 3) (𝓡 3) (toSphereThree ∘ slideMap f A B h)), modelLoop,
    (exists_modelLoop hf hA hB0 hB).choose_spec, ← range_comp]
  rfl

/-- The points of the loop lie at height `h`. -/
theorem exists_of_mem_image_slideLoop {p : K.sphereComplement}
    (hp : p ∈ (slideLoop hf hK hA hB0 hB hh).image) :
    ∃ q : E, toSphereThree q = p.1 ∧ q 2 = h := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨t, ht⟩ := (tangentMap_val_support_slideLoop hf hK hA hB0 hB hh).le
    (mem_image_of_mem _ hv)
  exact ⟨_, congrArg Bundle.TotalSpace.proj ht,
    show slideMap f A B h (halfCircle t) 2 = h by simp [slideMap_apply, halfCircle]⟩

/-- A link all of whose points lie above height `h` misses the loop at height `h`. -/
theorem disjoint_slideLoop {L : FramedLink (𝓡 3) K.sphereComplement}
    (hL : ∀ p ∈ L.image, ∀ q : E, toSphereThree q = p.1 → h < q 2) :
    Disjoint L.image (slideLoop hf hK hA hB0 hB hh).image :=
  disjoint_left.2 fun p hp hp' => by
    obtain ⟨q, hq, hqz⟩ := exists_of_mem_image_slideLoop hf hK hA hB0 hB hh hp'
    exact (hL p hp q hq).ne' hqz

include hf in
/-- Deep below the plane nothing meets the plat. -/
lemma slideMap_boxMap_notMem (u : E) : slideMap f A B (-5) (boxMap 1 1 u) ∉ platSet f := by
  have hw := (Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero u).2.2
  have h2 : slideMap f A B (-5) (boxMap 1 1 u) 2 < -1 := by
    simp [slideMap_apply]
    simp at hw
    linarith [(abs_lt.1 hw).2]
  intro hmem
  obtain ⟨a, ha, he⟩ := (mem_platSet_iff_of_le hf (by linarith)).1 hmem
  rw [← he, lowerMap_apply_two] at h2
  nlinarith [ha.1, sq_nonneg (a 0)]

/-- A ball below the plat around the bottom of the slide. -/
def slideBall (u : E) : K.sphereComplement :=
  ⟨toSphereThree (slideMap f A B (-5) (boxMap 1 1 u)), fun ⟨_, hp, he⟩ =>
    slideMap_boxMap_notMem hf u (toSphereThree_injective he ▸ hK ▸ hp)⟩

include hA hB0 in
theorem isPositiveEmbedding_slideBall
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap) :
    IsPositiveEmbedding K.complementOrientation (slideBall (A := A) (B := B) hf hK) := by
  have hg : ContDiff ℝ ∞ fun u => slideMap f A B (-5) (boxMap 1 1 u) :=
    (contDiff_slideMap_at f A B _).comp (Skein.contDiff_boxMap 1 1)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (slideBall (A := A) (B := B) hf hK) := fun u =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ u).1
      ((contMDiff_toSphereThree.comp hg.contMDiff) u)
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hs (fun u v e => ?_) fun u => ?_
  · exact Skein.injective_boxMap one_ne_zero one_ne_zero
      ((leftInverse_slideInv (zero_lt_one.trans hA).ne' hB0.ne' (-5)).injective
        (toSphereThree_injective (congrArg Subtype.val e)))
  · have hG : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun u => slideMap f A B (-5) (boxMap 1 1 u)) u := by
      unfold PreservesOrientationAt
      rw [Skein.Closure.differential_eq_fderiv]
      refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      rw [show fderiv ℝ (fun u => slideMap f A B (-5) (boxMap 1 1 u)) u = _ from
        fderiv_comp u (g := slideMap f A B (-5))
          ((contDiff_slideMap_at f A B _).differentiable (by simp) _)
          ((Skein.contDiff_boxMap 1 1).differentiable (by simp) _),
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos ?_ ?_
      · rw [det_fderiv_slideMap]
        exact mul_pos (by positivity) (hdet _)
      · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
          Matrix.det_fin_three]
        simp [LinearMap.toMatrix_apply, Skein.fderiv_boxMap_apply]
        exact mul_pos (mul_pos (Skein.Torus.deriv_squash_pos _) (Skein.Torus.deriv_squash_pos _))
          (Skein.Torus.deriv_squash_pos _)
    exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
      (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
      ((preservesOrientationAt_toSphereThree _).comp hG
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiableAt (by simp)))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))

/-- At the bottom of the slide the loop is the model unknot of the ball. -/
theorem localPiece_slideBall (h5 : (-5 : ℝ) ∈ Icc (-5 : ℝ) (1 / 8)) :
    localPiece (slideBall (A := A) (B := B) hf hK) unknotModel =
      (slideLoop hf hK hA hB0 hB h5).support := by
  have hg : ContDiff ℝ ∞ fun u => slideMap f A B (-5) (boxMap 1 1 u) :=
    (contDiff_slideMap_at f A B _).comp (Skein.contDiff_boxMap 1 1)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (slideBall (A := A) (B := B) hf hK) := fun u =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ u).1
      ((contMDiff_toSphereThree.comp hg.contMDiff) u)
  have key : ∀ p ∈ modelBox, tangentMap (𝓡 3) (𝓡 3) Subtype.val
      (tangentMap (𝓡 3) (𝓡 3) (slideBall (A := A) (B := B) hf hK) ⟨p, vertical⟩) =
      tangentMap (𝓡 3) (𝓡 3) (toSphereThree ∘ slideMap f A B (-5))
        (spaceFramedPoint p vertical) := by
    intro p hp
    rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
    have he : (Subtype.val ∘ slideBall (A := A) (B := B) hf hK) =ᶠ[𝓝 p]
        (toSphereThree ∘ slideMap f A B (-5)) := by
      have hU : IsOpen modelBox := by
        simp only [modelBox, Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hU.mem_nhds hp] with q hq
      have : boxMap 1 1 q = q := by
        rw [Skein.boxMap_of_mem hq]
        ext i; fin_cases i <;> simp
      show toSphereThree (slideMap f A B (-5) (boxMap 1 1 q)) = _
      rw [this]
      rfl
    exact tangentMap_eq_of_eventuallyEq (v := spaceFramedPoint p vertical) he
  refine (injective_tangentMap Subtype.val_injective (Knot.injective_mfderiv_val K)).image_injective ?_
  rw [tangentMap_val_support_slideLoop]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨p, ⟨⟨hr, hz⟩, hbox⟩, rfl⟩, rfl⟩
    rw [key p hbox]
    obtain ⟨t, ht⟩ : ∃ t, halfCircle t = p := by
      set w : ℂ := ⟨2 * p 0, 2 * p 1⟩ with hw
      have hn : ‖w‖ = 1 := by
        rw [Complex.norm_def, hw, Complex.normSq_mk, Real.sqrt_eq_one]
        linarith
      have hc : cos (Complex.arg w) = 2 * p 0 := by
        rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), hn, div_one]
      have hs : sin (Complex.arg w) = 2 * p 1 := by rw [Complex.sin_arg, hn, div_one]
      refine ⟨Complex.arg w / (2 * π), ?_⟩
      have e : 2 * π * (Complex.arg w / (2 * π)) = Complex.arg w := by field_simp
      ext i
      fin_cases i <;> simp [halfCircle, e, hc, hs, hz]
    exact ⟨t, by subst ht; rfl⟩
  · rintro _ ⟨t, rfl⟩
    have hbox : halfCircle t ∈ modelBox := fun i => by
      have := abs_cos_le_one (2 * π * t)
      have := abs_sin_le_one (2 * π * t)
      fin_cases i <;> simp [halfCircle, abs_div] <;> linarith
    have hmem : halfCircle t ∈ unknotModel := by
      refine ⟨?_, by simp [halfCircle]⟩
      simp [halfCircle]
      linear_combination (1 / 4 : ℝ) * sin_sq_add_cos_sq (2 * π * t)
    exact ⟨_, ⟨halfCircle t, ⟨hmem, hbox⟩, rfl⟩, key _ hbox⟩

/-- Beside a link above it the loop is `-(A² + A⁻²)`. -/
theorem mk_union_slideLoop {L : FramedLink (𝓡 3) K.sphereComplement}
    (hL : ∀ p ∈ L.image, ∀ q : E, toSphereThree q = p.1 → h < q 2)
    (hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ f p).toLinearMap) (h4 : -4 ≤ h) (R : Type*)
    [CommRing R] (t : Rˣ) :
    SkeinModule.mk K.complementOrientation R t
        (L.union (slideLoop hf hK hA hB0 hB hh) (disjoint_slideLoop hf hK hA hB0 hB hh hL)) =
      -((t : R) ^ 2 + (↑t⁻¹ : R) ^ 2) • SkeinModule.mk K.complementOrientation R t L := by
  have h5 : (-5 : ℝ) ∈ Icc (-5 : ℝ) (1 / 8) := by norm_num
  set ζ : ℝ → ℝ := fun s => h + smoothTransition s * (-5 - h)
  have hζ : ∀ s, ζ s ∈ Icc (-5 : ℝ) (1 / 8) := fun s => by
    have h0 := smoothTransition.nonneg s
    have h1 := smoothTransition.le_one s
    constructor <;> simp only [ζ] <;> nlinarith [hh.1, hh.2]
  have hζh : ∀ s, ζ s ≤ h := fun s => by
    have h0 := smoothTransition.nonneg s
    simp only [ζ]; nlinarith [hh.1]
  have hL5 : ∀ p ∈ L.image, ∀ q : E, toSphereThree q = p.1 → (-5 : ℝ) < q 2 :=
    fun p hp q hq => lt_of_le_of_lt hh.1 (hL p hp q hq)
  have hfam : (L.union (slideLoop hf hK hA hB0 hB hh) (disjoint_slideLoop hf hK hA hB0 hB hh hL)
      ).IsIsotopic (L.union (slideLoop hf hK hA hB0 hB h5)
        (disjoint_slideLoop hf hK hA hB0 hB h5 hL5)) := by
    set G : ℝ → slideDomain f A B → K.sphereComplement := fun s =>
      complementMap hK _ (mapsTo_slideMap ⟨ζ s, hζ s⟩)
    have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × slideDomain f A B => G p.1 p.2 :=
      fun p => by
        refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ p).1 ?_
        refine (contMDiff_toSphereThree.comp ?_) p
        exact ((contDiff_slideMap f A B).comp
          (((contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)).comp
            contDiff_fst).prodMk contDiff_snd)).contMDiff.comp
          (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))
    have h0 : ζ 0 = h := by simp [ζ]
    have h1 : ζ 1 = -5 := by simp [ζ]
    have hinj : ∀ s, Injective (G s) := fun s =>
      injective_complementMap hK _ (leftInverse_slideInv (zero_lt_one.trans hA).ne' hB0.ne' _)
    have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (G s) x) := fun s x =>
      (bijective_mfderiv_complementMap hK _ (contDiff_slideMap_at f A B _)
        (contDiff_slideInv f A B _) (leftInverse_slideInv (zero_lt_one.trans hA).ne' hB0.ne' _)
        x).1
    have hB' := FramedLink.isSmoothFamily_map (modelLoop hf hA hB0 hB) hG hinj himm
    have hAB := (FramedLink.isSmoothFamily_const L).append hB' fun s => by
      refine disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨i, u, rfl⟩ := FramedLink.mem_image.1 hp'
      obtain ⟨w, hw⟩ := (exists_modelLoop hf hA hB0 hB).choose_spec.le
        (mem_image_of_mem _ (mem_iUnion.2 ⟨i, u, rfl⟩))
      have hw' : (((modelLoop hf hA hB0 hB).band i u).proj : E) = halfCircle w :=
        (congrArg Bundle.TotalSpace.proj hw).symm
      have hlt := hL (G s ((modelLoop hf hA hB0 hB).band i u).proj) (by
        obtain ⟨j, v, hj⟩ := FramedLink.mem_image.1 hp
        exact FramedLink.mem_image.2 ⟨j, v, hj⟩) (slideMap f A B (ζ s) ((modelLoop hf hA hB0 hB).band i u).proj) rfl
      rw [hw'] at hlt
      simp [slideMap_apply, halfCircle] at hlt
      linarith [hζh s]
    have hGe : ∀ s (c : Icc (-5 : ℝ) (1 / 8)), ζ s = c → ∀ v,
        tangentMap (𝓡 3) (𝓡 3) (G s) v =
          tangentMap (𝓡 3) (𝓡 3) (complementMap hK _ (mapsTo_slideMap c)) v := fun s c e v => by
      rw [show G s = complementMap hK _ (mapsTo_slideMap c) from
        funext fun u => Subtype.ext
          (congrArg (fun a => toSphereThree (slideMap f A B a u)) e)]
    have hleft : ∀ i x, Fin.append (fun i (p : ℝ × ℝ) => L.band i p.2)
        (fun i p => tangentMap (𝓡 3) (𝓡 3) (G p.1) ((modelLoop hf hA hB0 hB).band i p.2))
        (Fin.castAdd _ i) x = L.band i x.2 :=
      fun i x => congrFun (Fin.append_left _ _ i) x
    have hright : ∀ i x, Fin.append (fun i (p : ℝ × ℝ) => L.band i p.2)
        (fun i p => tangentMap (𝓡 3) (𝓡 3) (G p.1) ((modelLoop hf hA hB0 hB).band i p.2))
        (Fin.natAdd _ i) x =
          tangentMap (𝓡 3) (𝓡 3) (G x.1) ((modelLoop hf hA hB0 hB).band i x.2) :=
      fun i x => congrFun (Fin.append_right _ _ i) x
    refine .trans _ (hAB.member 0) _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) ?_)
      (.trans _ (hAB.member 1) _ hAB.isIsotopic (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) ?_))
    · intro i
      refine Fin.addCases (m := L.numComponents) (n := (modelLoop hf hA hB0 hB).numComponents)
        (fun i => ?_) (fun i => ?_) i <;> funext t
      · refine (hleft i (0, t)).trans ?_
        exact (congrFun (Fin.append_left L.band _ i) t).symm
      · exact ((hright i (0, t)).trans (hGe 0 ⟨h, hh⟩ h0 _)).trans
          (congrFun (Fin.append_right L.band
            (slideLoop hf hK hA hB0 hB hh).band i) t).symm
    · intro i
      refine Fin.addCases (m := L.numComponents) (n := (modelLoop hf hA hB0 hB).numComponents)
        (fun i => ?_) (fun i => ?_) i <;> funext t
      · refine (congrFun (Fin.append_left L.band _ i) t).trans ?_
        exact (hleft i (1, t)).symm
      · exact (congrFun (Fin.append_right L.band (slideLoop hf hK hA hB0 hB h5).band i) t).trans
          ((hright i (1, t)).trans (hGe 1 ⟨-5, h5⟩ h1 _)).symm
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hfam]
  refine SkeinModule.mk_trivialCircleExtension ⟨slideBall (A := A) (B := B) hf hK,
    isPositiveEmbedding_slideBall hf hK hA hB0 hdet, ?_, ?_⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨u, hu, rfl⟩ := hp'
    have hlt := hL _ hp (slideMap f A B (-5) (boxMap 1 1 u)) rfl
    have hw := (Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero u).2.2
    simp [slideMap_apply] at hlt hw
    have hbox := Skein.boxMap_of_mem (δ := 1) (μ := 1) hu
    rw [hbox] at hlt
    simp at hlt
    linarith [(abs_lt.1 (hu 2)).2]
  · rw [FramedLink.support_union, localPiece_slideBall hf hK hA hB0 hB h5]

end Canon.PlatModel

end

import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgery
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Twists of the sphere along the unknot with a prescribed phase

The twist of `Canon.CircleSurgery.twist` moves every point. A diffeomorphism of the whole sphere,
given by an angle `α` depending on the second coordinate alone, corrects it: off the circle the
composite multiplies the first coordinate by a phase and keeps the second. It is the identity
wherever `α` is opposite to the argument of the second coordinate.

## Main results

* `Canon.CircleSurgery.coords_phasedTwist`
* `Canon.CircleSurgery.preservesOrientationAt_phasedTwist`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Complex Real Canon.SphereThree

namespace Canon.CircleSurgery

variable (b : Bool) (α : ℂ → ℝ)

/-- The correction of the twist in coordinates. -/
def phaseMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (conjIf b (p.2 * Complex.exp (α (conjIf b p.1) * I)), conjIf b p.1)

/-- The inverse of the correction, in coordinates. -/
def phaseMapInverse (p : ℂ × ℂ) : ℂ × ℂ :=
  (conjIf b p.2, conjIf b p.1 * Complex.exp (-(α p.2 * I)))

lemma normSq_phaseMap (p : ℂ × ℂ) :
    normSq (phaseMap b α p).1 + normSq (phaseMap b α p).2 = normSq p.1 + normSq p.2 := by
  simp [phaseMap, normSq_conjIf, normSq_mul, normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp,
    add_comm]

lemma normSq_phaseMapInverse (p : ℂ × ℂ) :
    normSq (phaseMapInverse b α p).1 + normSq (phaseMapInverse b α p).2 =
      normSq p.1 + normSq p.2 := by
  simp [phaseMapInverse, normSq_conjIf, normSq_mul, normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp, add_comm]

lemma phaseMapInverse_phaseMap (p : ℂ × ℂ) : phaseMapInverse b α (phaseMap b α p) = p := by
  simp [phaseMapInverse, phaseMap, conjIf_conjIf, mul_assoc, ← Complex.exp_add]

lemma phaseMap_phaseMapInverse (p : ℂ × ℂ) : phaseMap b α (phaseMapInverse b α p) = p := by
  simp [phaseMapInverse, phaseMap, conjIf_conjIf, mul_assoc, ← Complex.exp_add]

variable {α} (hα : ContDiff ℝ ∞ α)

include hα in
lemma contDiff_phase : ContDiff ℝ ∞ fun w => Complex.exp (α w * I) :=
  ((ofRealCLM.contDiff.comp hα).mul contDiff_const).cexp

include hα in
lemma contDiff_phaseMap : ContDiff ℝ ∞ (phaseMap b α) :=
  ((conjIf b).contDiff.comp (contDiff_snd.mul
    ((contDiff_phase hα).comp ((conjIf b).contDiff.comp contDiff_fst)))).prodMk
    ((conjIf b).contDiff.comp contDiff_fst)

include hα in
lemma contDiff_phaseMapInverse : ContDiff ℝ ∞ (phaseMapInverse b α) :=
  ((conjIf b).contDiff.comp contDiff_snd).prodMk (((conjIf b).contDiff.comp contDiff_fst).mul
    ((((ofRealCLM.contDiff.comp hα).mul contDiff_const).neg.cexp).comp contDiff_snd))

variable (α) in
lemma coords_ofCoordMap_phaseMap (q : SphereThree) :
    ((ofCoordMap (phaseMap b α) q).zCoord, (ofCoordMap (phaseMap b α) q).wCoord) =
      phaseMap b α (q.zCoord, q.wCoord) :=
  coords_ofCoordMap ((normSq_phaseMap b α _).trans q.normSq_coords)

variable (α) in
lemma coords_ofCoordMap_phaseMapInverse (q : SphereThree) :
    ((ofCoordMap (phaseMapInverse b α) q).zCoord, (ofCoordMap (phaseMapInverse b α) q).wCoord) =
      phaseMapInverse b α (q.zCoord, q.wCoord) :=
  coords_ofCoordMap ((normSq_phaseMapInverse b α _).trans q.normSq_coords)

/-- The correction of the twist, a diffeomorphism of the sphere. -/
def phaseCorrection : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree where
  toFun := ofCoordMap (phaseMap b α)
  invFun := ofCoordMap (phaseMapInverse b α)
  left_inv q := Subtype.ext <| by
    rw [← ofPair_coords (ofCoordMap _ _), coords_ofCoordMap_phaseMapInverse,
      coords_ofCoordMap_phaseMap, phaseMapInverse_phaseMap, ofPair_coords]
  right_inv q := Subtype.ext <| by
    rw [← ofPair_coords (ofCoordMap _ _), coords_ofCoordMap_phaseMap,
      coords_ofCoordMap_phaseMapInverse, phaseMap_phaseMapInverse, ofPair_coords]
  contMDiff_toFun := by
    rw [← contMDiffOn_univ]
    simpa using contMDiffOn_ofCoordMap (U := univ) isOpen_univ
      (contDiff_phaseMap b hα).contDiffOn fun p _ h => (normSq_phaseMap b α p).trans h
  contMDiff_invFun := by
    rw [← contMDiffOn_univ]
    simpa using contMDiffOn_ofCoordMap (U := univ) isOpen_univ
      (contDiff_phaseMapInverse b hα).contDiffOn
      fun p _ h => (normSq_phaseMapInverse b α p).trans h

lemma coords_phaseCorrection (q : SphereThree) :
    ((phaseCorrection b hα q).zCoord, (phaseCorrection b hα q).wCoord) =
      phaseMap b α (q.zCoord, q.wCoord) :=
  coords_ofCoordMap_phaseMap b α q

/-- The twist along the unit circle, corrected by the phase. -/
def phasedTwist (q : SphereThree) : SphereThree :=
  phaseCorrection b hα (ofCoordMap (twist b) q)

lemma coords_phasedTwist {q : SphereThree} (hq : q.wCoord ≠ 0) :
    ((phasedTwist b hα q).zCoord, (phasedTwist b hα q).wCoord) =
      (q.zCoord * conjIf b (q.wCoord / (‖q.wCoord‖ : ℂ) * Complex.exp (α q.wCoord * I)),
        q.wCoord) := by
  rw [phasedTwist, coords_phaseCorrection, coords_ofCoordMap
    ((normSq_twist b (p := (q.zCoord, q.wCoord)) hq).trans q.normSq_coords)]
  simp only [phaseMap, twist, conjIf_conjIf, Prod.mk.injEq, and_true]
  rw [mul_div_assoc, mul_assoc, conjIf_mul, conjIf_conjIf]

lemma isLocalDiffeomorphAt_phasedTwist {q : SphereThree} (hq : q.wCoord ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (phasedTwist b hα) q :=
  (isLocalDiffeomorphAt_twist b hq).comp _ _ ((phaseCorrection b hα).isLocalDiffeomorph _)

lemma injOn_phasedTwist : InjOn (phasedTwist b hα) {q | q.wCoord ≠ 0} := fun _ hp _ hq h =>
  (twistDiffeomorph b).toPartialEquiv.injOn hp hq ((phaseCorrection b hα).injective h)

/-- If the phase undoes the twist near the north pole, the twist preserves the orientation off
the circle. -/
theorem preservesOrientationAt_phasedTwist
    (hN : ∀ᶠ w in 𝓝 I, w / (‖w‖ : ℂ) * Complex.exp (α w * I) = 1) {q : SphereThree}
    (hq : q.wCoord ≠ 0) :
    PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      (phasedTwist b hα) q := by
  have hI : northPole.wCoord = I := by simp [northPole, wCoord, mk', Complex.ext_iff]
  refine PreservesOrientationAt.of_isPreconnected (s := {q : SphereThree | q.wCoord ≠ 0})
    ?_ (fun y hy => ((isLocalDiffeomorphAt_phasedTwist b hα hy).contMDiffAt).of_le (by simp))
    (fun y hy => bijective_differential (isLocalDiffeomorphAt_phasedTwist b hα hy) (by simp))
    (x := northPole) (by simp [hI]) ((preservesOrientationAt_id northPole).congr ?_) hq
  · rw [setOf_wCoord_ne_zero_eq_range b]
    exact isPreconnected_range (contMDiff_twistSolid b).continuous
  · have h0 : northPole.wCoord ≠ 0 := by simp [hI]
    filter_upwards [(continuous_wCoord.tendsto' northPole I hI).eventually hN,
      continuous_wCoord.continuousAt.eventually_ne h0] with y hy hy0
    apply Subtype.ext
    rw [← ofPair_coords (phasedTwist b hα y), coords_phasedTwist b hα hy0, hy]
    cases b <;> simp [conjIf, ofPair_coords]

/-- The new solid torus, corrected by the phase. -/
def phasedSolid (p : ℝ × ℂ) : SphereThree := phaseCorrection b hα (twistSolid b p)

lemma norm_wCoord_phasedSolid_le (p : ℝ × ℂ) : ‖(phasedSolid b hα p).wCoord‖ ≤ ‖p.2‖ := by
  rw [phasedSolid, show (phaseCorrection b hα (twistSolid b p)).wCoord = _ from
    congrArg Prod.snd (coords_phaseCorrection b hα _)]
  simp only [phaseMap, norm_conjIf]
  rw [show (twistSolid b p).zCoord = _ from congrArg Prod.fst (coords_twistSolid b p)]
  have h1 : 1 ≤ √(1 + normSq p.2) := by
    rw [Real.one_le_sqrt]; linarith [normSq_nonneg p.2]
  simp only [twistCore, norm_smul, norm_mul, Complex.norm_conj, norm_conjIf,
    norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
  rw [abs_of_pos (inv_pos.2 (lt_of_lt_of_le one_pos h1))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

lemma isLocalDiffeomorphAt_phasedSolid (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (phasedSolid b hα) p :=
  (isLocalDiffeomorphAt_twistSolid b p).comp _ _ ((phaseCorrection b hα).isLocalDiffeomorph _)

end Canon.CircleSurgery

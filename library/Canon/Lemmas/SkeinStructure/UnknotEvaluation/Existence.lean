/-
The evaluation at the 0-framed unknot exists.
-/
import Canon.Homfly.IteratedCable
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Annulus
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Canon.Lemmas.SkeinStructure.Interface.IteratedCable
import Canon.Lemmas.SkeinStructure.SolidTorus.PlaneMap
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.SpaceSkein

/-!
# The evaluation at the unknot from the values in the plane

Bands in space are framed links over the whole plane, so the value in the plane is a functional
on the skein of space which takes the empty link to `1`.  The standard tube is isotopic through
tubes to the one over the planar annulus, so the evaluation of a closed braid is its trace.

## Main results

* `SkeinStructure.UnknotEvaluation.mk_annulusPlane_braidBands`: the two tubes give one class.
* `SkeinStructure.UnknotEvaluation.existsUnique_isUnknotEvaluation`: existence, uniqueness and
  the values of closed braids.
-/

open Set Function Homfly Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.UnknotEvaluation

open BandBridge Homfly.FramedAnnulus

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Space is placed over the whole plane by the identity. -/
theorem isPlacement_id :
    IsPlacement (univ : Set ℂ) (Manifold.Orientation.euclidean 3) (id : R3 → R3) :=
  ⟨contMDiff_id, injective_id, fun p => Manifold.Orientation.preservesAt_id _ p,
    fun p _ => by simp [thickening]⟩

/-- The radii between the standard tube and the tube over the planar annulus. -/
def tubeRadius (u r : ℝ) : ℝ := u + r / (1 + u * r)

/-- The radii are positive. -/
theorem tubeRadius_pos {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) : 0 < tubeRadius u r := by
  unfold tubeRadius
  positivity

/-- A radius is recovered from the moved one. -/
theorem div_tubeRadius_sub {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    1 - u * (tubeRadius u r - u) = 1 / (1 + u * r) ∧
      (tubeRadius u r - u) / (1 - u * (tubeRadius u r - u)) = r := by
  have h : (1 : ℝ) + u * r ≠ 0 := by positivity
  have e : 1 - u * (tubeRadius u r - u) = 1 / (1 + u * r) := by
    unfold tubeRadius
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e]
  unfold tubeRadius
  field_simp
  ring

/-- The path of maps of the meridian plane between the two tubes. -/
def tubePath (u : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-Real.log (tubeRadius (Real.smoothTransition u) (Real.exp (-q.1))), q.2)

/-- The path is smooth. -/
theorem contDiff_tubePath : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => tubePath q.1 q.2 := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.exp (-q.2.1) :=
    Real.contDiff_exp.comp (contDiff_fst.comp contDiff_snd).neg
  refine ContDiff.prodMk (ContDiff.neg (ContDiff.log ?_ fun q => ?_))
    (contDiff_snd.comp contDiff_snd)
  · exact hu.add (hr.div (contDiff_const.add (hu.mul hr)) fun q => by
      have := Real.smoothTransition.nonneg q.1
      positivity)
  · exact (tubeRadius_pos (Real.smoothTransition.nonneg _) (Real.exp_pos _)).ne'

/-- The path carries bands of the solid torus to bands. -/
theorem isBandFamily_tubePath {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (u : ℝ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => planeMap (tubePath u) (b i p) := by
  have hc : 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg u
  refine isBandFamily_planeMap hb
    (contDiff_tubePath.comp (contDiff_const.prodMk contDiff_id))
    (Q := fun q => (-Real.log ((Real.exp (-q.1) - Real.smoothTransition u) /
      (1 - Real.smoothTransition u * (Real.exp (-q.1) - Real.smoothTransition u))), q.2))
    (fun q => ?_) fun q => ?_
  · obtain ⟨-, e⟩ := div_tubeRadius_sub hc (Real.exp_pos (-q.1))
    simp only [tubePath, neg_neg, Real.exp_log (tubeRadius_pos hc (Real.exp_pos _))]
    rw [e, Real.log_exp, neg_neg]
  · obtain ⟨h, e⟩ := div_tubeRadius_sub hc (Real.exp_pos (-q.1))
    have hr : Real.exp (-(tubePath u q).1) =
        tubeRadius (Real.smoothTransition u) (Real.exp (-q.1)) := by
      simp [tubePath, Real.exp_log (tubeRadius_pos hc (Real.exp_pos _))]
    have hden : 1 - Real.smoothTransition u *
        (Real.exp (-(tubePath u q).1) - Real.smoothTransition u) ≠ 0 := by
      rw [hr, h]
      positivity
    have hne : (Real.exp (-(tubePath u q).1) - Real.smoothTransition u) /
        (1 - Real.smoothTransition u *
          (Real.exp (-(tubePath u q).1) - Real.smoothTransition u)) ≠ 0 := by
      rw [hr, e]
      positivity
    have hx : DifferentiableAt ℝ (fun q : ℝ × ℝ => Real.exp (-q.1) - Real.smoothTransition u)
        (tubePath u q) :=
      (differentiable_fst.differentiableAt.neg.exp).sub_const _
    have hy : DifferentiableAt ℝ (fun q : ℝ × ℝ => 1 - Real.smoothTransition u *
        (Real.exp (-q.1) - Real.smoothTransition u)) (tubePath u q) :=
      (hx.const_mul _).const_sub 1
    have hdiv : DifferentiableAt ℝ (fun q : ℝ × ℝ => (Real.exp (-q.1) - Real.smoothTransition u) /
        (1 - Real.smoothTransition u * (Real.exp (-q.1) - Real.smoothTransition u)))
        (tubePath u q) :=
      by simpa only [div_eq_mul_inv] using hx.fun_mul (hy.fun_inv hden)
    exact (hdiv.log hne).neg.prodMk differentiable_snd.differentiableAt

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The closed braid in the two tubes gives one element of the skein of space. -/
theorem mk_annulusPlane_braidBands {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (h : IsBandFamily (𝓡 3) fun i p => annulusPlane (braidBands w i p)) :
    FramedSkein.map _ _ _ contMDiff_unknotTube injective_unknotTube preserves_unknotTube
        (FramedAnnulus.closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
          (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) w) =
      FramedSkein.mk (Manifold.Orientation.euclidean 3) (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
        (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (fun i p => annulusPlane (braidBands w i p)) h := by
  have h1 := isBandFamily_tubePath (isBandFamily_braidBands w) 1
  rw [FramedAnnulus.closure, FramedSkein.mk_congr _ _ _ _ (hb' := h1) (mk_comp_planeMap_eq
    (isBandFamily_braidBands w) contDiff_tubePath
    (isBandFamily_tubePath (isBandFamily_braidBands w)) (f₀ := braidBands w)
    (f₁ := fun i p => planeMap (tubePath 1) (braidBands w i p))
    (funext fun i => funext fun p => by
      simp [planeMap, tubePath, tubeRadius, Real.smoothTransition.zero_of_nonpos]) rfl _ h1),
    FramedSkein.map_mk]
  exact FramedSkein.mk_congr _ _ _ _
    (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => funext fun p => by
      simp [annulusPlane, planeMap, tubePath, tubeRadius, planeShift, planeRadius,
        AnnulusLoop.squash, Real.smoothTransition.one_of_one_le])

/-- The value in the plane of a closed braid is its trace. -/
theorem planeInvariant_eq_skeinTrace {z : K} (hz : IsUnit z) (hzs : z = (s : K) - (s : K)⁻¹)
    (hv : (v : K) ^ 2 ≠ 1) {n : ℕ} (β : Braid.BraidGroup n) {L : ClosedLink Annulus.region}
    (h : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle Annulus.region ∅ ∅)) L =
      Annulus.closureClass β) :
    planeInvariant 1 v hz L = skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ β) := by
  subst hzs
  exact planeInvariant_of_mk_eq_braidClass 1 v s hz hv _ β
    (h.trans (Annulus.closureClass_eq_braidClass β))

/-- **The evaluation at the 0-framed unknot exists and is unique, and a closed braid has its
trace**, when `s² ≠ 1` and `v² ≠ 1`. -/
theorem existsUnique_isUnknotEvaluation (hs : (s : K) - ↑s⁻¹ ≠ 0) (hv : (v : K) ^ 2 ≠ 1) :
    (∃! ev, IsUnknotEvaluation v s ev) ∧
      ∀ ev, IsUnknotEvaluation v s ev → ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        ev (FramedAnnulus.closure _ _ _ w) =
          skeinTrace 1 v s n
            (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  have hz : IsUnit ((s : K) - ↑s⁻¹) := isUnit_iff_ne_zero.2 hs
  obtain ⟨L, hL⟩ := exists_planeMap isPlacement_id hz (circle_value_mul v hs)
  set e := (planeValue (F := (univ : Set ℂ)) 1 v hz).comp L with he
  have h0 : e (FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _)) = 1 := by
    rw [he, LinearMap.comp_apply, hL]
    refine Eq.trans (congrArg _ (bandValue_eq_mk rfl)) ?_
    rw [← planeValue_empty (F := (univ : Set ℂ)) 1 v hz]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    show closedCurves _ _ = _
    exact congrArg₂ (fun a b => (⟨0, 0, a, b⟩ : FramedCurves))
      (funext fun i => i.elim0) (funext fun i => i.elim0)
  have hev : IsUnknotEvaluation v s (e.comp (FramedSkein.map _ _ _ contMDiff_unknotTube
      injective_unknotTube preserves_unknotTube)) := isUnknotEvaluation_of
      (fun h => hs (sub_eq_zero.2 (Units.val_inv_eq_inv_val s ▸
        eq_inv_of_mul_eq_one_left ((pow_two (s : K)).symm.trans h)))) e h0
  refine ⟨⟨_, hev, fun ev' h => eq_of_isUnknotEvaluation h hev⟩, fun ev hev' n w => ?_⟩
  rw [eq_of_isUnknotEvaluation hev' hev, LinearMap.comp_apply]
  have hb3 : IsBandFamily (𝓡 3) fun i p => annulusPlane (braidBands w i p) :=
    (isBandFamily_braidBands w).comp_of_preserves contMDiff_annulusPlane injective_annulusPlane
      preserves_annulusPlane
  rw [mk_annulusPlane_braidBands w hb3, he, LinearMap.comp_apply, hL]
  have hin := isBandsIn_annulusPlane (isBandFamily_braidBands w)
  rw [bandValue_eq_mk rfl, planeValue_mk]
  exact planeInvariant_eq_skeinTrace hz (by rw [Units.val_inv_eq_inv_val]) hv _
    (L := ⟨_, (hin.isCurvesIn_level abs_zero_le_one).isSurfaceTangle⟩)
    (bandClass_annulusPlane_braidBands w hin)

end SkeinStructure.UnknotEvaluation

end

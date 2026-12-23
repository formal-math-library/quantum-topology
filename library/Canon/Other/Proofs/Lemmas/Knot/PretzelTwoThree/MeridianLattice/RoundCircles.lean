import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.Straightening
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.PlaneLoops
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# The peripheral loops of the marked plane after straightening

The straightening carries the loop around the band to itself, moves the small circles about the
three points to circles about `(0, -3)`, the origin and `(0, 1)`, and the loop around all three
points to a large circle about the origin, up to isotopy in the plane less these points.

## Main definitions

* `Canon.PretzelTwoThree.straightenHom`
* `Canon.PretzelTwoThree.straightTarget`: the images of the three points.

## Main results

* `Canon.PretzelTwoThree.straightenHom_pairLoop_one`
* `Canon.PretzelTwoThree.straightenHom_holeLoop`
* `Canon.PretzelTwoThree.straightenHom_outerLoop`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (planeManifoldOrientation)
open Skein.FourPuncturedSphere (markedPlane puncture ellipsePoint contDiff_ellipsePoint
  periodic_ellipsePoint ellipsePoint_injective deriv_ellipsePoint_ne ellipsePoint_round pairLoop
  holeLoop outerLoop halfPlanePoint)
open Canon.PlatModel (IsPlaneLoop skein_eq_of_planeFamily map_skein_eq skein_eq_of_image_eq)

/-! ### Loops in the plane -/

/-- The plane seen from the centre of the band, less the three points. -/
def centredPlane : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{(-2, -1), (0, -1), (0, 1)}ᶜ, (toFinite _).isClosed.isOpen_compl⟩

lemma mem_centredPlane {p : ℝ × ℝ} :
    p ∈ centredPlane ↔ p ≠ (-2, -1) ∧ p ≠ (0, -1) ∧ p ≠ (0, 1) := by
  show p ∈ ({(-2, -1), (0, -1), (0, 1)}ᶜ : Set (ℝ × ℝ)) ↔ _
  simp

lemma straighten_one_mem {p : ℝ × ℝ} (hp : p ∈ centredPlane) :
    straighten (1, 1) p ∈ polarPlane := by
  obtain ⟨a, b, c⟩ := mem_centredPlane.1 hp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have inj := injective_straighten h1 h1
  refine mem_polarPlane.2 ⟨fun e => b (inj (e.trans ?_)),
    fun e => c (inj (e.trans (straighten_top _).symm)), fun e => a (inj (e.trans ?_))⟩
  · rw [straighten_middle h1]; norm_num
  · rw [straighten_left, show (-1 : ℝ) - 2 * 1 = -3 by norm_num, narrowBand_self]; norm_num

lemma injective_fderiv_straighten {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (p : ℝ × ℝ) : Injective (fderiv ℝ (straighten (s, r)) p) :=
  (LinearMap.equivOfDetNeZero _ (det_fderiv_straighten_pos hs hr p).ne').injective

/-- An injective immersion of the plane carries plane loops to plane loops. -/
lemma isPlaneLoop_comp {U W : TopologicalSpace.Opens (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hi : Injective g) (hd : ∀ p, Injective (fderiv ℝ g p))
    (hm : ∀ p ∈ U, g p ∈ W) {f : ℝ → ℝ × ℝ} (hf : IsPlaneLoop U f) :
    IsPlaneLoop W fun t => g (f t) := by
  refine ⟨hg.comp hf.smooth, fun t => hm _ (hf.mem t), fun t => congrArg g (hf.periodic t),
    fun s t e => hf.injective s t (hi e), fun t e => ?_⟩
  have h := ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hf.smooth.differentiable (by simp) t).hasDerivAt).deriv
  exact hf.immersion t (hd _ ((h.symm.trans e).trans (map_zero _).symm))

/-- The straightening carries plane loops to plane loops. -/
lemma isPlaneLoop_straighten {f : ℝ → ℝ × ℝ} (hf : IsPlaneLoop centredPlane f) :
    IsPlaneLoop polarPlane fun t => straighten (1, 1) (f t) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact isPlaneLoop_comp (contDiff_straighten_apply _) (injective_straighten h1 h1)
    (injective_fderiv_straighten h1 h1) (fun _ => straighten_one_mem) hf

lemma isPlaneLoop_ellipse {W : TopologicalSpace.Opens (ℝ × ℝ)} {O U V : ℝ × ℝ}
    (hUV : U.1 * V.2 - U.2 * V.1 ≠ 0) (hm : ∀ t, ellipsePoint O U V t ∈ W) :
    IsPlaneLoop W (ellipsePoint O U V) :=
  ⟨contDiff_ellipsePoint _ _ _, hm, periodic_ellipsePoint _ _ _, ellipsePoint_injective hUV,
    deriv_ellipsePoint_ne hUV⟩

/-- An axis-parallel ellipse as an equation. -/
lemma ellipsePoint_axes (c₁ c₂ a b t : ℝ) :
    b ^ 2 * ((ellipsePoint (c₁, c₂) (a, 0) (0, b) t).1 - c₁) ^ 2 +
      a ^ 2 * ((ellipsePoint (c₁, c₂) (a, 0) (0, b) t).2 - c₂) ^ 2 = a ^ 2 * b ^ 2 := by
  simp [ellipsePoint]
  linear_combination a ^ 2 * b ^ 2 * sin_sq_add_cos_sq (2 * π * t)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skeins of the marked plane, straightened. -/
def straightenHom : SkeinAlgebra Skein.FourPuncturedSphere.orientation R A →ₐ[R]
    SkeinAlgebra (planeManifoldOrientation.restrict polarPlane) R A :=
  SkeinAlgebra.inducedMap R A contMDiff_straightenMap injective_straightenMap
    isOrientationPreserving_straightenMap

variable {R A}

/-- A curve goes to the loop of the straightened points. -/
lemma straightenHom_skein (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane) {f : ℝ → ℝ × ℝ}
    (hf : IsPlaneLoop polarPlane f)
    (h : (range fun t => straighten (1, 1) ((γ t : ℝ × ℝ) - (1, 0))) = range f) :
    straightenHom R A (γ.skein Skein.FourPuncturedSphere.orientation R A) =
      hf.curve.skein (planeManifoldOrientation.restrict polarPlane) R A :=
  map_skein_eq R A contMDiff_straightenMap injective_straightenMap
    isOrientationPreserving_straightenMap γ hf.curve h

/-! ### The band -/

lemma straighten_bandCircle (t : ℝ) :
    straighten (1, 1) (ellipsePoint 0 (8 / 5, 0) (0, 8 / 5) t) =
      ellipsePoint 0 (8 / 5, 0) (0, 8 / 5) t := by
  have e := ellipsePoint_round 0 (8 / 5) t
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at e
  generalize ellipsePoint (0 : ℝ × ℝ) (8 / 5, 0) (0, 8 / 5) t = q at e
  refine straighten_of_far _ ?_ (.inl ?_) (.inl ?_)
  · by_contra! h
    nlinarith [h.1, h.2.1, h.2.2]
  · nlinarith [sq_nonneg q.2]
  · nlinarith [sq_nonneg q.1]

lemma bandCircle_mem (t : ℝ) : ellipsePoint 0 (8 / 5, 0) (0, 8 / 5) t ∈ polarPlane := by
  have e := ellipsePoint_round 0 (8 / 5) t
  refine mem_polarPlane.2 ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [h] at e <;> norm_num at e

/-- The loop around the band is the circle of radius `8 / 5` about the origin. -/
theorem straightenHom_pairLoop_one :
    straightenHom R A ((pairLoop 1).skein Skein.FourPuncturedSphere.orientation R A) =
      (isPlaneLoop_ellipse (W := polarPlane) (O := 0) (U := (8 / 5, 0)) (V := (0, 8 / 5))
        (by norm_num) bandCircle_mem).curve.skein (planeManifoldOrientation.restrict polarPlane)
          R A := by
  refine straightenHom_skein _ _ (congrArg range (funext fun t => ?_))
  rw [show ((pairLoop 1 t : markedPlane) : ℝ × ℝ) - (1, 0) =
    ellipsePoint 0 (8 / 5, 0) (0, 8 / 5) t by
      show ellipsePoint (Skein.FourPuncturedSphere.centre 1) _ _ t - (1, 0) = _
      simp [ellipsePoint, Skein.FourPuncturedSphere.centre], straighten_bandCircle]

/-! ### The small circles -/

/-- The three points seen from the centre of the band. -/
def centredPuncture : Fin 3 → ℝ × ℝ := ![(-2, -1), (0, -1), (0, 1)]

/-- The images of the three points. -/
def straightTarget : Fin 3 → ℝ × ℝ := ![(0, -3), (0, 0), (0, 1)]

lemma straighten_centredPuncture (i : Fin 3) :
    straighten (1, 1) (centredPuncture i) = straightTarget i := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  fin_cases i
  · show straighten (1, 1) (-2, -1) = (0, -3)
    rw [straighten_left, show (-1 : ℝ) - 2 * 1 = -3 by norm_num, narrowBand_self]; norm_num
  · show straighten (1, 1) (0, -1) = (0, 0)
    rw [straighten_middle h1]; norm_num
  · exact straighten_top _

lemma pushProfile_mem {A a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (t : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, pushProfile A a b c d t = A * x := by
  refine ⟨step a b t - step c d t, ⟨?_, by linarith [step_le_one a b t, step_nonneg c d t]⟩, rfl⟩
  rcases le_or_gt t c with h | h
  · rw [step_of_le hcd h, sub_zero]; exact step_nonneg a b t
  · rw [step_of_ge hab (hbc.trans h.le)]; linarith [step_le_one c d t]

/-- The small circle about the middle point rises less than the point. -/
lemma straighten_near_middle {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (h₁ : p.1 ^ 2 ≤ 1 / 100) (h₂ : p.2 ∈ Icc (-11 / 10 : ℝ) (-9 / 10)) :
    (straighten (σ, σ) p).2 ∈ Icc (-11 / 10) (-9 / 10 + σ) := by
  have hl : ∀ y, liftProfile y ∈ Icc (0 : ℝ) (1 / 2) := fun y => by
    obtain ⟨x, hx, e⟩ := pushProfile_mem (A := 1 / 2) (a := -11 / 10) (b := -1) (c := -1 / 2)
      (d := 7 / 10) (by norm_num) (by norm_num) (by norm_num) y
    rw [liftProfile, e]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have rise : ∀ q : ℝ × ℝ, (bandShift 0 liftProfile σ q).2 ∈ Icc q.2 (q.2 + σ / 2) := fun q => by
    have hb := narrowBand_mem 0 q.1
    have hq := hl q.2
    have h0 := mul_nonneg (mul_nonneg hσ.1 hb.1) hq.1
    have h1 : σ * narrowBand 0 q.1 * liftProfile q.2 ≤ σ * 1 * (1 / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hσ.1) hq.2 hq.1 (by linarith [hσ.1])
    simp only [bandShift]
    constructor <;> linarith
  set q := bandShift 0 liftProfile σ (bandShift 0 liftProfile σ p) with hq
  have r1 := rise p
  have r2 := rise (bandShift 0 liftProfile σ p)
  rw [← hq] at r2
  have e2 : bandShift (-2) dropProfile σ q = q := bandShift_of_far _ (.inl (by
    have : q.1 = p.1 := rfl
    rw [this]; nlinarith))
  have e3 : bandShift (-3) slideProfile σ q.swap = q.swap := bandShift_of_far _ (.inl (by
    simp only [Prod.fst_swap]; nlinarith [r1.1, r1.2, r2.1, r2.2, h₂.1, h₂.2, hσ.2]))
  simp only [straighten, horizontalShift, verticalShift, ← hq, e2, e3, Prod.swap_swap]
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, h₂.1, h₂.2]

/-- The small circle about the left point falls less than the point. -/
lemma straighten_near_left {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (h₁ : (p.1 + 2) ^ 2 ≤ 1 / 100) (h₂ : p.2 ∈ Icc (-11 / 10 : ℝ) (-9 / 10)) :
    (straighten (σ, σ) p).2 ∈ Icc (-11 / 10 - 2 * σ) (-9 / 10) := by
  have e1 : bandShift 0 liftProfile σ p = p := bandShift_of_far _ (.inl (by nlinarith))
  obtain ⟨x, hx, e⟩ := pushProfile_mem (A := -2) (a := -11 / 2) (b := -1) (c := -19 / 20)
    (d := -1 / 2) (by norm_num) (by norm_num) (by norm_num) p.2
  have hb := narrowBand_mem (-2) p.1
  have h0 := mul_nonneg (mul_nonneg hσ.1 hb.1) hx.1
  have h1 : σ * narrowBand (-2) p.1 * x ≤ σ * 1 * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hσ.1) hx.2 hx.1 (by linarith [hσ.1])
  simp only [straighten, horizontalShift, verticalShift, e1]
  simp only [bandShift, Prod.swap_prod_mk, dropProfile, e]
  constructor <;> linarith [h₂.1, h₂.2]

/-- The small circle about a point, straightened by the share `σ` and moved to its target. -/
def movedCircle (i : Fin 3) (σ t : ℝ) : ℝ × ℝ :=
  straighten (σ, σ) (ellipsePoint (centredPuncture i) (1 / 10, 0) (0, 1 / 10) t) -
    straighten (σ, σ) (centredPuncture i) + straightTarget i

lemma ellipsePoint_bounds (c : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ((ellipsePoint c (r, 0) (0, r) t).1 - c.1) ^ 2 ≤ r ^ 2 ∧
      (ellipsePoint c (r, 0) (0, r) t).2 ∈ Icc (c.2 - r) (c.2 + r) := by
  have e := ellipsePoint_round c r t
  exact ⟨by nlinarith, by constructor <;> nlinarith⟩

lemma isPlaneLoop_movedCircle (i : Fin 3) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop polarPlane (movedCircle i σ) := by
  have inj := injective_straighten hσ hσ
  have hc : ((1 / 10 : ℝ), (0 : ℝ)).1 * ((0 : ℝ), (1 / 10 : ℝ)).2 -
      ((1 / 10 : ℝ), (0 : ℝ)).2 * ((0 : ℝ), (1 / 10 : ℝ)).1 ≠ 0 := by norm_num
  refine ⟨(((contDiff_straighten_apply _).comp (contDiff_ellipsePoint _ _ _)).sub
    contDiff_const).add contDiff_const, fun t => ?_, fun t => ?_, fun s t e => ?_, fun t e => ?_⟩
  · obtain ⟨b₁, b₂⟩ := ellipsePoint_bounds (centredPuncture i) (r := 1 / 10) (by norm_num) t
    have hne : ellipsePoint (centredPuncture i) (1 / 10, 0) (0, 1 / 10) t ≠ centredPuncture i :=
      fun h => by
        have := ellipsePoint_round (centredPuncture i) (1 / 10) t
        rw [h] at this
        norm_num at this
    have h0 : movedCircle i σ t ≠ straightTarget i := fun h => hne (inj (by
      simpa [movedCircle, sub_eq_zero] using h))
    fin_cases i
    · simp only [centredPuncture, Matrix.cons_val_zero, Fin.zero_eta, sub_neg_eq_add] at b₁ b₂
      norm_num at b₁ b₂
      have hy := straighten_near_left hσ (p := ellipsePoint (-2, -1) (1 / 10, 0) (0, 1 / 10) t)
        (by norm_num; exact b₁) (by norm_num; exact b₂)
      have e : (movedCircle 0 σ t).2 =
          (straighten (σ, σ) (ellipsePoint (-2, -1) (1 / 10, 0) (0, 1 / 10) t)).2 -
            (-1 - 2 * σ) + -3 := by
        simp [movedCircle, centredPuncture, straightTarget, straighten_left]
      refine mem_polarPlane.2 ⟨fun h => ?_, fun h => ?_, h0⟩ <;>
        have h' := congrArg Prod.snd h <;> simp only [Fin.zero_eta] at h' <;> rw [e] at h' <;>
        norm_num at h' <;> linarith [hy.1, hy.2, hσ.1, hσ.2]
    · simp only [centredPuncture, Matrix.cons_val_one, Fin.mk_one] at b₁ b₂
      norm_num at b₁ b₂
      have hy := straighten_near_middle hσ (p := ellipsePoint (0, -1) (1 / 10, 0) (0, 1 / 10) t)
        (by norm_num; exact b₁) (by norm_num; exact b₂)
      have e : (movedCircle 1 σ t).2 =
          (straighten (σ, σ) (ellipsePoint (0, -1) (1 / 10, 0) (0, 1 / 10) t)).2 - (-1 + σ) := by
        simp [movedCircle, centredPuncture, straightTarget, straighten_middle hσ]
      refine mem_polarPlane.2 ⟨h0, fun h => ?_, fun h => ?_⟩ <;>
        have h' := congrArg Prod.snd h <;> simp only [Fin.mk_one] at h' <;> rw [e] at h' <;>
        norm_num at h' <;> linarith [hy.1, hy.2, hσ.1, hσ.2]
    · simp only [centredPuncture, Fin.reduceFinMk, Matrix.cons_val] at b₁ b₂
      norm_num at b₁ b₂
      have e : movedCircle 2 σ t = ellipsePoint (0, 1) (1 / 10, 0) (0, 1 / 10) t := by
        have : straighten (σ, σ) (ellipsePoint (0, 1) (1 / 10, 0) (0, 1 / 10) t) =
            ellipsePoint (0, 1) (1 / 10, 0) (0, 1 / 10) t := by
          refine straighten_of_far _ (.inr (.inr ?_)) (.inl ?_) (.inl ?_) <;>
            norm_num <;> nlinarith [b₂.1, b₂.2]
        simp only [movedCircle, centredPuncture, straightTarget, Matrix.cons_val, this,
          straighten_top, sub_add_cancel]
      refine mem_polarPlane.2 ⟨fun h => ?_, h0, fun h => ?_⟩ <;>
        have h' := congrArg Prod.snd h <;> simp only [Fin.reduceFinMk] at h' <;> rw [e] at h' <;>
        norm_num at h' <;> linarith [b₂.1, b₂.2]
  · simp only [movedCircle, periodic_ellipsePoint (centredPuncture i) _ _ t]
  · exact ellipsePoint_injective hc s t (inj (sub_left_injective (add_right_cancel e)))
  · have hd : HasDerivAt (movedCircle i σ)
        (fderiv ℝ (straighten (σ, σ)) (ellipsePoint (centredPuncture i) (1 / 10, 0) (0, 1 / 10) t)
          (deriv (ellipsePoint (centredPuncture i) (1 / 10, 0) (0, 1 / 10)) t)) t :=
      ((((contDiff_straighten_apply _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((contDiff_ellipsePoint _ _ _).differentiable (by simp)
          t).hasDerivAt).sub_const _).add_const
          _
    rw [hd.deriv] at e
    exact deriv_ellipsePoint_ne hc t
      (injective_fderiv_straighten hσ hσ _ (e.trans (map_zero _).symm))

lemma targetCircle_mem (i : Fin 3) (t : ℝ) :
    ellipsePoint (straightTarget i) (1 / 10, 0) (0, 1 / 10) t ∈ polarPlane := by
  have e : ∀ p, ellipsePoint (straightTarget i) (1 / 10, 0) (0, 1 / 10) t = p →
      (p.1 - (straightTarget i).1) ^ 2 + (p.2 - (straightTarget i).2) ^ 2 = (1 / 10) ^ 2 :=
    fun p hp => hp ▸ ellipsePoint_round _ _ t
  refine mem_polarPlane.2 ⟨?_, ?_, ?_⟩ <;> intro h <;> have h' := e _ h <;>
    fin_cases i <;> norm_num [straightTarget] at h'

/-- The small circle about a point goes to the small circle about its image. -/
theorem straightenHom_holeLoop (i : Fin 3) :
    straightenHom R A ((holeLoop i).skein Skein.FourPuncturedSphere.orientation R A) =
      (isPlaneLoop_ellipse (W := polarPlane) (O := straightTarget i) (U := (1 / 10, 0))
        (V := (0, 1 / 10)) (by norm_num) (targetCircle_mem i)).curve.skein
          (planeManifoldOrientation.restrict polarPlane) R A := by
  have h1 := isPlaneLoop_movedCircle i (σ := 1) ⟨zero_le_one, le_rfl⟩
  rw [straightenHom_skein _ h1 (congrArg range (funext fun t => ?_))]
  · refine skein_eq_of_planeFamily _ R A (fun s => movedCircle i (1 - s)) ?_
      (fun s hs => isPlaneLoop_movedCircle i ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (by simp) (congrArg range (funext fun t => ?_))
    · have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((1 - x.1, 1 - x.1) : ℝ × ℝ) :=
        (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_fst)
      exact ((contDiff_straighten.comp (hσ.prodMk
        ((contDiff_ellipsePoint _ _ _).comp contDiff_snd))).sub
        (contDiff_straighten.comp (hσ.prodMk contDiff_const))).add contDiff_const
    · simp [movedCircle, straighten, verticalShift, horizontalShift, bandShift, ellipsePoint]
      ext <;> simp [add_comm]
  · have hp : centredPuncture i = puncture i - (1, 0) := by
      fin_cases i <;> norm_num [centredPuncture, puncture]
    rw [movedCircle, straighten_centredPuncture, sub_add_cancel, hp]
    show straighten (1, 1) (ellipsePoint (puncture i) _ _ t - (1, 0)) = _
    congr 1
    simp [ellipsePoint]
    abel

/-! ### The outer loop -/

/-- The outer loop seen from the centre, with the exponential partly replaced by its tangent. -/
def flatOuter (s t : ℝ) : ℝ × ℝ :=
  let q := ellipsePoint (0 : ℝ × ℝ) (4, 0) (0, 4) t
  ((q.1 + 7 / 2 * ((1 - s) * exp q.2 + s * (1 + q.2)) - 3 / 2) / 2 - 1,
    (q.1 - 7 / 2 * ((1 - s) * exp q.2 + s * (1 + q.2)) + 3 / 2) / 2)

lemma isPlaneLoop_flatOuter {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop centredPlane (flatOuter s) := by
  set e := ellipsePoint (0 : ℝ × ℝ) (4, 0) (0, 4) with he
  have hc : ((4 : ℝ), (0 : ℝ)).1 * ((0 : ℝ), (4 : ℝ)).2 -
      ((4 : ℝ), (0 : ℝ)).2 * ((0 : ℝ), (4 : ℝ)).1 ≠ 0 := by norm_num
  set F : ℝ → ℝ := fun y => (1 - s) * exp y + s * (1 + y)
  have hF : ∀ y, HasDerivAt F ((1 - s) * exp y + s) y := fun y =>
    (((Real.hasDerivAt_exp y).const_mul (1 - s)).add
      (((hasDerivAt_id' y).const_add 1).const_mul s)).congr_deriv (by ring)
  have hpos : ∀ y, 0 < (1 - s) * exp y + s := fun y => by
    rcases hs.1.eq_or_lt with h | h
    · simp [← h, exp_pos]
    · nlinarith [exp_pos y, hs.2]
  have hFm : StrictMono F := strictMono_of_deriv_pos fun y => by rw [(hF y).deriv]; exact hpos y
  have hsm : ContDiff ℝ ∞ (flatOuter s) := by
    have := contDiff_ellipsePoint (0 : ℝ × ℝ) (4, 0) (0, 4)
    unfold flatOuter; fun_prop
  refine ⟨hsm, fun t => ?_, fun t => ?_, fun a b h => ?_, fun t h => ?_⟩
  · have hq := ellipsePoint_round (0 : ℝ × ℝ) 4 t
    rw [← he] at hq
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hq
    have key : (e t).1 ^ 2 ≤ 4 → F (e t).2 < 3 / 7 ∨ 1 < F (e t).2 := fun h4 => by
      rcases le_or_gt (e t).2 0 with hy | hy
      · refine .inl ?_
        have h3 : (e t).2 ≤ -3 := by nlinarith
        have hexp : exp (e t).2 ≤ 1 / 4 := by
          refine (exp_le_exp.2 h3).trans ?_
          rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
          linarith [add_one_le_exp (3 : ℝ)]
        simp only [F]
        nlinarith [mul_le_mul_of_nonneg_left hexp (sub_nonneg.2 hs.2), hs.1, hs.2]
      · refine .inr ?_
        have h3 : 3 ≤ (e t).2 := by nlinarith
        simp only [F]
        nlinarith [add_one_le_exp (e t).2, hs.1, hs.2]
    refine mem_centredPlane.2 ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp only [flatOuter, ← he, Prod.ext_iff] at h <;> obtain ⟨ha, hb⟩ := h <;>
      have h1 : (e t).1 ^ 2 ≤ 4 := by nlinarith
    all_goals
      rcases key h1 with hk | hk <;> simp only [F] at hk <;> linarith
  · simp only [flatOuter, periodic_ellipsePoint (0 : ℝ × ℝ) (4, 0) (0, 4) t]
  · simp only [flatOuter, ← he, Prod.ext_iff] at h
    refine ellipsePoint_injective hc a b (Prod.ext (show (e a).1 = (e b).1 by linarith [h.1, h.2])
      (hFm.injective (show F (e a).2 = F (e b).2 by simp only [F]; linarith [h.1, h.2])))
  · have hd := ((contDiff_ellipsePoint (0 : ℝ × ℝ) (4, 0) (0, 4)).differentiable (by simp)
      t).hasDerivAt
    rw [← he] at hd
    have d1 : HasDerivAt (fun x => (e x).1) (deriv e t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd
    have d2 := (hF (e t).2).comp t
      (show HasDerivAt (fun x => (e x).2) (deriv e t).2 t from
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd)
    have hD : HasDerivAt (flatOuter s)
        (((deriv e t).1 + 7 / 2 * (((1 - s) * exp (e t).2 + s) * (deriv e t).2)) / 2,
          ((deriv e t).1 - 7 / 2 * (((1 - s) * exp (e t).2 + s) * (deriv e t).2)) / 2) t :=
      ((((d1.add (d2.const_mul (7 / 2))).sub_const (3 / 2)).div_const 2).sub_const 1).prodMk
        (((d1.sub (d2.const_mul (7 / 2))).add_const (3 / 2)).div_const 2)
    rw [hD.deriv, Prod.mk_eq_zero] at h
    have hx : (deriv e t).1 = 0 := by linarith [h.1, h.2]
    have hy : ((1 - s) * exp (e t).2 + s) * (deriv e t).2 = 0 := by linarith [h.1, h.2]
    exact deriv_ellipsePoint_ne hc t
      (Prod.ext hx ((mul_eq_zero.1 hy).resolve_left (hpos _).ne'))

/-- The linear outer loop, partly replaced by the large circle. -/
def roundingOuter (s : ℝ) : ℝ → ℝ × ℝ :=
  ellipsePoint (0, -1 + s) (2 + 18 * s, 2 - 2 * s) (7 - 7 * s, -7 - 13 * s)

lemma isPlaneLoop_roundingOuter {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop centredPlane (roundingOuter s) := by
  obtain ⟨h0, h1⟩ := hs
  have hd : (2 + 18 * s) * (-7 - 13 * s) - (2 - 2 * s) * (7 - 7 * s) < 0 := by nlinarith
  refine isPlaneLoop_ellipse hd.ne fun t => ?_
  have key : ∀ a b : ℝ, (a * (-7 - 13 * s) - b * (7 - 7 * s)) ^ 2 +
      ((2 + 18 * s) * b - (2 - 2 * s) * a) ^ 2 <
      ((2 + 18 * s) * (-7 - 13 * s) - (2 - 2 * s) * (7 - 7 * s)) ^ 2 →
      roundingOuter s t ≠ (a, b + (-1 + s)) := fun a b hlt h => by
    have hsc := sin_sq_add_cos_sq (2 * π * t)
    simp only [roundingOuter, ellipsePoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      Prod.mk.injEq] at h
    obtain ⟨ha, hb⟩ := h
    refine hlt.ne ?_
    rw [show a = cos (2 * π * t) * (2 + 18 * s) + sin (2 * π * t) * (7 - 7 * s) by linarith,
      show b = cos (2 * π * t) * (2 - 2 * s) + sin (2 * π * t) * (-7 - 13 * s) by linarith]
    linear_combination
      ((2 + 18 * s) * (-7 - 13 * s) - (2 - 2 * s) * (7 - 7 * s)) ^ 2 * hsc
  have hp := mul_nonneg h0 (sub_nonneg.2 h1)
  refine mem_centredPlane.2 ⟨?_, ?_, ?_⟩
  · have := key (-2) (-s) (by nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (s - 1)])
    rwa [show -s + (-1 + s) = -1 by ring] at this
  · have := key 0 (-s) (by nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (s - 1)])
    rwa [show -s + (-1 + s) = -1 by ring] at this
  · have := key 0 (2 - s) (by nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (s - 1)])
    rwa [show 2 - s + (-1 + s) = 1 by ring] at this

lemma bigCircle_mem (t : ℝ) : ellipsePoint 0 (20, 0) (0, -20) t ∈ polarPlane := by
  have e : ((ellipsePoint (0 : ℝ × ℝ) (20, 0) (0, -20) t).1) ^ 2 +
      ((ellipsePoint (0 : ℝ × ℝ) (20, 0) (0, -20) t).2) ^ 2 = 400 := by
    simp [ellipsePoint]
    linear_combination 400 * sin_sq_add_cos_sq (2 * π * t)
  refine mem_polarPlane.2 ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [h] at e <;> norm_num at e

/-- The loop around all three points goes to a large circle. -/
theorem straightenHom_outerLoop :
    straightenHom R A (outerLoop.skein Skein.FourPuncturedSphere.orientation R A) =
      (isPlaneLoop_ellipse (W := polarPlane) (O := 0) (U := (20, 0)) (V := (0, -20))
        (by norm_num) bigCircle_mem).curve.skein (planeManifoldOrientation.restrict polarPlane)
          R A := by
  have h0 := isPlaneLoop_straighten (isPlaneLoop_flatOuter ⟨le_rfl, zero_le_one⟩)
  have h1 := isPlaneLoop_straighten (isPlaneLoop_flatOuter ⟨zero_le_one, le_rfl⟩)
  rw [straightenHom_skein _ h0 (congrArg range (funext fun t => ?_))]
  · have hflat : h0.curve.skein (planeManifoldOrientation.restrict polarPlane) R A =
        h1.curve.skein (planeManifoldOrientation.restrict polarPlane) R A := by
      refine skein_eq_of_planeFamily _ R A (fun s t => straighten (1, 1) (flatOuter s t))
        ((contDiff_straighten_apply _).comp ?_)
        (fun s hs => isPlaneLoop_straighten (isPlaneLoop_flatOuter hs)) rfl rfl
      have := contDiff_ellipsePoint (0 : ℝ × ℝ) (4, 0) (0, 4)
      have hq : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
          ellipsePoint (0 : ℝ × ℝ) (4, 0) (0, 4) x.2 := this.comp contDiff_snd
      unfold flatOuter; fun_prop
    refine hflat.trans (skein_eq_of_planeFamily _ R A
      (fun s t => straighten (1, 1) (roundingOuter s t))
      ((contDiff_straighten_apply _).comp ?_)
      (fun s hs => isPlaneLoop_straighten (isPlaneLoop_roundingOuter hs))
      (congrArg range (funext fun t => ?_)) (congrArg range (funext fun t => ?_)))
    · unfold roundingOuter ellipsePoint; fun_prop
    · show straighten (1, 1) (flatOuter 1 t) = _
      congr 1
      simp [flatOuter, roundingOuter, ellipsePoint]
      constructor <;> ring
    · show ellipsePoint 0 (20, 0) (0, -20) t = _
      have e : roundingOuter 1 t = ellipsePoint 0 (20, 0) (0, -20) t := by
        norm_num [roundingOuter, ellipsePoint]
      rw [e, straighten_of_far]
      all_goals
        have hq : ((ellipsePoint (0 : ℝ × ℝ) (20, 0) (0, -20) t).1) ^ 2 +
            ((ellipsePoint (0 : ℝ × ℝ) (20, 0) (0, -20) t).2) ^ 2 = 400 := by
          simp [ellipsePoint]
          linear_combination 400 * sin_sq_add_cos_sq (2 * π * t)
        generalize ellipsePoint (0 : ℝ × ℝ) (20, 0) (0, -20) t = q at hq
        by_contra! hcon
        obtain ⟨ca, cb, cc⟩ := hcon
        nlinarith
  · show straighten (1, 1) (halfPlanePoint _ - (1, 0)) = straighten (1, 1) (flatOuter 0 t)
    congr 1
    simp [halfPlanePoint, flatOuter]

end Canon.PretzelTwoThree

end

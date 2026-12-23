/-
The framed points of the changed pictures in the box and the bent cube.
-/
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.Skein.SLnCounit.InteriorBendStages
import Canon.Lemmas.Skein.SLnCounit.InteriorBox
import Canon.Lemmas.Skein.SLnCounit.InteriorPairPaths

/-!
# The changed pictures in the bent cube

In the box the changed pictures of the sink next to the source and of the positive braids are
curves framed along the first coordinate.  The bent cube contains all of them but the same far
parts of `2 n` level lines, and inside it they are the images of curves of the cube; near the
vertices the legs are cut at the same time.

## Main definitions

* `Skein.SLnCounit.boxPoint`, `Skein.SLnCounit.horseSolid`: coordinates and the bent cube.
* `Skein.SLnCounit.braidFrames`, `Skein.SLnCounit.pairFrames`, `Skein.SLnCounit.armFrames`: the
  pictures and the common far parts.

## Main results

* `Skein.SLnCounit.braidFrames_inter_horse`, `Skein.SLnCounit.braidFrames_diff_horse`: a braid.
* `Skein.SLnCounit.pairFrames_inter_horse`, `Skein.SLnCounit.pairFrames_diff_horse`: the sink
  next to the source.
* `Skein.SLnCounit.image_horseCubeMap_curveFigure`: curves of the cube pushed into the box.
-/

open Set Real Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-- The point of the box of the point of the plane `q` at the height `a`. -/
def boxPoint (r : ℝ) (q : ℝ × ℝ) (a : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * a, 1 / 2 + r * q.1, 1 / 4 + r * q.2)

/-- The bent cube in the box. -/
def horseSolid (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  horseCubeMap r '' Icc 0 1

/-- A point of the changed picture in the box. -/
theorem boxMap_ballCube_turnLift (r : ℝ) (q : ℝ × ℝ) (a : ℝ) :
    boxMap r (ballCube (turnLift q a)) = boxPoint r q a := by
  rw [boxMap_apply, ballCube_apply]
  simp only [boxPoint, turnLift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- A changed point in the ball. -/
theorem turnLift_mem_standardBall_iff (q : ℝ × ℝ) (a : ℝ) :
    turnLift q a ∈ standardBall ↔ (|q.1| ≤ 3 ∧ |q.2| ≤ 3) ∧ |a| ≤ 3 := by
  refine ⟨fun h => ⟨⟨?_, ?_⟩, ?_⟩, fun h k => ?_⟩
  · simpa [turnLift] using h 1
  · simpa [turnLift] using h 0
  · simpa [turnLift] using h 2
  · fin_cases k <;> simp [turnLift, h.1.1, h.1.2, h.2]

/-- Points of the box determine the points of the plane. -/
theorem boxPoint_injective {r : ℝ} (hr : r ≠ 0) {q q' : ℝ × ℝ} {a a' : ℝ}
    (h : boxPoint r q a = boxPoint r q' a') : q = q' ∧ a = a' := by
  simp only [boxPoint, Prod.mk.injEq, add_right_inj] at h
  exact ⟨Prod.ext (mul_left_cancel₀ hr h.2.1) (mul_left_cancel₀ hr h.2.2),
    mul_left_cancel₀ hr h.1⟩

/-- The bent cube at a point of the picture. -/
theorem horseCubeMap_horseCoord (r : ℝ) {a : ℝ} {q : ℝ × ℝ} (hq2 : |q.2| ≤ 1 / 4)
    (hq1 : |q.1| ≤ 51 / 20 + q.2) :
    horseCubeMap r (horseCoord flatProfile 0 a q) = boxPoint r q a := by
  obtain ⟨t0, t1⟩ := abs_le.1 hq2
  have hd : flatProfile.drop q.1 ≤ 51 / 20 + q.2 :=
    (flatProfile.drop_le q.1).trans (max_le (by linarith) hq1)
  have h : (bend flatProfile 0 q).2 ∈ Icc (-13 / 5 : ℝ) (3 / 5) := by
    constructor <;> simp only [bend] <;> linarith [flatProfile.drop_nonneg q.1]
  rw [horseCubeMap, horseMap_horseCoord h]
  simp only [horseCoord, boxPoint]
  refine Prod.ext ?_ rfl
  simp only
  ring

/-- The bent cube is in the box. -/
theorem horseSolid_subset_box {r : ℝ} (hr : 0 < r) : horseSolid r ⊆ box r := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hb, ht⟩ := horseMap_mem (q := x.2) ⟨⟨hx.1.2.1, hx.1.2.2⟩, hx.2.2.1, hx.2.2.2⟩
  rw [mem_box_iff hr]
  simp only [horseCubeMap, add_sub_cancel_left, abs_mul, abs_of_pos hr, mul_comm (3 : ℝ) r]
  refine ⟨?_, mul_le_mul_of_nonneg_left hb hr.le, mul_le_mul_of_nonneg_left ht hr.le⟩
  have h1 : 0 ≤ x.1 := hx.1.1
  have h2 : x.1 ≤ 1 := hx.2.1
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hr.le

/-- **Which points of the picture are in the bent cube.** -/
theorem boxPoint_mem_horseSolid_iff {r : ℝ} (hr : r ≠ 0) {a : ℝ} {q : ℝ × ℝ} (ha : |a| ≤ 3)
    (hq2 : |q.2| ≤ 1 / 4) : boxPoint r q a ∈ horseSolid r ↔ |q.1| ≤ 5 / 2 + q.2 := by
  obtain ⟨t0, t1⟩ := abs_le.1 hq2
  constructor
  · rintro ⟨x, hx, e⟩
    have hx2 : x.2.2 ∈ Icc (0 : ℝ) 1 := ⟨hx.1.2.2, hx.2.2.2⟩
    obtain ⟨e2, -⟩ := boxPoint_injective hr
      (show boxPoint r (horseMap x.2) (6 * x.1 - 3) = boxPoint r q a from e)
    have hb := bend_horseMap x.2 hx2
    rw [e2] at hb
    have h2 := congrArg Prod.snd hb
    simp only [bend] at h2
    by_cases h1 : 1 ≤ |q.1|
    · have hd : flatProfile.drop q.1 = |q.1| := by
        rcases le_abs.1 h1 with h | h
        · rw [(flatProfile.of_one_le _ h).2, abs_of_pos (by linarith)]
        · rw [(flatProfile.of_le_neg_one _ (by linarith)).2, abs_of_neg (by linarith)]
      linarith [hx2.1]
    · linarith
  · intro h
    refine ⟨horseCoord flatProfile 0 a q, ?_, horseCubeMap_horseCoord r hq2 (by linarith)⟩
    obtain ⟨s0, s1⟩ := abs_le.1 (flatProfile.abs_side_le q.1)
    have hd : flatProfile.drop q.1 ≤ 5 / 2 + q.2 :=
      (flatProfile.drop_le q.1).trans (max_le (by linarith) h)
    have hd0 := flatProfile.drop_nonneg q.1
    obtain ⟨a0, a1⟩ := abs_le.1 ha
    have hβ : |(1 + q.2 / 4) * flatProfile.side q.1| ≤ 9 / 8 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + q.2 / 4)]
      exact (mul_le_of_le_one_right (by linarith) (flatProfile.abs_side_le _)).trans (by linarith)
    obtain ⟨β0, β1⟩ := abs_le.1 hβ
    simp only [horseCoord, bend]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] <;> linarith

/-! ### Curves and their framed points -/

/-- The part of framed points in a set. -/
theorem framedSet_inter {K : Set ℝ} {c v ν : ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)} :
    framedSet K c v ν ∩ {z | z.1 ∈ S} = framedSet {t ∈ K | c t ∈ S} c v ν := by
  ext z
  constructor
  · rintro ⟨⟨t, ht, hp, hs⟩, hz⟩
    exact ⟨t, ⟨ht, hp ▸ hz⟩, hp, hs⟩
  · rintro ⟨t, ⟨ht, htS⟩, hp, hs⟩
    exact ⟨⟨t, ht, hp, hs⟩, show z.1 ∈ S from hp.symm ▸ htS⟩

/-- **A curve of the changed pictures in the box.** -/
theorem boxFrame_image_framedPoints {r : ℝ} (hr : 0 < r) {q : ℝ → ℝ × ℝ} {a : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (ha : ContDiff ℝ ∞ a) {K : Set ℝ} (hK : UniqueDiffOn ℝ K) :
    boxFrame r '' (framedPoints (WebPicture.spaceCurve fun t => turnLift (q t) (a t)) K ∩
        pairsOver standardBall) =
      framedSet {t ∈ K | turnLift (q t) (a t) ∈ standardBall}
        (fun t => boxPoint r (q t) (a t)) (deriv fun t => boxPoint r (q t) (a t))
        fun _ => (1, 0, 0) := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => turnLift (q t) (a t) with hγdef
  have hγ : Differentiable ℝ γ := by
    refine (contDiff_euclidean.2 fun k => ?_).differentiable (n := ∞) (by simp)
    fin_cases k
    exacts [hq.snd, hq.fst.neg, ha]
  have hP : ∀ t, HasDerivAt (fun t => boxPoint r (q t) (a t))
      ((6 * r) • ballCubeLin (deriv γ t)) t := fun t => by
    have h := (hasFDerivAt_boxMap r (ballCube (γ t))).comp_hasDerivAt t
      ((ballCubeLin.hasFDerivAt.comp_hasDerivAt t (hγ t).hasDerivAt).add_const
        ((1 : ℝ) / 2, (1 : ℝ) / 2, (1 : ℝ) / 2))
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (boxMap_ballCube_turnLift r _ _).symm)
  have hv : ∀ t ∈ K, curveVelocity (WebPicture.spaceCurve γ) K t = deriv γ t := fun t ht => by
    rw [← (hγ t).derivWithin (hK t ht), curveVelocity, mfderivWithin_eq_fderivWithin]
    rfl
  have hup : (6 * r) • ballCubeLin (EuclideanSpace.single (2 : Fin 3) 1) =
      r • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simp [ballCubeLin_apply]
    ring
  have hlin : ∀ (x y : EuclideanSpace ℝ (Fin 3)) (b c : ℝ),
      (6 * r) • ballCubeLin (b • x + c • y) =
        b • (6 * r) • ballCubeLin x + c • (6 * r) • ballCubeLin y := fun x y b c => by
    rw [map_add, map_smul, map_smul]
    module
  ext z
  constructor
  · rintro ⟨_, ⟨⟨t, ht, α, β, c, hα, hβ, rfl⟩, hball⟩, rfl⟩
    refine ⟨t, ⟨ht, hball⟩, boxMap_ballCube_turnLift r _ _, α, β * r, c, hα, by positivity,
      ?_, ?_⟩
    · simp only [boxFrame, hv t ht, (hP t).deriv]
      rw [smul_comm α, ← map_smul ballCubeLin]
      rfl
    · simp only [boxFrame, hv t ht, (hP t).deriv, WebPicture.spaceCurve]
      exact (hlin _ _ _ _).trans (by rw [hup]; module)
  · rintro ⟨t, ⟨ht, hball⟩, hp, α, β, c, hα, hβ, hv', hν⟩
    refine ⟨_, ⟨⟨t, ht, α, β / r, c, hα, div_pos hβ hr, rfl⟩, hball⟩, ?_⟩
    refine Prod.ext ((boxMap_ballCube_turnLift r _ _).trans hp.symm) (Prod.ext ?_ ?_)
    · simp only [boxFrame, hv t ht]
      rw [hv', (hP t).deriv, smul_comm α, ← map_smul ballCubeLin]
      rfl
    · simp only [boxFrame, hv t ht, WebPicture.spaceCurve]
      refine (hlin _ _ _ _).trans ?_
      rw [hν, (hP t).deriv, hup, smul_smul (β / r), div_mul_cancel₀ _ hr.ne']

/-- The derivative of the bent cube along the first coordinate. -/
theorem fderiv_horseCubeMap_along (r : ℝ) (x : ℝ × ℝ × ℝ) :
    fderiv ℝ (horseCubeMap r) x (1, 0, 0) = (6 * r) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have h := ((contDiff_horseCubeMap r).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
    ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  refine h.unique ?_
  have e : (fun s : ℝ => horseCubeMap r (x + s • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =
      fun s => horseCubeMap r x + s • ((6 * r) • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) := by
    funext s
    simp [horseCubeMap, Prod.mk_zero_zero]
    ring
  rw [HasLineDerivAt, e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    ((6 * r) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))).const_add (horseCubeMap r x)

/-- **A curve of the cube pushed into the box** with an increasing linear change of the
parameter. -/
theorem image_horseCubeMap_curveFigure {C : Type*} [CategoryTheory.Category C] {r : ℝ} (hr : 0 < r)
    {c P : ℝ → ℝ × ℝ × ℝ} {l h : ℝ} (hlh : l < h) (hc : Differentiable ℝ c)
    (hP : Differentiable ℝ P)
    (heq : ∀ s ∈ Icc (0 : ℝ) 1,
      horseCubeMap r ∘ c =ᶠ[𝓝 s] fun s => P ((1 - s) * l + s * h)) (X : C) :
    (fun z => (horseCubeMap r z.1, fderiv ℝ (horseCubeMap r) z.1 z.2.1,
        fderiv ℝ (horseCubeMap r) z.1 z.2.2.1, z.2.2.2)) ''
        (curveFigure c (fun _ => (1, 0, 0)) 1 X).1 =
      (fun z => (z.1, z.2.1, z.2.2, X)) ''
        framedSet (Icc l h) P (deriv P) fun _ => (1, 0, 0) := by
  set g := horseCubeMap r
  set τ : ℝ → ℝ := fun s => (1 - s) * l + s * h with hτ
  have hd : ∀ s ∈ Icc (0 : ℝ) 1,
      fderiv ℝ g (c s) (deriv c s) = (h - l) • deriv P (τ s) := by
    intro s hs
    have h1 :=
      ((contDiff_horseCubeMap r).differentiable (by simp) (c s)).hasFDerivAt.comp_hasDerivAt
      s (hc s).hasDerivAt
    have hτd : HasDerivAt τ (h - l) s := by
      have := ((hasDerivAt_id s).mul_const (h - l)).const_add l
      rw [one_mul] at this
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp only [hτ, id_eq]
      ring
    exact h1.unique (((hP (τ s)).hasDerivAt.scomp s hτd).congr_of_eventuallyEq (heq s hs))
  have hlin : ∀ (x : ℝ × ℝ × ℝ) (b e : ℝ) (w : ℝ × ℝ × ℝ),
      fderiv ℝ g x (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • w) =
        (b * (6 * r)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • fderiv ℝ g x w := fun x b e w => by
    rw [map_add, map_smul, map_smul, fderiv_horseCubeMap_along, smul_smul]
  have hh : 0 < h - l := sub_pos.2 hlh
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, α, hα, β, hβ, e, rfl⟩, rfl⟩
    refine ⟨(P (τ s), (α * (h - l)) • deriv P (τ s),
      (β * (6 * r)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (e * (h - l)) • deriv P (τ s)),
      ⟨τ s, ⟨?_, ?_⟩, rfl, α * (h - l), β * (6 * r), e * (h - l), mul_pos hα hh,
        by positivity, rfl, rfl⟩, ?_⟩
    · simp only [hτ]; nlinarith [hs.1, hs.2]
    · simp only [hτ]; nlinarith [hs.1, hs.2]
    · refine Prod.ext (heq s hs).self_of_nhds.symm (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        simp only [mul_one, map_smul, hlin, hd s hs, smul_smul]
  · rintro ⟨w, ⟨t, ht, hp, α, β, e, hα, hβ, hv, hν⟩, rfl⟩
    have hts : τ ((t - l) / (h - l)) = t := by
      simp only [hτ]
      field_simp [hh.ne']
      ring
    have hs : (t - l) / (h - l) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) hh.le, (div_le_one hh).2 (by linarith [ht.2])⟩
    refine ⟨_, ⟨(t - l) / (h - l), hs, α / (h - l), div_pos hα hh, β / (6 * r),
      by positivity, e / (h - l), rfl⟩, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (heq _ hs).self_of_nhds.trans (by rw [hp]; exact congrArg P hts)
    · simp only [mul_one, map_smul, hd _ hs, hts, smul_smul, div_mul_cancel₀ _ hh.ne', hv]
    · simp only [hlin, hd _ hs, hts, smul_smul, div_mul_cancel₀ _ hh.ne',
        div_mul_cancel₀ _ (show (6 * r) ≠ 0 by positivity), hν]

/-! ### The pictures -/

variable (n : ℕ)

/-- A strand of a changed braid in the box. -/
def braidBox (r : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : ℝ) : ℝ × ℝ × ℝ :=
  boxPoint r (twistPlane 1 (braidPoint n σ i b)) (braidLift n i b)

/-- The changed picture of a braid in the box. -/
def braidFrames (r : ℝ) (σ : Equiv.Perm (Fin n)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  ⋃ i, framedSet (Icc (-3) 3) (braidBox n r σ i) (deriv (braidBox n r σ i)) fun _ => (1, 0, 0)

/-- A leg of the changed sink next to the source in the box. -/
def pairBox (r : ℝ) (right : Bool) (i : Fin n) (b : ℝ) : ℝ × ℝ × ℝ :=
  boxPoint r (pairPath n right i b) 0

/-- The times of the legs on one side, in the ball. -/
def pairDomain (right : Bool) : Set ℝ :=
  if right then Icc (1 / 2) 3 else Icc (-3) (-1 / 2)

/-- The changed picture of the sink next to the source in the box. -/
def pairFrames (r : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  ⋃ right, ⋃ i, framedSet (pairDomain right) (pairBox n r right i)
    (deriv (pairBox n r right i)) fun _ => (1, 0, 0)

/-- The far parts of the level lines outside the bent cube. -/
def armFrames (r : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  ⋃ i, framedSet (Ico (-3) (-(5 / 2 + farPos n i)) ∪ Ioc (5 / 2 + farPos n i) 3)
    (fun b => boxPoint r (b, farPos n i) 0) (deriv fun b => boxPoint r (b, farPos n i) 0)
    fun _ => (1, 0, 0)

/-- The strands of a braid are smooth. -/
theorem contDiff_braidBox (r : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ContDiff ℝ ∞ (fun b => twistPlane 1 (braidPoint n σ i b)) ∧
      ContDiff ℝ ∞ (braidLift n i) ∧ ContDiff ℝ ∞ (braidBox n r σ i) := by
  have h1 : ContDiff ℝ ∞ fun b => twistPlane 1 (braidPoint n σ i b) :=
    contDiff_twistPlane contDiff_const (contDiff_id.prodMk ((contDiff_stretch n).mul
      (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const _))))))
  have h2 : ContDiff ℝ ∞ (braidLift n i) :=
    contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_id.mul contDiff_id)))
  exact ⟨h1, h2, (contDiff_const.add (contDiff_const.mul h2)).prodMk
    ((contDiff_const.add (contDiff_const.mul h1.fst)).prodMk
      (contDiff_const.add (contDiff_const.mul h1.snd)))⟩

/-- The legs are smooth. -/
theorem contDiff_pairBox (r : ℝ) (right : Bool) (i : Fin n) :
    ContDiff ℝ ∞ (pairPath n right i) ∧ ContDiff ℝ ∞ (pairBox n r right i) := by
  have h1 : ContDiff ℝ ∞ (pairPath n right i) := by
    refine contDiff_twistPlane contDiff_const (contDiff_id.prodMk ((contDiff_stretch n).mul
      (contDiff_const.mul ?_)))
    cases right
    · exact contDiff_const.sub ((contDiff_const.sub (contDiff_const.sub contDiff_id)).mul
        (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.sub contDiff_id))))
    · exact contDiff_const.sub ((contDiff_const.sub (contDiff_id.sub contDiff_const)).mul
        (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.sub contDiff_const))))
  exact ⟨h1, (contDiff_const.add (contDiff_const.mul contDiff_const)).prodMk
    ((contDiff_const.add (contDiff_const.mul h1.fst)).prodMk
      (contDiff_const.add (contDiff_const.mul h1.snd)))⟩

variable {n}

/-- A point close to the axis stays so under the twists. -/
theorem twistPlane_small (b : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 4) :
    |(twistPlane 1 (b, y)).2| ≤ 1 / 4 ∧
      (|b| ≤ 2 → |(twistPlane 1 (b, y)).1| ≤ 2) ∧ (1 ≤ |b| → twistPlane 1 (b, y) = (b, y)) := by
  have hs : squashScale < 1 / 100 := scaleBelow_lt (by norm_num)
  have hid : 1 ≤ |b| → twistPlane 1 (b, y) = (b, y) := fun h => by
    refine twistPlane_of_ge _ ?_ ?_ <;> rcases le_abs.1 h with h | h <;> nlinarith [sq_nonneg y]
  refine ⟨?_, fun h => ?_, hid⟩
  · rcases twistPlane_eq_or 1 (b, y) with h | h
    · rw [h]; exact hy
    · exact h.2.trans (by norm_num)
  · rcases twistPlane_eq_or 1 (b, y) with h' | h'
    · rw [h']; exact h
    · exact h'.1.trans (by norm_num)

/-- The places of a strand of a braid. -/
theorem braidPoint_facts (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : ℝ) :
    |(braidPoint n σ i b).2| ≤ 1 / 4 ∧ |braidLift n i b| ≤ 1 ∧
      (1 ≤ |b| → (braidPoint n σ i b).2 = farPos n (if 0 < b then σ i else i) ∧
        braidLift n i b = 0) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · obtain ⟨h0, h1⟩ := stretch_mem n i.pos b
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_strandPos_le_one i)
    obtain ⟨c0, c1⟩ := abs_le.1 (abs_strandPos_le_one (σ i))
    have s0 := smoothTransition.nonneg ((b + 1) / 2)
    have s1 := smoothTransition.le_one ((b + 1) / 2)
    simp only [braidPoint, abs_mul, abs_of_pos h0]
    exact (mul_le_of_le_one_right h0.le (abs_le.2 ⟨by nlinarith, by nlinarith⟩)).trans h1
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    rw [braidLift, abs_of_nonneg (mul_nonneg (by positivity)
      (show 0 ≤ hill b from smoothTransition.nonneg _))]
    exact mul_le_one₀ ((div_le_one hn).2 hi) (smoothTransition.nonneg _) (smoothTransition.le_one _)
  · have hh : hill b = 0 :=
      smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self b])
    refine ⟨?_, by rw [braidLift, hh, mul_zero]⟩
    simp only [braidPoint, stretch_of_one_le_abs h, farPos]
    split_ifs with hb
    · rw [smoothTransition.one_of_one_le (by rw [abs_of_pos hb] at h; linarith)]
      ring
    · rw [smoothTransition.zero_of_nonpos (by rw [abs_of_nonpos (not_lt.1 hb)] at h; linarith)]
      ring

/-- A strand of a braid beyond `±1`. -/
theorem braidBox_far (r : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) {b : ℝ} (h : 1 ≤ |b|) :
    braidBox n r σ i b = boxPoint r (b, farPos n (if 0 < b then σ i else i)) 0 := by
  obtain ⟨h1, -, h3⟩ := braidPoint_facts σ i b
  obtain ⟨e1, e2⟩ := h3 h
  have hb : braidPoint n σ i b = (b, farPos n (if 0 < b then σ i else i)) :=
    Prod.ext rfl e1
  rw [braidBox, e2, hb, (twistPlane_small b (e1 ▸ h1)).2.2 h]

/-- The places of a leg. -/
theorem pairPath_facts (right : Bool) (i : Fin n) {b : ℝ} (hb : b ∈ pairDomain right) :
    |(pairPath n right i b).2| ≤ 1 / 4 ∧ (|b| ≤ 2 → |(pairPath n right i b).1| ≤ 2) ∧
      (3 / 2 ≤ |b| → pairPath n right i b = (b, farPos n i)) ∧
      untwistPlane 1 (pairPath n right i b) = (b, stretch n b *
        (WebPicture.strandPos n i * WebPicture.fan (if right then b - 1 / 2 else -1 / 2 - b))) := by
  have hu : 0 ≤ if right then b - 1 / 2 else -1 / 2 - b := by
    cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc]
      at hb ⊢ <;>
      linarith [hb.1, hb.2]
  obtain ⟨h0, h1⟩ := stretch_mem n i.pos b
  have hy : |stretch n b * (WebPicture.strandPos n i *
      WebPicture.fan (if right then b - 1 / 2 else -1 / 2 - b))| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos h0]
    exact (mul_le_of_le_one_right h0.le (abs_strandPos_mul_fan_le n i hu)).trans h1
  obtain ⟨e1, e2, e3⟩ := twistPlane_small b hy
  refine ⟨e1, e2, fun h => ?_, untwistPlane_twistPlane _ _⟩
  have hfan : WebPicture.fan (if right then b - 1 / 2 else -1 / 2 - b) = 1 := by
    have h1u : 1 ≤ if right then b - 1 / 2 else -1 / 2 - b := by
      cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc] at hb ⊢
      · rw [abs_of_nonpos (by linarith [hb.2])] at h; linarith
      · rw [abs_of_nonneg (by linarith [hb.1])] at h; linarith
    rw [WebPicture.fan, smoothTransition.zero_of_nonpos (sub_nonpos.2 h1u)]
    ring
  rw [pairPath, e3 (by linarith), hfan, stretch_of_one_le_abs (by linarith), mul_one, farPos]

/-- **A braid inside the bent cube.** -/
theorem braidFrames_inter_horse {r : ℝ} (hr : r ≠ 0) (σ : Equiv.Perm (Fin n)) :
    braidFrames n r σ ∩ {z | z.1 ∈ horseSolid r} =
      ⋃ i, framedSet (Icc (-(5 / 2 + farPos n i)) (5 / 2 + farPos n (σ i))) (braidBox n r σ i)
        (deriv (braidBox n r σ i)) fun _ => (1, 0, 0) := by
  rw [braidFrames, iUnion_inter]
  refine iUnion_congr fun i => ?_
  rw [framedSet_inter]
  congr 1
  ext b
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
  obtain ⟨c0, c1⟩ := abs_le.1 (abs_farPos_le n (σ i))
  obtain ⟨h1, h2, -⟩ := braidPoint_facts σ i b
  have hiff := boxPoint_mem_horseSolid_iff hr (h2.trans (by norm_num))
    (twistPlane_small b (y := (braidPoint n σ i b).2) h1).1
  change b ∈ Icc (-3 : ℝ) 3 ∧ braidBox n r σ i b ∈ horseSolid r ↔ _
  by_cases hb : |b| ≤ 2
  · obtain ⟨b0, b1⟩ := abs_le.1 hb
    refine ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨⟨by linarith, by linarith⟩, hiff.2 ?_⟩⟩
    linarith [(twistPlane_small b (y := (braidPoint n σ i b).2) h1).2.1 hb,
      (abs_le.1 (twistPlane_small b (y := (braidPoint n σ i b).2) h1).1).1]
  · rw [braidBox_far r σ i (by linarith [not_le.1 hb]),
      boxPoint_mem_horseSolid_iff hr (by norm_num)
        ((abs_farPos_le n _).trans (by norm_num))]
    simp only [mem_Icc]
    rcases lt_abs.1 (not_le.1 hb) with h | h
    · rw [if_pos (by linarith), abs_of_pos (show (0 : ℝ) < b by linarith)]
      constructor
      · rintro ⟨-, h'⟩; constructor <;> linarith
      · rintro ⟨-, h'⟩; exact ⟨⟨by linarith, by linarith⟩, h'⟩
    · rw [if_neg (by linarith), abs_of_neg (show b < 0 by linarith)]
      constructor
      · rintro ⟨-, h'⟩; constructor <;> linarith
      · rintro ⟨h', -⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- **A braid outside the bent cube** is the arms. -/
theorem braidFrames_diff_horse {r : ℝ} (hr : r ≠ 0) (σ : Equiv.Perm (Fin n)) :
    braidFrames n r σ ∩ {z | z.1 ∉ horseSolid r} = armFrames n r := by
  have hout : ∀ i b, b ∈ Icc (-3 : ℝ) 3 → (braidBox n r σ i b ∉ horseSolid r ↔
      b < -(5 / 2 + farPos n i) ∨ 5 / 2 + farPos n (σ i) < b) := by
    intro i b hb
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
    obtain ⟨c0, c1⟩ := abs_le.1 (abs_farPos_le n (σ i))
    obtain ⟨h1, h2, -⟩ := braidPoint_facts σ i b
    by_cases hb2 : |b| ≤ 2
    · obtain ⟨b0, b1⟩ := abs_le.1 hb2
      refine ⟨fun h => (h ((boxPoint_mem_horseSolid_iff hr (h2.trans (by norm_num))
        (twistPlane_small b (y := (braidPoint n σ i b).2) h1).1).2 ?_)).elim, fun h => ?_⟩
      · linarith [(twistPlane_small b (y := (braidPoint n σ i b).2) h1).2.1 hb2,
          (abs_le.1 (twistPlane_small b (y := (braidPoint n σ i b).2) h1).1).1]
      · rcases h with h | h <;> linarith
    · rw [braidBox_far r σ i (by linarith [not_le.1 hb2]),
        boxPoint_mem_horseSolid_iff hr (by norm_num) ((abs_farPos_le n _).trans (by norm_num))]
      rcases lt_abs.1 (not_le.1 hb2) with h | h
      · rw [if_pos (by linarith), abs_of_pos (show (0 : ℝ) < b by linarith), not_le]
        exact ⟨Or.inr, fun h' => h'.resolve_left (by linarith)⟩
      · rw [if_neg (by linarith), abs_of_neg (show b < 0 by linarith), not_le]
        exact ⟨fun h' => Or.inl (by linarith), fun h' => by
          rcases h' with h' | h' <;> linarith⟩
  have hnear : ∀ i (b : ℝ), 1 < |b| → braidBox n r σ i =ᶠ[𝓝 b]
      fun x => boxPoint r (x, farPos n (if 0 < b then σ i else i)) 0 := by
    intro i b hb
    rcases lt_abs.1 hb with h | h
    · filter_upwards [Ioi_mem_nhds h] with x hx
      rw [braidBox_far r σ i (le_abs.2 (Or.inl hx.le)), if_pos (by linarith [mem_Ioi.1 hx]),
        if_pos (by linarith)]
    · filter_upwards [Iio_mem_nhds (show b < -1 by linarith)] with x hx
      rw [braidBox_far r σ i (le_abs.2 (Or.inr (by linarith [mem_Iio.1 hx]))),
        if_neg (by linarith [mem_Iio.1 hx]), if_neg (by linarith)]
  ext z
  simp only [braidFrames, armFrames, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, b, hb, hp, hs⟩, hz⟩
    have hcase := (hout i b hb).1 (hp ▸ hz)
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
    obtain ⟨c0, c1⟩ := abs_le.1 (abs_farPos_le n (σ i))
    rcases hcase with h | h
    · have h1 : 1 < |b| := lt_abs.2 (Or.inr (by linarith))
      have e := hnear i b h1
      simp only [show ¬0 < b by linarith, if_false] at e
      exact ⟨i, b, Or.inl ⟨hb.1, h⟩, hp.trans e.self_of_nhds, e.deriv_eq ▸ hs⟩
    · have h1 : 1 < |b| := lt_abs.2 (Or.inl (by linarith))
      have e := hnear i b h1
      simp only [show 0 < b by linarith, if_true] at e
      exact ⟨σ i, b, Or.inr ⟨h, hb.2⟩, hp.trans e.self_of_nhds, e.deriv_eq ▸ hs⟩
  · rintro ⟨j, b, hb, hp, hs⟩
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n j)
    rcases hb with hb | hb
    · have h1 : 1 < |b| := lt_abs.2 (Or.inr (by linarith [hb.2]))
      have e := hnear j b h1
      simp only [show ¬0 < b by linarith [hb.2], if_false] at e
      have hI : b ∈ Icc (-3 : ℝ) 3 := ⟨hb.1, by linarith [hb.2]⟩
      refine ⟨⟨j, b, hI, hp.trans e.self_of_nhds.symm, e.deriv_eq.symm ▸ hs⟩, ?_⟩
      rw [hp, ← e.self_of_nhds]
      exact (hout j b hI).2 (Or.inl hb.2)
    · have h1 : 1 < |b| := lt_abs.2 (Or.inl (by linarith [hb.1]))
      have e := hnear (σ.symm j) b h1
      simp only [show 0 < b by linarith [hb.1], if_true, Equiv.apply_symm_apply] at e
      have hI : b ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hb.1], hb.2⟩
      refine ⟨⟨σ.symm j, b, hI, hp.trans e.self_of_nhds.symm, e.deriv_eq.symm ▸ hs⟩, ?_⟩
      rw [hp, ← e.self_of_nhds]
      exact (hout _ b hI).2 (Or.inr (by simpa using hb.1))

/-- Whether a point of a leg is outside the bent cube. -/
theorem pairBox_notMem_horseSolid_iff {r : ℝ} (hr : r ≠ 0) (right : Bool) (i : Fin n) {b : ℝ}
    (hb : b ∈ pairDomain right) :
    pairBox n r right i b ∉ horseSolid r ↔ 5 / 2 + farPos n i < |b| := by
  obtain ⟨h1, h2, h3, -⟩ := pairPath_facts right i hb
  obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
  rw [pairBox, boxPoint_mem_horseSolid_iff hr (by norm_num) h1, not_le]
  by_cases hb2 : |b| ≤ 2
  · constructor <;> intro h
    · linarith [h2 hb2, (abs_le.1 h1).1]
    · linarith
  · rw [h3 (by linarith [not_le.1 hb2])]

/-- **A point of a leg near its vertex** is on the ray of its slope. -/
theorem pairBox_ray (r : ℝ) (right : Bool) (i : Fin n) {u : ℝ} (hu : 2 * u ^ 2 ≤ twistScale) :
    pairBox n r right i (if right then 1 / 2 + u else -1 / 2 - u) =
      boxPoint r (pairCentre right) 0 +
        (r * u / 2 * spiderArm (spiderSlope n (pairIndex n right i))) •
        (0, Real.cos (spiderAngle (spiderSlope n (pairIndex n right i))),
          Real.sin (spiderAngle (spiderSlope n (pairIndex n right i)))) := by
  rw [pairBox, pairPath_ray n right i hu]
  simp only [boxPoint, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, mul_assoc,
    spiderArm_mul_cos, spiderArm_mul_sin]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [pairCentre] <;> ring

/-- **The cut points of the legs.** -/
theorem pairBox_cut_iff {r : ℝ} (hr : 0 < r) {η : ℝ} (hsmall : 8 * (η ^ 2 / r) ^ 2 ≤ twistScale)
    (right : Bool) (i : Fin n) {b : ℝ} (hb : b ∈ pairDomain right) :
    (∀ side k, ∀ s : ℝ, 0 ≤ s → s < η ^ 2 * spiderArm (spiderSlope n k) →
      pairBox n r right i b ≠ boxPoint r (pairCentre side) 0 +
        s • (0, Real.cos (spiderAngle (spiderSlope n k)),
          Real.sin (spiderAngle (spiderSlope n k)))) ↔
      2 * (η ^ 2 / r) ≤ if right then b - 1 / 2 else -1 / 2 - b := by
  set e := η ^ 2 / r with he
  have hre : r * e = η ^ 2 := by rw [he]; field_simp
  have hu0 : 0 ≤ if right then b - 1 / 2 else -1 / 2 - b := by
    cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc]
      at hb ⊢ <;>
      linarith [hb.1, hb.2]
  constructor
  · intro h
    by_contra hlt
    set u := if right then b - 1 / 2 else -1 / 2 - b with hu
    have hb' : b = if right then 1 / 2 + u else -1 / 2 - u := by
      cases right <;> simp [hu]
    have hlt' : u < 2 * e := not_le.1 hlt
    refine h right (pairIndex n right i)
      (r * u / 2 * spiderArm (spiderSlope n (pairIndex n right i)))
      (mul_nonneg (by positivity) (spiderArm_pos _).le) ?_ ?_
    · refine mul_lt_mul_of_pos_right ?_ (spiderArm_pos _)
      nlinarith
    · rw [hb']
      exact pairBox_ray r right i (by nlinarith)
  · intro h side k s hs hlt heq
    have harm := spiderArm_pos (spiderSlope n k)
    set j : Fin n := if side then k else k.rev
    have hj : pairIndex n side j = k := by cases side <;> simp [pairIndex, j]
    set u := 2 * s / (r * spiderArm (spiderSlope n k)) with hu
    have hu1 : u < 2 * e := by
      rw [hu, div_lt_iff₀ (by positivity)]
      nlinarith
    have hu2 : 0 ≤ u := by positivity
    have hsu : r * u / 2 * spiderArm (spiderSlope n k) = s := by
      rw [hu]; field_simp
    have hu3 : 2 * u ^ 2 ≤ twistScale := by nlinarith
    have e1 := pairBox_ray r side j hu3
    rw [hj, hsu, ← heq] at e1
    have hdom : (if side then 1 / 2 + u else -1 / 2 - u) ∈ pairDomain side := by
      have hts : twistScale < 1 / 100 :=
        (scaleBelow_lt squashScale_pos).trans (scaleBelow_lt (by norm_num))
      cases side <;> simp [pairDomain] <;> constructor <;> nlinarith
    have e2 := congrArg (untwistPlane 1) (boxPoint_injective hr.ne' e1).1
    rw [(pairPath_facts side j hdom).2.2.2, (pairPath_facts right i hb).2.2.2] at e2
    have e3 := congrArg Prod.fst e2
    simp only at e3
    cases side <;> cases right <;>
      simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc] at hb h e3 hdom <;>
      linarith [hb.1, hb.2, hdom.1, hdom.2]

/-- **The cut sink next to the source inside the bent cube.** -/
theorem pairFrames_inter_horse {r : ℝ} (hr : 0 < r) {η : ℝ}
    (hsmall : 8 * (η ^ 2 / r) ^ 2 ≤ twistScale) :
    {z ∈ pairFrames n r | (∀ side k, ∀ s : ℝ, 0 ≤ s → s < η ^ 2 * spiderArm (spiderSlope n k) →
        z.1 ≠ boxPoint r (pairCentre side) 0 +
          s • (0, Real.cos (spiderAngle (spiderSlope n k)),
            Real.sin (spiderAngle (spiderSlope n k)))) ∧ z.1 ∈ horseSolid r} =
      ⋃ right, ⋃ i, framedSet
        (Icc (pairTime n right i (η ^ 2 / r) 0) (pairTime n right i (η ^ 2 / r) 1))
        (pairBox n r right i) (deriv (pairBox n r right i)) fun _ => (1, 0, 0) := by
  have hts : twistScale < 1 / 100 :=
    (scaleBelow_lt squashScale_pos).trans (scaleBelow_lt (by norm_num))
  have he : 0 ≤ η ^ 2 / r := by positivity
  have he' : η ^ 2 / r < 1 / 10 := by nlinarith
  have key : ∀ right i b, (b ∈ pairDomain right ∧
      2 * (η ^ 2 / r) ≤ (if right then b - 1 / 2 else -1 / 2 - b) ∧ |b| ≤ 5 / 2 + farPos n i) ↔
      b ∈ Icc (pairTime n right i (η ^ 2 / r) 0) (pairTime n right i (η ^ 2 / r) 1) := by
    intro right i b
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
    cases right <;>
      simp only [pairDomain, pairTime, Bool.false_eq_true, if_false, if_true, mem_Icc, abs_le] <;>
      constructor
    all_goals intro h
    · constructor <;> linarith [h.1.1, h.2.1, h.2.2.1]
    · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]
    · constructor <;> linarith [h.1.2, h.2.1, h.2.2.2]
    · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2]
  ext z
  simp only [pairFrames, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨right, i, b, hb, hp, hs⟩, hcut, hH⟩
    refine ⟨right, i, b, (key right i b).1 ⟨hb, ?_, ?_⟩, hp, hs⟩
    · exact (pairBox_cut_iff hr hsmall right i hb).1 fun side k s h0 h1 => hp ▸ hcut side k s h0 h1
    · exact not_lt.1 fun h => (pairBox_notMem_horseSolid_iff hr.ne' right i hb).2 h (hp ▸ hH)
  · rintro ⟨right, i, b, hb, hp, hs⟩
    obtain ⟨hb1, hb2, hb3⟩ := (key right i b).2 hb
    refine ⟨⟨right, i, b, hb1, hp, hs⟩, fun side k s h0 h1 => hp.symm ▸
      (pairBox_cut_iff hr hsmall right i hb1).2 hb2 side k s h0 h1, ?_⟩
    rw [hp]
    exact not_not.1 fun h => ((pairBox_notMem_horseSolid_iff hr.ne' right i hb1).1 h).not_ge hb3

/-- **The sink next to the source outside the bent cube** is the arms, none of them cut. -/
theorem pairFrames_diff_horse {r : ℝ} (hr : 0 < r) {η : ℝ}
    (hsmall : 8 * (η ^ 2 / r) ^ 2 ≤ twistScale) :
    {z ∈ pairFrames n r | (∀ side k, ∀ s : ℝ, 0 ≤ s → s < η ^ 2 * spiderArm (spiderSlope n k) →
        z.1 ≠ boxPoint r (pairCentre side) 0 +
          s • (0, Real.cos (spiderAngle (spiderSlope n k)),
            Real.sin (spiderAngle (spiderSlope n k)))) ∧ z.1 ∉ horseSolid r} =
      armFrames n r := by
  have hts : twistScale < 1 / 100 :=
    (scaleBelow_lt squashScale_pos).trans (scaleBelow_lt (by norm_num))
  have he' : η ^ 2 / r < 1 / 10 := by
    have : 0 ≤ η ^ 2 / r := by positivity
    nlinarith
  have hnear : ∀ right i (b : ℝ), b ∈ pairDomain right → 2 < |b| →
      pairBox n r right i =ᶠ[𝓝 b] fun x => boxPoint r (x, farPos n i) 0 := by
    intro right i b hb h2
    have hfar : ∀ x : ℝ, (if right then 2 < x else x < -2) →
        pairBox n r right i x = boxPoint r (x, farPos n i) 0 := by
      intro x hx
      have hfan : WebPicture.fan (if right then x - 1 / 2 else -1 / 2 - x) = 1 := by
        have hu : 1 ≤ if right then x - 1 / 2 else -1 / 2 - x := by
          cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hx ⊢ <;> linarith
        rw [WebPicture.fan, smoothTransition.zero_of_nonpos (sub_nonpos.2 hu)]
        ring
      have h1 : 1 ≤ |x| := by
        cases right <;> simp only [Bool.false_eq_true, if_false, if_true] at hx
        · exact le_abs.2 (Or.inr (by linarith))
        · exact le_abs.2 (Or.inl (by linarith))
      have hy : |farPos n i| ≤ 1 / 4 := (abs_farPos_le n i).trans (by norm_num)
      rw [pairBox, pairPath, hfan, mul_one, stretch_of_one_le_abs h1, ← farPos,
        (twistPlane_small x hy).2.2 h1]
    cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc] at hb
    · filter_upwards [Iio_mem_nhds (show b < -2 by
        rw [abs_of_nonpos (by linarith [hb.2])] at h2; linarith)] with x hx
      exact hfar x (by simpa using hx)
    · filter_upwards [Ioi_mem_nhds (show 2 < b by
        rw [abs_of_nonneg (by linarith [hb.1])] at h2; linarith)] with x hx
      exact hfar x (by simpa using hx)
  ext z
  simp only [pairFrames, armFrames, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨right, i, b, hb, hp, hs⟩, -, hH⟩
    have hout := (pairBox_notMem_horseSolid_iff hr.ne' right i hb).1 (hp ▸ hH)
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
    have e := hnear right i b hb (by linarith)
    refine ⟨i, b, ?_, hp.trans e.self_of_nhds, e.deriv_eq ▸ hs⟩
    cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc] at hb
    · rw [abs_of_nonpos (by linarith [hb.2])] at hout
      exact Or.inl ⟨hb.1, by linarith⟩
    · rw [abs_of_nonneg (by linarith [hb.1])] at hout
      exact Or.inr ⟨hout, hb.2⟩
  · rintro ⟨i, b, hb, hp, hs⟩
    obtain ⟨a0, a1⟩ := abs_le.1 (abs_farPos_le n i)
    obtain ⟨right, hbd, habs⟩ : ∃ right, b ∈ pairDomain right ∧ 5 / 2 + farPos n i < |b| := by
      rcases hb with hb | hb
      · exact ⟨false, ⟨hb.1, by linarith [hb.2]⟩, lt_abs.2 (Or.inr (by linarith [hb.2]))⟩
      · exact ⟨true, ⟨by linarith [hb.1], hb.2⟩, lt_abs.2 (Or.inl hb.1)⟩
    have e := hnear right i b hbd (by linarith)
    refine ⟨⟨right, i, b, hbd, hp.trans e.self_of_nhds.symm, e.deriv_eq.symm ▸ hs⟩, ?_, ?_⟩
    · rw [hp, ← e.self_of_nhds]
      refine (pairBox_cut_iff hr hsmall right i hbd).2 ?_
      cases right <;> simp only [pairDomain, Bool.false_eq_true, if_false, if_true, mem_Icc]
        at hbd ⊢
      · rw [abs_of_nonpos (by linarith [hbd.2])] at habs; linarith
      · rw [abs_of_nonneg (by linarith [hbd.1])] at habs; linarith
    · rw [hp, ← e.self_of_nhds]
      exact (pairBox_notMem_horseSolid_iff hr.ne' right i hbd).2 habs

end Skein.SLnCounit

end

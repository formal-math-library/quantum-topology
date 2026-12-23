import Canon.Other.Proofs.Lemmas.Knot.PlaneLifts
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Family
import Canon.Other.Proofs.Skein.IntervalBundle

/-!
# Signed coordinates of the fibres of an oriented interval bundle

Over the domain of a trivialisation the fibres of an interval bundle have a coordinate with
values in `(-1, 1)`. In an oriented bundle over a surface it is given the sign that makes, with
the plane chart at a chosen point, positively oriented coordinates; along each fibre the sign is
constant and any two signed coordinates increase together.
-/

noncomputable section

open Set Filter Module
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

variable (I J) in
/-- A coordinate, with values in `(-1, 1)`, of the fibres of `p` over an open set, with the
inverse map. -/
structure FibreCoordinate (p : M → F) where
  /-- The set over which the coordinate is defined. -/
  domain : Set F
  /-- The coordinate. -/
  coord : M → ℝ
  /-- The point over a point of the domain with a given coordinate. -/
  lift : F → ℝ → M
  isOpen_domain : IsOpen domain
  coord_mem : ∀ y, p y ∈ domain → coord y ∈ Ioo (-1 : ℝ) 1
  proj_lift : ∀ x ∈ domain, ∀ v ∈ Ioo (-1 : ℝ) 1, p (lift x v) = x
  coord_lift : ∀ x ∈ domain, ∀ v ∈ Ioo (-1 : ℝ) 1, coord (lift x v) = v
  lift_coord : ∀ y, p y ∈ domain → lift (p y) (coord y) = y
  contMDiffOn_coord : ContMDiffOn J 𝓘(ℝ) ∞ coord (p ⁻¹' domain)
  contMDiffOn_lift : ContMDiffOn (I.prod 𝓘(ℝ)) J ∞ (fun z : F × ℝ => lift z.1 z.2)
    (domain ×ˢ Ioo (-1 : ℝ) 1)

/-- Over a neighbourhood of each point an interval bundle has a fibre coordinate. -/
theorem IsIntervalBundleWithZeroSection.exists_fibreCoordinate {p : M → F} {s : F → M}
    (hp : IsIntervalBundleWithZeroSection I J p s) (b : F) :
    ∃ c : FibreCoordinate I J p, b ∈ c.domain := by
  classical
  obtain ⟨hp, -, hps, htriv⟩ := hp
  obtain ⟨U, e, hb, hep, -⟩ := htriv b
  let u : ℝ → openUnitInterval := fun v =>
    if hv : v ∈ Ioo (-1 : ℝ) 1 then
      ⟨(v + 1) / 2, by constructor <;> linarith [hv.1, hv.2]⟩
    else middleHeight
  refine ⟨⟨U, fun y => if h : p y ∈ U then 2 * ((e ⟨y, h⟩).2 : ℝ) - 1 else 0,
    fun x v => if h : x ∈ U then (e.symm (⟨x, h⟩, u v)).1 else s x,
    U.isOpen, fun y h => ?_, fun x hx v hv => ?_, fun x hx v hv => ?_, fun y h => ?_, ?_, ?_⟩, hb⟩
  · have hy : p y ∈ U := h
    have h1 := (e ⟨y, hy⟩).2.2.1
    have h2 := (e ⟨y, hy⟩).2.2.2
    simp only [dif_pos hy]
    constructor <;> linarith
  · simp only [dif_pos (show x ∈ U from hx)]
    rw [← hep, e.apply_symm_apply]
  · simp only [dif_pos (show x ∈ U from hx)]
    have hm : p (e.symm (⟨x, hx⟩, u v)).1 ∈ U := (e.symm (⟨x, hx⟩, u v)).2
    rw [dif_pos hm, Subtype.coe_eta, e.apply_symm_apply]
    simp only [u, dif_pos hv]
    ring
  · have hy : p y ∈ U := h
    simp only [dif_pos hy]
    have hu : u (2 * ((e ⟨y, hy⟩).2 : ℝ) - 1) = (e ⟨y, hy⟩).2 := by
      have h1 := (e ⟨y, hy⟩).2.2.1
      have h2 := (e ⟨y, hy⟩).2.2.2
      simp only [u]
      rw [dif_pos ⟨by linarith, by linarith⟩]
      ext
      simp
    rw [hu, show (⟨p y, hy⟩ : U) = (e ⟨y, hy⟩).1 from Subtype.ext (hep ⟨y, hy⟩).symm,
      Prod.mk.eta, e.symm_apply_apply]
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contMDiffAt_subtype_iff
      (U := ⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩) (x := ⟨y, hy⟩)).1 ?_
    have h1 : ContMDiff J 𝓘(ℝ) ∞
        fun z : (⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩ : TopologicalSpace.Opens M) =>
          2 * ((e z).2 : ℝ) - 1 :=
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp
        (contMDiff_subtype_val.comp (contMDiff_snd.comp e.contMDiff))
    exact h1.contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun z => dif_pos (show p z.1 ∈ U from z.2))
  · intro z hz
    refine ContMDiffAt.contMDiffWithinAt ?_
    have ho : IsOpen ((U : Set F) ×ˢ Ioo (-1 : ℝ) 1) := U.isOpen.prod isOpen_Ioo
    refine (contMDiffAt_subtype_iff
      (U := ⟨(U : Set F) ×ˢ Ioo (-1 : ℝ) 1, ho⟩) (x := ⟨z, hz⟩)).1 ?_
    have h1 : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
        fun w : (⟨(U : Set F) ×ˢ Ioo (-1 : ℝ) 1, ho⟩ : TopologicalSpace.Opens (F × ℝ)) =>
          ((⟨w.1.1, w.2.1⟩ : U), u w.1.2) := by
      refine ((ContMDiff.subtypeVal_comp_iff _ _).1
        (contMDiff_fst.comp contMDiff_subtype_val)).prodMk ?_
      refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
      have hu : ContDiff ℝ ∞ fun v : ℝ => (id v + 1) / 2 :=
        (contDiff_id.add contDiff_const).div_const 2
      refine (hu.contMDiff.comp
        (contMDiff_snd.comp contMDiff_subtype_val)).congr fun w => ?_
      show ((u w.1.2 : openUnitInterval) : ℝ) = (id w.1.2 + 1) / 2
      simp only [u]
      rw [dif_pos (show w.1.2 ∈ Ioo (-1 : ℝ) 1 from w.2.2)]
      rfl
    exact (contMDiff_subtype_val.comp (e.symm.contMDiff.comp h1)).contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun w => dif_pos (show w.1.1 ∈ U from w.2.1))

namespace FibreCoordinate

variable {p : M → F} (c : FibreCoordinate I J p)

/-- The coordinate is smooth at the points over its domain. -/
theorem contMDiffAt_coord (hp : Continuous p) {y : M} (hy : p y ∈ c.domain) :
    ContMDiffAt J 𝓘(ℝ) ∞ c.coord y :=
  c.contMDiffOn_coord.contMDiffAt ((c.isOpen_domain.preimage hp).mem_nhds hy)

/-- The inverse of the coordinate is smooth at interior parameters over the domain. -/
theorem contMDiffAt_lift {x : F} (hx : x ∈ c.domain) {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt (I.prod 𝓘(ℝ)) J ∞ (fun z : F × ℝ => c.lift z.1 z.2) (x, v) :=
  c.contMDiffOn_lift.contMDiffAt ((c.isOpen_domain.prod isOpen_Ioo).mem_nhds ⟨hx, hv⟩)

/-- The path along a fibre with the coordinate as parameter is smooth. -/
theorem contMDiffAt_lift_right {x : F} (hx : x ∈ c.domain) {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ) J ∞ (c.lift x) v :=
  (c.contMDiffAt_lift hx hv).comp v (f := fun w => (x, w))
    (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The projection and the coordinate separate tangent vectors over the domain. -/
theorem eq_zero_of_differential (hp : ContMDiff J I ∞ p) {y : M}
    (hy : p y ∈ c.domain) {z : E'} (h1 : differential J I p y z = 0)
    (h2 : differential J 𝓘(ℝ) c.coord y z = 0) : z = 0 := by
  have hd : MDifferentiableAt J (I.prod 𝓘(ℝ)) (fun w => (p w, c.coord w)) y :=
    (hp.mdifferentiableAt (by simp)).prodMk
      ((c.contMDiffAt_coord hp.continuous hy).mdifferentiableAt (by simp))
  have hl : MDifferentiableAt (I.prod 𝓘(ℝ)) J (fun w : F × ℝ => c.lift w.1 w.2)
      (p y, c.coord y) :=
    (c.contMDiffAt_lift hy (c.coord_mem y hy)).mdifferentiableAt (by simp)
  have he : (fun w : F × ℝ => c.lift w.1 w.2) ∘ (fun w => (p w, c.coord w)) =ᶠ[𝓝 y] id := by
    filter_upwards [(c.isOpen_domain.preimage hp.continuous).mem_nhds hy] with w hw
    exact c.lift_coord w hw
  have hc := mfderiv_comp y hl hd
  rw [he.mfderiv_eq, mfderiv_id, mfderiv_prodMk (hp.mdifferentiableAt (by simp))
    ((c.contMDiffAt_coord hp.continuous hy).mdifferentiableAt (by simp))] at hc
  have := congrArg (fun A : E' →L[ℝ] E' => A z) hc
  refine this.trans ?_
  show mfderiv (I.prod 𝓘(ℝ)) J (fun w : F × ℝ => c.lift w.1 w.2) (p y, c.coord y)
    ((differential J I p y z, differential J 𝓘(ℝ) c.coord y z) : E × ℝ) = 0
  rw [h1, h2]
  exact map_zero _

variable [FiniteDimensional ℝ E'] [IsManifold J 1 M] (o : ManifoldOrientation J M)
  (L : E ≃L[ℝ] ℝ × ℝ) (b : F)

/-- The chart at `b` below, followed by the fibre coordinate. -/
def coordMap (y : M) : (ℝ × ℝ) × ℝ := (surfaceCoord I L b (p y), c.coord y)

open Classical in
/-- The fibre coordinate with the sign that makes it, after the chart at `b`, positively
oriented. -/
def signed (y : M) : ℝ :=
  if PreservesOrientationAt o spaceOrientation (c.coordMap L b) y then c.coord y else -c.coord y

variable {o L b} [IsManifold I ∞ F] {y : M}

omit [FiniteDimensional ℝ E'] [IsManifold J 1 M] in
/-- The coordinates are smooth over the chart and the domain. -/
theorem contMDiffAt_coordMap (hp : ContMDiff J I ∞ p) (hy : p y ∈ c.domain)
    (hyb : p y ∈ (extChartAt I b).source) :
    ContMDiffAt J 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (c.coordMap L b) y := by
  rw [extChartAt_source] at hyb
  exact ((L.contDiff.contMDiff.contMDiffAt).comp y
    ((contMDiffAt_extChartAt' hyb).comp y hp.contMDiffAt)).prodMk_space
      (c.contMDiffAt_coord hp.continuous hy)

omit [FiniteDimensional ℝ E'] [IsManifold J 1 M] in
/-- The differential of the coordinates. -/
theorem differential_coordMap (hp : ContMDiff J I ∞ p) (hy : p y ∈ c.domain)
    (hyb : p y ∈ (extChartAt I b).source) (z : E') :
    differential J 𝓘(ℝ, (ℝ × ℝ) × ℝ) (c.coordMap L b) y z =
      (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y z),
        differential J 𝓘(ℝ) c.coord y z) := by
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (surfaceCoord I L b) (p y) := by
    rw [extChartAt_source] at hyb
    exact L.contDiff.contMDiff.contMDiffAt.comp (p y) (contMDiffAt_extChartAt' hyb)
  have h1 : MDifferentiableAt J 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b ∘ p) y :=
    (hs.comp y hp.contMDiffAt).mdifferentiableAt (by simp)
  have h2 := ((c.contMDiffAt_coord hp.continuous hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasMFDerivAt J 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun w => ((surfaceCoord I L b ∘ p) w, c.coord w)) y
      (ContinuousLinearMap.prod (mfderiv J 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b ∘ p) y)
        (mfderiv J 𝓘(ℝ) c.coord y)) :=
    ⟨h1.hasMFDerivAt.1.prodMk h2.1, h1.hasMFDerivAt.2.prodMk h2.2⟩
  refine (congrArg (fun A : E' →L[ℝ] (ℝ × ℝ) × ℝ => A z) h3.mfderiv).trans ?_
  refine Prod.ext ?_ rfl
  exact congrArg (fun A : E' →L[ℝ] ℝ × ℝ => A z)
    (mfderiv_comp y (hs.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp)))

omit [IsManifold J 1 M] in
/-- The differential of the coordinates is bijective. -/
theorem bijective_differential_coordMap (hp : ContMDiff J I ∞ p) (hM : finrank ℝ E' = 3)
    (hy : p y ∈ c.domain) (hyb : p y ∈ (extChartAt I b).source) :
    Function.Bijective (differential J 𝓘(ℝ, (ℝ × ℝ) × ℝ) (c.coordMap L b) y) := by
  have hL : ∀ v : E, differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) v = 0 → v = 0 :=
    fun v hv => by
      obtain ⟨Φ, hΦ⟩ := isInvertible_mfderiv_extChartAt hyb
      have he : mfderiv I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) v = L (Φ v) := by
        have hc : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I b) (p y) :=
          (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source I])).mdifferentiableAt
            (by simp)
        rw [show surfaceCoord I L b = L ∘ extChartAt I b from rfl,
          mfderiv_comp (p y) L.differentiableAt.mdifferentiableAt hc, mfderiv_eq_fderiv,
          L.fderiv, ← hΦ]
        rfl
      exact Φ.map_eq_zero_iff.1 (L.map_eq_zero_iff.1 (he.symm.trans hv))
  have hi : Function.Injective (differential J 𝓘(ℝ, (ℝ × ℝ) × ℝ) (c.coordMap L b) y) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [c.differential_coordMap hp hy hyb] at hz
    simp only [Prod.mk_eq_zero] at hz
    exact c.eq_zero_of_differential hp hy (hL _ hz.1) hz.2
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential J 𝓘(ℝ, (ℝ × ℝ) × ℝ) (c.coordMap L b) y).toLinearMap)
    (hM.trans finrank_space.symm)).1 hi⟩

/-- A frame at a point of the space, with vertical last vector, is positive for the opposite of
the standard orientation exactly when the product of the turn and the rise is negative. -/
theorem isPositiveFrame_neg_space (x u v : (ℝ × ℝ) × ℝ) (t : ℝ) :
    IsPositiveFrame (-(spaceOrientation.orient x))
        (fun k => ![u, v, ((0, 0), t)] (Fin.cast finrank_space k)) ↔
      Link.planeCross u.1 v.1 * t < 0 := by
  rw [spaceOrientation, ManifoldOrientation.ofVectorSpace, Basis.orientation,
    isPositiveFrame_neg_rayOfNeZero, Basis.det_reindex]
  have : (fun k => ![u, v, (((0 : ℝ), (0 : ℝ)), t)] (Fin.cast finrank_space k)) ∘
      (finCongr finrank_space.symm) = ![u, v, ((0, 0), t)] := by
    funext k
    simp [Fin.cast]
  rw [this, spaceBasis_det, Link.planeCross]
  constructor <;> intro h <;> linarith

/-- Near a point the signed coordinate is the coordinate up to a constant sign. -/
theorem eventually_signed (hp : ContMDiff J I ∞ p) (hM : finrank ℝ E' = 3)
    (hy : p y ∈ c.domain) (hyb : p y ∈ (extChartAt I b).source) :
    (PreservesOrientationAt o spaceOrientation (c.coordMap L b) y ∧
      c.signed o L b =ᶠ[𝓝 y] c.coord) ∨
    (PreservesOrientationAt o (-spaceOrientation) (c.coordMap L b) y ∧
      c.signed o L b =ᶠ[𝓝 y] fun w => -c.coord w) := by
  have hs : ContMDiffAt J 𝓘(ℝ, (ℝ × ℝ) × ℝ) 1 (c.coordMap L b) y :=
    (c.contMDiffAt_coordMap hp hy hyb).of_le (by simp)
  rcases preservesOrientationAt_or_neg (o := o) (o' := spaceOrientation)
    (c.bijective_differential_coordMap (L := L) hp hM hy hyb) with h | h
  · exact .inl ⟨h, (h.eventually hs).mono fun w hw => if_pos hw⟩
  · exact .inr ⟨h, (h.eventually hs).mono fun w hw => if_neg fun hw' => hw'.not_neg hw⟩

/-- The signed coordinate is smooth over the chart and the domain. -/
theorem contMDiffAt_signed (hp : ContMDiff J I ∞ p) (hM : finrank ℝ E' = 3)
    (hy : p y ∈ c.domain) (hyb : p y ∈ (extChartAt I b).source) :
    ContMDiffAt J 𝓘(ℝ) ∞ (c.signed o L b) y := by
  have hc := c.contMDiffAt_coord hp.continuous hy
  rcases c.eventually_signed (o := o) (L := L) hp hM hy hyb with ⟨-, h⟩ | ⟨-, h⟩
  · exact hc.congr_of_eventuallyEq h
  · exact (contDiff_neg.contMDiff.contMDiffAt.comp y hc).congr_of_eventuallyEq h

/-- The chart at `b` and the signed coordinate are positively oriented coordinates. -/
theorem positive_signed (hp : ContMDiff J I ∞ p) (hM : finrank ℝ E' = 3)
    (hy : p y ∈ c.domain) (hyb : p y ∈ (extChartAt I b).source) (za zb zc : E')
    (hzc : differential J I p y zc = 0) :
    IsPositiveFrame (o.orient y) (fun k => ![za, zb, zc] (Fin.cast hM k)) ↔
      0 < Link.planeCross
          (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y za))
          (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y zb)) *
        differential J 𝓘(ℝ) (c.signed o L b) y zc := by
  set A := differential J 𝓘(ℝ, (ℝ × ℝ) × ℝ) (c.coordMap L b) y with hA
  have hfr : ∀ h : finrank ℝ ((ℝ × ℝ) × ℝ) = finrank ℝ E',
      frameMap A.toLinearMap h (fun k => ![za, zb, zc] (Fin.cast hM k)) =
        fun k => ![A za, A zb, ((0, 0), differential J 𝓘(ℝ) c.coord y zc)]
          (Fin.cast finrank_space k) := fun h => by
    have hAc : A zc = ((0, 0), differential J 𝓘(ℝ) c.coord y zc) := by
      rw [hA, c.differential_coordMap hp hy hyb, hzc, map_zero, Prod.zero_eq_mk]
    funext k
    rw [frameMap, show Fin.cast hM (Fin.cast h k) = Fin.cast finrank_space k from rfl]
    generalize Fin.cast finrank_space k = i
    fin_cases i <;> simp [hAc]
  have e1 : ∀ z, (A z).1 =
      differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I L b) (p y) (differential J I p y z) :=
    fun z => by rw [hA, c.differential_coordMap hp hy hyb]
  rcases c.eventually_signed (o := o) (L := L) hp hM hy hyb with ⟨⟨h, hh⟩, he⟩ | ⟨⟨h, hh⟩, he⟩
  · rw [hh _, hfr, isPositiveFrame_space, e1, e1,
      show differential J 𝓘(ℝ) (c.signed o L b) y zc = differential J 𝓘(ℝ) c.coord y zc from
        congrArg (fun B : E' →L[ℝ] ℝ => B zc) he.mfderiv_eq]
  · rw [hh _, hfr, ManifoldOrientation.neg_orient, isPositiveFrame_neg_space, e1, e1,
      show differential J 𝓘(ℝ) (c.signed o L b) y zc = -differential J 𝓘(ℝ) c.coord y zc from ?_,
      mul_neg, neg_pos]
    exact congrArg (fun B : E' →L[ℝ] ℝ => B zc) (he.mfderiv_eq.trans
      ((((c.contMDiffAt_coord hp.continuous hy).mdifferentiableAt
        (by simp)).hasMFDerivAt.neg).mfderiv))

omit [IsManifold I ∞ F] in
/-- Signed coordinates take values in `(-1, 1)`. -/
theorem signed_mem (hy : p y ∈ c.domain) : c.signed o L b y ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := c.coord_mem y hy
  unfold signed
  split_ifs <;> constructor <;> linarith

/-- Over a point of the domain the signed coordinate is the coordinate up to one sign. -/
theorem exists_sign (hp : ContMDiff J I ∞ p) (hM : finrank ℝ E' = 3) {x : F}
    (hx : x ∈ c.domain) (hxb : x ∈ (extChartAt I b).source) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ w, p w = x → c.signed o L b w = σ * c.coord w := by
  set S := c.lift x '' Ioo (-1 : ℝ) 1
  have hS : IsPreconnected S := isPreconnected_Ioo.image _ fun v hv =>
    (c.contMDiffAt_lift_right hx hv).continuousAt.continuousWithinAt
  have hmem : ∀ w, p w = x → w ∈ S := fun w hw => by
    subst hw
    exact ⟨_, c.coord_mem w hx, c.lift_coord w hx⟩
  have hproj : ∀ w ∈ S, p w = x := by
    rintro _ ⟨v, hv, rfl⟩
    exact c.proj_lift x hx v hv
  by_cases h : ∃ w ∈ S, PreservesOrientationAt o spaceOrientation (c.coordMap L b) w
  · obtain ⟨w₀, hw₀, h₀⟩ := h
    refine ⟨1, .inl rfl, fun w hw => ?_⟩
    rw [one_mul]
    refine if_pos (h₀.of_isPreconnected hS (fun v hv => ?_) (fun v hv => ?_) hw₀ (hmem w hw))
    · exact (c.contMDiffAt_coordMap hp (by rw [hproj v hv]; exact hx)
        (by rw [hproj v hv]; exact hxb)).of_le (by simp)
    · exact c.bijective_differential_coordMap hp hM (by rw [hproj v hv]; exact hx)
        (by rw [hproj v hv]; exact hxb)
  · refine ⟨-1, .inr rfl, fun w hw => ?_⟩
    rw [neg_one_mul]
    exact if_neg fun h' => h ⟨w, hmem w hw, h'⟩

end FibreCoordinate

end Canon

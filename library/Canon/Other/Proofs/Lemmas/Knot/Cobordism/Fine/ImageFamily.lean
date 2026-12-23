import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# A moving link carried by a map of space-time

A diffeomorphism of space-time that keeps the times carries a moving link to one. Where the map
fixes the link at the time of an event and the points over the place of the event, the event is
kept.

## Main results

* `LinkCobordism.IsSliceFamily.image`;
* `CurveFamily.IsCuspAt.image`, `CurveFamily.IsTangencyAt.image`, `CurveFamily.IsTripleAt.image`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

namespace CurveFamily

variable (F : CurveFamily) (a b : ℝ)

/-- The point of space-time at a parameter of a moving link whose times run from `a` to `b`. -/
def spaceTimePoint (i : Fin F.numComponents) (q : ℝ × ℝ) : SpaceTime :=
  (!₂[(F.plane i q).1, (F.plane i q).2, F.height i q], a + q.1 * (b - a))

theorem contDiff_spaceTimePoint (i : Fin F.numComponents) :
    ContDiff ℝ ∞ (F.spaceTimePoint a b i) := by
  refine ContDiff.prodMk (contDiff_euclidean.2 fun j => ?_) (contDiff_const.add
    (contDiff_fst.mul contDiff_const))
  fin_cases j
  exacts [(F.contDiff_plane i).fst, (F.contDiff_plane i).snd, F.contDiff_height i]

theorem partialParam_spaceTimePoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents)
    (u : ℝ) :
    partialParam (F.spaceTimePoint a b i) (s, u) = (deriv ((F.link hs).curve i) u, 0) := by
  refine (hasDerivAt_param ((F.contDiff_spaceTimePoint a b i).differentiable (by simp) _)).unique ?_
  exact (((F.link hs).smooth i).differentiable (by simp) u).hasDerivAt.prodMk
    (hasDerivAt_const u (a + s * (b - a)))

theorem shadowPoint_spaceTimePoint (i : Fin F.numComponents) (q : ℝ × ℝ) :
    shadowPoint (F.spaceTimePoint a b i q) = F.plane i q := by
  simp [shadowPoint, spaceTimePoint]

variable {e : SpaceTime ≃ SpaceTime} (he : ContDiff ℝ ∞ e) (he' : Differentiable ℝ e.symm)
  (hsnd : ∀ p, (e p).2 = p.2)

/-- The moving link that a diffeomorphism keeping the times makes of one. -/
@[simps numComponents]
def image : CurveFamily where
  numComponents := F.numComponents
  plane i q := shadowPoint (e (F.spaceTimePoint a b i q))
  height i q := (e (F.spaceTimePoint a b i q)).1 2
  contDiff_plane i :=
    have h := contDiff_euclidean.1 (he.comp (F.contDiff_spaceTimePoint a b i)).fst
    (h 0).prodMk (h 1)
  contDiff_height i := contDiff_euclidean.1 (he.comp (F.contDiff_spaceTimePoint a b i)).fst 2
  periodic_plane i τ t := by simp [spaceTimePoint, F.periodic_plane, F.periodic_height]
  periodic_height i τ t := by simp [spaceTimePoint, F.periodic_plane, F.periodic_height]
  injective τ hτ i j s t h₁ h₂ := by
    have h : e (F.spaceTimePoint a b i (τ, s)) = e (F.spaceTimePoint a b j (τ, t)) := by
      refine Prod.ext (PiLp.ext fun k => ?_) (by rw [hsnd, hsnd]; rfl)
      fin_cases k
      exacts [congrArg Prod.fst h₁, congrArg Prod.snd h₁, h₂]
    exact (F.link hτ).eq_imp i j s t (congrArg Prod.fst (e.injective h))
  immersed τ hτ i t := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := h
    have hC := F.contDiff_spaceTimePoint a b i
    have hd := ((he.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_param (hC.differentiable (by simp) (τ, t))))
    rw [F.partialParam_spaceTimePoint a b hτ] at hd
    set V := fderiv ℝ e (F.spaceTimePoint a b i (τ, t)) (deriv ((F.link hτ).curve i) t, 0)
    have hfd : ∀ f : SpaceTime →L[ℝ] ℝ, HasDerivAt
        (fun u => f (e (F.spaceTimePoint a b i (τ, u)))) (f V) t := fun f =>
      f.hasFDerivAt.comp_hasDerivAt t hd
    have hx : ∀ k : Fin 3, V.1 k = 0 := fun k => by
      have hk := hfd ((EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ _ ℝ))
      have hp : ContDiff ℝ ∞ fun q => shadowPoint (e (F.spaceTimePoint a b i q)) :=
        have h := contDiff_euclidean.1 (he.comp hC).fst
        (h 0).prodMk (h 1)
      have hP := hasDerivAt_param (hp.differentiable (by simp) (τ, t))
      rw [h₁] at hP
      have hh : ContDiff ℝ ∞ fun q => (e (F.spaceTimePoint a b i q)).1 2 :=
        contDiff_euclidean.1 (he.comp hC).fst 2
      have hH := hasDerivAt_param (hh.differentiable (by simp) (τ, t))
      rw [h₂] at hH
      fin_cases k
      · exact hk.unique hP.fst
      · exact hk.unique hP.snd
      · exact hk.unique hH
    have hV : V = 0 := by
      refine Prod.ext (PiLp.ext hx) ((hfd (ContinuousLinearMap.snd ℝ _ ℝ)).unique ?_)
      exact (hasDerivAt_const t (a + τ * (b - a))).congr_of_eventuallyEq
        (Eventually.of_forall fun u => hsnd _)
    have h := EndFixed.fderiv_symm_fderiv (he.differentiable (by simp)) he'
      (F.spaceTimePoint a b i (τ, t)) (deriv ((F.link hτ).curve i) t, 0)
    rw [show fderiv ℝ e _ _ = V from rfl, hV, map_zero] at h
    exact (F.link hτ).deriv_ne_zero i t (congrArg Prod.fst h).symm

theorem image_curve {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) (u : ℝ) :
    ((F.image a b he he' hsnd).link hs).curve i u = (e (F.spaceTimePoint a b i (s, u))).1 := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [link, image, shadowPoint]

variable {a b} {τ₀ : ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
  (hfix : ∀ p : SpaceTime, p.2 = a + τ₀ * (b - a) ∨ shadowPoint p ∈ W → e p = p)

include hfix

theorem image_apply_eq {q : ℝ × ℝ} (i : Fin F.numComponents)
    (hq : q.1 = τ₀ ∨ F.plane i q ∈ W) :
    (F.image a b he he' hsnd).plane i q = F.plane i q ∧
      (F.image a b he he' hsnd).height i q = F.height i q := by
  have h : e (F.spaceTimePoint a b i q) = F.spaceTimePoint a b i q := hfix _
    (hq.imp (fun h => by simp [spaceTimePoint, h])
      fun h => by rwa [shadowPoint_spaceTimePoint])
  simp only [image, h, shadowPoint_spaceTimePoint]
  simp [spaceTimePoint]

theorem partialParam_image (i : Fin F.numComponents) (t : ℝ) :
    partialParam ((F.image a b he he' hsnd).plane i) (τ₀, t) =
      partialParam (F.plane i) (τ₀, t) := by
  refine ((F.image a b he he' hsnd).hasDerivAt_plane i τ₀ t).unique ?_
  simpa only [(F.image_apply_eq he he' hsnd hfix i (q := (τ₀, _)) (Or.inl rfl)).1] using
    F.hasDerivAt_plane i τ₀ t

theorem isMeeting_image (p q : Fin F.numComponents × ℝ) :
    (F.image a b he he' hsnd).IsMeeting τ₀ p q ↔ F.IsMeeting τ₀ p q := by
  simp only [IsMeeting, (F.image_apply_eq he he' hsnd hfix _ (q := (τ₀, _)) (Or.inl rfl)).1]
  rfl

theorem cross_image (p q : Fin F.numComponents × ℝ) :
    (F.image a b he he' hsnd).cross τ₀ p q = F.cross τ₀ p q := by
  simp only [cross, F.partialParam_image he he' hsnd hfix]

theorem hasNoTriple_image (h : F.HasNoTriple τ₀) : (F.image a b he he' hsnd).HasNoTriple τ₀ :=
  fun p q r h₁ h₂ => h p q r ((F.isMeeting_image he he' hsnd hfix p q).1 h₁)
    ((F.isMeeting_image he he' hsnd hfix p r).1 h₂)

include hW

theorem image_eventuallyEq {i : Fin F.numComponents} {u : ℝ} (h : F.plane i (τ₀, u) ∈ W) :
    (F.image a b he he' hsnd).plane i =ᶠ[𝓝 (τ₀, u)] F.plane i :=
  eventually_of_mem ((F.contDiff_plane i).continuous.continuousAt.preimage_mem_nhds
    (hW.mem_nhds h)) fun _ hq => (F.image_apply_eq he he' hsnd hfix i (Or.inr hq)).1

variable {F}

/-- A cusp over a place that is kept is kept. -/
theorem IsCuspAt.image {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt τ₀ x)
    (hx : F.plane x.1 (τ₀, x.2) ∈ W) : (F.image a b he he' hsnd).IsCuspAt τ₀ x := by
  have hp := F.partialParam_image he he' hsnd hfix
  have hm := F.isMeeting_image he he' hsnd hfix
  have heq := F.image_eventuallyEq he he' hsnd hW hfix hx
  have h1 : partialParam ((F.image a b he he' hsnd).plane x.1) =ᶠ[𝓝 (τ₀, x.2)]
      partialParam (F.plane x.1) := (heq.fderiv (𝕜 := ℝ)).mono fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (0, 1)) hq
  have h2 : partialParam (partialParam ((F.image a b he he' hsnd).plane x.1)) =ᶠ[𝓝 (τ₀, x.2)]
      partialParam (partialParam (F.plane x.1)) := (h1.fderiv (𝕜 := ℝ)).mono fun q hq =>
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (0, 1)) hq
  have h3 : partialParam (partialParam (partialParam ((F.image a b he he' hsnd).plane x.1)))
      =ᶠ[𝓝 (τ₀, x.2)] partialParam (partialParam (partialParam (F.plane x.1))) :=
    (h2.fderiv (𝕜 := ℝ)).mono fun q hq => congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (0, 1)) hq
  exact
    { eq_zero := (hp _ _).trans h.eq_zero
      sameParam := fun p h0 => h.sameParam p ((hp _ _).symm.trans h0)
      third_ne := by rw [h2.eq_of_nhds, h3.eq_of_nhds]; exact h.third_ne
      speed_ne := by
        rw [h2.eq_of_nhds, partialTime, h1.fderiv_eq]
        exact h.speed_ne
      not_isMeeting := fun q hq => h.not_isMeeting q ((hm _ _).1 hq)
      cross_ne := fun p q hq =>
        (F.cross_image he he' hsnd hfix p q).trans_ne (h.cross_ne p q ((hm _ _).1 hq))
      noTriple := F.hasNoTriple_image he he' hsnd hfix h.noTriple }

/-- A tangency over a place that is kept is kept. -/
theorem IsTangencyAt.image {x y : Fin F.numComponents × ℝ} (h : F.IsTangencyAt τ₀ x y)
    (hx : F.plane x.1 (τ₀, x.2) ∈ W) : (F.image a b he he' hsnd).IsTangencyAt τ₀ x y := by
  have hp := F.partialParam_image he he' hsnd hfix
  have hm := F.isMeeting_image he he' hsnd hfix
  have hy : F.plane y.1 (τ₀, y.2) ∈ W := h.isMeeting.1 ▸ hx
  have h1 : ∀ z : Fin F.numComponents × ℝ, F.plane z.1 (τ₀, z.2) ∈ W →
      partialTime ((F.image a b he he' hsnd).plane z.1) (τ₀, z.2) =
        partialTime (F.plane z.1) (τ₀, z.2) ∧
      partialParam (partialParam ((F.image a b he he' hsnd).plane z.1)) (τ₀, z.2) =
        partialParam (partialParam (F.plane z.1)) (τ₀, z.2) := fun z hz => by
    have heq := F.image_eventuallyEq he he' hsnd hW hfix hz
    refine ⟨by simp only [partialTime, heq.fderiv_eq], ?_⟩
    have h : partialParam ((F.image a b he he' hsnd).plane z.1) =ᶠ[𝓝 (τ₀, z.2)]
        partialParam (F.plane z.1) := (heq.fderiv (𝕜 := ℝ)).mono fun q hq =>
      congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (0, 1)) hq
    rw [partialParam, h.fderiv_eq]
    rfl
  exact
    { immersed := fun i t h0 => h.immersed i t ((hp _ _).symm.trans h0)
      isMeeting := (hm _ _).2 h.isMeeting
      cross_eq_zero := (F.cross_image he he' hsnd hfix _ _).trans h.cross_eq_zero
      sameParam := fun p q hq h0 =>
        h.sameParam p q ((hm _ _).1 hq) ((F.cross_image he he' hsnd hfix _ _).symm.trans h0)
      curvature_ne := fun c hc => by
        rw [hp, (h1 x hx).2, (h1 y hy).2]
        exact h.curvature_ne c ((hp _ _).symm.trans (hc.trans (congrArg (c • ·) (hp _ _))))
      speed_ne := by rw [hp, (h1 x hx).1, (h1 y hy).1]; exact h.speed_ne
      noTriple := F.hasNoTriple_image he he' hsnd hfix h.noTriple }

/-- A triple point over a place that is kept is kept. -/
theorem IsTripleAt.image {x y z : Fin F.numComponents × ℝ} (h : F.IsTripleAt τ₀ x y z)
    (hx : F.plane x.1 (τ₀, x.2) ∈ W) : (F.image a b he he' hsnd).IsTripleAt τ₀ x y z := by
  have hp := F.partialParam_image he he' hsnd hfix
  have hm := F.isMeeting_image he he' hsnd hfix
  have hh := fun (i : Fin F.numComponents) (u : ℝ) =>
    (F.image_apply_eq he he' hsnd hfix i (q := (τ₀, u)) (Or.inl rfl)).2
  have h1 : ∀ w : Fin F.numComponents × ℝ, F.plane w.1 (τ₀, w.2) ∈ W →
      partialTime ((F.image a b he he' hsnd).plane w.1) (τ₀, w.2) =
        partialTime (F.plane w.1) (τ₀, w.2) := fun w hw => by
    simp only [partialTime, (F.image_eventuallyEq he he' hsnd hW hfix hw).fderiv_eq]
  exact
    { immersed := fun i t h0 => h.immersed i t ((hp _ _).symm.trans h0)
      cross_ne := fun p q hq =>
        (F.cross_image he he' hsnd hfix p q).trans_ne (h.cross_ne p q ((hm _ _).1 hq))
      isMeeting_top_middle := (hm _ _).2 h.isMeeting_top_middle
      isMeeting_top_bottom := (hm _ _).2 h.isMeeting_top_bottom
      isMeeting_middle_bottom := (hm _ _).2 h.isMeeting_middle_bottom
      middle_lt_top := by rw [hh, hh]; exact h.middle_lt_top
      bottom_lt_middle := by rw [hh, hh]; exact h.bottom_lt_middle
      sameParam := fun p q r h₁ h₂ hne => h.sameParam p q r ((hm _ _).1 h₁) ((hm _ _).1 h₂) hne
      sameParam_of_isMeeting := fun q hq => h.sameParam_of_isMeeting q ((hm _ _).1 hq)
      speed_ne := by
        rw [hp, hp, hp, h1 x hx, h1 y (h.isMeeting_top_middle.1 ▸ hx),
          h1 z (h.isMeeting_top_bottom.1 ▸ hx)]
        exact h.speed_ne }

end CurveFamily

namespace LinkCobordism.IsSliceFamily

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁} {a b : ℝ}
  {F : CurveFamily}

/-- The image of the slices is the slices of the image. -/
theorem image (hF : T.IsSliceFamily a b F) {e : SpaceTime ≃ SpaceTime} (he : ContDiff ℝ ∞ e)
    (he' : Differentiable ℝ e.symm) (hsnd : ∀ p, (e p).2 = p.2)
    (himg : T'.carrier = e '' T.carrier)
    (hfr : ∀ p u v, T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v)) :
    T'.IsSliceFamily a b (F.image a b he he' hsnd) := by
  refine ⟨hF.1, fun s hs => ⟨?_, fun (i : Fin F.numComponents) u => ?_⟩⟩
  · ext x
    simp only [mem_ofPred_eq, himg, mem_image, Link.image, mem_iUnion, mem_range]
    constructor
    · rintro ⟨⟨y, t⟩, hp, hpe⟩
      obtain rfl : t = a + s * (b - a) := (hsnd _).symm.trans (congrArg Prod.snd hpe)
      obtain ⟨j, v, rfl⟩ := mem_iUnion.1 ((hF.2 s hs).1.subset hp)
      exact ⟨j, v, (F.image_curve a b he he' hsnd hs j v).trans (congrArg Prod.fst hpe)⟩
    · rintro ⟨j, v, rfl⟩
      exact ⟨F.spaceTimePoint a b j (s, v), (hF.2 s hs).1.ge (mem_iUnion.2 ⟨j, v, rfl⟩),
        Prod.ext (F.image_curve a b he he' hsnd hs j v).symm (hsnd _)⟩
  · obtain ⟨w, hw, hpos⟩ := (hF.2 s hs).2 i u
    have h := hfr _ _ _ hpos
    have hd := he.differentiable (by simp) (F.spaceTimePoint a b i (s, u))
    have hsd : ∀ z, (fderiv ℝ e (F.spaceTimePoint a b i (s, u)) z).2 = z.2 := fun z => by
      have h₁ : HasFDerivAt (fun q => (e q).2) ((ContinuousLinearMap.snd ℝ _ ℝ).comp
          (fderiv ℝ e (F.spaceTimePoint a b i (s, u)))) (F.spaceTimePoint a b i (s, u)) :=
        hd.hasFDerivAt.snd
      exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L z)
        (h₁.unique (hasFDerivAt_snd.congr_of_eventuallyEq (Eventually.of_forall hsnd)))
    refine ⟨_, (hsd w).symm ▸ hw, ?_⟩
    have hder : deriv (((F.image a b he he' hsnd).link hs).curve i) u =
        (fderiv ℝ e (F.spaceTimePoint a b i (s, u)) (deriv ((F.link hs).curve i) u, 0)).1 := by
      rw [funext (F.image_curve a b he he' hsnd hs i), ← F.partialParam_spaceTimePoint a b hs]
      exact ((ContinuousLinearMap.fst ℝ _ ℝ).hasFDerivAt.comp_hasDerivAt u
        (hd.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_param
          ((F.contDiff_spaceTimePoint a b i).differentiable (by simp) (s, u))))).deriv
    have hpt : ((((F.image a b he he' hsnd).link hs).curve i u, a + s * (b - a)) : SpaceTime) =
        e (F.spaceTimePoint a b i (s, u)) :=
      Prod.ext (F.image_curve a b he he' hsnd hs i u) (hsnd (F.spaceTimePoint a b i (s, u))).symm
    set V := fderiv ℝ e (F.spaceTimePoint a b i (s, u)) (deriv ((F.link hs).curve i) u, 0)
    rw [hder, hpt, show ((V.1, (0 : ℝ)) : SpaceTime) = V from Prod.ext rfl
      (hsd (deriv ((F.link hs).curve i) u, (0 : ℝ))).symm]
    exact h

end LinkCobordism.IsSliceFamily

end Canon

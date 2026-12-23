/-
Compactly supported isotopies of `ℝ³` implanted in the half-ball of a chart at the boundary.
-/
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.Wall.Displace
import Canon.Lemmas.Skein.Wall.HalfBallOff
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# Isotopies inside the half-ball of a chart at the boundary

The pictures of the boundary relations of the stated skein module are drawn in the image of the
standard half-ball under a chart `ψ` at the boundary and a change of heights `f`.  In the
coordinates `(x₀, x₁, h)` the interior of the half-ball is the open box `0 < x₀ < 3`, `|x₁| < 3`,
`|h| < 3` of `ℝ³`.  A compactly supported isotopy of `ℝ³` with support in this box is implanted
in the thickened surface: it moves a stated tangle by an isotopy which does not touch the
boundary, so the ends keep their places and their labels, and it carries a picture in the
half-ball to its image.

## Main definitions

* `Skein.KRel.halfBallCoord`, `Skein.KRel.halfBallPt`: the coordinates `(x₀, x₁, h)` of a point
  of the thickened half-plane, and the point with given coordinates.
* `Skein.KRel.openHalfBox`: the open box.

## Main results

* `Skein.IsOrientedHalfDisc.exists_isInteriorDiffeotopy_halfBall`: the implanted isotopy is an
  interior diffeotopy of the thickened surface.
* `Skein.StatedTangle.exists_isotopicB_halfBall`: a stated tangle which is a picture `R` inside
  the half-ball is isotopic to one which is the picture `R'` inside and the same outside, when a
  compactly supported isotopy of the box carries `R` to `R'`.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

open BallStandard

namespace KRel

/-- The coordinates `(x₀, x₁, h)` of a point of the thickened half-plane, as a point of `ℝ³`. -/
def halfBallCoord (p : EuclideanHalfSpace 2 × ℝ) : E3 :=
  !₂[p.1.1 0, p.1.1 1, p.2]

/-- The point of the thickened half-plane with the coordinates `(x₀, x₁, h) = (x 0, x 1, x 2)`;
a negative `x₀` is read as `0`. -/
def halfBallPt (x : E3) : EuclideanHalfSpace 2 × ℝ :=
  (halfPlanePt (x 0) (x 1), x 2)

/-- The open box `0 < x₀ < 3`, `|x₁| < 3`, `|h| < 3` of `ℝ³`: the coordinates of the interior
points of the standard half-ball. -/
def openHalfBox : Set E3 :=
  {x | 0 < x 0 ∧ x 0 < 3 ∧ |x 1| < 3 ∧ |x 2| < 3}

@[simp]
theorem halfBallCoord_zero (p : EuclideanHalfSpace 2 × ℝ) : halfBallCoord p 0 = p.1.1 0 :=
  rfl

@[simp]
theorem halfBallCoord_one (p : EuclideanHalfSpace 2 × ℝ) : halfBallCoord p 1 = p.1.1 1 :=
  rfl

@[simp]
theorem halfBallCoord_two (p : EuclideanHalfSpace 2 × ℝ) : halfBallCoord p 2 = p.2 :=
  rfl

/-- A point of the thickened half-plane is the point with its coordinates. -/
theorem halfBallPt_halfBallCoord (p : EuclideanHalfSpace 2 × ℝ) :
    halfBallPt (halfBallCoord p) = p := by
  refine Prod.ext (halfPlane_ext ?_ rfl) rfl
  show max (p.1.1 0) 0 = p.1.1 0
  exact max_eq_left p.1.2

/-- The coordinates of the point with the coordinates `x`, for `0 ≤ x₀`. -/
theorem halfBallCoord_halfBallPt {x : E3} (hx : 0 ≤ x 0) : halfBallCoord (halfBallPt x) = x := by
  ext i
  fin_cases i
  · show max (x 0) 0 = x 0
    exact max_eq_left hx
  · rfl
  · rfl

/-- A point is in the standard half-ball exactly when its coordinates are in the closed box. -/
theorem mem_standardHalfBall_iff (p : EuclideanHalfSpace 2 × ℝ) :
    p ∈ standardHalfBall ↔ p.1.1 0 ≤ 3 ∧ |p.1.1 1| ≤ 3 ∧ |p.2| ≤ 3 := by
  have h0 : 0 ≤ p.1.1 0 := p.1.2
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(abs_le.1 (h1 0)).2, h1 1, abs_le.2 ⟨h2.1, h2.2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by linarith, h1⟩, h2⟩, (abs_le.1 h3).1,
      (abs_le.1 h3).2⟩

/-- The point with coordinates in the open box is a point of the standard half-ball. -/
theorem halfBallPt_mem_standardHalfBall {x : E3} (hx : x ∈ openHalfBox) :
    halfBallPt x ∈ standardHalfBall := by
  rw [mem_standardHalfBall_iff]
  refine ⟨?_, hx.2.2.1.le, hx.2.2.2.le⟩
  show max (x 0) 0 ≤ 3
  exact max_le hx.2.1.le (by norm_num)

/-- The open box is open. -/
theorem isOpen_openHalfBox : IsOpen openHalfBox := by
  have c : ∀ k : Fin 3, Continuous fun x : E3 => x k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const (c 0)).inter ((isOpen_lt (c 0) continuous_const).inter
    ((isOpen_lt (c 1).abs continuous_const).inter (isOpen_lt (c 2).abs continuous_const)))

end KRel

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- The splitting of `ℝ³` into the plane and the line of heights is a local diffeomorphism for
the product structure of the target. -/
theorem KRel.isLocalDiffeomorphAt_planeCoordinates_prodMk (x : E3) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E3) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : E3 => (planeCoordinates y, y 2)) x := by
  have h2 : ContDiff ℝ ∞ fun y : E3 => y 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  refine ⟨{ toFun := fun y : E3 => (planeCoordinates y, y 2)
            invFun := fun p => Fibred.planeLift p.1 + Fibred.heightLift p.2
            source := univ
            target := univ
            map_source' := fun _ _ => mem_univ _
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun y _ => Fibred.planeLift_add_heightLift y
            right_inv' := fun p _ => ?_
            open_source := isOpen_univ
            open_target := isOpen_univ
            contMDiffOn_toFun :=
              (planeCoordinates.contDiff.contMDiff.prodMk h2.contMDiff).contMDiffOn
            contMDiffOn_invFun := ?_ }, mem_univ _, fun _ _ => rfl⟩
  · refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp [planeCoordinates, Fibred.planeLift, Fibred.heightLift]
    · simp [Fibred.planeLift, Fibred.heightLift]
  · exact ((Fibred.planeLift.contDiff.contMDiff.comp contMDiff_fst).add
      (Fibred.heightLift.contDiff.contMDiff.comp contMDiff_snd)).contMDiffOn

/-- The picture map of a chart at the boundary and a change of heights, read in the coordinates
`(x₀, x₁, h)`, is a local diffeomorphism at the points with `0 < x₀`. -/
theorem IsOrientedHalfDisc.isLocalDiffeomorphAt_prodMap_halfBallPt (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {x : E3} (hx : 0 < x 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E3) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ f ∘ halfBallPt) x := by
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (ψ ∘ (𝓡∂ 2).symm) f) (planeCoordinates x, x 2) :=
    IsLocalDiffeomorphAt.prodMap (hψ.isLocalDiffeomorphAt_comp_symm (z := planeCoordinates x) hx)
      (Manifold.isLocalDiffeomorph_of_deriv_ne_zero hf.1 (fun t => (hf.2 t).ne') _)
  have h2 := IsLocalDiffeomorphAt.comp (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)
    (isLocalDiffeomorphAt_planeCoordinates_prodMk x) h1
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_
  have hopen : IsOpen {y : E3 | 0 < y 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hy' : (0 : ℝ) < y 0 := hy
  show (ψ ((𝓡∂ 2).symm (planeCoordinates y)), f (y 2)) = (ψ (halfPlanePt (y 0) (y 1)), f (y 2))
  have hval : ((𝓡∂ 2).symm (planeCoordinates y)).val = planeCoordinates y :=
    (𝓡∂ 2).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact show 0 ≤ (planeCoordinates y) 0 from hy'.le)
  have hpt : (𝓡∂ 2).symm (planeCoordinates y) = halfPlanePt (y 0) (y 1) := by
    refine halfPlane_ext ?_ ?_
    · rw [hval, halfPlanePt_val_zero, max_eq_left hy'.le]
      rfl
    · rw [hval, halfPlanePt_val_one]
      rfl
  rw [hpt]

/-- **A compactly supported isotopy of the open box, implanted.**  Let `ψ` be a chart at the
boundary of a Hausdorff surface and `f` a change of heights, and let `D` be a compactly
supported isotopy of `ℝ³` with support in the open box `0 < x₀ < 3`, `|x₁| < 3`, `|h| < 3`.
There is an interior diffeotopy of the thickened surface which moves the image under `ψ × f` of
a point of the standard half-ball with the coordinates `x` to the image of the point with the
coordinates `D u x`, and does not move the points outside the image of the half-ball. -/
theorem IsOrientedHalfDisc.exists_isInteriorDiffeotopy_halfBall [T2Space S]
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {D : ℝ → E3 → E3} {K : Set E3}
    (hD : Fibred.IsCompactIsotopy D K) (hK : K ⊆ openHalfBox) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u, ∀ p ∈ standardHalfBall,
        Φ u (Prod.map ψ f p) = Prod.map ψ f (halfBallPt (D u (halfBallCoord p)))) ∧
      ∀ u, ∀ y ∉ Prod.map ψ f '' standardHalfBall, Φ u y = y := by
  obtain ⟨hsm, h0, hbij, hder, hKc, hsupp⟩ := hD
  set q : E3 → S × ℝ := Prod.map ψ f ∘ halfBallPt with hq
  have hinj : InjOn q openHalfBox := by
    intro x hx y hy hxy
    have h1 := injOn_prodMap hψ hf (halfBallPt_mem_standardHalfBall hx)
      (halfBallPt_mem_standardHalfBall hy) hxy
    rw [← halfBallCoord_halfBallPt hx.1.le, ← halfBallCoord_halfBallPt hy.1.le, h1]
  have hmapsK : ∀ v, ∀ z ∈ K, D v z ∈ K := by
    intro v z hz
    by_contra hn
    have h1 : D v z = z := (hbij v).1 (hsupp v _ hn)
    rw [h1] at hn
    exact hn hz
  have hmaps : ∀ v, ∀ z ∈ openHalfBox, D v z ∈ openHalfBox := by
    intro v z hz
    by_cases hzK : z ∈ K
    · exact hK (hmapsK v z hzK)
    · rw [hsupp v z hzK]
      exact hz
  have hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ z,
      IsLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun z => D v z) z := by
    intro v _ z
    obtain ⟨f', hf'⟩ := hder v z
    have hDv : ContDiff ℝ ∞ (D v) := Fibred.contDiff_of_contDiff_uncurry hsm v
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hDv.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, hf'.fderiv]
    exact f'.bijective
  have hΦ : IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ))
      fun v => Manifold.implantOn q openHalfBox fun z => D v z :=
    isInteriorDiffeotopy_implantOn isOpen_openHalfBox
      (fun z hz => hψ.isLocalDiffeomorphAt_prodMap_halfBallPt hf hz.1) hinj hKc hK
      (h := fun z : ℝ × E3 => D z.1 z.2) hsm (fun v z hz => hsupp v z hz) hmaps h0
      (fun v _ => (hbij v).1) hloc
  have hsub : q '' openHalfBox ⊆ Prod.map ψ f '' standardHalfBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, halfBallPt_mem_standardHalfBall hz, rfl⟩
  refine ⟨_, hΦ, fun u p hp => ?_,
    fun u y hy => Manifold.implantOn_of_notMem _ fun h => hy (hsub h)⟩
  by_cases hx : halfBallCoord p ∈ openHalfBox
  · have e : Prod.map ψ f p = q (halfBallCoord p) := by
      rw [hq, comp_apply, halfBallPt_halfBallCoord]
    rw [e, Manifold.implantOn_apply hinj _ hx]
    rfl
  · rw [hsupp u _ fun hmem => hx (hK hmem), halfBallPt_halfBallCoord]
    refine Manifold.implantOn_of_notMem _ ?_
    rintro ⟨z, hz, hzp⟩
    have h1 := injOn_prodMap hψ hf (halfBallPt_mem_standardHalfBall hz) hp hzp
    exact hx (by rw [← h1, halfBallCoord_halfBallPt hz.1.le]; exact hz)

variable {X : Set S} {L : Type*}

/-- **A picture moved inside the half-ball.**  Let the stated tangle `T` be the picture `R`
inside the image of the standard half-ball under `ψ × f`, and let `D` be a compactly supported
isotopy of the open box whose end carries the coordinates of the points of `R` in the half-ball
onto those of the points of `R'`.  Then `T` is isotopic to a stated tangle which is the picture
`R'` inside the image of the half-ball, coincides with `T` outside, and has the same ends with
the same labels. -/
theorem StatedTangle.exists_isotopicB_halfBall [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {D : ℝ → E3 → E3} {K : Set E3} (hD : Fibred.IsCompactIsotopy D K)
    (hK : K ⊆ openHalfBox) {R R' : Set (EuclideanHalfSpace 2 × ℝ)}
    (hR : D 1 '' (halfBallCoord '' (R ∩ standardHalfBall)) =
      halfBallCoord '' (R' ∩ standardHalfBall))
    {T : StatedTangle I X L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (R ∩ standardHalfBall)) :
    ∃ T₁ : StatedTangle I X L, T.IsotopicB T₁ ∧
      T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (R' ∩ standardHalfBall) ∧
      T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      T₁.1.2 = T.1.2 := by
  obtain ⟨Φ, hΦ, hin, hout⟩ := hψ.exists_isInteriorDiffeotopy_halfBall hf hD hK
  obtain ⟨T₁, hiso, hB, he⟩ := T.exists_isotopicB_image hΦ
  have hmem : ∀ p ∈ standardHalfBall, halfBallPt (D 1 (halfBallCoord p)) ∈ standardHalfBall := by
    intro p hp
    by_cases hx : halfBallCoord p ∈ K
    · have hx' : D 1 (halfBallCoord p) ∈ K := by
        by_contra hn
        have h1 : D 1 (halfBallCoord p) = halfBallCoord p :=
          (hD.2.2.1 1).1 (hD.2.2.2.2.2 1 _ hn)
        rw [h1] at hn
        exact hn hx
      exact halfBallPt_mem_standardHalfBall (hK hx')
    · rw [hD.2.2.2.2.2 1 _ hx, halfBallPt_halfBallCoord]
      exact hp
  have himg : Φ 1 '' (Prod.map ψ f '' (R ∩ standardHalfBall)) =
      Prod.map ψ f '' (R' ∩ standardHalfBall) := by
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [hin 1 p hp.2]
      have h1 : D 1 (halfBallCoord p) ∈ halfBallCoord '' (R' ∩ standardHalfBall) := by
        rw [← hR]
        exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨p', hp', hpe⟩ := h1
      rw [← hpe, halfBallPt_halfBallCoord]
      exact ⟨p', hp', rfl⟩
    · rintro ⟨p', hp', rfl⟩
      have h1 : halfBallCoord p' ∈ D 1 '' (halfBallCoord '' (R ∩ standardHalfBall)) := by
        rw [hR]
        exact ⟨p', hp', rfl⟩
      obtain ⟨_, ⟨p, hp, rfl⟩, hpe⟩ := h1
      refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
      rw [hin 1 p hp.2, hpe, halfBallPt_halfBallCoord]
  refine ⟨T₁, hiso, ?_, ?_, he⟩
  · rw [hB, ← himg, ← hT]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      by_contra hzB
      rw [hout 1 z hzB] at hy
      exact hzB hy
    · rintro ⟨z, ⟨hz, ⟨p, hp, rfl⟩⟩, rfl⟩
      exact ⟨⟨_, hz, rfl⟩, by rw [hin 1 p hp]; exact ⟨_, hmem p hp, rfl⟩⟩
  · rw [hB]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      by_cases hzB : z ∈ Prod.map ψ f '' standardHalfBall
      · obtain ⟨p, hp, rfl⟩ := hzB
        exact absurd (by rw [hin 1 p hp]; exact ⟨_, hmem p hp, rfl⟩) hy
      · rw [hout 1 z hzB] at hy ⊢
        exact ⟨hz, hy⟩
    · rintro ⟨hy, hyB⟩
      exact ⟨⟨y, hy, hout 1 y hyB⟩, hyB⟩

end Skein

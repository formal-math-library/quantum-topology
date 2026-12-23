import Canon.Other.Proofs.Lemmas.Manifold.ArcHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band
import Canon.Other.Proofs.Lemmas.Manifold.EndStraightening
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.Faces
import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves

/-!
# The radii of a smooth quadrilateral

The chart of a smooth quadrilateral is smooth in the open disc and only continuous at the four
corners. Its four radii along the axes are given straightened ends at the corners; with the chart
on a smaller closed disc they make the spine of the quadrilateral.

## Main definitions

* `Canon.IdealTriangulation.spineMap`

## Main results

* `Canon.IdealTriangulation.IsSmoothQuad.exists_straightenedRadii`
* `Canon.IdealTriangulation.IsSmoothQuad.spineMap_injOn`
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- The unit vectors of the four half axes, anticlockwise from the positive first one. -/
def spineDir : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![planePoint 1 0, planePoint 0 1, planePoint (-1) 0, planePoint 0 (-1)]

@[simp] lemma spineDir_zero : spineDir 0 = planePoint 1 0 := rfl

@[simp] lemma spineDir_one : spineDir 1 = planePoint 0 1 := rfl

@[simp] lemma spineDir_two : spineDir 2 = planePoint (-1) 0 := rfl

@[simp] lemma spineDir_three : spineDir 3 = planePoint 0 (-1) := rfl

lemma norm_spineDir (k : Fin 4) : ‖spineDir k‖ = 1 := by
  fin_cases k <;> exact discSurface.norm_planePoint_eq_one (by norm_num)

lemma norm_smul_spineDir {ρ : ℝ} (hρ : 0 ≤ ρ) (k : Fin 4) : ‖ρ • spineDir k‖ = ρ := by
  rw [norm_smul, norm_spineDir, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]

/-- The half axis through a point on an axis, away from the centre. -/
def spineIndex (p : EuclideanSpace ℝ (Fin 2)) : Fin 4 :=
  if 0 < p 0 then 0 else if 0 < p 1 then 1 else if p 0 < 0 then 2 else 3

lemma spineIndex_smul {ρ : ℝ} (hρ : 0 < ρ) (k : Fin 4) : spineIndex (ρ • spineDir k) = k := by
  fin_cases k <;> simp [spineIndex, spineDir, hρ, hρ.le]

/-- A point of the plane of norm below one is a pair in the open disc. -/
lemma planePair_mem_seamDisc {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < 1) :
    planePair p ∈ seamDisc := by
  show (p 0) ^ 2 + (p 1) ^ 2 < 1
  nlinarith [norm_sq_plane p, norm_nonneg p]

/-- A point of the plane of norm at most one is a pair in the closed disc. -/
lemma planePair_mem_seamClosedDisc {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ 1) :
    planePair p ∈ seamClosedDisc := by
  show (p 0) ^ 2 + (p 1) ^ 2 ≤ 1
  nlinarith [norm_sq_plane p, norm_nonneg p]

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- The point of the radius along the half axis `k` at the distance `t` from the centre. -/
def quadRadius (Φ : ℝ × ℝ → S.carrier) (k : Fin 4) (t : ℝ) : S.carrier :=
  Φ (planePair (t • spineDir k))

/-- The image of the closed disc of radius `9 / 10`. -/
def quadCore (Φ : ℝ × ℝ → S.carrier) : Set S.carrier :=
  (fun p => Φ (planePair p)) '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)

/-- The chart on the disc of radius `9 / 10`, continued outside it along the paths `g` over the
four half axes. -/
def spineMap (Φ : ℝ × ℝ → S.carrier) (g : Fin 4 → ℝ → S.carrier)
    (p : EuclideanSpace ℝ (Fin 2)) : S.carrier :=
  if ‖p‖ ≤ 9 / 10 then Φ (planePair p) else g (spineIndex p) ‖p‖

/-- The points of the open disc at which the spine map is used. -/
def spineSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall 0 (9 / 10) ∪ {p | ∃ k, ∃ ρ ∈ Ioo (9 / 10 : ℝ) 1, p = ρ • spineDir k}

variable {T : IdealTriangulation S} {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3}
  {Φ : ℝ × ℝ → S.carrier}

namespace IsSmoothQuad

variable (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ)
include hQ

/-- The chart has injective differential in the open disc. -/
lemma injective_mfderiv {p : ℝ × ℝ} (hp : p ∈ seamDisc) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p) := by
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p
  show Function.Injective D
  refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
  obtain ⟨c, hc, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff (Φ p)
  have hdet := (hiff (D (1, 0)) (D (0, 1))).1 (hQ.isPositiveFrame p hp)
  have e : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [e] at hv
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  set x := D (1, 0) 0 * D (0, 1) 1 - D (0, 1) 0 * D (1, 0) 1
  have hx : x ≠ 0 := fun e => by simp [e] at hdet
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hx) ((mul_eq_zero.1 ?_).resolve_right hx)
  · linear_combination (D (0, 1) 1) * h0 - (D (0, 1) 0) * h1
  · linear_combination (D (1, 0) 0) * h1 - (D (1, 0) 1) * h0

/-- The chart in plane coordinates is smooth inside the disc, with the derivative of the chart. -/
lemma contMDiffAt_quadPoint {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (fun q => Φ (planePair q)) p ∧
      ∀ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (fun q => Φ (planePair q)) p v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (planePair p) (planePair v) := by
  have hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ (planePair p) :=
    hQ.contMDiffOn.contMDiffAt (isOpen_seamDisc.mem_nhds (planePair_mem_seamDisc hp))
  refine ⟨hΦ.comp p planePair.contDiff.contMDiff.contMDiffAt, fun v => ?_⟩
  show mfderiv _ _ (Φ ∘ planePair) p v = _
  rw [((hΦ.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    planePair.hasFDerivAt.hasMFDerivAt).mfderiv]
  rfl

/-- A curve of the open disc gives a smooth curve of the surface with the pushed velocity. -/
lemma contMDiffAt_comp_curve {c : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hc : ContDiffAt ℝ ∞ c t) (ht : ‖c t‖ < 1) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (fun s => Φ (planePair (c s))) t ∧
      mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun s => Φ (planePair (c s))) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (planePair (c t)) (planePair (deriv c t)) := by
  obtain ⟨h1, h2⟩ := hQ.contMDiffAt_quadPoint ht
  refine ⟨h1.comp t hc.contMDiffAt, ?_⟩
  refine Eq.trans ?_ (h2 (deriv c t))
  show mfderiv _ _ ((fun q => Φ (planePair q)) ∘ c) t (1 : ℝ) = _
  rw [mfderiv_comp t (h1.mdifferentiableAt (by simp))
    (hc.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  exact congrArg (fun v => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
    (fun q => Φ (planePair q)) (c t) v) (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := c) (x := t))

/-- The chart is injective in plane coordinates. -/
lemma injOn_quadPoint : InjOn (fun q => Φ (planePair q))
    (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun p hp q hq e => by
  have := hQ.injOn (planePair_mem_seamDisc (mem_ball_zero_iff.1 hp))
    (planePair_mem_seamDisc (mem_ball_zero_iff.1 hq)) e
  simp only [planePair_apply, Prod.mk.injEq] at this
  exact plane_ext this.1 this.2

lemma continuousOn_quadPoint :
    ContinuousOn (fun q => Φ (planePair q)) (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  hQ.continuousOn.comp planePair.continuous.continuousOn fun _ hp =>
    planePair_mem_seamClosedDisc (mem_closedBall_zero_iff.1 hp)

/-- The horizontal diameter is a parametrisation of the common edge. -/
theorem exists_equator_isArcHomotopic : ∃ b : Bool, MarkedSurface.IsArcHomotopic
    (fun t : ℝ => Φ (2 * t - 1, 0))
    fun t => (T.edge (T.side f₁ k₁)).toFun (bif b then 1 - t else t) := by
  refine (T.edge (T.side f₁ k₁)).exists_isArcHomotopic ?_ ?_ ?_
  · refine hQ.continuousOn.comp (by fun_prop) fun t ht => ?_
    show (2 * t - 1) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    nlinarith [ht.1, ht.2]
  · intro s hs t ht e
    have h' := hQ.equator.injOn ⟨rfl, by linarith [hs.1], by linarith [hs.2]⟩
      ⟨rfl, by linarith [ht.1], by linarith [ht.2]⟩ e
    have := congrArg Prod.fst h'
    simpa using this
  · rw [← hQ.equator.image_eq, show seamEquator = (fun t : ℝ => (2 * t - 1, (0 : ℝ))) '' Ioo 0 1
      from ?_, image_image]
    ext p
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      exact ⟨(p.1 + 1) / 2, ⟨by linarith, by linarith⟩,
        Prod.ext (show 2 * ((p.1 + 1) / 2) - 1 = p.1 by ring) h₀.symm⟩
    · rintro ⟨t, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨rfl, by linarith, by linarith⟩

/-- The four corners are marked points. -/
lemma corner_mem_marked (k : Fin 4) : Φ (planePair (spineDir k)) ∈ S.marked := by
  obtain ⟨b, hb⟩ := hQ.exists_equator_isArcHomotopic
  obtain ⟨e₀, e₁⟩ := hb.apply_zero_one
  set e := T.edge (T.side f₁ k₁)
  have hm : ∀ t : ℝ, t = 0 ∨ t = 1 → e.toFun (bif b then 1 - t else t) ∈ S.marked := by
    rintro t (rfl | rfl) <;> cases b <;> simp [e.zero_mem, e.one_mem]
  fin_cases k
  · have h := e₁ ▸ hm 1 (.inr rfl)
    norm_num at h
    simpa [spineDir] using h
  · simp only [spineDir, planePair_apply]
    simpa [hQ.north] using T.face_vertex_mem_marked f₁ _
  · have h := e₀ ▸ hm 0 (.inl rfl)
    norm_num at h
    simpa [spineDir] using h
  · simp only [spineDir, planePair_apply]
    simpa [hQ.south] using T.face_vertex_mem_marked f₂ _

variable (hne : f₁ ≠ f₂) (h : T.side f₁ k₁ = T.side f₂ k₂)
include hne h

/-- The radii have straightened ends which avoid the core. -/
theorem exists_straightenedRadii (hb : S.BoundaryMarked) :
    ∃ g, StraightenedEnds (quadRadius Φ) (9 / 10) (quadCore Φ) g := by
  have hnorm : ∀ k, ∀ t ∈ Ico (9 / 10 : ℝ) 1, ‖t • spineDir k‖ < 1 := fun k t ht => by
    rw [norm_smul_spineDir (by linarith [ht.1])]
    exact ht.2
  have hcurve : ∀ k, ∀ t ∈ Ioo (9 / 10 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (quadRadius Φ k) t ∧
        mfderiv 𝓘(ℝ) (𝓡∂ 2) (quadRadius Φ k) t (1 : ℝ) ≠ 0 := fun k t ht => by
    have hd : deriv (fun s : ℝ => s • spineDir k) t = spineDir k :=
      ((hasDerivAt_id t).smul_const (spineDir k)).deriv.trans (one_smul _ _)
    obtain ⟨h1, h2⟩ := hQ.contMDiffAt_comp_curve (c := fun s : ℝ => s • spineDir k) (t := t)
      (by fun_prop) (hnorm k t (Ioo_subset_Ico_self ht))
    refine ⟨h1, fun h0 => ?_⟩
    rw [hd] at h2
    have h3 := hQ.injective_mfderiv (planePair_mem_seamDisc (hnorm k t (Ioo_subset_Ico_self ht)))
      ((h2.symm.trans h0).trans (map_zero _).symm)
    have h4 : spineDir k = 0 := by
      simp only [planePair_apply] at h3
      exact plane_ext (congrArg Prod.fst h3) (congrArg Prod.snd h3)
    simpa [h4] using norm_spineDir k
  have hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10), ‖p‖ < 1 := fun p hp =>
    (mem_closedBall_zero_iff.1 hp).trans_lt (by norm_num)
  refine exists_straightenedEnds ?_ ?_ (by norm_num) (fun k => ?_)
    (fun k t ht => (hcurve k t ht).1.contMDiffWithinAt) (fun k t ht => (hcurve k t ht).2)
    (fun k t ht => hQ.mem_interior hne h (planePair_mem_seamDisc (hnorm k t ht))) (fun k => ?_)
    fun k j t ht s hs e => ?_
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      (hQ.continuousOn_quadPoint.mono (closedBall_subset_closedBall (by norm_num)))
  · rintro _ ⟨p, hp, rfl⟩
    exact hQ.mem_interior hne h (planePair_mem_seamDisc (hball p hp))
  · refine hQ.continuousOn_quadPoint.comp (by fun_prop) fun t ht => ?_
    rw [mem_closedBall_zero_iff, norm_smul_spineDir (by linarith [ht.1])]
    exact ht.2
  · rw [show quadRadius Φ k 1 = Φ (planePair (spineDir k)) by simp [quadRadius]]
    exact hb (hQ.corner_mem_marked k)
  · have e' : t • spineDir k = s • spineDir j := hQ.injOn_quadPoint
      (mem_ball_zero_iff.2 (hnorm k t ht)) (mem_ball_zero_iff.2 (hnorm j s hs)) e
    have := congrArg spineIndex e'
    rw [spineIndex_smul (by linarith [ht.1]), spineIndex_smul (by linarith [hs.1])] at this
    subst this
    refine ⟨rfl, ?_⟩
    have := congrArg norm e'
    rwa [norm_smul_spineDir (by linarith [ht.1]), norm_smul_spineDir (by linarith [hs.1])] at this

variable {g : Fin 4 → ℝ → S.carrier}
  (hg : StraightenedEnds (quadRadius Φ) (9 / 10) (quadCore Φ) g)
include hg

omit hQ hne h in
/-- On the half axes the spine map is the straightened radius. -/
lemma spineMap_smul (k : Fin 4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    spineMap Φ g (ρ • spineDir k) = g k ρ := by
  obtain ⟨T₀, hT₀, he⟩ := hg.eqOn k
  simp only [spineMap, norm_smul_spineDir hρ]
  split_ifs with h'
  · exact (he (show ρ ≤ T₀ from h'.trans hT₀.1.le)).symm
  · rw [spineIndex_smul ((by norm_num : (0 : ℝ) < 9 / 10).trans (not_le.1 h'))]

omit hQ hne h in
/-- Up to the radius of the core a straightened radius is the radius. -/
lemma eventuallyEq_radius (k : Fin 4) {ρ : ℝ} (hρ : ρ ∈ Ioc (1 / 2 : ℝ) (9 / 10)) :
    g k =ᶠ[𝓝 ρ] quadRadius Φ k := by
  obtain ⟨T₀, hT₀, he⟩ := hg.eqOn k
  exact eventuallyEq_of_mem (Iio_mem_nhds (hρ.2.trans_lt hT₀.1)) fun s hs =>
    he (show s ≤ T₀ from le_of_lt hs)

omit hne h in
/-- The straightened radius is smooth on the outer half. -/
lemma contMDiffOn_radius (k : Fin 4) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (g k) (Ioc (1 / 2 : ℝ) 1) := fun ρ hρ => by
  rcases le_or_gt ρ (9 / 10) with h' | h'
  · refine ((hQ.contMDiffAt_comp_curve (c := fun s : ℝ => s • spineDir k) (by fun_prop) ?_).1
      |>.congr_of_eventuallyEq (eventuallyEq_radius hg k ⟨hρ.1, h'⟩)).contMDiffWithinAt
    rw [norm_smul_spineDir (by linarith [hρ.1])]
    linarith
  · refine (hg.contMDiffOn k ρ ⟨h', hρ.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h')] with s hs hs'
    exact ⟨hs', hs.2⟩

omit hne h in
/-- The straightened radius has non-zero velocity on the outer half. -/
lemma velocity_radius_ne_zero (k : Fin 4) {ρ : ℝ} (hρ : ρ ∈ Ioc (1 / 2 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g k) (Ioc (1 / 2 : ℝ) 1) ρ (1 : ℝ) ≠ 0 := by
  rcases le_or_gt ρ (9 / 10) with h' | h'
  · have hn : ‖ρ • spineDir k‖ < 1 := by rw [norm_smul_spineDir (by linarith [hρ.1])]; linarith
    obtain ⟨-, h2⟩ := hQ.contMDiffAt_comp_curve (c := fun s : ℝ => s • spineDir k) (t := ρ)
      (by fun_prop) hn
    rw [show deriv (fun s : ℝ => s • spineDir k) ρ = spineDir k from
      ((hasDerivAt_id ρ).smul_const (spineDir k)).deriv.trans (one_smul _ _)] at h2
    rw [mfderivWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds hρ.1
      (show ρ < 1 by linarith)) Ioo_subset_Ioc_self),
      (eventuallyEq_radius hg k ⟨hρ.1, h'⟩).mfderiv_eq]
    intro h0
    have h3 := hQ.injective_mfderiv (planePair_mem_seamDisc hn)
      ((h2.symm.trans h0).trans (map_zero _).symm)
    have h4 : spineDir k = 0 := by
      simp only [planePair_apply] at h3
      exact plane_ext (congrArg Prod.fst h3) (congrArg Prod.snd h3)
    simpa [h4] using norm_spineDir k
  · rw [mfderivWithin_congr_set (t := Ioc (9 / 10 : ℝ) 1) ?_]
    · exact hg.velocity_ne_zero k ρ ⟨h', hρ.2⟩
    filter_upwards [Ioi_mem_nhds h'] with s hs
    exact propext ⟨fun hh => ⟨hs, hh.2⟩, fun hh => ⟨by linarith [hh.1], hh.2⟩⟩

/-- The spine map sends the spine to the interior. -/
lemma spineMap_mem_interior {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ spineSet) :
    spineMap Φ g p ∈ S.interior := by
  rcases hp with hp | ⟨k, ρ, hρ, rfl⟩
  · rw [mem_closedBall_zero_iff] at hp
    rw [spineMap, if_pos hp]
    exact hQ.mem_interior hne h (planePair_mem_seamDisc (hp.trans_lt (by norm_num)))
  · rw [spineMap_smul hg k (by linarith [hρ.1])]
    exact hg.isInteriorPoint k ρ (Ioo_subset_Ico_self hρ)

omit hne h in
/-- The spine map is injective on the spine. -/
theorem spineMap_injOn : InjOn (spineMap Φ g) spineSet := by
  have mixed : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ≤ 9 / 10 → ∀ k, ∀ ρ ∈ Ioo (9 / 10 : ℝ) 1,
      Φ (planePair p) ≠ g k ρ := fun p hp k ρ hρ e => by
    have hC : g k ρ ∈ quadCore Φ := ⟨p, mem_closedBall_zero_iff.2 hp, e⟩
    rw [hg.apply_eq_of_mem k ρ (Ioo_subset_Ico_self hρ) hC] at e
    have := hQ.injOn_quadPoint (mem_ball_zero_iff.2 (hp.trans_lt (by norm_num)))
      (mem_ball_zero_iff.2 (by rw [norm_smul_spineDir (by linarith [hρ.1])]; exact hρ.2)) e
    rw [this, norm_smul_spineDir (by linarith [hρ.1])] at hp
    linarith [hρ.1]
  rintro p (hp | ⟨k, ρ, hρ, rfl⟩) q (hq | ⟨j, σ, hσ, rfl⟩) e
  · rw [mem_closedBall_zero_iff] at hp hq
    rw [spineMap, if_pos hp, spineMap, if_pos hq] at e
    exact hQ.injOn_quadPoint (mem_ball_zero_iff.2 (hp.trans_lt (by norm_num)))
      (mem_ball_zero_iff.2 (hq.trans_lt (by norm_num))) e
  · rw [mem_closedBall_zero_iff] at hp
    rw [spineMap, if_pos hp, spineMap_smul hg j (by linarith [hσ.1])] at e
    exact absurd e (mixed p hp j σ hσ)
  · rw [mem_closedBall_zero_iff] at hq
    rw [spineMap_smul hg k (by linarith [hρ.1]), spineMap, if_pos hq] at e
    exact absurd e.symm (mixed q hq k ρ hρ)
  · rw [spineMap_smul hg k (by linarith [hρ.1]), spineMap_smul hg j (by linarith [hσ.1])] at e
    obtain ⟨rfl, rfl⟩ := hg.injective k j ρ (Ioo_subset_Ico_self hρ) σ (Ioo_subset_Ico_self hσ) e
    rfl

end IsSmoothQuad

end IdealTriangulation

end Canon

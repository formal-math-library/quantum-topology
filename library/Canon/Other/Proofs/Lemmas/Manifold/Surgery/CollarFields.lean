import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity

/-!
# The fixed fields of the collars of a surgery link

In the punctured tubes of a surgery link the adapted fields read in space only depend on the
tubes: they are the velocity round the meridians and the radial vector. These fixed fields and a
weight, zero next to the link and one away from it, are the collar data of the invariant of
fields.

## Main definitions

* `Canon.Link.tubeExtend`: a periodic function of the tube coordinates read in space.
* `Canon.Link.thinCollar`: the punctured tubes of a radius.
* `Canon.Link.collarField`, `Canon.Link.collarRadial`, `Canon.Link.turnWeight`.

## Main results

* `Canon.Link.IsSurgeryGluing.eqOn_pullVector_collarField`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric

namespace Canon.Link

variable {L : Link} {α : Type*}

/-- A function of the tube coordinates read in space, with a default value off the tubes. -/
def tubeExtend (τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3)))
    (F : Fin L.numComponents → ℝ × ℂ → α)
    (d : α) : (EuclideanSpace ℝ (Fin 3)) → α :=
  Function.extend (fun q : Fin L.numComponents × ℝ × ℂ => τ q.1 q.2) (fun q => F q.1 q.2) fun _ => d

/-- The points of the tubes at positive radius less than `r`. -/
def thinCollar (τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))) (r : ℝ) : Set
    (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ i p, p.2 ≠ 0 ∧ ‖p.2‖ < r ∧ τ i p = x}

/-- The velocity round the meridians, against the positive sense: the common value of adapted
nonsingular fields in the punctured tubes. -/
def collarField (τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))) :
    (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) :=
  tubeExtend τ
    (fun i p => -tubeSign (τ i) • fderiv ℝ (τ i) p (0, (2 * π * Complex.I) * p.2)) 0

/-- The radial vector of the tubes, cut off between the radii `3/4` and `1`. -/
def collarRadial (τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))) :
    (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) :=
  tubeExtend τ (fun i p => max 0 (min 1 (4 - 4 * ‖p.2‖)) • fderiv ℝ (τ i) p (0, p.2)) 0

/-- The weight of the turn: zero within radius `1/4` and one beyond radius `1/2`. -/
def turnWeight (τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))) :
    (EuclideanSpace ℝ (Fin 3)) → ℝ :=
  tubeExtend τ (fun _ p => max 0 (min 1 (4 * ‖p.2‖ - 1))) 1

variable {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
    {F : Fin L.numComponents → ℝ × ℂ → α} {d : α}

theorem tubeExtend_of_notMem {x : (EuclideanSpace ℝ (Fin 3))} (hx : ∀ i p, τ i p ≠ x) : tubeExtend
    τ F d x = d :=
  extend_apply' _ _ _ fun ⟨q, hq⟩ => hx q.1 q.2 hq

theorem thinCollar_mono {r r' : ℝ} (h : r ≤ r') : thinCollar τ r ⊆ thinCollar τ r' :=
  fun _ ⟨i, p, h0, h1, hp⟩ => ⟨i, p, h0, h1.trans_le h, hp⟩

namespace IsOpenTubeFamily

variable (hτ : L.IsOpenTubeFamily τ)
include hτ

/-- A periodic function of the tube coordinates is read correctly. -/
theorem tubeExtend_apply (hF : ∀ i t z, F i (t + 1, z) = F i (t, z)) (i : Fin L.numComponents)
    (p : ℝ × ℂ) : tubeExtend τ F d (τ i p) = F i p := by
  refine FactorsThrough.extend_apply (f := fun q : Fin L.numComponents × ℝ × ℂ => τ q.1 q.2)
    (fun q q' e => ?_) _ (i, p)
  obtain ⟨h1, h2, k, hk⟩ := hτ.eq_imp _ _ _ _ e
  obtain ⟨j, t, z⟩ := q
  obtain ⟨j', t', z'⟩ := q'
  simp only at h1 h2 hk ⊢
  subst h1 h2 hk
  have hP : Function.Periodic (fun s => F j (s, z)) 1 := fun s => hF j s z
  simpa using (hP.int_mul k t).symm

/-- Each tube is an open map. -/
theorem map_nhds_eq (i : Fin L.numComponents) (p : ℝ × ℂ) : map (τ i) (𝓝 p) = 𝓝 (τ i p) := by
  let D := (LinearEquiv.ofBijective (fderiv ℝ (τ i) p).toLinearMap
    (hτ.deriv_bijective i p)).toContinuousLinearEquiv
  exact (((hτ.smooth i).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
    (show fderiv ℝ (τ i) p = (D : ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3))) from
      ContinuousLinearMap.ext fun _ => rfl)).map_nhds_eq_of_equiv

/-- A continuous periodic function of the coordinates is continuous at the points of the tubes. -/
theorem continuousAt_tubeExtend [TopologicalSpace α] (hF : ∀ i t z, F i (t + 1, z) = F i (t, z))
    {i : Fin L.numComponents} {p : ℝ × ℂ} (hc : ContinuousAt (F i) p) :
    ContinuousAt (tubeExtend τ F d) (τ i p) := by
  rw [ContinuousAt, ← hτ.map_nhds_eq i p, tendsto_map'_iff, hτ.tubeExtend_apply hF]
  exact hc.tendsto.congr fun q => (hτ.tubeExtend_apply hF i q).symm

/-- A periodic function of the coordinates equal to the default beyond some radius is the default
near the points off the closed tubes of that radius. -/
theorem eventually_tubeExtend_eq (hF : ∀ i t z, F i (t + 1, z) = F i (t, z)) {R : ℝ}
    (hR : ∀ i p, R ≤ ‖p.2‖ → F i p = d) {x : (EuclideanSpace ℝ (Fin 3))}
        (hx : ∀ i p, ‖p.2‖ ≤ R → τ i p ≠ x) :
    ∀ᶠ y in 𝓝 x, tubeExtend τ F d y = d := by
  have hK : IsClosed (⋃ i, τ i '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R)) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (hτ.smooth i).continuous).isClosed
  have hxK : x ∉ ⋃ i, τ i '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) R) := fun h => by
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
    exact hx i p (mem_closedBall_zero_iff.1 hp.2) e
  filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
  by_cases hy' : ∃ i p, τ i p = y
  · obtain ⟨i, ⟨t, z⟩, rfl⟩ := hy'
    rw [hτ.tubeExtend_apply hF]
    refine hR i _ (le_of_not_gt fun hlt => hy (mem_iUnion.2 ⟨i, (Int.fract t, z),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hlt.le⟩, ?_⟩))
    have hP : Function.Periodic (fun s => τ i (s, z)) 1 := fun s => hτ.periodic i s z
    simpa [Int.self_sub_floor] using hP.sub_int_mul_eq ⌊t⌋ (x := t)
  · push Not at hy'
    exact tubeExtend_of_notMem hy'

/-- A periodic function of the coordinates equal to the default beyond some radius is
continuous. -/
theorem continuous_tubeExtend [TopologicalSpace α] (hF : ∀ i t z, F i (t + 1, z) = F i (t, z))
    (hc : ∀ i, Continuous (F i)) {R : ℝ} (hR : ∀ i p, R ≤ ‖p.2‖ → F i p = d) :
    Continuous (tubeExtend τ F d) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ i p, τ i p = x
  · obtain ⟨i, p, rfl⟩ := hx
    exact hτ.continuousAt_tubeExtend hF (hc i).continuousAt
  · push Not at hx
    exact continuousAt_const.congr ((hτ.eventually_tubeExtend_eq hF hR fun i p _ => hx i p).mono
      fun y hy => hy.symm)

theorem collarField_apply (i : Fin L.numComponents) (p : ℝ × ℂ) :
    collarField τ (τ i p) = -tubeSign (τ i) • fderiv ℝ (τ i) p (0, (2 * π * Complex.I) * p.2) :=
  hτ.tubeExtend_apply (fun i t z => by simp only [hτ.fderiv_add_one]) i p

theorem collarRadial_apply (i : Fin L.numComponents) (p : ℝ × ℂ) :
    collarRadial τ (τ i p) = max 0 (min 1 (4 - 4 * ‖p.2‖)) • fderiv ℝ (τ i) p (0, p.2) :=
  hτ.tubeExtend_apply (fun i t z => by simp only [hτ.fderiv_add_one]) i p

theorem turnWeight_apply (i : Fin L.numComponents) (p : ℝ × ℂ) :
    turnWeight τ (τ i p) = max 0 (min 1 (4 * ‖p.2‖ - 1)) :=
  hτ.tubeExtend_apply (fun _ _ _ => rfl) i p

theorem continuous_turnWeight : Continuous (turnWeight τ) :=
  hτ.continuous_tubeExtend (fun _ _ _ => rfl) (fun _ => by fun_prop) (R := 1 / 2) fun i p hp => by
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem continuous_collarRadial : Continuous (collarRadial τ) :=
  hτ.continuous_tubeExtend (fun i t z => by simp only [hτ.fderiv_add_one])
    (fun i => (continuous_const.max (continuous_const.min (continuous_const.sub
      (continuous_const.mul continuous_snd.norm)))).smul
        (((hτ.smooth i).continuous_fderiv (by simp)).clm_apply
          (continuous_const.prodMk continuous_snd))) (R := 1) fun i p hp => by
    rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_smul]

theorem turnWeight_eq_zero {x : (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ thinCollar τ (1 / 4)) :
    turnWeight τ x = 0 := by
  obtain ⟨i, p, -, hp, rfl⟩ := hx
  rw [hτ.turnWeight_apply, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Near the points off the link and off the collar of radius `3/4` the weight is one. -/
theorem eventually_turnWeight_eq_one {x : (EuclideanSpace ℝ (Fin 3))} (hL : x ∉ L.image)
    (hx : x ∉ thinCollar τ (3 / 4)) : turnWeight τ =ᶠ[𝓝 x] fun _ => 1 :=
  hτ.eventually_tubeExtend_eq (fun _ _ _ => rfl) (R := 1 / 2)
    (fun i p hp => by rw [min_eq_left (by linarith), max_eq_right zero_le_one]) fun i p hp e => by
    refine hx ⟨i, p, fun hz => hL (mem_iUnion.2 ⟨i, p.1, ?_⟩), by linarith, e⟩
    rw [← hτ.core, ← e, show p = (p.1, 0) from Prod.ext rfl hz]

/-- In the collars the fixed fields are independent. -/
theorem linearIndependent_collar (hs : ∀ i, tubeSign (τ i) ≠ 0) {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : x ∈ thinCollar τ (3 / 4)) :
    LinearIndependent ℝ ![collarField τ x, collarRadial τ x] := by
  obtain ⟨i, p, h0, hp, rfl⟩ := hx
  rw [hτ.collarField_apply, hτ.collarRadial_apply, min_eq_left (by linarith),
    max_eq_right zero_le_one, one_smul, ← map_smul]
  refine linearIndependent_pair_map _ (hτ.deriv_bijective i p).1
    (LinearIndependent.pair_iff.2 fun s t e => ?_)
  have e2 : ((s * -tubeSign (τ i) : ℝ) : ℂ) * ((2 * π * Complex.I) * p.2) + (t : ℂ) * p.2 = 0 := by
    simpa [Complex.real_smul, mul_assoc] using congrArg Prod.snd e
  have e3 : ((t : ℂ) + ((s * -tubeSign (τ i) * (2 * π) : ℝ) : ℂ) * Complex.I) * p.2 = 0 := by
    rw [← e2]; push_cast; ring
  rcases mul_eq_zero.1 e3 with e4 | e4
  · have hre := congrArg Complex.re e4
    have him := congrArg Complex.im e4
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
    exact ⟨(mul_eq_zero.1 ((mul_eq_zero.1 him).resolve_right (by positivity))).resolve_right
      (neg_ne_zero.2 (hs i)), hre⟩
  · exact absurd e4 h0

end IsOpenTubeFamily

/-- A section equal to the adapted direction up to some radius of the new solid tori is read in
space as the fixed field in the collar of that radius. -/
theorem IsSurgeryGluing.eqOn_pullVector_collarField {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        {o : ManifoldOrientation (𝓡 3) M}
    {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M}
    (g : L.IsSurgeryGluing o τ ψ σ) {X : ∀ x : M, TangentSpace (𝓡 3) x} {r : ℝ}
    (hX : ∀ i (p : ℝ × ℂ), ‖p.2‖ < r → (X (σ i p) : (EuclideanSpace ℝ (Fin 3))) =
      -tubeSign (τ i) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) p (1, 0)) :
    EqOn (pullVector (ψ ∘ toSphereThree) X) (collarField τ) (thinCollar τ r) := by
  rintro _ ⟨i, ⟨u, z⟩, hz, hzr, rfl⟩
  obtain ⟨p, hp, e, hA, -⟩ := g.differential_tube i u hz
  rw [g.tubes.collarField_apply]
  refine pullVector_eq_of_differential
    (g.isLocalDiffeomorphAt_exterior (g.tubes.apply_notMem_image (m := i) u hz)) ?_
  rw [map_smul, hA]
  show _ = (X (ψ (toSphereThree (τ i (u, z)))) : (EuclideanSpace ℝ (Fin 3)))
  rw [e]
  exact (hX i p (hp.trans_lt hzr)).symm

end Canon.Link

end

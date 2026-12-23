import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Revolution
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two tubes turning about a vertical axis

Two tubes of radius one over the unit circles about `(0, 0)` and `(3, 0)`, turned about the point
`(3/2, 0)` by the angle `θ t` at time `t`. For `θ = π` the tube starting over one circle ends over
the other, and the turning carries the straight tubes to the twisted ones fixing the bottom only.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.Tubes

open Revolution (coord timeCoord wedge surface)

/-- The first coordinate of the centre, on the side `ε`, at time `t`. -/
def centreX (θ ε t : ℝ) : ℝ := 3 / 2 + ε * (3 / 2 * Real.cos (θ * t))

/-- The second coordinate of the centre, on the side `ε`, at time `t`. -/
def centreY (θ ε t : ℝ) : ℝ := ε * (3 / 2 * Real.sin (θ * t))

/-- The signed distance from the plane between the two tubes. -/
def side (θ : ℝ) (q : SpaceTime) : ℝ :=
  Real.cos (θ * q.2) * (q.1 0 - 3 / 2) + Real.sin (θ * q.2) * q.1 1

/-- The sign of the tube near a point. -/
def sgn (θ : ℝ) (q : SpaceTime) : ℝ := if 0 < side θ q then 1 else -1

/-- The offset from the centre on the side `ε`. -/
def offsetX (θ ε : ℝ) (q : SpaceTime) : ℝ := q.1 0 - centreX θ ε q.2

/-- The offset from the centre on the side `ε`, second coordinate. -/
def offsetY (θ ε : ℝ) (q : SpaceTime) : ℝ := q.1 1 - centreY θ ε q.2

/-- The two tubes. -/
def carrier (θ : ℝ) : Set SpaceTime :=
  {q | q.1 2 = 0 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧
    offsetX θ (sgn θ q) q ^ 2 + offsetY θ (sgn θ q) q ^ 2 = 1}

variable {θ ε : ℝ} {q : SpaceTime}

theorem contDiff_centreX (θ ε : ℝ) : ContDiff ℝ ∞ (centreX θ ε) := by unfold centreX; fun_prop

theorem contDiff_centreY (θ ε : ℝ) : ContDiff ℝ ∞ (centreY θ ε) := by unfold centreY; fun_prop

theorem continuous_side (θ : ℝ) : Continuous (side θ) := by unfold side; fun_prop

theorem sgn_eq_one_or (θ : ℝ) (q : SpaceTime) : sgn θ q = 1 ∨ sgn θ q = -1 := by
  unfold sgn; split <;> simp

theorem side_eq (θ ε : ℝ) (q : SpaceTime) :
    side θ q = ε * (3 / 2) + (Real.cos (θ * q.2) * offsetX θ ε q +
      Real.sin (θ * q.2) * offsetY θ ε q) := by
  simp only [side, offsetX, offsetY, centreX, centreY]
  linear_combination ε * (3 / 2) * Real.cos_sq_add_sin_sq (θ * q.2)

/-- A point on the circle of the side `ε` lies strictly on that side. -/
theorem half_le_side (hε : ε = 1 ∨ ε = -1)
    (h : offsetX θ ε q ^ 2 + offsetY θ ε q ^ 2 = 1) : 1 / 2 ≤ ε * side θ q := by
  rw [side_eq θ ε q]
  have h1 := Real.cos_sq_add_sin_sq (θ * q.2)
  rcases hε with rfl | rfl <;>
    nlinarith [sq_nonneg (Real.cos (θ * q.2) + offsetX θ 1 q),
      sq_nonneg (Real.sin (θ * q.2) + offsetY θ 1 q),
      sq_nonneg (Real.cos (θ * q.2) - offsetX θ (-1) q),
      sq_nonneg (Real.sin (θ * q.2) - offsetY θ (-1) q)]

theorem sgn_eq (hε : ε = 1 ∨ ε = -1) (h : 0 < ε * side θ q) : sgn θ q = ε := by
  rcases hε with rfl | rfl
  · rw [one_mul] at h; simp [sgn, h]
  · have : ¬ 0 < side θ q := by linarith
    simp [sgn, this]

theorem mem_carrier_iff (hε : ε = 1 ∨ ε = -1) (h : 0 < ε * side θ q) :
    q ∈ carrier θ ↔ q.1 2 = 0 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧
      offsetX θ ε q ^ 2 + offsetY θ ε q ^ 2 = 1 := by
  rw [carrier, mem_ofPred_eq, sgn_eq hε h]

theorem mem_carrier_of (hε : ε = 1 ∨ ε = -1) (hz : q.1 2 = 0) (ht : q.2 ∈ Icc (0 : ℝ) 1)
    (h : offsetX θ ε q ^ 2 + offsetY θ ε q ^ 2 = 1) : q ∈ carrier θ :=
  (mem_carrier_iff hε ((one_half_pos).trans_le (half_le_side hε h))).2 ⟨hz, ht, h⟩

theorem sgn_side_pos (h : q ∈ carrier θ) : 0 < sgn θ q * side θ q :=
  (one_half_pos).trans_le (half_le_side (sgn_eq_one_or θ q) h.2.2)

theorem isCompact_carrier (θ : ℝ) : IsCompact (carrier θ) := by
  have key : carrier θ = ⋃ ε ∈ ({1, -1} : Set ℝ), {q : SpaceTime |
      q.1 2 = 0 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ offsetX θ ε q ^ 2 + offsetY θ ε q ^ 2 = 1} := by
    ext q
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨_, sgn_eq_one_or θ q, h⟩,
      fun ⟨_, hε, hz, ht, h⟩ => mem_carrier_of hε hz ht h⟩
  rw [key]
  refine (Set.toFinite _).isCompact_biUnion fun ε _ => ?_
  have hx : Continuous (centreX θ ε) := (contDiff_centreX θ ε).continuous
  have hy : Continuous (centreY θ ε) := (contDiff_centreY θ ε).continuous
  let shift : SpaceTime → SpaceTime := fun q =>
    (q.1 + !₂[centreX θ ε q.2, centreY θ ε q.2, 0], q.2)
  convert (Revolution.isCompact_surface (w := fun _ => (1 : ℝ)) continuous_const).image
    (show Continuous shift by fun_prop) using 1
  ext q
  constructor
  · rintro ⟨hz, ht, h⟩
    refine ⟨(q.1 - !₂[centreX θ ε q.2, centreY θ ε q.2, 0], q.2), ⟨?_, ht, ?_⟩, by simp [shift]⟩
    · simpa using hz
    · simpa [offsetX, offsetY] using h
  · rintro ⟨p, ⟨hz, ht, h⟩, rfl⟩
    exact ⟨by simpa [shift] using hz, ht, by simpa [shift, offsetX, offsetY] using h⟩

/-- The orienting form of the two tubes. -/
def form (θ : ℝ) (q : SpaceTime) : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
  (2 * offsetX θ (sgn θ q) q) • wedge timeCoord (coord 1) +
    (2 * offsetY θ (sgn θ q) q) • wedge (coord 0) timeCoord +
    (2 * (offsetX θ (sgn θ q) q * deriv (centreX θ (sgn θ q)) q.2 +
      offsetY θ (sgn θ q) q * deriv (centreY θ (sgn θ q)) q.2)) • wedge (coord 0) (coord 1)

theorem form_apply (θ : ℝ) (q u v : SpaceTime) :
    form θ q u v = 2 * offsetX θ (sgn θ q) q * (u.2 * v.1 1 - u.1 1 * v.2) +
      2 * offsetY θ (sgn θ q) q * (u.1 0 * v.2 - u.2 * v.1 0) +
      2 * (offsetX θ (sgn θ q) q * deriv (centreX θ (sgn θ q)) q.2 +
        offsetY θ (sgn θ q) q * deriv (centreY θ (sgn θ q)) q.2) *
        (u.1 0 * v.1 1 - u.1 1 * v.1 0) := by
  simp [form, wedge, coord, timeCoord]

theorem eventually_sgn_eq (h : q ∈ carrier θ) :
    ∀ᶠ p in 𝓝 q, sgn θ p = sgn θ q :=
  Eventually.mono ((isOpen_lt continuous_const
    ((continuous_const (y := sgn θ q)).mul (continuous_side θ))).mem_nhds (sgn_side_pos h))
    fun _ hp => sgn_eq (sgn_eq_one_or θ q) hp

theorem continuousOn_form (θ : ℝ) : ContinuousOn (form θ) (carrier θ) := fun q hq => by
  refine ContinuousAt.continuousWithinAt ?_
  set ε := sgn θ q
  have hx : Continuous (deriv (centreX θ ε)) := (contDiff_centreX θ ε).continuous_deriv (by simp)
  have hy : Continuous (deriv (centreY θ ε)) := (contDiff_centreY θ ε).continuous_deriv (by simp)
  have hx0 : Continuous (centreX θ ε) := (contDiff_centreX θ ε).continuous
  have hy0 : Continuous (centreY θ ε) := (contDiff_centreY θ ε).continuous
  have hox : Continuous (offsetX θ ε) := by unfold offsetX; fun_prop
  have hoy : Continuous (offsetY θ ε) := by unfold offsetY; fun_prop
  have h0 : Continuous fun p : SpaceTime => (2 * offsetX θ ε p) • wedge timeCoord (coord 1) :=
    (continuous_const.mul hox).smul continuous_const
  have h1 : Continuous fun p : SpaceTime => (2 * offsetY θ ε p) • wedge (coord 0) timeCoord :=
    (continuous_const.mul hoy).smul continuous_const
  have h2 : Continuous fun p : SpaceTime => (2 * (offsetX θ ε p * deriv (centreX θ ε) p.2 +
      offsetY θ ε p * deriv (centreY θ ε) p.2)) • wedge (coord 0) (coord 1) :=
    (continuous_const.mul ((hox.mul (hx.comp continuous_snd)).add
      (hoy.mul (hy.comp continuous_snd)))).smul continuous_const
  have : ContinuousAdd (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) :=
    @SeminormedAddCommGroup.toIsTopologicalAddGroup _
      ContinuousLinearMap.toNormedAddCommGroup.toSeminormedAddCommGroup |>.toContinuousAdd
  refine ((h0.add h1).add h2).continuousAt.congr ?_
  filter_upwards [eventually_sgn_eq hq] with p hp
  simp [form, hp, ε]

/-- The linearised equations of the two tubes. -/
theorem of_mem_tangentSpan {u : SpaceTime} (hq : q ∈ carrier θ)
    (hu : u ∈ Submodule.span ℝ (tangentConeAt ℝ (carrier θ) q)) :
    u.1 2 = 0 ∧ 2 * offsetX θ (sgn θ q) q * u.1 0 + 2 * offsetY θ (sgn θ q) q * u.1 1 =
      2 * (offsetX θ (sgn θ q) q * deriv (centreX θ (sgn θ q)) q.2 +
        offsetY θ (sgn θ q) q * deriv (centreY θ (sgn θ q)) q.2) * u.2 := by
  set ε := sgn θ q
  have h2 := tangentSpan_le_ker (S := carrier θ) (coord 2).hasFDerivAt
    (eventually_nhdsWithin_of_forall fun p hp => by simp [coord, hp.1, hq.1]) hu
  have hd := (((coord 0).hasFDerivAt (x := q)).sub
    (((contDiff_centreX θ ε).differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      (timeCoord.hasFDerivAt (x := q)))).pow 2
  have he := (((coord 1).hasFDerivAt (x := q)).sub
    (((contDiff_centreY θ ε).differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
      (timeCoord.hasFDerivAt (x := q)))).pow 2
  have h := tangentSpan_le_ker (S := carrier θ) (hd.add he) (by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_sgn_eq hq)] with p hp hs
    have hp' : offsetX θ (sgn θ q) p ^ 2 + offsetY θ (sgn θ q) p ^ 2 = 1 := hs ▸ hp.2.2
    exact (show _ = (1 : ℝ) from hp').trans (show (1 : ℝ) = _ from hq.2.2.symm)) hu
  simp [coord, timeCoord] at h2 h
  refine ⟨h2, ?_⟩
  simp only [offsetX, offsetY]
  linarith

/-- The form does not vanish on a tangent plane. -/
theorem form_ne_zero {u v : SpaceTime} (hq : q ∈ carrier θ)
    (hu : u ∈ Submodule.span ℝ (tangentConeAt ℝ (carrier θ) q))
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ (carrier θ) q))
    (hlin : LinearIndependent ℝ ![u, v]) : form θ q u v ≠ 0 := by
  obtain ⟨hu2, hu'⟩ := of_mem_tangentSpan hq hu
  obtain ⟨hv2, hv'⟩ := of_mem_tangentSpan hq hv
  rw [form_apply]
  refine Revolution.area_ne_zero ?_ hu' hv' fun c d h₀ h₁ hₜ => ?_
  · nlinarith [hq.2.2, sq_nonneg (2 * (offsetX θ (sgn θ q) q * deriv (centreX θ (sgn θ q)) q.2 +
      offsetY θ (sgn θ q) q * deriv (centreY θ (sgn θ q)) q.2))]
  · rw [LinearIndependent.pair_iff] at hlin
    exact hlin c d (Prod.ext (PiLp.ext fun i => by fin_cases i <;> simp [h₀, h₁, hu2, hv2])
      (by simp [hₜ]))

/-- Near each of its points the two tubes have coordinates as a cobordism needs. -/
theorem exists_chart (hq : q ∈ carrier θ) :
    ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
      q ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ carrier θ ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  set ε := sgn θ q
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[centreX θ ε t, centreY θ ε t, 0]
  have hc : ContDiff ℝ ∞ c := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [c, contDiff_centreX, contDiff_centreY, contDiff_const]
  have hto : ContDiff ℝ ∞ fun p : SpaceTime => (p.1 - c p.2, p.2) :=
    (contDiff_fst.sub (hc.comp contDiff_snd)).prodMk contDiff_snd
  have hinv : ContDiff ℝ ∞ fun p : SpaceTime => (p.1 + c p.2, p.2) :=
    (contDiff_fst.add (hc.comp contDiff_snd)).prodMk contDiff_snd
  let h : SpaceTime ≃ₜ SpaceTime :=
    { toFun := fun p => (p.1 - c p.2, p.2)
      invFun := fun p => (p.1 + c p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := hto.continuous
      continuous_invFun := hinv.continuous }
  have hp : h q ∈ surface fun _ => (1 : ℝ) :=
    ⟨by simpa [h, c] using hq.1, hq.2.1, by simpa [h, c, offsetX, offsetY] using hq.2.2⟩
  obtain ⟨φ, hpφ, hs, hs', hslab, hmem⟩ :=
    Revolution.exists_chart_rim contDiff_const hp one_pos
  refine ⟨(h.toOpenPartialHomeomorph.trans φ).restrOpen {p | 0 < ε * side θ p}
    (isOpen_lt continuous_const (continuous_const.mul (continuous_side θ))),
    ⟨⟨mem_univ _, hpφ⟩, sgn_side_pos hq⟩, hs.comp hto.contDiffOn fun x hx => hx.1.2,
    hinv.comp_contDiffOn (hs'.mono fun y hy => hy.1.1), fun x hx => hslab (h x) hx.1.2,
    fun x hx => ?_⟩
  rw [mem_carrier_iff (sgn_eq_one_or θ q) hx.2]
  refine Iff.trans ?_ (hmem (h x) hx.1.2)
  simp [Revolution.mem_surface, h, c, offsetX, offsetY, ε]

/-- The velocity of a point that moves with the centre of the tube on the side `ε`. -/
def rising (θ ε t : ℝ) : SpaceTime :=
  (!₂[deriv (centreX θ ε) t, deriv (centreY θ ε) t, 0], 1)

/-- The unit circle about `(3 m, 0)` and its velocity. -/
theorem unitCircleAt_eq (m s : ℝ) :
    Link.unitCircleAt m s =
        !₂[3 * m + Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0] ∧
      deriv (Link.unitCircleAt m) s = !₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * s),
        2 * Real.pi * Real.cos (2 * Real.pi * s), 0] := by
  refine ⟨rfl, ?_⟩
  rw [← FlatDisc.deriv_unitCircleAt s, show Link.unitCircleAt m =
    fun u => !₂[3 * m, 0, 0] + Link.unitCircleAt 0 u from funext fun u => by
      ext j; fin_cases j <;> simp [Link.unitCircleAt], deriv_const_add]

/-- At a time when the tubes lie over the two circles their slice is the standard unlink of two
components, and a rising vector followed by the velocity is positive. -/
theorem slice_unlink_two {t σ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hσ : σ = 1 ∨ σ = -1)
    (hcos : Real.cos (θ * t) = σ) (hsin : Real.sin (θ * t) = 0) :
    {x | (x, t) ∈ carrier θ} = (Link.unlink 2).image ∧
      ∀ i s, ∃ w : SpaceTime, 0 < w.2 ∧ ((Link.unlink 2).curve i s, t) ∈ carrier θ ∧
        w ∈ Submodule.span ℝ (tangentConeAt ℝ (carrier θ) ((Link.unlink 2).curve i s, t)) ∧
        (deriv ((Link.unlink 2).curve i) s, 0) ∈
          Submodule.span ℝ (tangentConeAt ℝ (carrier θ) ((Link.unlink 2).curve i s, t)) ∧
        0 < form θ ((Link.unlink 2).curve i s, t) w (deriv ((Link.unlink 2).curve i) s, 0) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let ε : Fin 2 → ℝ := fun i => σ * (2 * (i : ℝ) - 1)
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    fin_cases i <;> rcases hσ with rfl | rfl <;> norm_num [ε]
  have hcx : ∀ i : Fin 2, centreX θ (ε i) t = 3 * (i : ℝ) := fun i => by
    rw [centreX, hcos]
    linear_combination (3 / 2 * (2 * (i : ℝ) - 1)) * hσσ
  have hcy : ∀ i : Fin 2, centreY θ (ε i) t = 0 := fun i => by simp [centreY, hsin]
  have hoff : ∀ (i : Fin 2) (s : ℝ),
      offsetX θ (ε i) (Link.unitCircleAt (i : ℝ) s, t) = Real.cos (2 * Real.pi * s) ∧
      offsetY θ (ε i) (Link.unitCircleAt (i : ℝ) s, t) = Real.sin (2 * Real.pi * s) := fun i s =>
    ⟨by simp [offsetX, hcx, Link.unitCircleAt], by simp [offsetY, hcy, Link.unitCircleAt]⟩
  have hmem : ∀ (i : Fin 2) (s : ℝ), (Link.unitCircleAt (i : ℝ) s, t) ∈ carrier θ := fun i s =>
    mem_carrier_of (hε i) (by simp [Link.unitCircleAt]) ht
      (by rw [(hoff i s).1, (hoff i s).2, Real.cos_sq_add_sin_sq])
  constructor
  · ext x
    simp only [Link.image, Link.unlink, mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro hx
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, sgn θ (x, t) = ε i := by
        rcases sgn_eq_one_or θ (x, t) with h | h <;> rcases hσ with rfl | rfl <;> rw [h]
        exacts [⟨1, by norm_num [ε]⟩, ⟨0, by norm_num [ε]⟩, ⟨0, by norm_num [ε]⟩,
          ⟨1, by norm_num [ε]⟩]
      obtain ⟨hz, -, he⟩ := hx
      rw [hi] at he
      simp only [offsetX, offsetY, hcx, hcy, sub_zero] at he
      have hy : (!₂[x 0 - 3 * (i : ℝ), x 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          (Link.unlink 1).image := by
        rw [FlatDisc.image_unlink_one]
        simp [he]
      obtain ⟨j, s, hs⟩ := by
        simpa only [Link.image, Link.unlink, mem_iUnion, mem_range] using hy
      refine ⟨i, s, ?_⟩
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hs
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hs
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp [Link.unitCircleAt] at h0 h1
      ext k
      fin_cases k <;> simp [Link.unitCircleAt, h0, h1]
      exact hz.symm
    · rintro ⟨i, s, rfl⟩
      exact hmem i s
  intro i s
  change Fin 2 at i
  have hsg : ∀ s, sgn θ (Link.unitCircleAt (i : ℝ) s, t) = ε i := fun s =>
    sgn_eq (hε i) ((one_half_pos).trans_le (half_le_side (hε i)
      (by rw [(hoff i s).1, (hoff i s).2, Real.cos_sq_add_sin_sq])))
  have hcurve : (Link.unlink 2).curve i = Link.unitCircleAt (i : ℝ) := rfl
  rw [hcurve]
  refine ⟨rising θ (ε i) t, one_pos, hmem i s, ?_, ?_, ?_⟩
  · let γ : ℝ → SpaceTime := fun u => (!₂[centreX θ (ε i) u + Real.cos (2 * Real.pi * s),
      centreY θ (ε i) u + Real.sin (2 * Real.pi * s), 0], u)
    have hγ0 : γ t = (Link.unitCircleAt (i : ℝ) s, t) := by
      simp [γ, hcx, hcy, Link.unitCircleAt]
    have hd : HasDerivAt γ (rising θ (ε i) t) t := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_id t)
      have hpi : HasDerivAt (fun u => (![centreX θ (ε i) u + Real.cos (2 * Real.pi * s),
          centreY θ (ε i) u + Real.sin (2 * Real.pi * s), 0] : Fin 3 → ℝ))
          ![deriv (centreX θ (ε i)) t, deriv (centreY θ (ε i)) t, 0] t := by
        refine hasDerivAt_pi.2 fun j => ?_
        fin_cases j
        · exact ((contDiff_centreX θ (ε i)).differentiable (by simp) t).hasDerivAt.add_const _
        · exact ((contDiff_centreY θ (ε i)).differentiable (by simp) t).hasDerivAt.add_const _
        · simpa using hasDerivAt_const t (0 : ℝ)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
    rw [← hγ0]
    exact mem_tangentSpan_of_hasDerivWithinAt (S := carrier θ) (A := Icc 0 1)
      hd.hasDerivWithinAt ((uniqueDiffOn_Icc one_pos t ht).accPt) fun u hu =>
        mem_carrier_of (hε i) (by simp [γ]) hu (by simp [γ, offsetX, offsetY])
  · exact mem_tangentSpan_of_eventually (γ := fun u => (Link.unitCircleAt (i : ℝ) u, t)) (a := s)
      ((((Link.unlink 2).smooth i).differentiable (by simp) s).hasDerivAt.prodMk
        (hasDerivAt_const s t)) (Eventually.of_forall (hmem i))
  · rw [form_apply, hsg s, (hoff i s).1, (hoff i s).2, (unitCircleAt_eq _ s).2]
    simp [rising]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s), Real.pi_pos,
      mul_nonneg Real.pi_pos.le (sq_nonneg (Real.cos (2 * Real.pi * s) * deriv (centreX θ (ε i)) t +
        Real.sin (2 * Real.pi * s) * deriv (centreY θ (ε i)) t))]

/-- Turning space by the angle `θ t` at time `t` about the point `(3/2, 0)`. -/
def turnMap (θ : ℝ) (q : SpaceTime) : SpaceTime :=
  (!₂[3 / 2 + Real.cos (θ * q.2) * (q.1 0 - 3 / 2) - Real.sin (θ * q.2) * q.1 1,
    Real.sin (θ * q.2) * (q.1 0 - 3 / 2) + Real.cos (θ * q.2) * q.1 1, q.1 2], q.2)

theorem turnMap_neg (θ : ℝ) (q : SpaceTime) : turnMap (-θ) (turnMap θ q) = q := by
  refine Prod.ext (PiLp.ext fun i => ?_) rfl
  have h := Real.cos_sq_add_sin_sq (θ * q.2)
  fin_cases i <;> simp [turnMap, neg_mul]
  · linear_combination (q.1 0 - 3 / 2) * h
  · linear_combination q.1 1 * h

/-- Turning as a bijection of space-time. -/
def turn (θ : ℝ) : SpaceTime ≃ SpaceTime where
  toFun := turnMap θ
  invFun := turnMap (-θ)
  left_inv := turnMap_neg θ
  right_inv q := by simpa using turnMap_neg (-θ) q

theorem contDiff_turnMap : ContDiff ℝ ∞ fun p : ℝ × SpaceTime => turnMap p.1 p.2 := by
  refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (by fun_prop)
  fin_cases i <;> simp <;> fun_prop

theorem offset_turn (θ ε : ℝ) (q : SpaceTime) :
    offsetX θ ε (turnMap θ q) = Real.cos (θ * q.2) * offsetX 0 ε q -
        Real.sin (θ * q.2) * offsetY 0 ε q ∧
      offsetY θ ε (turnMap θ q) = Real.sin (θ * q.2) * offsetX 0 ε q +
        Real.cos (θ * q.2) * offsetY 0 ε q := by
  constructor <;> simp [offsetX, offsetY, centreX, centreY, turnMap] <;> ring

theorem sgn_turn (θ : ℝ) (q : SpaceTime) : sgn θ (turnMap θ q) = sgn 0 q := by
  have h : side θ (turnMap θ q) = side 0 q := by
    simp [side, turnMap]
    linear_combination (q.1 0 - 3 / 2) * Real.cos_sq_add_sin_sq (θ * q.2)
  simp [sgn, h]

theorem mem_carrier_turn_iff (θ : ℝ) (q : SpaceTime) :
    turnMap θ q ∈ carrier θ ↔ q ∈ carrier 0 := by
  have key : ∀ ε, offsetX θ ε (turnMap θ q) ^ 2 + offsetY θ ε (turnMap θ q) ^ 2 =
      offsetX 0 ε q ^ 2 + offsetY 0 ε q ^ 2 := fun ε => by
    rw [(offset_turn θ ε q).1, (offset_turn θ ε q).2]
    linear_combination (offsetX 0 ε q ^ 2 + offsetY 0 ε q ^ 2) *
      Real.cos_sq_add_sin_sq (θ * q.2)
  simp only [carrier, mem_ofPred_eq, sgn_turn, key]
  simp [turnMap]

theorem turn_image (θ : ℝ) : turn θ '' carrier 0 = carrier θ := by
  ext q
  rw [mem_image_equiv]
  show turnMap (-θ) q ∈ carrier 0 ↔ _
  rw [← mem_carrier_turn_iff θ]
  exact iff_of_eq (congrArg (· ∈ carrier θ) (by simpa using turnMap_neg (-θ) q))

/-- The differential of the turning. -/
theorem fderiv_turnMap (θ : ℝ) (q u : SpaceTime) :
    fderiv ℝ (turnMap θ) q u =
      (!₂[Real.cos (θ * q.2) * u.1 0 - Real.sin (θ * q.2) * u.1 1 -
            θ * u.2 * (Real.sin (θ * q.2) * (q.1 0 - 3 / 2) + Real.cos (θ * q.2) * q.1 1),
          Real.sin (θ * q.2) * u.1 0 + Real.cos (θ * q.2) * u.1 1 +
            θ * u.2 * (Real.cos (θ * q.2) * (q.1 0 - 3 / 2) - Real.sin (θ * q.2) * q.1 1),
          u.1 2], u.2) := by
  have hd : Differentiable ℝ (turnMap θ) :=
    (contDiff_turnMap.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ fun p : SpaceTime => (θ, p))).differentiable (by simp)
  have hl : ∀ a b : ℝ, HasDerivAt (fun r => a + r * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hline : HasDerivAt (fun r : ℝ => q + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
  refine ((hd q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique ?_
  have hC := ((hl q.2 u.2).const_mul θ).cos
  have hS := ((hl q.2 u.2).const_mul θ).sin
  have hX := (hl (q.1 0) (u.1 0)).sub_const (3 / 2)
  have hY := hl (q.1 1) (u.1 1)
  have hpi : HasDerivAt (fun r : ℝ =>
      (![3 / 2 + Real.cos (θ * (q.2 + r * u.2)) * (q.1 0 + r * u.1 0 - 3 / 2) -
          Real.sin (θ * (q.2 + r * u.2)) * (q.1 1 + r * u.1 1),
        Real.sin (θ * (q.2 + r * u.2)) * (q.1 0 + r * u.1 0 - 3 / 2) +
          Real.cos (θ * (q.2 + r * u.2)) * (q.1 1 + r * u.1 1),
        q.1 2 + r * u.1 2] : Fin 3 → ℝ))
      ![Real.cos (θ * q.2) * u.1 0 - Real.sin (θ * q.2) * u.1 1 -
          θ * u.2 * (Real.sin (θ * q.2) * (q.1 0 - 3 / 2) + Real.cos (θ * q.2) * q.1 1),
        Real.sin (θ * q.2) * u.1 0 + Real.cos (θ * q.2) * u.1 1 +
          θ * u.2 * (Real.cos (θ * q.2) * (q.1 0 - 3 / 2) - Real.sin (θ * q.2) * q.1 1),
        u.1 2] 0 := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · exact (((hC.mul hX).const_add (3 / 2)).sub (hS.mul hY)).congr_deriv (by simp; ring)
    · exact ((hS.mul hX).add (hC.mul hY)).congr_deriv (by simp; ring)
    · exact hl (q.1 2) (u.1 2)
  refine (((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi).prodMk
    (hl q.2 u.2)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  refine Prod.ext (PiLp.ext fun j => ?_) ?_
  · fin_cases j <;> simp [turnMap]
  · simp [turnMap]

theorem deriv_centre (θ ε t : ℝ) :
    deriv (centreX θ ε) t = -(θ * centreY θ ε t) ∧
      deriv (centreY θ ε) t = θ * (centreX θ ε t - 3 / 2) := by
  have h := (hasDerivAt_id t).const_mul θ
  constructor
  · exact (((h.cos.const_mul (3 / 2)).const_mul ε).const_add (3 / 2)).deriv.trans
      (by simp [centreY]; ring)
  · exact ((h.sin.const_mul (3 / 2)).const_mul ε).deriv.trans (by simp [centreX]; ring)

/-- A rotation at a speed proportional to time multiplies the area along the gradient of a
horizontal unit vector by a positive factor. -/
theorem turn_area_pos {c s θ e dx dy u₀ u₁ uₜ v₀ v₁ vₜ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hd : dx ^ 2 + dy ^ 2 = 1) (hu : dx * u₀ + dy * u₁ = 0) (hv : dx * v₀ + dy * v₁ = 0)
    (h : 0 < dx * (uₜ * v₁ - u₁ * vₜ) + dy * (u₀ * vₜ - uₜ * v₀)) :
    0 < (c * dx - s * dy) *
          (uₜ * (s * v₀ + c * v₁ + θ * vₜ * (c * (dx + e) - s * dy)) -
            (s * u₀ + c * u₁ + θ * uₜ * (c * (dx + e) - s * dy)) * vₜ) +
        (s * dx + c * dy) *
          ((c * u₀ - s * u₁ - θ * uₜ * (s * (dx + e) + c * dy)) * vₜ -
            uₜ * (c * v₀ - s * v₁ - θ * vₜ * (s * (dx + e) + c * dy))) +
        ((c * dx - s * dy) * -(θ * (s * e)) + (s * dx + c * dy) * (θ * (c * e))) *
          ((c * u₀ - s * u₁ - θ * uₜ * (s * (dx + e) + c * dy)) *
              (s * v₀ + c * v₁ + θ * vₜ * (c * (dx + e) - s * dy)) -
            (s * u₀ + c * u₁ + θ * uₜ * (c * (dx + e) - s * dy)) *
              (c * v₀ - s * v₁ - θ * vₜ * (s * (dx + e) + c * dy))) := by
  obtain ⟨a, rfl, rfl⟩ : ∃ a, u₀ = -(a * dy) ∧ u₁ = a * dx :=
    ⟨dx * u₁ - dy * u₀, by linear_combination -u₀ * hd + dx * hu,
      by linear_combination -u₁ * hd + dy * hu⟩
  obtain ⟨b, rfl, rfl⟩ : ∃ b, v₀ = -(b * dy) ∧ v₁ = b * dx :=
    ⟨dx * v₁ - dy * v₀, by linear_combination -v₀ * hd + dx * hv,
      by linear_combination -v₁ * hd + dy * hv⟩
  have hW : 0 < uₜ * b - vₜ * a := by nlinarith
  refine lt_of_lt_of_eq
    (mul_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (θ * e * dy))) hW) ?_
  linear_combination
    -(uₜ * b - vₜ * a) * ((dx ^ 2 + dy ^ 2) + (θ * e * dy) ^ 2 * (c ^ 2 + s ^ 2 + 1)) * hcs -
      (uₜ * b - vₜ * a) * hd

/-- Turning carries positive frames of the straight tubes to those of the turned ones. -/
theorem form_turn_pos (θ : ℝ) {q u v : SpaceTime} (hq : q ∈ carrier 0)
    (hu : u ∈ Submodule.span ℝ (tangentConeAt ℝ (carrier 0) q))
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ (carrier 0) q)) (h : 0 < form 0 q u v) :
    0 < form θ (turnMap θ q) (fderiv ℝ (turnMap θ) q u) (fderiv ℝ (turnMap θ) q v) := by
  obtain ⟨-, hu'⟩ := of_mem_tangentSpan hq hu
  obtain ⟨-, hv'⟩ := of_mem_tangentSpan hq hv
  have hd := hq.2.2
  rw [(deriv_centre 0 (sgn 0 q) _).1, (deriv_centre 0 (sgn 0 q) _).2] at hu' hv'
  rw [form_apply, (deriv_centre 0 (sgn 0 q) _).1, (deriv_centre 0 (sgn 0 q) _).2] at h
  rw [form_apply, fderiv_turnMap, fderiv_turnMap, sgn_turn,
    (deriv_centre θ (sgn 0 q) _).1, (deriv_centre θ (sgn 0 q) _).2,
    (offset_turn θ _ q).1, (offset_turn θ _ q).2]
  have hX : q.1 0 - 3 / 2 = offsetX 0 (sgn 0 q) q + sgn 0 q * (3 / 2) := by
    simp [offsetX, centreX]; ring
  have hY : q.1 1 = offsetY 0 (sgn 0 q) q := by simp [offsetY, centreY]
  simp only [hX, hY]
  set dx := offsetX 0 (sgn 0 q) q
  set dy := offsetY 0 (sgn 0 q) q
  simp only [zero_mul, neg_zero, mul_zero, add_zero] at hu' hv' h
  have key := turn_area_pos (θ := θ) (e := sgn 0 q * (3 / 2)) (u₀ := u.1 0) (u₁ := u.1 1)
    (uₜ := u.2) (v₀ := v.1 0) (v₁ := v.1 1) (vₜ := v.2) (Real.cos_sq_add_sin_sq (θ * q.2)) hd
    (by linarith) (by linarith) (by linarith)
  refine lt_of_lt_of_eq (mul_pos two_pos key) ?_
  simp [turnMap, centreX, centreY]
  ring

/-- A point of the circle about `(3, 0)`. -/
def rightPoint : EuclideanSpace ℝ (Fin 3) := !₂[(4 : ℝ), 0, 0]

/-- The straight tubes join a point of a circle to itself. -/
theorem joinedIn_straight : JoinedIn (carrier 0) (rightPoint, 0) (rightPoint, 1) := by
  refine JoinedIn.ofLine (f := fun t : ℝ => ((rightPoint, t) : SpaceTime))
    (Continuous.continuousOn (by fun_prop)) rfl rfl ?_
  rintro _ ⟨t, ht, rfl⟩
  exact mem_carrier_of (ε := 1) (Or.inl rfl) (by simp [rightPoint]) ht
    (by simp [offsetX, offsetY, centreX, centreY, rightPoint]; norm_num)

/-- The twisted tubes do not join that point to itself. -/
theorem not_joinedIn_twisted :
    ¬ JoinedIn (carrier Real.pi) (rightPoint, 0) (rightPoint, 1) := by
  intro h
  obtain ⟨γ, hγ⟩ := h
  have h0 : 0 < side Real.pi (γ 0) := by rw [γ.source]; simp [side, rightPoint]; norm_num
  have h1 : side Real.pi (γ 1) < 0 := by rw [γ.target]; simp [side, rightPoint]; norm_num
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0
    ((continuous_side Real.pi).comp γ.continuous) ⟨h1.le, h0.le⟩
  have := sgn_side_pos (hγ t)
  simp only [Function.comp_apply] at ht
  rw [ht, mul_zero] at this
  exact lt_irrefl 0 this

end Canon.Tubes

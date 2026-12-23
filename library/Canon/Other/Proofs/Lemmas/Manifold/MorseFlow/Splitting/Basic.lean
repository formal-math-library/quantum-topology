import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Levels transverse to a flow

A function that increases along a vector field at each point of its zero level cuts the manifold
in two. Two such cuts which divide the zeros of the field in the same way are carried into each
other by a flow, as their levels meet the same orbits, each of them once.

## Main definitions

* `IsFlowCut X h`: the zero level of `h` is transverse to `X`, crossed upwards.
* `IsFlowMovable U V`: a chain of flows carries `U` to `V`.

## Main results

* `IsFlowCut.isFlowMovable`: cuts with the same division of the zeros are moved into each other.
* `IsFlowCut.eventually_of_continuous`: a field varying continuously keeps its cuts.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The smooth function `h` increases along `X` at each point of its zero level. -/
structure IsFlowCut (X : M → EuclideanSpace ℝ (Fin n)) (h : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h
  pos : ∀ x, h x = 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x)

/-- A finite chain of times-one maps of flows carries `U` onto `V`. -/
def IsFlowMovable (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (U V : Set M) : Prop :=
  Relation.ReflTransGen (fun A B => ∃ (ψ : ℝ → M → M) (Y : M → EuclideanSpace ℝ (Fin n)),
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) ∧
      IsFlowOf ψ Y ∧ ψ 1 '' A = B) U V

/-- Being moved by flows is symmetric: the reversed flows move back. -/
theorem IsFlowMovable.symm {U V : Set M} (h : IsFlowMovable n U V) : IsFlowMovable n V U := by
  refine Relation.ReflTransGen.head_induction_on h .refl fun {A B} hAB _ hBV => hBV.tail ?_
  obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hAB
  refine ⟨fun t => ψ (-t), fun x => -Y x, hY.neg_section, hψ.reverse, ?_⟩
  rw [image_image]
  simp [hψ.neg_apply]

/-- The rate of a function along a field, read off an orbit. -/
theorem IsFlowOf.differential_eq_of_hasDerivAt {X : M → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → M → M} (hφ : IsFlowOf φ X) {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    {x : M} {d : ℝ} (hd : HasDerivAt (fun t => u (φ t x)) d 0) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) = d := by
  have := (hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0).unique hd
  rwa [hφ.map_zero] at this

/-- The rate of a smooth function along a smooth field is continuous. -/
theorem continuous_differential_apply {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :
    Continuous fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x) :=
  (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
    ((hu.continuous_tangentMap (by simp)).comp hX.continuous)

namespace IsFlowCut

variable {X : M → EuclideanSpace ℝ (Fin n)} {h h' : M → ℝ} {φ : ℝ → M → M}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The level contains no zero of the field. -/
theorem ne_zero_of_field_eq_zero (hh : IsFlowCut X h) {x : M} (hx : X x = 0) : h x ≠ 0 :=
  fun h0 => by
    have := hh.pos x h0
    rw [hx, map_zero] at this
    exact lt_irrefl _ this

/-- An orbit on or above the level is above it ever after. -/
theorem pos_of_lt (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} {s t : ℝ}
    (hs : 0 ≤ h (φ s x)) (hst : s < t) : 0 < h (φ t x) := by
  have hd := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x
  have hc : Continuous fun u => h (φ u x) :=
    continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have hpos : ∀ u, h (φ u x) = 0 → ∀ᶠ v in 𝓝[>] u, 0 < h (φ v x) := by
    intro u hu
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 (hd u)).mono_left
        (nhdsWithin_mono u fun v (hv : u < v) => (hv.ne' : v ≠ u))).eventually
        (eventually_gt_nhds (hh.pos _ hu)), self_mem_nhdsWithin] with v hv (huv : u < v)
    rw [slope_def_field, hu, sub_zero] at hv
    exact (div_pos_iff_of_pos_right (sub_pos.2 huv)).1 hv
  have hge : ∀ u ∈ Icc s t, 0 ≤ h (φ u x) := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      ((isClosed_le continuous_const hc).inter isClosed_Icc) hs fun u hu hsub => ?_
    rcases (show (0 : ℝ) ≤ h (φ u x) from hsub (right_mem_Icc.2 hu.1)).eq_or_lt with he | hlt
    · exact (hpos u he.symm).mono fun v hv => hv.le
    · exact mem_nhdsWithin_of_mem_nhds ((hc.tendsto u).eventually (eventually_ge_nhds hlt))
  rcases (hge t (right_mem_Icc.2 hst.le)).eq_or_lt with he | hlt
  swap
  · exact hlt
  exfalso
  have hneg : ∀ᶠ v in 𝓝[<] t, h (φ v x) < 0 := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 (hd t)).mono_left
        (nhdsWithin_mono t fun v (hv : v < t) => (hv.ne : v ≠ t))).eventually
        (eventually_gt_nhds (hh.pos _ he.symm)), self_mem_nhdsWithin] with v hv (hvt : v < t)
    rw [slope_def_field, ← he, sub_zero] at hv
    exact ((div_pos_iff.1 hv).resolve_left fun h' => by linarith [h'.2]).1
  obtain ⟨v, hv, hvI⟩ := (hneg.and (Ioo_mem_nhdsLT hst)).exists
  linarith [hge v ⟨hvI.1.le, hvI.2.le⟩]

/-- An orbit crosses the level once at most. -/
theorem eq_of_zero (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} {s t : ℝ}
    (hs : h (φ s x) = 0) (ht : h (φ t x) = 0) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd ht (hh.pos_of_lt hφ hs.ge h1).ne'
  · exact h1
  · exact absurd hs (hh.pos_of_lt hφ ht.ge h1).ne'

/-- The orbits that meet the level. -/
def crossed (φ : ℝ → M → M) (h : M → ℝ) : Set M := {x | ∃ t, h (φ t x) = 0}

/-- The time at which an orbit has come from the level. -/
def crossTime (φ : ℝ → M → M) (h : M → ℝ) (x : M) : ℝ :=
  Classical.epsilon fun t => h (φ (-t) x) = 0

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] in
/-- Going back by the crossing time gives a point of the level. -/
theorem apply_crossTime {x : M} (hx : x ∈ crossed φ h) :
    h (φ (-crossTime φ h x) x) = 0 := by
  obtain ⟨t, ht⟩ := hx
  exact Classical.epsilon_spec (p := fun t => h (φ (-t) x) = 0) ⟨-t, by simpa using ht⟩

/-- The crossing time is the only one. -/
theorem crossTime_eq (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} {t : ℝ}
    (ht : h (φ (-t) x) = 0) : crossTime φ h x = t :=
  neg_injective (hh.eq_of_zero hφ (apply_crossTime ⟨-t, ht⟩) ht)

/-- The crossed orbits form an invariant set on which the crossing time grows with the time. -/
theorem crossTime_flow (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ crossed φ h)
    (s : ℝ) : φ s x ∈ crossed φ h ∧ crossTime φ h (φ s x) = crossTime φ h x + s := by
  have e : h (φ (-(crossTime φ h x + s)) (φ s x)) = 0 := by
    rw [← hφ.map_add, show -(crossTime φ h x + s) + s = -crossTime φ h x by ring]
    exact apply_crossTime hx
  exact ⟨⟨_, e⟩, hh.crossTime_eq hφ e⟩

/-- Near a crossed orbit all orbits are crossed, at smoothly varying times. -/
theorem contMDiffAt_crossTime (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∈ crossed φ h) :
    crossed φ h ∈ 𝓝 x ∧ ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (crossTime φ h) x := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  set t₀ := crossTime φ h x
  have hex : x ∈ e.source := mem_chart_source _ x
  let G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z => h (φ (-z.2) (e.symm z.1))
  have hu : (e x, t₀).1 ∈ e.target := e.map_source hex
  have hG : ContDiffAt ℝ ∞ G (e x, t₀) := by
    refine ContMDiffAt.contDiffAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) (𝓡 n) ∞
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ => e.symm z.1) (e x, t₀) :=
      ((contMDiffOn_chart_symm (x := x)).contMDiffAt (e.open_target.mem_nhds hu)).comp _
        contDiff_fst.contMDiff.contMDiffAt
    exact hh.contMDiff.contMDiffAt.comp _ (hφ.contMDiff.contMDiffAt.comp _
      ((contDiff_snd.neg).contMDiff.contMDiffAt.prodMk h1))
  have hd : HasDerivAt (fun t => G (e x, t))
      (-differential (𝓡 n) 𝓘(ℝ, ℝ) h (φ (-t₀) x) (X (φ (-t₀) x))) t₀ := by
    have h1 := (hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x (-t₀)).scomp t₀
      (hasDerivAt_neg t₀)
    simpa [G, e.left_inv hex, comp_def] using h1
  have hfd : fderiv ℝ G (e x, t₀) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) =
      -differential (𝓡 n) 𝓘(ℝ, ℝ) h (φ (-t₀) x) (X (φ (-t₀) x)) :=
    ((hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ (e x)).prodMk (hasDerivAt_id t₀))).unique hd
  have hinv : (fderiv ℝ G (e x, t₀) ∘L
      .inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    set L := fderiv ℝ G (e x, t₀) ∘L .inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ
    have hne : L 1 ≠ 0 := by
      simpa [L, hfd] using (hh.pos _ (apply_crossTime hx)).ne'
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), by ext; simp⟩
  set ψ := hG.implicitFunction (by simp) hinv
  have hev : ∀ᶠ y in 𝓝 x, h (φ (-ψ (e y)) y) = 0 := by
    have h2 := (e.continuousAt hex).eventually
      (hG.eventually_apply_implicitFunction (by simp) hinv)
    filter_upwards [h2, e.open_source.mem_nhds hex] with y hy hye
    have h0 : G (e x, t₀) = 0 := by simpa [G, e.left_inv hex] using apply_crossTime hx
    simpa [G, h0, e.left_inv hye] using hy
  refine ⟨hev.mono fun y hy => ⟨_, hy⟩, ?_⟩
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun y hy => hh.crossTime_eq hφ hy)
  exact ((hG.contDiffAt_implicitFunction (by simp) hinv).contMDiffAt).comp x
    ((contMDiffOn_chart (x := x)).contMDiffAt (e.open_source.mem_nhds hex))

/-- The sign of a cut at the backward limit of an orbit which has a forward limit as well tells
whether the orbit is crossed. -/
theorem mem_crossed_iff (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x a b : M}
    (ha : X a = 0) (hb : X b = 0) (hta : Tendsto (fun t => φ t x) atBot (𝓝 a))
    (htb : Tendsto (fun t => φ t x) atTop (𝓝 b)) :
    x ∈ crossed φ h ↔ h a < 0 ∧ 0 < h b := by
  have hA : Tendsto (fun t => h (φ t x)) atBot (𝓝 (h a)) :=
    (hh.contMDiff.continuous.tendsto a).comp hta
  have hB : Tendsto (fun t => h (φ t x)) atTop (𝓝 (h b)) :=
    (hh.contMDiff.continuous.tendsto b).comp htb
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨(hh.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_right fun hpos => ?_,
      (hh.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun hneg => ?_⟩
    · obtain ⟨s, hs, hst⟩ := ((hA.eventually (eventually_gt_nhds hpos)).and
        (eventually_lt_atBot t)).exists
      linarith [hh.pos_of_lt hφ hs.le hst]
    · obtain ⟨s, hs, hts⟩ := ((hB.eventually (eventually_lt_nhds hneg)).and
        (eventually_gt_atTop t)).exists
      linarith [hh.pos_of_lt hφ ht.ge hts]
  · rintro ⟨hna, hpb⟩
    obtain ⟨s, hs⟩ := (hA.eventually (eventually_lt_nhds hna)).exists
    obtain ⟨t, ht⟩ := (hB.eventually (eventually_gt_nhds hpb)).exists
    exact intermediate_value_univ s t (hh.contMDiff.continuous.comp
      (hφ.continuous.comp (continuous_id.prodMk continuous_const))) ⟨hs.le, ht.le⟩

variable [T2Space M] [CompactSpace M]

/-- Two cuts of a field with converging orbits which divide its zeros in the same way are moved
into each other by flows. -/
theorem isFlowMovable
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X)
    (hbot : ∀ x, ∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a))
    (htop : ∀ x, ∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b))
    (hh : IsFlowCut X h) (hh' : IsFlowCut X h') (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0)) :
    IsFlowMovable n {x | h x < 0} {x | h' x < 0} := by
  set D := crossed φ h
  have hD : crossed φ h' = D := by
    ext x
    obtain ⟨a, ha, hta⟩ := hbot x
    obtain ⟨b, hb, htb⟩ := htop x
    rw [hh'.mem_crossed_iff hφ ha hb hta htb, hh.mem_crossed_iff hφ ha hb hta htb, hz a ha]
    have e1 : ¬h b < 0 ↔ 0 < h b :=
      ⟨fun h0 => lt_of_le_of_ne (not_lt.1 h0) (hh.ne_zero_of_field_eq_zero hb).symm,
        fun h0 => h0.asymm⟩
    have e2 : ¬h' b < 0 ↔ 0 < h' b :=
      ⟨fun h0 => lt_of_le_of_ne (not_lt.1 h0) (hh'.ne_zero_of_field_eq_zero hb).symm,
        fun h0 => h0.asymm⟩
    rw [← e1, ← e2, hz b hb]
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  set T : M → ℝ := fun x => crossTime φ h x - crossTime φ h' x
  have hTs : ∀ x ∈ D, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ T x := fun x hx =>
    (hh.contMDiffAt_crossTime hφ hx).2.sub (hh'.contMDiffAt_crossTime hφ (hD.symm ▸ hx)).2
  have hTinv : ∀ x ∈ D, ∀ s, T (φ s x) = T x := fun x hx s => by
    simp only [T, (hh.crossTime_flow hφ hx s).2, (hh'.crossTime_flow hφ (hD.symm ▸ hx) s).2]
    ring
  have hZD : ∀ x, h x = 0 → x ∈ D := fun x hx => ⟨0, by rwa [hφ.map_zero]⟩
  set S : Set M := (fun q : ℝ × M => φ (q.1 * T q.2) q.2) '' (Icc 0 1 ×ˢ {x | h x = 0})
  have hS : IsCompact S := (isCompact_Icc.prod (isClosed_eq hh.contMDiff.continuous
    continuous_const).isCompact).image_of_continuousOn <| hφ.continuous.comp_continuousOn
      ((continuousOn_fst.mul (ContinuousOn.comp
        (fun x hx => (hTs x (hZD x hx)).continuousAt.continuousWithinAt)
        continuousOn_snd fun q hq => hq.2)).prodMk continuousOn_snd)
  have hSD : S ⊆ D := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hh.crossTime_flow hφ (hZD q.2 hq.2) _).1
  obtain ⟨K, hK, hSK, hKD⟩ := exists_compact_between hS hDo hSD
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 n)
    (isOpen_interior (s := K)).isClosed_compl hS.isClosed
      (disjoint_left.2 fun y hy hyS => hy (hSK hyS))
    (n := (⊤ : ℕ∞))
  let k : M → ℝ := fun x => ρ x * T x
  have hρsupp : tsupport (ρ : M → ℝ) ⊆ D :=
    (closure_minimal (fun y (hy : ρ y ≠ 0) => by_contra fun hyK =>
      hy (hρ0 fun hyi => hyK (interior_subset hyi))) hK.isClosed).trans hKD
  have hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k := contMDiff_of_tsupport fun y hy =>
    ρ.contMDiff.contMDiffAt.mul (hTs y (hρsupp (tsupport_mul_subset_left hy)))
  let Y : M → EuclideanSpace ℝ (Fin n) := fun x => k x • X x
  have hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M) :=
    hk.smul_section hX
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY
  have hmove : ∀ x, h x = 0 → ψ 1 x = φ (T x) x := by
    intro x hx
    have hcurve : IsMIntegralCurveOn (I := 𝓡 n) (fun u => φ (u * T x) x) (fun y => Y y)
        (Ioo (0 : ℝ) 1) := by
      intro u hu
      have hk' : k (φ (u * T x) x) = T x := by
        simp only [k, hTinv x (hZD x hx)]
        rw [show ρ (φ (u * T x) x) = 1 from hρ1 ⟨(u, x), ⟨⟨hu.1.le, hu.2.le⟩, hx⟩, rfl⟩, one_mul]
      have h1 := ((hφ.isIntegralCurve x).comp_mul (T x)) u
      refine (h1.congr_mfderiv ?_).hasMFDerivWithinAt
      simp [Y, hk']
      rfl
    have heq : EqOn (fun u => φ (u * T x) x) (fun u => ψ u x) (Ioo 0 1) := by
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, u₀ ∈ Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
      intro u hu
      have hc : IsMIntegralCurveOn (I := 𝓡 n)
          (fun v => ψ (v - u₀) (φ (u₀ * T x) x)) (fun y => Y y) (Ioo (0 : ℝ) 1) :=
        ((isMIntegralCurve_comp_sub (dt := u₀)).2 (hψ.isIntegralCurve _)).isMIntegralCurveOn _
      have h3 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hu₀
        (hY.of_le (by simp)) hcurve hc (by simp [hψ.map_zero])
      have hlim : ψ (-u₀) (φ (u₀ * T x) x) = x := by
        refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ)) (f := fun v => φ (v * T x) x) ?_ ?_
        · have : Continuous fun v => ψ (v - u₀) (φ (u₀ * T x) x) :=
            hψ.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
          have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simp only [zero_sub] at this
          refine this.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT one_pos] with v hv using (h3 hv).symm
        · have : Continuous fun v => φ (v * T x) x :=
            hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
          simpa [hφ.map_zero] using (this.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h4 : φ (u * T x) x = ψ (u - u₀) (φ (u₀ * T x) x) := h3 hu
      show φ (u * T x) x = ψ u x
      rw [h4, show ψ u x = ψ u (ψ (-u₀) (φ (u₀ * T x) x)) by rw [hlim], ← hψ.map_add]
      simp [sub_eq_add_neg]
    have c1 : Continuous fun u => φ (u * T x) x :=
      hφ.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have c2 : Continuous fun u => ψ u x :=
      hψ.continuous.comp (continuous_id.prodMk continuous_const)
    have := heq.closure c1 c2
    rw [closure_Ioo zero_ne_one] at this
    simpa using (this (right_mem_Icc.2 zero_le_one)).symm
  have hiff : ∀ x, h' (ψ 1 x) = 0 ↔ h x = 0 := by
    intro x
    constructor
    · intro h'x
      have hy : ψ 1 x ∈ D := hD ▸ ⟨0, by rwa [hφ.map_zero]⟩
      set y := φ (-crossTime φ h (ψ 1 x)) (ψ 1 x)
      have hy0 : h y = 0 := apply_crossTime hy
      have : ψ 1 y = ψ 1 x := by
        rw [hmove y hy0, hTinv _ hy]
        simp only [y, T, hh'.crossTime_eq hφ (x := ψ 1 x) (t := 0)
          (by simpa [hφ.map_zero] using h'x),
          sub_zero, hφ.apply_neg]
      have e := congrArg (ψ (-1)) this
      rw [hψ.neg_apply, hψ.neg_apply] at e
      exact e ▸ hy0
    · intro hx
      have h0 : crossTime φ h x = 0 := hh.crossTime_eq hφ (by simpa [hφ.map_zero] using hx)
      rw [hmove x hx]
      simpa [T, h0] using apply_crossTime (φ := φ) (h := h') (x := x) (hD.symm ▸ hZD x hx)
  have hsign : ∀ x, h' (ψ 1 x) < 0 ↔ h x < 0 := by
    intro x
    obtain ⟨a, ha, hta⟩ := hbot x
    obtain ⟨b, hb, htb⟩ := htop x
    have hfix : ∀ p, X p = 0 → ψ 1 p = p := fun p hp =>
      hψ.eq_self_of_field_eq_zero hY (by simp [Y, hp]) 1
    have hc : Continuous fun t => h' (ψ 1 (φ t x)) := hh'.contMDiff.continuous.comp
      (hψ.continuous.comp (continuous_const.prodMk
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))))
    have hlimit : ∀ l : Filter ℝ, ∀ p, X p = 0 → Tendsto (fun t => φ t x) l (𝓝 p) →
        Tendsto (fun t => h (φ t x)) l (𝓝 (h p)) ∧
          Tendsto (fun t => h' (ψ 1 (φ t x))) l (𝓝 (h' p)) := fun l p hp htp => by
      refine ⟨(hh.contMDiff.continuous.tendsto p).comp htp, ?_⟩
      have hcomp : Continuous fun y => h' (ψ 1 y) := hh'.contMDiff.continuous.comp
        (hψ.continuous.comp (continuous_const.prodMk continuous_id))
      have := (hcomp.tendsto p).comp htp
      rw [hfix p hp] at this
      exact this
    have hwlog : ∀ J : Set ℝ, IsPreconnected J → 0 ∈ J → (∀ t ∈ J, h (φ t x) ≠ 0) →
        ∀ p, X p = 0 → ∀ l : Filter ℝ, l.NeBot → J ∈ l → Tendsto (fun t => φ t x) l (𝓝 p) →
          (h' (ψ 1 x) < 0 ↔ h x < 0) := by
      intro J hJ h0J hne p hp l _ hJl htp
      obtain ⟨hl1, hl2⟩ := hlimit l p hp htp
      have key : ∀ g : ℝ → ℝ, Continuous g → (∀ t ∈ J, g t ≠ 0) → ∀ v, v ≠ 0 →
          Tendsto g l (𝓝 v) → (g 0 < 0 ↔ v < 0) := by
        intro g hg hgne v hv hgl
        refine ⟨fun h0 => hv.lt_or_gt.resolve_right fun hpos => ?_, fun hneg => ?_⟩
        · obtain ⟨t, htJ, ht⟩ := (Eventually.and (show ∀ᶠ t in l, t ∈ J from hJl)
            (hgl.eventually (eventually_gt_nhds hpos))).exists
          obtain ⟨u, hu, hgu⟩ := hJ.intermediate_value h0J htJ hg.continuousOn ⟨h0.le, ht.le⟩
          exact hgne u hu hgu
        · obtain ⟨t, htJ, ht⟩ := (Eventually.and (show ∀ᶠ t in l, t ∈ J from hJl)
            (hgl.eventually (eventually_lt_nhds hneg))).exists
          by_contra! h0
          obtain ⟨u, hu, hgu⟩ := hJ.intermediate_value htJ h0J hg.continuousOn ⟨ht.le, h0⟩
          exact hgne u hu hgu
      have k1 := key _ hc (fun t ht h1 => hne t ht ((hiff _).1 h1)) _
        (hh'.ne_zero_of_field_eq_zero hp) hl2
      have k2 := key _ (hh.contMDiff.continuous.comp
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))) hne _
        (hh.ne_zero_of_field_eq_zero hp) hl1
      simp only [hφ.map_zero, comp_apply, id_eq] at k1 k2
      rw [k1, k2, hz p hp]
    rcases lt_trichotomy (h x) 0 with hlt | heq | hgt
    · refine hwlog (Iic 0) isPreconnected_Iic self_mem_Iic (fun t ht h0 => ?_) a ha atBot
        atBot_neBot (Iic_mem_atBot 0) hta
      rcases (mem_Iic.1 ht).eq_or_lt with rfl | ht'
      · rw [hφ.map_zero] at h0; linarith
      · have := hh.pos_of_lt hφ h0.ge ht'
        rw [hφ.map_zero] at this; linarith
    · simp [(hiff x).2 heq, heq]
    · refine hwlog (Ici 0) isPreconnected_Ici self_mem_Ici (fun t ht h0 => ?_) b hb atTop
        atTop_neBot (Ici_mem_atTop 0) htb
      rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht'
      · rw [hφ.map_zero] at h0; linarith
      · linarith [hh.pos_of_lt hφ (s := 0) (t := t) (x := x)
          (by rw [hφ.map_zero]; exact hgt.le) ht']
  refine .single ⟨ψ, Y, hY, hψ, ?_⟩
  ext y
  refine ⟨?_, fun hy => ⟨ψ (-1) y, ?_, hψ.apply_neg _ _⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hsign x).2 hx
  · refine (hsign _).1 ?_
    rw [hψ.apply_neg]
    exact hy

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A field varying continuously has the same cut for nearby parameters. -/
theorem eventually_of_continuous {A : Type*} [TopologicalSpace A]
    {V : A → M → EuclideanSpace ℝ (Fin n)} {a : A}
    (hh : IsFlowCut (V a) h)
    (hV : Continuous fun q : A × M => differential (𝓡 n) 𝓘(ℝ, ℝ) h q.2 (V q.1 q.2)) :
    ∀ᶠ b in 𝓝 a, IsFlowCut (V b) h := by
  have hK : IsCompact {x | h x = 0} :=
    (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact
  refine (hK.eventually_forall_of_forall_eventually
    (P := fun b x => 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) h x (V b x)) fun x hx =>
    (hV.tendsto (a, x)).eventually (eventually_gt_nhds (hh.pos x hx))).mono fun b hb => ?_
  exact ⟨hh.contMDiff, hb⟩

end IsFlowCut

end Canon

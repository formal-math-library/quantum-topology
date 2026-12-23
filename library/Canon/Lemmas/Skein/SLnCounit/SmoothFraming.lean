/-
Smooth framings of readings.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Skein.SLnCounit.EndGerms

/-!
# Smooth framings

A field of vectors that lies, along a reading of a web, on the side of its framings and agrees
with them at the ends frames a reading of a web that is joined to the first by a continuous
family.  A reading of a web has a smooth field of this kind outside a closed set, constant near
its ends there and prescribed near the frontier of the set.

## Main results

* `Skein.SLnCounit.Reading.IsWeb.exists_framingField`: the field.
* `Skein.SLnCounit.Reading.IsWeb.exists_family_reframe`: the family to the reading framed by it.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-! ### The side of a framing -/

/-- The normal part is normal. -/
theorem dot3_normalPart_left (v ν : ℝ × ℝ × ℝ) : dot3 v (normalPart v ν) = 0 := by
  simp only [normalPart, dot3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- The side is affine in the vector. -/
theorem dot3_combination (a b : ℝ) (w w' u : ℝ × ℝ × ℝ) :
    dot3 (a • w + b • w') u = a * dot3 w u + b * dot3 w' u := by
  simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A framing is on its side. -/
theorem dot3_normalPart_self {v ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, ν]) :
    0 < dot3 ν (normalPart v ν) := by
  have hv : 0 < dot3 v v := dot3_self_pos (h.ne_zero 0)
  have e : dot3 v v * dot3 ν (normalPart v ν) = dot3 (normalPart v ν) (normalPart v ν) := by
    simp only [normalPart, dot3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  nlinarith [dot3_normalPart_self_pos h]

/-- A framing of the same framed point is on the side. -/
theorem dot3_normalPart_of_sameFrame {v ν w : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![v, ν])
    (hw : SameFrame v ν v w) : 0 < dot3 w (normalPart v ν) := by
  obtain ⟨a, b, c, -, hb, -, rfl⟩ := hw
  rw [dot3_combination, dot3_normalPart_left, mul_zero, add_zero]
  exact mul_pos hb (dot3_normalPart_self h)

/-- A vector on the side of a framing is independent of the velocity. -/
theorem linearIndependent_of_dot3_pos {v ν w : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (hw : 0 < dot3 w (normalPart v ν)) : LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun x z hxz => ?_
  have h := congrArg (fun u => dot3 u (normalPart v ν)) hxz
  simp only [dot3_combination, dot3_normalPart_left, mul_zero, zero_add] at h
  have h0 : dot3 (0 : ℝ × ℝ × ℝ) (normalPart v ν) = 0 := by simp [dot3]
  rw [h0] at h
  obtain rfl : z = 0 := (mul_eq_zero.1 h).resolve_right hw.ne'
  rw [zero_smul, add_zero, smul_eq_zero] at hxz
  exact ⟨hxz.resolve_right hv, rfl⟩

/-- General position passes to a framing of the same framed points of two legs. -/
theorem ne_combination_of_sameFrame {X : Type*} [AddCommGroup X] [Module ℝ X] {v w ν F : X}
    {b c b' c' : ℝ} (h : LinearIndependent ℝ ![v, ν]) (hgen : ∀ a r : ℝ, 0 < a → w ≠ a • v + r • ν)
    (hb : 0 < b) (hF : F = b • ν + c • v) (hb' : 0 < b') (hF' : F = b' • ν + c' • w) {a : ℝ}
    (ha : 0 < a) (r : ℝ) : w ≠ a • v + r • F := by
  intro he
  have he' : w = (a + r * c) • v + (r * b) • ν := by
    rw [he, hF]
    module
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (c' * (a + r * c) - c)
    (b' + c' * (r * b) - b) (by
      have e := hF.symm.trans hF'
      rw [he'] at e
      rw [← sub_eq_zero_of_eq e.symm]
      module)
  have hb'' : 0 < 1 - r * c' := by nlinarith
  have hpos : 0 < a + r * c := by
    have e : (a + r * c) * (1 - r * c') = a := by linear_combination -r * h1
    by_contra hle
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hle) hb''.le]
  exact hgen _ _ hpos he'

/-- The side depends continuously on the vectors. -/
theorem continuous_side : Continuous fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    dot3 z.1 (normalPart z.2.1 z.2.2) := by
  unfold normalPart dot3
  fun_prop

/-- Being on the side of the framings of one curve is an open condition. -/
theorem eventually_side_curve {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ} (hg : ContinuousAt g q)
    {c v ν : ℝ → ℝ × ℝ × ℝ} (hc : ContinuousOn c (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hν : ContinuousOn ν (Icc 0 1))
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, c t = q → 0 < dot3 (g q) (normalPart (v t) (ν t))) :
    ∀ᶠ p in 𝓝 q, ∀ t ∈ Icc (0 : ℝ) 1, c t = p → 0 < dot3 (g p) (normalPart (v t) (ν t)) := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (q, t), z.2 ∈ Icc (0 : ℝ) 1 →
      c z.2 = z.1 → 0 < dot3 (g z.1) (normalPart (v z.2) (ν z.2)) := by
    intro t ht
    have hm : MapsTo Prod.snd ((univ : Set (ℝ × ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
      fun z hz => hz.2
    have hlift : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContinuousOn f (Icc 0 1) →
        ContinuousWithinAt (fun z : (ℝ × ℝ × ℝ) × ℝ => f z.2) (univ ×ˢ Icc 0 1) (q, t) :=
      fun hf => ContinuousWithinAt.comp (hf t ht) continuous_snd.continuousWithinAt hm
    suffices h' : ∀ᶠ z in 𝓝[univ ×ˢ Icc 0 1] (q, t),
        c z.2 = z.1 → 0 < dot3 (g z.1) (normalPart (v z.2) (ν z.2)) from
      (eventually_nhdsWithin_iff.1 h').mono fun z hz ht' => hz ⟨mem_univ _, ht'⟩
    by_cases he : c t = q
    · have hgw : ContinuousWithinAt (fun z : (ℝ × ℝ × ℝ) × ℝ => g z.1) (univ ×ˢ Icc 0 1) (q, t) :=
        (ContinuousAt.comp' (g := g) (f := Prod.fst) hg continuousAt_fst).continuousWithinAt
      have hside := ContinuousAt.comp_continuousWithinAt
        (g := fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
          dot3 z.1 (normalPart z.2.1 z.2.2))
        (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (g z.1, v z.2, ν z.2))
        continuous_side.continuousAt (hgw.prodMk ((hlift hv).prodMk (hlift hν)))
      have hgt := hside.tendsto.eventually (eventually_gt_nhds (hq t ht he))
      exact hgt.mono fun z hz _ => hz
    · filter_upwards [((hlift hc).prodMk continuous_fst.continuousWithinAt).tendsto.eventually_mem
        ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds he)] with z hz hz'
      exact absurd hz' hz
  exact ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun p t => t ∈ Icc (0 : ℝ) 1 → c t = p → 0 < dot3 (g p) (normalPart (v t) (ν t)))
    (x₀ := q) hpt).mono fun p hp t ht => hp t ht ht

namespace Reading.IsWeb

variable {γ : Reading N} (hγ : γ.IsWeb)
include hγ

/-- The directions and framings of the framed points are independent. -/
theorem framedPoints_independent {z} (hz : z ∈ γ.framedPoints) :
    LinearIndependent ℝ ![z.2.1, z.2.2] := by
  obtain ⟨v, ν, h, a, b, c, ha, hb, hv, hν⟩ :
      ∃ v ν, LinearIndependent ℝ ![v, ν] ∧ SameFrame v ν z.2.1 z.2.2 := by
    rcases hz with hz | hz <;> obtain ⟨i, t, ht, -, h⟩ := mem_iUnion.1 hz
    exacts [⟨_, _, hγ.loop_independent i t ht, h⟩, ⟨_, _, hγ.edge_independent i t ht, h⟩]
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (x * a + y * c) (y * b) (by
    rw [← hxy, hv, hν]
    module)
  obtain rfl : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
  simp only [zero_mul, add_zero] at h1
  exact ⟨(mul_eq_zero.1 h1).resolve_right ha.ne', rfl⟩

/-- Being on the side of the framings is an open condition. -/
theorem eventually_side {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ} (hg : ContinuousAt g q)
    (h : ∀ z ∈ γ.framedPoints, z.1 = q → 0 < dot3 (g q) (normalPart z.2.1 z.2.2)) :
    ∀ᶠ p in 𝓝 q, ∀ z ∈ γ.framedPoints, z.1 = p → 0 < dot3 (g p) (normalPart z.2.1 z.2.2) := by
  have hl := eventually_all.2 fun i => eventually_side_curve (c := γ.loop i) (v := γ.loopVel i) (ν := γ.loopFraming i) hg
    (hγ.loop_continuousOn i _) (hγ.loop_continuous i).continuousOn
    (hγ.loopFraming_continuous i).continuousOn
    fun t ht e => h (γ.loop i t, γ.loopVel i t, γ.loopFraming i t)
      (γ.loop_mem_framedPoints i ht (SameFrame.refl _ _)) e
  have he := eventually_all.2 fun j => eventually_side_curve (c := γ.edge j) (v := γ.edgeVel j) (ν := γ.edgeFraming j) hg
    (hγ.edge_continuousOn j) (hγ.edge_continuous j) (hγ.edgeFraming_continuous j)
    fun t ht e => h (γ.edge j t, γ.edgeVel j t, γ.edgeFraming j t)
      (γ.edge_mem_framedPoints j ht (SameFrame.refl _ _)) e
  filter_upwards [hl, he] with p hl he z hz hp
  rcases hz with hz | hz <;> obtain ⟨i, t, ht, hz, hs⟩ := mem_iUnion.1 hz
  · exact hs.dot3_normalPart_pos_iff.2 (hl i t ht (hz.symm.trans hp))
  · exact hs.dot3_normalPart_pos_iff.2 (he i t ht (hz.symm.trans hp))

/-- The framed points at one point away from the ends are one. -/
theorem sameFrame_of_notMem_range {z z'} (hz : z ∈ γ.framedPoints) (hz' : z' ∈ γ.framedPoints)
    (he : z'.1 = z.1) (hn : z.1 ∉ range γ.pos) : SameFrame z.2.1 z.2.2 z'.2.1 z'.2.2 := by
  rcases hz with hz | hz <;> obtain ⟨i, t, ht, hp, hs⟩ := mem_iUnion.1 hz <;>
    rcases hz' with hz' | hz' <;> obtain ⟨i', t', ht', hp', hs'⟩ := mem_iUnion.1 hz' <;>
    rw [hp', hp] at he
  · obtain ⟨rfl, hk⟩ := hγ.loop_injective i' i t' ht' t ht he
    have e : γ.loopVel i' t' = γ.loopVel i' t ∧ γ.loopFraming i' t' = γ.loopFraming i' t := by
      rcases hk with rfl | hk
      · exact ⟨rfl, rfl⟩
      · rcases (abs_eq zero_le_one).1 hk with hk | hk
        · obtain rfl : t' = t + 1 := by linarith
          exact ⟨hγ.loopVel_periodic i' t, hγ.loopFraming_periodic i' t⟩
        · obtain rfl : t = t' + 1 := by linarith
          exact ⟨(hγ.loopVel_periodic i' t').symm, (hγ.loopFraming_periodic i' t').symm⟩
    rw [e.1, e.2] at hs'
    exact hs.symm.trans hs'
  · exact absurd he.symm (hγ.loop_edge i i' t ht t' ht')
  · exact absurd he (hγ.loop_edge i' i t' ht' t ht)
  · rcases hγ.edge_injective i' i t' ht' t ht he with ⟨rfl, rfl⟩ | ⟨a, b, w, -, rfl, -, -⟩
    · exact hs.symm.trans hs'
    · exact absurd ⟨(i, b), hp.symm⟩ hn

/-- The ends at one point have one framing. -/
theorem frame_eq_of_pos_eq {x y : Fin N.edges × Bool} (h : γ.pos x = γ.pos y) :
    γ.frame x = γ.frame y := by
  by_cases hne : x = y
  · rw [hne]
  · obtain ⟨v, hx, hy⟩ := hγ.exists_vertex_of_pos_eq h hne
    exact (hγ.joined x y v hx hy).2

/-- The framed points at an end are those of the legs there. -/
theorem exists_leg_of_pos {z} (hz : z ∈ γ.framedPoints) {x₀ : Fin N.edges × Bool}
    (he : z.1 = γ.pos x₀) :
    ∃ x, γ.pos x = γ.pos x₀ ∧ SameFrame (γ.vel x) (γ.frame x) z.2.1 z.2.2 := by
  rcases hz with hz | hz <;> obtain ⟨i, t, ht, hp, hs⟩ := mem_iUnion.1 hz <;> rw [hp] at he
  · exact absurd he (hγ.loop_edge i x₀.1 t ht _ (endTime_mem_unit _))
  · rcases hγ.edge_injective i x₀.1 t ht _ (endTime_mem_unit _) he with
      ⟨rfl, rfl⟩ | ⟨a, b, w, rfl, hb, hw, hw'⟩
    · exact ⟨x₀, rfl, hs⟩
    · obtain rfl := endTime_injective hb
      exact ⟨(i, a), (hγ.joined (i, a) x₀ w hw hw').1, hs⟩

/-- **The smooth field.**  It is on the side of the framings outside `B`, constant near each end
there with a positive multiple of the framing as value, and agrees with `G` near a compact set. -/
theorem exists_framingField {B O Φ : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ContDiff ℝ ∞ G) (hΦ : IsCompact Φ) (hΦO : Φ ⊆ O)
    (hΦend : ∀ x, γ.pos x ∉ B → γ.pos x ∉ Φ)
    (hΦside : ∀ z ∈ γ.framedPoints, z.1 ∈ Φ → 0 < dot3 (G z.1) (normalPart z.2.1 z.2.2))
    (hfr : ∀ z ∈ γ.framedPoints, z.1 ∈ frontier B → z.1 ∈ Φ) :
    ∃ F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ F ∧
      (∀ z ∈ γ.framedPoints, z.1 ∉ B → 0 < dot3 (F z.1) (normalPart z.2.1 z.2.2)) ∧
      (∀ x, γ.pos x ∉ B → (∀ᶠ q in 𝓝 (γ.pos x), F q = F (γ.pos x)) ∧
        ∃ r : ℝ, 0 < r ∧ F (γ.pos x) = r • γ.frame x ∧
          ∀ i, N.attach x = .inl i → F (γ.pos x) = (1, 0, 0)) ∧
      ∀ p ∈ Φ, p ∈ O → ∀ᶠ q in 𝓝 p, F q = G q := by
  classical
  -- the values at the ends
  let val : Fin N.edges × Bool → ℝ × ℝ × ℝ := fun x =>
    match N.attach x with
    | .inl _ => (1, 0, 0)
    | .inr _ => γ.frame x
  have hval : ∀ x, ∃ r : ℝ, 0 < r ∧ val x = r • γ.frame x := fun x => by
    cases hx : N.attach x with
    | inl i =>
      obtain ⟨r, hr, e⟩ := hγ.end_framing i
      rw [(N.attach_eq_inl x i).1 hx] at e
      exact ⟨r⁻¹, inv_pos.2 hr, by simp [val, hx, e, hr.ne']⟩
    | inr v => exact ⟨1, one_pos, by simp [val, hx]⟩
  have hsame : ∀ x y, γ.pos x = γ.pos y → val x = val y := fun x y he => by
    by_cases hne : x = y
    · rw [hne]
    · obtain ⟨v, hx, hy⟩ := hγ.exists_vertex_of_pos_eq he hne
      simp [val, hx, hy, hγ.frame_eq_of_pos_eq he]
  have hside : ∀ x z, z ∈ γ.framedPoints → z.1 = γ.pos x →
      0 < dot3 (val x) (normalPart z.2.1 z.2.2) := fun x z hz he => by
    obtain ⟨y, hy, hs⟩ := hγ.exists_leg_of_pos hz he
    obtain ⟨r, hr, hrv⟩ := hval x
    rw [hs.dot3_normalPart_pos_iff, hrv, hγ.frame_eq_of_pos_eq hy.symm]
    exact dot3_normalPart_of_sameFrame (hγ.edge_independent y.1 _ (endTime_mem_unit _))
      ⟨1, r, 0, one_pos, hr, by simp [Reading.vel], by simp [Reading.frame]⟩
  -- one radius for all ends outside
  have hsep : ∀ x : {x // γ.pos x ∉ B}, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ p ∈ Metric.closedBall (γ.pos x) (2 * ρ), p ∉ Φ ∧ ∀ z ∈ γ.framedPoints, z.1 = p →
          0 < dot3 (val x) (normalPart z.2.1 z.2.2)) ∧
      ∀ y : {x // γ.pos x ∉ B}, γ.pos y ≠ γ.pos x →
        Disjoint (Metric.closedBall (γ.pos x) (2 * ρ))
          (Metric.closedBall (γ.pos y) (2 * ρ)) := by
    intro x
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      ((hΦ.isClosed.isOpen_compl.eventually_mem (hΦend x x.2)).and
        (hγ.eventually_side (g := fun _ => val x) continuousAt_const fun z hz he =>
          hside x z hz he))
    refine Filter.Eventually.and ?_ (eventually_all.2 fun y => ?_)
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with ρ hρ p hp
      exact hball ((Metric.mem_closedBall.1 hp).trans_lt (by linarith [hρ.2]))
    · by_cases hy : γ.pos y = γ.pos x
      · exact Eventually.of_forall fun ρ h' => absurd hy h'
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < dist (γ.pos y) (γ.pos x) / 4 by
          have := dist_pos.2 hy
          positivity)] with ρ hρ _
        exact Metric.closedBall_disjoint_closedBall (by rw [dist_comm]; linarith [hρ.2])
  obtain ⟨ρ, hρ, hρ0⟩ := ((eventually_all.2 hsep).and self_mem_nhdsWithin).exists
    (f := 𝓝[>] (0 : ℝ))
  replace hρ0 : (0 : ℝ) < ρ := hρ0
  -- the neighbourhood of `Φ`
  set U : Set (ℝ × ℝ × ℝ) := interior {p | ∀ z ∈ γ.framedPoints, z.1 = p →
    0 < dot3 (G p) (normalPart z.2.1 z.2.2)} ∩ O ∩
      ⋂ x : {x // γ.pos x ∉ B}, (Metric.closedBall (γ.pos x) ρ)ᶜ with hU
  have hUo : IsOpen U := (isOpen_interior.inter hO).inter
    (isOpen_iInter_of_finite fun x => Metric.isClosed_closedBall.isOpen_compl)
  have hΦU : Φ ⊆ U := fun p hp =>
    ⟨⟨mem_interior_iff_mem_nhds.2 (hγ.eventually_side hG.continuous.continuousAt
      fun z hz he => by rw [← he] at hp ⊢; exact hΦside z hz hp), hΦO hp⟩,
      mem_iInter.2 fun x hx =>
        ((hρ x).1 p (Metric.closedBall_subset_closedBall (by linarith) hx)).1 hp⟩
  obtain ⟨L, hLc, hΦL, hLU⟩ := exists_compact_between hΦ hUo hΦU
  obtain ⟨F, hF, hFt⟩ := IsotopyExtension.exists_contDiff_forall_mem_convex_of_local
    (t := fun q => {w | (∀ z ∈ γ.framedPoints, z.1 = q → q ∉ B →
        0 < dot3 w (normalPart z.2.1 z.2.2)) ∧
      (∀ x : {x // γ.pos x ∉ B}, q ∈ Metric.closedBall (γ.pos x) ρ → w = val x) ∧
      (q ∈ L → w = G q)})
    (fun q => by
      intro w hw w' hw' a b ha hb hab
      refine ⟨fun z hz he hn => ?_, fun x hx => ?_, fun hq => ?_⟩
      · rw [dot3_combination]
        rcases ha.eq_or_lt with rfl | ha'
        · rw [zero_add] at hab
          simpa [hab] using hw'.1 z hz he hn
        · nlinarith [mul_pos ha' (hw.1 z hz he hn), mul_nonneg hb (hw'.1 z hz he hn).le]
      · rw [hw.2.1 x hx, hw'.2.1 x hx, ← add_smul, hab, one_smul]
      · rw [hw.2.2 hq, hw'.2.2 hq, ← add_smul, hab, one_smul]) fun q => by
    have hopen : ∀ P : {x // γ.pos x ∉ B} → Prop, IsOpen
        (⋂ y : {y : {x // γ.pos x ∉ B} // P y}, (Metric.closedBall (γ.pos y.1) ρ)ᶜ) :=
      fun P => isOpen_iInter_of_finite fun y => Metric.isClosed_closedBall.isOpen_compl
    by_cases hq : ∃ x : {x // γ.pos x ∉ B}, q ∈ Metric.closedBall (γ.pos x) ρ
    · -- near an end the constant
      obtain ⟨x, hx⟩ := hq
      have hx2 : q ∈ Metric.ball (γ.pos x) (2 * ρ) :=
        Metric.mem_ball.2 ((Metric.mem_closedBall.1 hx).trans_lt (by linarith))
      refine ⟨Metric.ball (γ.pos x) (2 * ρ) ∩ Lᶜ ∩
          ⋂ y : {y : {x // γ.pos x ∉ B} // γ.pos y ≠ γ.pos x},
            (Metric.closedBall (γ.pos y.1) ρ)ᶜ,
        ((Metric.isOpen_ball.inter hLc.isClosed.isOpen_compl).inter
          (hopen fun y => γ.pos y ≠ γ.pos x)).mem_nhds
            ⟨⟨hx2, fun hqL => mem_iInter.1 (hLU hqL).2 x hx⟩,
              mem_iInter.2 fun y hy => Set.disjoint_left.1 ((hρ x).2 y.1 y.2)
                (Metric.ball_subset_closedBall hx2)
                (Metric.closedBall_subset_closedBall (by linarith) hy)⟩,
        fun _ => val x, contDiffOn_const, fun p hp => ⟨fun z hz he _ =>
          ((hρ x).1 p (Metric.ball_subset_closedBall hp.1.1)).2 z hz he, fun y hy => ?_,
          fun h => absurd h hp.1.2⟩⟩
      by_cases he : γ.pos y = γ.pos x
      · exact (hsame _ _ he).symm
      · exact absurd hy (mem_iInter.1 hp.2 ⟨y, he⟩)
    · push Not at hq
      by_cases hqL : q ∈ L
      · exact ⟨U, hUo.mem_nhds (hLU hqL), G, hG.contDiffOn, fun p hp =>
          ⟨fun z hz he _ => interior_subset hp.1.1 z hz he,
            fun x hx => absurd hx (mem_iInter.1 hp.2 x), fun _ => rfl⟩⟩
      obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ × ℝ, ∀ᶠ p in 𝓝 q, ∀ z ∈ γ.framedPoints, z.1 = p → p ∉ B →
          0 < dot3 w (normalPart z.2.1 z.2.2) := by
        by_cases hz : ∃ z ∈ γ.framedPoints, z.1 = q
        · obtain ⟨z, hz, rfl⟩ := hz
          by_cases hn : z.1 ∈ B
          · have hint : z.1 ∈ interior B := by
              by_contra h'
              exact hqL (interior_subset (hΦL (hfr z hz ⟨subset_closure hn, h'⟩)))
            exact ⟨0, (isOpen_interior.eventually_mem hint).mono fun p hp z' _ _ hn' =>
              absurd (interior_subset hp) hn'⟩
          · refine ⟨z.2.2, (hγ.eventually_side (g := fun _ => z.2.2) continuousAt_const
              fun z' hz' he => ?_).mono fun p hp z' hz' he _ => hp z' hz' he⟩
            rw [(hγ.sameFrame_of_notMem_range hz hz' he
              fun ⟨x, hx⟩ => hq ⟨x, hx ▸ hn⟩ (by simp [hx, hρ0.le])).dot3_normalPart_pos_iff]
            exact dot3_normalPart_self (hγ.framedPoints_independent hz)
        · push Not at hz
          exact ⟨0, (hγ.eventually_side (g := fun _ => 0) continuousAt_const fun z hz' he =>
            absurd he (hz z hz')).mono fun p hp z hz' he _ => hp z hz' he⟩
      obtain ⟨V, hV, hVo, hqV⟩ := eventually_nhds_iff.1 hw
      refine ⟨V ∩ Lᶜ ∩ ⋂ x : {x // γ.pos x ∉ B}, (Metric.closedBall (γ.pos x) ρ)ᶜ,
        ((hVo.inter hLc.isClosed.isOpen_compl).inter
          (isOpen_iInter_of_finite fun x => Metric.isClosed_closedBall.isOpen_compl)).mem_nhds
            ⟨⟨hqV, hqL⟩, mem_iInter.2 hq⟩,
        fun _ => w, contDiffOn_const, fun p hp => ⟨hV p hp.1.1,
          fun x hx => absurd hx (mem_iInter.1 hp.2 x), fun h => absurd h hp.1.2⟩⟩
  refine ⟨F, hF, fun z hz hn => (hFt z.1).1 z hz rfl hn, fun x hx => ?_, fun p hp _ => ?_⟩
  · have hball : ∀ q ∈ Metric.closedBall (γ.pos x) ρ, F q = val x := fun q hq =>
      (hFt q).2.1 ⟨x, hx⟩ hq
    have h0 : F (γ.pos x) = val x := hball _ (Metric.mem_closedBall_self hρ0.le)
    refine ⟨?_, ?_⟩
    · filter_upwards [Metric.closedBall_mem_nhds _ hρ0] with q hq
      rw [hball q hq, h0]
    · obtain ⟨r, hr, hrv⟩ := hval x
      exact ⟨r, hr, h0.trans hrv, fun i hi => by rw [h0]; simp [val, hi]⟩
  · filter_upwards [mem_interior_iff_mem_nhds.1 (hΦL hp)] with q hq
    exact (hFt q).2.2 hq

/-- **Reframing.**  A field on the side of the framings which is a positive multiple of them up to
multiples of the velocities at the ends frames a reading of a web in the family of the first. -/
theorem exists_family_reframe {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ∀ z ∈ γ.framedPoints, ContinuousAt H z.1)
    (hside : ∀ z ∈ γ.framedPoints, 0 < dot3 (H z.1) (normalPart z.2.1 z.2.2))
    (hleg : ∀ x, ∃ b c : ℝ, 0 < b ∧ H (γ.pos x) = b • γ.frame x + c • γ.vel x)
    (hend : ∀ i, ∃ r : ℝ, 0 < r ∧ H (γ.pos (N.freeEnd i)) = (r, 0, 0)) :
    ∃ Γ : ℝ → Reading N, Reading.IsContinuousFamily Γ (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (Γ u).IsWeb) ∧ Γ 0 = γ ∧
      Γ 1 = γ.reframe (fun i t => H (γ.loop i t)) fun j t => H (γ.edge j t) := by
  have hloopH : ∀ i, Continuous fun t => H (γ.loop i t) := fun i => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨s, hs, he⟩ := Function.Periodic.exists_mem_Ico₀ (hγ.loop_periodic i) one_pos t
    exact ContinuousAt.comp' (by
        rw [he]
        exact hH _ (γ.loop_mem_framedPoints i (Ico_subset_Icc_self hs) (SameFrame.refl _ _)))
      (hγ.loop_hasDeriv i t).continuousAt
  have hedgeH : ∀ j, ContinuousOn (fun t => H (γ.edge j t)) (Icc 0 1) := fun j t ht =>
    ContinuousAt.comp_continuousWithinAt (g := H) (f := γ.edge j)
      (hH _ (γ.edge_mem_framedPoints j ht (SameFrame.refl _ _))) (hγ.edge_continuousOn j t ht)
  let Γ : ℝ → Reading N := fun u =>
    γ.reframe (fun i t => (1 - u) • γ.loopFraming i t + u • H (γ.loop i t))
      fun j t => (1 - u) • γ.edgeFraming j t + u • H (γ.edge j t)
  have hmix : ∀ {z} (_ : z ∈ γ.framedPoints) {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      0 < dot3 ((1 - u) • z.2.2 + u • H z.1) (normalPart z.2.1 z.2.2) := fun {z} hz {u} hu => by
    rw [dot3_combination]
    exact combination_pos (dot3_normalPart_self (hγ.framedPoints_independent hz)) (hside z hz) hu
  refine ⟨Γ, ?_, fun u hu => ?_, ?_, ?_⟩
  · exact
      { loop := fun i => ((hγ.loop_continuousOn i univ).comp continuousOn_snd
            fun _ _ => mem_univ _)
        loopVel := fun i => ((hγ.loop_continuous i).comp continuous_snd).continuousOn
        loopFraming := fun i => (((continuous_const.sub continuous_fst).smul
            ((hγ.loopFraming_continuous i).comp continuous_snd)).add
              (continuous_fst.smul ((hloopH i).comp continuous_snd))).continuousOn
        edge := fun j => (hγ.edge_continuousOn j).comp continuousOn_snd fun _ hp => hp.2
        edgeVel := fun j => (hγ.edge_continuous j).comp continuousOn_snd fun _ hp => hp.2
        edgeFraming := fun j => ((continuousOn_const.sub continuousOn_fst).smul
            ((hγ.edgeFraming_continuous j).comp continuousOn_snd fun _ hp => hp.2)).add
              (continuousOn_fst.smul ((hedgeH j).comp continuousOn_snd fun _ hp => hp.2)) }
  · have hframe : ∀ x, (Γ u).frame x = (1 - u) • γ.frame x + u • H (γ.pos x) := fun x => rfl
    refine
      { loop_mem := hγ.loop_mem
        edge_mem := hγ.edge_mem
        loop_independent := fun i s hs => linearIndependent_of_dot3_pos
          ((hγ.loop_independent i s hs).ne_zero 0)
          (hmix (γ.loop_mem_framedPoints i hs (SameFrame.refl _ _)) hu)
        edge_independent := fun j s hs => linearIndependent_of_dot3_pos
          ((hγ.edge_independent j s hs).ne_zero 0)
          (hmix (γ.edge_mem_framedPoints j hs (SameFrame.refl _ _)) hu)
        loop_injective := hγ.loop_injective
        loop_edge := hγ.loop_edge
        edge_injective := hγ.edge_injective
        generic := fun x y v hx hy hxy a r ha => ?_
        end_order := hγ.end_order
        loop_periodic := hγ.loop_periodic
        loopVel_periodic := hγ.loopVel_periodic
        loopFraming_periodic := fun i s => ?_
        joined := fun x y v hx hy => ⟨(hγ.joined x y v hx hy).1, by
          rw [hframe, hframe, (hγ.joined x y v hx hy).1, (hγ.joined x y v hx hy).2]⟩
        end_level := hγ.end_level
        end_framing := fun i => ?_
        loop_below := hγ.loop_below
        edge_below := hγ.edge_below
        loop_continuous := hγ.loop_continuous
        loopFraming_continuous := fun i => (((hγ.loopFraming_continuous i).const_smul (1 - u)).add
          ((hloopH i).const_smul u)).congr fun t => rfl
        loop_hasDeriv := hγ.loop_hasDeriv
        edge_continuous := hγ.edge_continuous
        edgeFraming_continuous := fun j => (((hγ.edgeFraming_continuous j).const_smul (1 - u)).add
          ((hedgeH j).const_smul u)).congr fun t _ => rfl
        edge_hasDeriv := hγ.edge_hasDeriv }
    · obtain ⟨b, c, hb, e⟩ := hleg x
      obtain ⟨b', c', hb', e'⟩ := hleg y
      obtain ⟨hpos, hfr⟩ := hγ.joined x y v hx hy
      rw [← hpos, ← hfr] at e'
      have hb1 : ∀ {β : ℝ}, 0 < β → 0 < (1 - u) * 1 + u * β := fun hβ =>
        combination_pos one_pos hβ hu
      refine ne_combination_of_sameFrame (hγ.edge_independent x.1 _ (endTime_mem_unit _))
        (hγ.generic x y v hx hy hxy) (hb1 hb) (c := u * c) ?_ (hb1 hb') (c' := u * c') ?_ ha r
      · show (Γ u).frame x = _
        rw [hframe, e]
        simp only [Reading.frame, Reading.vel]
        module
      · show (Γ u).frame x = _
        rw [hframe, e']
        simp only [Reading.frame, Reading.vel]
        module
    · show (1 - u) • γ.loopFraming i (s + 1) + u • H (γ.loop i (s + 1)) = _
      rw [hγ.loopFraming_periodic, hγ.loop_periodic]
      rfl
    · obtain ⟨r, hr, e⟩ := hγ.end_framing i
      obtain ⟨r', hr', e'⟩ := hend i
      refine ⟨(1 - u) * r + u * r', combination_pos hr hr' hu, ?_⟩
      rw [hframe, e, e']
      simp
  · simp [Γ, Reading.reframe]
  · simp [Γ, Reading.reframe]

end Reading.IsWeb

end Skein.SLnCounit

end

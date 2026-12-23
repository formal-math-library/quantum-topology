import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Meridian
import Canon.Other.Proofs.Lemmas.Topology.SpanClass
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The vertical shift of a link and small circles about it

Shifted slightly upwards, a component passes below another strand only at its lower visits, and
there its class is the meridian of the upper strand or its inverse, according to the sign of the
crossing. A small ellipse in the vertical plane across a strand at a point that is no double
point is the meridian there.

## Main results

* `Canon.LinkDiagram.Visits.spanClass_shift_eq_one`
* `Canon.LinkDiagram.Visits.spanClass_shift_eq_meridian`
* `Canon.Link.spanClass_circle_eq_meridian`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

namespace Link

variable {L : Link} {i : Fin L.numComponents}

/-- Near a point with a single strand over it, the points off a double cone about the direction
of the strand's shadow have no strand over them. -/
lemma eventually_not_overlies_of_cone (hL : L.IsGeneric) {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ∀ j u, L.Overlies j u q → j = i ∧ ∃ k : ℤ, u = t + k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 q,
      ε * ‖groundPoint r - L.shadow i t‖ <
          |planeCross (deriv (L.shadow i) t) (groundPoint r - L.shadow i t)| →
        ∀ j u, ¬ L.Overlies j u r := by
  set o := deriv (L.shadow i) t
  have hslope : Tendsto (slope (L.shadow i) t) (𝓝[≠] t) (𝓝 o) :=
    hasDerivAt_iff_tendsto_slope.1
      ((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt
  have hcross : ContinuousAt (fun v : ℝ × ℝ => ε * ‖v‖ - |planeCross o v|) o := by
    simp only [planeCross]; fun_prop
  have hpos : 0 < ε * ‖o‖ - |planeCross o o| := by
    have h0 : planeCross o o = 0 := by simp only [planeCross]; ring
    simp [h0, hε, hL.immersed i t, o]
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hslope.eventually (hcross.eventually (eventually_gt_nhds hpos)))
  let U : Fin L.numComponents → Set ℝ :=
    fun j => {u | j = i ∧ ∃ k : ℤ, u ∈ Metric.ball (t + k) η}
  have hU : ∀ j, IsOpen (U j) := fun j => isOpen_iff_mem_nhds.2 fun u ⟨hj, k, hk⟩ =>
    mem_of_superset (Metric.isOpen_ball.mem_nhds hk) fun v hv => ⟨hj, k, hv⟩
  have hper : ∀ j u (m : ℤ), u ∈ U j → u + m ∈ U j := fun j u m ⟨hj, k, hk⟩ =>
    ⟨hj, k + m, by simpa [Real.dist_eq, add_sub_add_right_eq_sub, ← add_assoc] using hk⟩
  have hUq : ∀ j u, L.Overlies j u q → u ∈ U j := fun j u hu =>
    let ⟨hj, k, hk⟩ := hq j u hu
    ⟨hj, k, by rw [hk]; exact Metric.mem_ball_self hη⟩
  filter_upwards [L.eventually_overlies hU hper hUq] with r hr hcone j u hu
  obtain ⟨rfl, k, hk⟩ := hr j u hu
  have hk' : u - k ∈ Metric.ball t η := by
    simpa [Real.dist_eq, sub_sub, add_comm] using hk
  have hsh : groundPoint r - L.shadow j t = L.shadow j (u - k) - L.shadow j t := by
    rw [← hu.1, sub_eq_add_neg u, ← Int.cast_neg, L.shadow_add_int]
  rw [hsh] at hcone
  rcases eq_or_ne (u - k) t with h | h
  · simp [h, planeCross] at hcone
  · have hlt : 0 < ε * ‖slope (L.shadow j) t (u - k)‖ -
        |planeCross o (slope (L.shadow j) t (u - k))| := hball ⟨hk', h⟩
    set d := u - k - t
    have hd : d ≠ 0 := sub_ne_zero.2 h
    have e : L.shadow j (u - k) - L.shadow j t = d • slope (L.shadow j) t (u - k) :=
      ((sub_smul_slope (L.shadow j) t (u - k)).trans (vsub_eq_sub _ _)).symm
    have e' : planeCross o (d • slope (L.shadow j) t (u - k)) =
        d * planeCross o (slope (L.shadow j) t (u - k)) := by
      simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e, e', norm_smul, Real.norm_eq_abs, abs_mul] at hcone
    nlinarith [abs_pos.2 hd]

namespace SimpleBox

variable (S : L.SimpleBox i) {p : ↥L.complement}

/-- Near a point of the strand of a box, the side of a point off a double cone about the
direction of the strand has the sign of its cross product with that direction. -/
lemma eventually_mul_side_pos (hL : L.IsGeneric) (hp : p ∈ S.carrier) (hs : S.side p = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 p, ∀ ζ : ℝ, |ζ| = 1 →
      ε * ‖groundPoint r.1 - L.shadow i (S.param p)‖ <
          ζ * planeCross (deriv (L.shadow i) (S.param p))
            (groundPoint r.1 - L.shadow i (S.param p)) →
        r ∈ S.carrier ∧ 0 < ζ * S.side r := by
  set o := deriv (L.shadow i) (S.param p)
  set c := L.shadow i (S.param p)
  have ho : 0 < planeCross o (turnLeft o) := planeCross_turnLeft_pos (hL.immersed i _)
  set ε' := min ε (planeCross o (turnLeft o) / (2 * (‖turnLeft o‖ + 1)))
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have hε'o : ε' * ‖turnLeft o‖ < planeCross o (turnLeft o) := by
    have h1 : ε' * (2 * (‖turnLeft o‖ + 1)) ≤ planeCross o (turnLeft o) :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [norm_nonneg (turnLeft o)]
  have hc : c = groundPoint p.1 := (S.onlyUnder hp hs).1.1
  obtain ⟨O, hO, hOS⟩ := Metric.mem_nhds_iff.1 <| inter_mem
    ((L.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val _ S.isOpen).mem_nhds
      (mem_image_of_mem _ hp))
    (eventually_not_overlies_of_cone hL (S.onlyUnder hp hs).2 hε')
  obtain ⟨η, hη, hpush⟩ := Metric.eventually_nhds_iff.1
    (((L.continuous_push i (S.param p) p.1).tendsto' 0 p.1 (L.push_zero _ _ _)).eventually
      (Metric.ball_mem_nhds p.1 hO) |>.and (S.push_side p hp hs))
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds p.1 hO)] with r hr ζ hζ hcone
  have hζ2 : ζ * ζ = 1 := by rw [← abs_mul_abs_self, hζ, one_mul]
  obtain ⟨hw, hside⟩ := hpush (show dist (ζ * (η / 2)) 0 < η by
    rw [Real.dist_0_eq_abs, abs_mul, hζ, abs_of_pos (half_pos hη)]; linarith)
  set w := L.push i (S.param p) (ζ * (η / 2)) p.1
  -- both points and the segment between them are in the cone
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {z | z ∈ Metric.ball p.1 O ∧
    ε' * ‖groundPoint z - c‖ < ζ * planeCross o (groundPoint z - c)}
  have hC : Convex ℝ C := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    refine ⟨convex_ball _ _ hx hy ha hb hab, ?_⟩
    have e : groundPoint (a • x + b • y) - c =
        a • (groundPoint x - c) + b • (groundPoint y - c) := by
      have ea : a = 1 - b := by linarith
      subst ea
      ext <;> simp [groundPoint] <;> ring
    rw [e]
    have h1 := norm_add_le (a • (groundPoint x - c)) (b • (groundPoint y - c))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h1
    have e2 : planeCross o (a • (groundPoint x - c) + b • (groundPoint y - c)) =
        a * planeCross o (groundPoint x - c) + b * planeCross o (groundPoint y - c) := by
      simp only [planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e2]
    have h2 := mul_le_mul_of_nonneg_left h1 hε'.le
    rcases ha.eq_or_lt with h | h
    · subst h
      nlinarith [show b = 1 by linarith]
    · nlinarith [mul_lt_mul_of_pos_left hx' h, mul_le_mul_of_nonneg_left hy'.le hb]
  have hrC : r.1 ∈ C :=
    ⟨hr, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)) hcone⟩
  have hwC : w ∈ C := by
    refine ⟨hw, ?_⟩
    rw [L.groundPoint_push, ← hc, add_sub_cancel_left]
    simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_mul, hζ, abs_of_pos (half_pos hη)] at hε'o ⊢
    have := mul_lt_mul_of_pos_left hε'o (half_pos hη)
    linear_combination this - η / 2 * (o.1 * (turnLeft o).2 - o.2 * (turnLeft o).1) * hζ2
  have hmem : ∀ z ∈ C, ∃ h : z ∈ L.complement,
      (⟨z, h⟩ : ↥L.complement) ∈ S.carrier ∩ L.upperRegion := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨⟨x, hx, rfl⟩, hno⟩ := hOS hz
    exact ⟨x.2, hx, hno (hz'.trans_le ((le_abs_self _).trans (by rw [abs_mul, hζ, one_mul])))⟩
  obtain ⟨hwc, hwS, -⟩ := hmem w hwC
  have hj : JoinedIn (S.carrier ∩ L.upperRegion) (⟨w, hwc⟩ : ↥L.complement) r := by
    obtain ⟨γ, hγ⟩ := JoinedIn.of_segment_subset (hC.segment_subset hwC hrC)
    exact ⟨⟨⟨fun s => ⟨γ s, (hmem _ (hγ s)).1⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩, fun s => (hmem _ (hγ s)).2⟩
  refine ⟨(hmem _ hrC).2.1, ?_⟩
  have h1 := S.mul_pos_of_joinedIn hj
  have h2 := hside hwc hwS (mul_ne_zero (fun h => by simp [h] at hζ) (half_pos hη).ne')
  have h3 : 0 < ζ * S.side ⟨w, hwc⟩ :=
    pos_of_mul_pos_left (b := η / 2) (by linear_combination h2) (half_pos hη).le
  nlinarith [mul_pos h3 h1, mul_self_nonneg (S.side ⟨w, hwc⟩)]

end SimpleBox

/-- A path through a point of a strand from one side to the other, off the cone about the strand,
gives its meridian. -/
lemma spanClass_eq_meridian (hL : L.IsGeneric) {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion)
    {g : C(ℝ, ↥L.complement)} {a b u₀ t : ℝ} (hab : a < u₀ ∧ u₀ < b)
    (hR : ∀ u ∈ Icc a b, u ≠ u₀ → g u ∈ L.upperRegion)
    (hq : L.OnlyUnder i t (g u₀).1) {d : ℝ × ℝ}
    (hd : HasDerivAt (fun u => groundPoint (g u).1) d u₀)
    {ζ : ℤ} (hζ : ζ = 1 ∨ ζ = -1) (hcross : 0 < ζ * planeCross (deriv (L.shadow i) t) d) :
    spanClass g L.isSimplyConnected_upperRegion hx₀ (hR a (left_mem_Icc.2 (hab.1.trans hab.2).le)
      hab.1.ne) (hR b (right_mem_Icc.2 (hab.1.trans hab.2).le) hab.2.ne') =
        L.meridian hx₀ hL i t ^ ζ := by
  obtain ⟨S, hpS, -, hpt, hps⟩ := exists_simpleBox hL hq (O := univ) univ_mem
  set o := deriv (L.shadow i) t
  set ε := ζ * planeCross o d / (2 * (‖d‖ + 1))
  have hε : 0 < ε := by positivity
  have hεd : ε * ‖d‖ < ζ * planeCross o d := by
    have : ε * (2 * (‖d‖ + 1)) = ζ * planeCross o d := div_mul_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg d]
  have hζa : |(ζ : ℝ)| = 1 := by rcases hζ with rfl | rfl <;> simp
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd
  have hcont : ContinuousAt (fun v : ℝ × ℝ => ζ * planeCross o v - ε * ‖v‖) d := by
    simp only [planeCross]; fun_prop
  have hside : ∀ᶠ u in 𝓝[≠] u₀, g u ∈ S.carrier ∧ 0 < ζ * (u - u₀) * S.side (g u) := by
    filter_upwards [hslope.eventually (hcont.eventually (eventually_gt_nhds (sub_pos.2 hεd))),
      nhdsWithin_le_nhds ((g.continuous.tendsto u₀).eventually
        (S.eventually_mul_side_pos hL hpS hps hε)), self_mem_nhdsWithin] with u hu hS hu0
    have hne : u - u₀ ≠ 0 := sub_ne_zero.2 hu0
    set v := slope (fun u => groundPoint (g u).1) u₀ u
    have e : groundPoint (g u).1 - L.shadow i (S.param (g u₀)) = (u - u₀) • v := by
      rw [sub_smul_slope, hpt, hq.1.1, vsub_eq_sub]
    have e' : planeCross o ((u - u₀) • v) = (u - u₀) * planeCross o v := by
      simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    set τ : ℝ := if 0 < u - u₀ then 1 else -1
    have hτ : |τ| = 1 ∧ |u - u₀| = τ * (u - u₀) := by
      rcases lt_or_gt_of_ne hne with h | h
      · simp [τ, h.not_gt, abs_of_neg h]
      · simp [τ, h, abs_of_pos h]
    obtain ⟨h1, h2⟩ := hS (τ * ζ) (by rw [abs_mul, hτ.1, hζa, one_mul]) (by
      rw [e, show deriv (L.shadow i) (S.param (g u₀)) = o by rw [hpt], e', norm_smul,
        Real.norm_eq_abs, hτ.2]
      calc ε * (τ * (u - u₀) * ‖v‖) = (τ * (u - u₀)) * (ε * ‖v‖) := by ring
        _ < (τ * (u - u₀)) * (ζ * planeCross o v) :=
          mul_lt_mul_of_pos_left (by linarith) (hτ.2 ▸ abs_pos.2 hne)
        _ = τ * ζ * ((u - u₀) * planeCross o v) := by ring)
    refine ⟨h1, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · simp [τ, h.not_gt] at h2; nlinarith
    · simp [τ, h] at h2; nlinarith
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hside
  set ρ := min (η / 2) (min (u₀ - a) (b - u₀))
  have hρ : 0 < ρ := lt_min (half_pos hη) (lt_min (sub_pos.2 hab.1) (sub_pos.2 hab.2))
  have hρa : a ≤ u₀ - ρ := by
    linarith [(min_le_right (η / 2) _).trans (min_le_left (u₀ - a) (b - u₀))]
  have hρb : u₀ + ρ ≤ b := by
    linarith [(min_le_right (η / 2) _).trans (min_le_right (u₀ - a) (b - u₀))]
  have hin : ∀ u ∈ Icc (u₀ - ρ) (u₀ + ρ), u ≠ u₀ →
      g u ∈ S.carrier ∧ 0 < ζ * (u - u₀) * S.side (g u) := fun u hu hne => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, min_le_left (η / 2) (min (u₀ - a) (b - u₀))], hne⟩
  have hm := hR (u₀ - ρ) ⟨hρa, by linarith⟩ (by linarith)
  have hn := hR (u₀ + ρ) ⟨by linarith, hρb⟩ (by linarith)
  have ha := hR a (left_mem_Icc.2 (hab.1.trans hab.2).le) hab.1.ne
  have hb := hR b (right_mem_Icc.2 (hab.1.trans hab.2).le) hab.2.ne'
  have hS := L.isSimplyConnected_upperRegion
  have h1 : spanClass g hS hx₀ ha hm = 1 := spanClass_eq_one hS hx₀ ha hm fun u hu => by
    rw [uIcc_of_le hρa] at hu
    exact hR u ⟨hu.1, by linarith [hu.2]⟩ (by linarith [hu.2])
  have h2 : spanClass g hS hx₀ hn hb = 1 := spanClass_eq_one hS hx₀ hn hb fun u hu => by
    rw [uIcc_of_le hρb] at hu
    exact hR u ⟨by linarith [hu.1], hu.2⟩ (by linarith [hu.1])
  rw [← spanClass_mul hS hx₀ ha hn hb, ← spanClass_mul hS hx₀ ha hm hn, h1, h2, one_mul, mul_one]
  have hedge := isEdgeLoop_spanClass hS hx₀ hm hn (N := S.carrier) fun u hu => by
    rw [uIcc_of_le (by linarith)] at hu
    rcases eq_or_ne u u₀ with rfl | h
    exacts [hpS, (hin u hu h).1]
  obtain ⟨-, hA⟩ := hin (u₀ - ρ) ⟨le_rfl, by linarith⟩ (by linarith)
  obtain ⟨-, hB⟩ := hin (u₀ + ρ) ⟨by linarith, le_rfl⟩ (by linarith)
  rw [← hpt, meridian_eq hx₀ hL S hpS hps]
  rcases hζ with rfl | rfl
  · rw [zpow_one]
    exact SimpleBox.IsMeridianLoop.unique ⟨_, _, by push_cast at hA; nlinarith,
      by push_cast at hB; nlinarith, hedge⟩ (S.isMeridianLoop_meridian hx₀)
  · obtain ⟨δ, hδ⟩ := IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
      S.isSimplyConnected.isPathConnected hx₀ hedge.right_mem hedge.left_mem
    have hδ' : δ = S.meridian hx₀ := SimpleBox.IsMeridianLoop.unique
      ⟨_, _, by push_cast at hB; nlinarith, by push_cast at hA; nlinarith, hδ⟩
      (S.isMeridianLoop_meridian hx₀)
    rw [zpow_neg_one, ← hδ']
    exact eq_inv_of_mul_eq_one_left ((hδ.mul hS hedge).unique hS S.isSimplyConnected
      (.refl L.isPathConnected_upperRegion hx₀ hδ.left_mem))

/-- The ellipse about a point of a component in the vertical plane across its shadow: its
axes are the vertical and the horizontal vector across the velocity. -/
def normalCircle (L : Link) (i : Fin L.numComponents) (t ρ : ℝ) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  L.curve i t + (ρ * Real.cos (2 * Real.pi * u)) • !₂[0, 0, 1] +
    (ρ * Real.sin (2 * Real.pi * u)) • !₂[deriv (L.curve i) t 1, -deriv (L.curve i) t 0, 0]

lemma groundPoint_normalCircle (t ρ u : ℝ) :
    groundPoint (L.normalCircle i t ρ u) =
      L.shadow i t - (ρ * Real.sin (2 * Real.pi * u)) • turnLeft (deriv (L.shadow i) t) := by
  rw [L.deriv_shadow]
  ext <;> simp [normalCircle, groundPoint, shadow, turnLeft]
  ring

/-- A small ellipse in the vertical plane across the strand at a point that is no double point is
the meridian there. -/
theorem spanClass_circle_eq_meridian (hL : L.IsGeneric) {t : ℝ}
    (ht : ¬ L.IsDoublePoint (i, t)) :
    ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ (g : C(ℝ, ↥L.complement)),
      (∀ u, (g u).1 = L.normalCircle i t ρ u) → ∀ (x₀ : ↥L.complement) (hx₀ : x₀ ∈ L.upperRegion)
        (ha : g 0 ∈ L.upperRegion) (hb : g 1 ∈ L.upperRegion),
        spanClass g L.isSimplyConnected_upperRegion hx₀ ha hb = L.meridian hx₀ hL i t := by
  set o := deriv (L.shadow i) t
  set P := L.curve i t
  have hP : ∀ j u, L.Overlies j u P → j = i ∧ ∃ k : ℤ, u = t + k := by
    intro j u hu
    by_contra hne
    refine ht ⟨(j, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_, ?_⟩
    · rintro ⟨rfl, k, hk⟩
      refine hne ⟨rfl, ⌊u⌋ - k, ?_⟩
      push_cast
      linarith [Int.fract_add_floor u, hk]
    · show L.shadow j (Int.fract u) = L.shadow i t
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int, hu.1, L.groundPoint_curve]
  have ho : 0 < planeCross o (turnLeft o) := planeCross_turnLeft_pos (hL.immersed i t)
  set ε := planeCross o (turnLeft o) / (2 * (‖turnLeft o‖ + 1))
  have hε : 0 < ε := by positivity
  have hεo : ε * ‖turnLeft o‖ < planeCross o (turnLeft o) := by
    have : ε * (2 * (‖turnLeft o‖ + 1)) = planeCross o (turnLeft o) :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg (turnLeft o)]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (eventually_not_overlies_of_cone hL hP hε)
      (L.eventually_overlies (U := fun j => {u | j = i ∧ ∃ k : ℤ, u ∈ Ioo (t + k - 1) (t + k + 1)})
        (fun j => isOpen_iff_mem_nhds.2 fun u ⟨hj, k, hk⟩ =>
          mem_of_superset (isOpen_Ioo.mem_nhds hk) fun v hv => ⟨hj, k, hv⟩)
        (fun j u m ⟨hj, k, hk⟩ => ⟨hj, k + m, by push_cast; constructor <;> linarith [hk.1, hk.2]⟩)
        fun j u hu => let ⟨hj, k, hk⟩ := hP j u hu; ⟨hj, k, by constructor <;> linarith⟩))
  set n : EuclideanSpace ℝ (Fin 3) := !₂[deriv (L.curve i) t 1, -deriv (L.curve i) t 0, 0]
  set e : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  refine ⟨r / (2 * (‖e‖ + ‖n‖ + 1)), by positivity, fun ρ hρ hρr g hg x₀ hx₀ ha hb => ?_⟩
  have hmem : ∀ u, (g u).1 ∈ Metric.ball P r := fun u => by
    rw [hg, Metric.mem_ball, dist_eq_norm, normalCircle, add_assoc, add_sub_cancel_left]
    have h1 := norm_add_le ((ρ * Real.cos (2 * Real.pi * u)) • e)
      ((ρ * Real.sin (2 * Real.pi * u)) • n)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hρ] at h1
    have h2 := (le_div_iff₀ (by positivity)).1 hρr
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * u), Real.abs_sin_le_one (2 * Real.pi * u),
      norm_nonneg e, norm_nonneg n, mul_nonneg hρ.le (norm_nonneg e),
      mul_nonneg hρ.le (norm_nonneg n)]
  have hR : ∀ u, Real.sin (2 * Real.pi * u) ≠ 0 → g u ∈ L.upperRegion := fun u hu j v hv => by
    refine (hball (hmem u)).1 ?_ j v hv
    rw [hg, groundPoint_normalCircle, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      show planeCross o (-((ρ * Real.sin (2 * Real.pi * u)) • turnLeft o)) =
        -((ρ * Real.sin (2 * Real.pi * u)) * planeCross o (turnLeft o)) by
        simp only [planeCross, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
          Prod.snd_neg, smul_eq_mul]; ring, abs_neg, abs_mul (ρ * _) (planeCross _ _),
      abs_of_pos ho]
    have hs : 0 < |ρ * Real.sin (2 * Real.pi * u)| := abs_pos.2 (mul_ne_zero hρ.ne' hu)
    nlinarith [mul_lt_mul_of_pos_left hεo hs]
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 1 / 2 → g u ∈ L.upperRegion := by
    intro u hu hne
    rcases eq_or_ne u 0 with rfl | h0
    · exact ha
    rcases eq_or_ne u 1 with rfl | h1
    · exact hb
    refine hR u fun h => ?_
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
    have hm' : (m : ℝ) = 2 * u := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    have a1 : (0 : ℝ) < m := by rw [hm']; linarith [lt_of_le_of_ne hu.1 h0.symm]
    have a2 : (m : ℝ) < 2 := by rw [hm']; linarith [lt_of_le_of_ne hu.2 h1]
    have a1' : 0 < m := by exact_mod_cast a1
    have a2' : m < 2 := by exact_mod_cast a2
    obtain rfl : m = 1 := by omega
    exact hne (by push_cast at hm'; linarith)
  have hbot : (g (1 / 2)).1 = P + (-ρ) • e := by
    rw [hg, normalCircle, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp [P, e]
  have hq : L.OnlyUnder i t (g (1 / 2)).1 := by
    refine ⟨⟨by rw [hbot]; simp [P, e, groundPoint, shadow], by rw [hbot]; simp [P, e]; linarith⟩,
      fun j v hv => ?_⟩
    have hground : groundPoint (g (1 / 2)).1 = groundPoint P := by
      rw [hbot]; simp [e, groundPoint]
    by_contra hne
    refine ht ⟨(j, Int.fract v), ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩, ?_, ?_⟩
    · rintro ⟨rfl, k, hk⟩
      refine hne ⟨rfl, ⌊v⌋ - k, ?_⟩
      push_cast
      linarith [Int.fract_add_floor v, hk]
    · show L.shadow j (Int.fract v) = L.shadow i t
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int, hv.1, hground,
        L.groundPoint_curve]
  have hd : HasDerivAt (fun u => groundPoint (g u).1) ((2 * Real.pi * ρ) • turnLeft o) (1 / 2) := by
    have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * Real.pi)
    have h2 := ((h1.sin.const_mul ρ).smul_const (turnLeft o)).const_sub (L.shadow i t)
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h2
    simp only [hg, groundPoint_normalCircle]
    refine h2.congr_deriv ?_
    rw [← neg_smul]; congr 1; ring
  have := spanClass_eq_meridian hL hx₀ (a := 0) (b := 1) ⟨by norm_num, by norm_num⟩ hu hq hd
    (ζ := 1) (Or.inl rfl) (by
      simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ho ⊢
      push_cast
      nlinarith [mul_pos (mul_pos Real.two_pi_pos hρ) ho])
  rwa [zpow_one] at this

end Link

namespace LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) {i : Fin L.numComponents} {δ : ℝ}

include V in
/-- Shifts upwards by less than every gap at the crossings exist. -/
lemma exists_shift_pos : ∃ δ₀ > 0, ∀ c,
    δ₀ < L.curve (V.comp (c, true)) (V.time (c, true)) 2 -
      L.curve (V.comp (c, false)) (V.time (c, false)) 2 := by
  have : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ c, δ < L.curve (V.comp (c, true)) (V.time (c, true)) 2 -
      L.curve (V.comp (c, false)) (V.time (c, false)) 2 :=
    eventually_all.2 fun c => nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 (V.higher c)))
  obtain ⟨δ, h, hδ⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, h⟩

variable (hδ : 0 < δ) (hgap : ∀ c, δ < L.curve (V.comp (c, true)) (V.time (c, true)) 2 -
  L.curve (V.comp (c, false)) (V.time (c, false)) 2)

include V hδ in
/-- Only an upper strand lies over a point shifted upwards, and that at a lower visit only. -/
lemma overlies_shift {t : ℝ} {j : Fin L.numComponents} {u : ℝ}
    (h : L.Overlies j u (L.curve i t + δ • !₂[0, 0, 1])) :
    ∃ c, ∃ k m : ℤ, i = V.comp (c, false) ∧ t = V.time (c, false) + k ∧ j = V.comp (c, true) ∧
      u = V.time (c, true) + m := by
  have hz : L.curve i t 2 + δ ≤ L.curve j u 2 := by simpa using h.2
  have hsh : L.shadow j u = L.shadow i t := by
    rw [h.1, ← L.groundPoint_curve]; simp [groundPoint]
  have hne : ¬(j = i ∧ ∃ k : ℤ, u = t + k) := by
    rintro ⟨rfl, k, rfl⟩
    rw [L.curve_add_int] at hz
    linarith
  have hf : ∀ (l : Fin L.numComponents) (v : ℝ), L.shadow l (Int.fract v) = L.shadow l v :=
    fun l v => by rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]
  have hdp : ∀ (l l' : Fin L.numComponents) (v v' : ℝ), L.shadow l v = L.shadow l' v' →
      ¬(l = l' ∧ ∃ k : ℤ, v = v' + k) → ∃ x, V.comp x = l ∧ ∃ k : ℤ, v = V.time x + k := by
    intro l l' v v' hvv hnn
    obtain ⟨x, hx⟩ := (V.mem_range (l, Int.fract v)).2 ⟨⟨Int.fract_nonneg v, Int.fract_lt_one v⟩,
      (l', Int.fract v'), ⟨Int.fract_nonneg v', Int.fract_lt_one v'⟩, fun ⟨hl, k, hk⟩ =>
        hnn ⟨hl.symm, ⌊v⌋ - ⌊v'⌋ + k, by
          push_cast; linarith [Int.fract_add_floor v, Int.fract_add_floor v', hk]⟩,
      ((hf l' v').trans (hvv.symm.trans (hf l v).symm) :)⟩
    exact ⟨x, congrArg Prod.fst hx, ⌊v⌋, by
      rw [show V.time x = Int.fract v from congrArg Prod.snd hx, Int.fract_add_floor]⟩
  obtain ⟨⟨c, b⟩, hjc, m, rfl⟩ := hdp j i u t hsh hne
  obtain ⟨⟨c', b'⟩, hic, k, rfl⟩ := hdp i j t (V.time (c, b) + m) hsh.symm fun ⟨hl, k, hk⟩ =>
    hne ⟨hl.symm, -k, by push_cast; linarith⟩
  subst hjc hic
  rw [L.shadow_add_int, L.shadow_add_int] at hsh
  obtain rfl : c = c' := V.fst_eq_of_shadow_eq hsh
  rw [L.curve_add_int, L.curve_add_int] at hz
  cases b <;> cases b'
  · exact absurd ⟨rfl, m - k, by push_cast; ring⟩ hne
  · linarith [V.higher c]
  · exact ⟨c, k, m, rfl, rfl, rfl, rfl⟩
  · exact absurd ⟨rfl, m - k, by push_cast; ring⟩ hne

include V hδ hgap in
/-- A shifted point is off the link. -/
lemma shift_mem_complement (i : Fin L.numComponents) (t : ℝ) :
    L.curve i t + δ • !₂[0, 0, 1] ∈ L.complement := fun h => by
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  obtain ⟨c, k, m, hi, ht, hj, hu'⟩ := V.overlies_shift hδ (i := i) (t := t) (j := j)
    (u := u) ⟨by rw [← L.groundPoint_curve, hu], by rw [hu]⟩
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hu
  rw [hi, ht, hj, hu'] at this
  simp [L.curve_add_int] at this
  linarith [hgap c]

variable {g : C(ℝ, ↥L.complement)} (hg : ∀ t, (g t).1 = L.curve i t + δ • !₂[0, 0, 1])

include V hδ hg in
lemma shift_mem_upperRegion {t : ℝ} (ht : ¬ V.IsUnder i t) : g t ∈ L.upperRegion := fun j u hu => by
  rw [hg] at hu
  obtain ⟨c, k, m, hi, hk, -, -⟩ := V.overlies_shift hδ hu
  exact ht ⟨c, k, hi.symm, hk⟩

include V hδ hg in
/-- A span of the shift without a lower visit is trivial. -/
theorem spanClass_shift_eq_one {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion) {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, ¬ V.IsUnder i t) (ha : g a ∈ L.upperRegion) (hb : g b ∈ L.upperRegion) :
    spanClass g L.isSimplyConnected_upperRegion hx₀ ha hb = 1 :=
  spanClass_eq_one _ _ ha hb fun t ht => V.shift_mem_upperRegion hδ hg (h t ht)

include V hδ hgap hg in
/-- A span of the shift with one lower visit is the meridian of the upper strand or its inverse,
according to the sign of the crossing. -/
theorem spanClass_shift_eq_meridian {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion) {a b : ℝ}
    {c : Fin D.numCrossings} {k : ℤ} (hc : V.comp (c, false) = i)
    (hab : a < V.time (c, false) + k ∧ V.time (c, false) + k < b)
    (h : ∀ t ∈ Icc a b, t ≠ V.time (c, false) + k → ¬ V.IsUnder i t)
    (ha : g a ∈ L.upperRegion) (hb : g b ∈ L.upperRegion) :
    spanClass g L.isSimplyConnected_upperRegion hx₀ ha hb =
      L.meridian hx₀ V.generic (V.comp (c, true)) (V.time (c, true)) ^
        (if D.isPositive c then 1 else -1 : ℤ) := by
  set u₀ := V.time (c, false) + k
  have hq : L.OnlyUnder (V.comp (c, true)) (V.time (c, true)) (g u₀).1 := by
    rw [hg]
    subst hc
    refine ⟨⟨?_, ?_⟩, fun j u hu => ?_⟩
    · rw [show V.time (c, true) = (V.strand (c, true)).2 from rfl, V.meets c, ← L.groundPoint_curve,
        show L.curve (V.comp (c, false)) u₀ = L.curve (V.comp (c, false)) (V.time (c, false)) from
          L.curve_add_int _ _ _]
      simp [groundPoint]
    · simp [u₀, L.curve_add_int]
      linarith [hgap c]
    · obtain ⟨c', k', m, hi, ht, rfl, rfl⟩ := V.overlies_shift hδ hu
      obtain ⟨he, -⟩ := V.eq_of_time_eq (x := (c, false)) (y := (c', false)) hi ht
      obtain rfl : c = c' := congrArg Prod.fst he
      exact ⟨rfl, m, rfl⟩
  have hd : HasDerivAt (fun u => groundPoint (g u).1)
      (deriv (L.shadow i) (V.time (c, false))) u₀ := by
    have e : (fun u => groundPoint (g u).1) = L.shadow i := funext fun u => by
      rw [hg, ← L.groundPoint_curve]; simp [groundPoint]
    rw [e, ← L.deriv_shadow_add_int i _ k]
    exact ((L.contDiff_shadow_infty i).differentiable (by simp) _).hasDerivAt
  refine Link.spanClass_eq_meridian V.generic hx₀ hab
    (fun t ht hne => V.shift_mem_upperRegion hδ hg (h t ht hne)) hq hd ?_ ?_
  · split_ifs <;> simp
  · subst hc
    have hne := V.generic.transverse (V.strand (c, true)) (V.strand (c, false)) (V.time_mem _)
      (V.time_mem _) (fun e => by simpa using V.injective e) (V.meets c)
    by_cases hp : D.isPositive c
    · simpa [hp] using (V.positive c).1 hp
    · have : ¬ 0 < Link.planeCross (deriv (L.shadow (V.comp (c, true))) (V.time (c, true)))
          (deriv (L.shadow (V.comp (c, false))) (V.time (c, false))) :=
        fun h => hp ((V.positive c).2 h)
      simpa [hp] using lt_of_le_of_ne (not_lt.1 this) hne

end LinkDiagram.Visits

end Canon

end

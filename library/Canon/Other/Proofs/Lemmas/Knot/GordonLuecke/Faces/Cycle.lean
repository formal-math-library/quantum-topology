import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Faces.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.HandleCycle
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.PushedFace
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# No Scharlemann cycle on the level of the knot

Round a point `z` of the knot the trace of a level of the dual knot leaves the meridian disc at the
directions `u` with `z * u ^ (-framing)` a point of the dual knot on its level. A Scharlemann cycle
is a disc face on the level of the knot all of whose corners run from one of these points to the
same neighbour. In the sphere of the dual knot the level of the dual knot is then a wall, the dual
knot between the two points the axis of a handle, and the face runs along the handle on the rays
through the beginnings of the corners in a chart turned once in `|framing|` turns of the axis.
The sphere is simply connected, so it holds no such face.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.ScharlemannCycle`

## Main results

* `Canon.GordonLuecke.SurgeryPair.isEmpty_scharlemannCycle`
-/

noncomputable section

open Set Metric Topology Filter Function
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open PropertyR (FaceDisc HandleCycle twistedChart)

open Classical in
/-- The pairs of angles of the corners at a point `z` of the knot that begin at the directions
`corners`, where the dual knot is at `first`, and have width `width` along the dual knot. -/
def cycleAngles (n : ℤ) (first : Circle) (width : ℝ) (corners : Finset Circle) (z : Circle) :
    Finset (ℝ × ℝ) :=
  (corners.filter fun c => first * c ^ n = z).image fun c : Circle =>
    (Complex.arg (c : ℂ), Complex.arg (c : ℂ) + width / n.natAbs)

/-- A point is in the sectors at a point `z` if it lies over the interval of a corner at `z`. -/
theorem mem_sectors_cycleAngles {n : ℤ} {first z : Circle} {width : ℝ} {corners : Finset Circle}
    {w : ℂ} :
    w ∈ PropertyR.sectors (cycleAngles n first width corners z) ↔
      ∃ c ∈ corners, first * c ^ n = z ∧ ∃ r : ℝ, 0 < r ∧ ∃ t ∈ Ioo 0 (width / n.natAbs),
        w = (r : ℂ) * (c * Circle.exp t : Circle) := by
  classical
  simp only [PropertyR.mem_sectors, cycleAngles, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨c, ⟨hc, hz⟩, rfl⟩, ⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    refine ⟨c, hc, hz, r, hr, θ - Complex.arg (c : ℂ), ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
      ?_⟩
    rw [Circle.exp_sub, Circle.exp_arg, mul_div_cancel]
  · rintro ⟨c, hc, hz, r, hr, t, ht, rfl⟩
    refine ⟨_, ⟨c, ⟨hc, hz⟩, rfl⟩, (r, Complex.arg (c : ℂ) + t),
      ⟨hr, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simp [Circle.exp_add, Circle.exp_arg]

variable {S : SurgeryPair}

open Classical in
/-- **A Scharlemann cycle** on a level of the knot: a disc face whose corners all run, along the
dual knot, from the point `first` of a level of the dual knot over an interval of length `width`
to the next one, and whose rim goes from the end of each corner along the trace to the beginning
of another one. -/
structure SurgeryPair.ScharlemannCycle (P : SphereLevel S.tube) (Q : SphereLevel S.dualTube) where
  /-- The point of the dual knot at the beginnings of the corners. -/
  first : Circle
  /-- The length of the interval of the dual knot to the point at the ends of the corners. -/
  width : ℝ
  width_pos : 0 < width
  width_lt : width < 2 * π
  first_mem : first ∈ Q.points
  last_mem : first * Circle.exp (-((S.framing.sign : ℝ) * width)) ∈ Q.points
  gap : ∀ t ∈ Ioo 0 width, first * Circle.exp (-((S.framing.sign : ℝ) * t)) ∉ Q.points
  /-- The directions in the meridian discs at which the corners begin. -/
  corners : Finset Circle
  one_lt_card : 1 < corners.card
  /-- The face. -/
  face : FaceDisc S.tube ((coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map x) = 0}) P.collar
    (corners.image fun c => first * c ^ S.framing)
    (cycleAngles S.framing first width corners)
  /-- The corner at which the rim goes on after the edge at a corner. -/
  next : Circle → Circle
  next_mem : ∀ c ∈ corners, next c ∈ corners
  next_ne : ∀ c ∈ corners, next c ≠ c
  edge : ∀ c ∈ corners, ∃ α β : ℝ,
    P.collar (face.disc (Circle.exp α : ℂ), 0) = S.tube (first * c ^ S.framing,
      ((1 / 2 : ℝ) : ℂ) * (c * Circle.exp (width / S.framing.natAbs) : Circle)) ∧
    P.collar (face.disc (Circle.exp β : ℂ), 0) = S.tube (first * next c ^ S.framing,
      ((1 / 2 : ℝ) : ℂ) * (next c : ℂ)) ∧
    ∀ t ∈ uIcc α β, P.collar (face.disc (Circle.exp t : ℂ), 0) ∈
      (coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map x) = 0}

/-- The point of the circle under a product with a point of the circle. -/
private theorem exp_arg_mul {g : ℂ} (hg : g ≠ 0) (u : Circle) :
    Circle.exp (g * u).arg = Circle.exp g.arg * u := by
  refine Circle.coe_injective
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hg)) ?_)
  have h := Complex.norm_mul_exp_arg_mul_I (g * u)
  rw [norm_mul, Circle.norm_coe, mul_one, ← Circle.coe_exp] at h
  rw [h, Circle.coe_mul, ← mul_assoc, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- Raising the angle along the dual knot to a power of the framing. -/
private theorem exp_zpow_neg {n : ℤ} (hn : n ≠ 0) (θ : ℝ) :
    Circle.exp (θ / n.natAbs) ^ (-n) = Circle.exp (-((n.sign : ℝ) * θ)) := by
  rw [← Circle.exp_intCast_mul]
  congr 1
  have h : (n : ℝ) = (n.sign : ℝ) * n.natAbs := by
    rw [← Int.cast_natCast n.natAbs, ← Int.cast_mul, Int.sign_mul_natAbs]
  have : (n.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hn)
  push_cast
  rw [h]
  field_simp

/-- A point of an interval of angles shorter than a turn is the only one over its point. -/
private theorem eq_of_exp_eq {w θ t : ℝ} (hw : w < 2 * π) (hθ : θ ∈ Icc 0 w) (ht : t ∈ Icc 0 w)
    (h : Circle.exp θ = Circle.exp t) : θ = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : (m : ℝ) < 1 := by nlinarith [hθ.1, hθ.2, ht.1, ht.2, Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [hθ.1, hθ.2, ht.1, ht.2, Real.pi_pos]
  have : m < 1 := by exact_mod_cast h1
  have : -1 < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- The dual tube read from the point `first`, in the direction in which the corners run. -/
private def axisTube (S : SurgeryPair) (first : Circle) (v : Circle × ℂ) : SphereThree :=
  S.dualTube (first * v.1 ^ (-S.framing.sign), v.2)

private theorem sign_eq (S : SurgeryPair) : S.framing.sign = 1 ∨ S.framing.sign = -1 := by
  rcases S.framing_ne_zero.lt_or_gt with h | h
  exacts [Or.inr (Int.sign_eq_neg_one_of_neg h), Or.inl (Int.sign_eq_one_of_pos h)]

private theorem isOpenEmbedding_axisTube (first : Circle) :
    IsOpenEmbedding (axisTube S first) := by
  refine S.dual_seifert.1.isOpenEmbedding.comp (IsOpenEmbedding.prodMap
    (f := fun u : Circle => first * u ^ (-S.framing.sign)) ?_ IsOpenEmbedding.id)
  rcases sign_eq S with h | h
  · simp only [h, zpow_neg, zpow_one]
    exact ((Homeomorph.inv Circle).trans (Homeomorph.mulLeft first)).isOpenEmbedding
  · simp only [h, neg_neg, zpow_one]
    exact (Homeomorph.mulLeft first).isOpenEmbedding

private theorem axisTube_exp (first : Circle) (θ : ℝ) (v : ℂ) :
    axisTube S first (Circle.exp θ, v) =
      S.dualTube (first * Circle.exp (-((S.framing.sign : ℝ) * θ)), v) := by
  rw [axisTube, ← Circle.exp_intCast_mul, Int.cast_neg, neg_mul]

private theorem coreCircle_axisTube (first : Circle) :
    coreCircle (axisTube S first) = coreCircle S.dualTube := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(first⁻¹ * u) ^ (-S.framing.sign), ?_⟩
    rcases sign_eq S with h | h <;> simp [axisTube, h]

private theorem axisTube_eq_map (first u : Circle) {w : ℂ} (hw : w ≠ 0) :
    axisTube S first (u, w) =
      S.map (S.tube (first * u ^ (-S.framing.sign) * Circle.exp w.arg ^ S.framing, w)) := by
  rw [S.map_tube _ _ hw]
  simp [axisTube]

/-- A point of the chart is the image of a point over the vertex of its ray. -/
private theorem twistedChart_eq_map (first : Circle) (θ : ℝ) {g : ℂ} (hg : g ≠ 0) :
    twistedChart (axisTube S first) (S.framing.natAbs : ℝ)⁻¹ (θ, g) =
      S.map (S.tube (first * Circle.exp g.arg ^ S.framing,
        g * Circle.exp ((S.framing.natAbs : ℝ)⁻¹ * θ))) := by
  rw [twistedChart, axisTube_exp, S.map_tube _ _ (mul_ne_zero hg (Circle.coe_ne_zero _)),
    exp_arg_mul hg, mul_zpow, ← mul_assoc, mul_assoc first, ← zpow_add, add_neg_cancel,
    zpow_zero, mul_one, inv_mul_eq_div, exp_zpow_neg S.framing_ne_zero]

/-- A point of the tube off its axis is off the knot. -/
private theorem notMem_coreCircle (z : Circle) {v : ℂ} (hv : v ≠ 0) :
    S.tube (z, v) ∉ coreCircle S.tube := fun ⟨_, hw⟩ =>
  hv (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hw)).symm

variable {P : SphereLevel S.tube} {Q : SphereLevel S.dualTube}

open Classical in
/-- The plane of the face, its levels increasing on every ray with the angle across the ray. -/
private theorem exists_cyclePlane (D : S.ScharlemannCycle P Q) :
    ∃ p : ℂ × ℝ → SphereThree, IsOpenEmbedding p ∧ (∀ x, p (x, 0) ∉ coreCircle S.tube) ∧
      (∀ x z w, ‖w‖ < 1 → p (x, 0) = S.tube (z, w) → ∃ c ∈ D.corners,
        D.first * c ^ S.framing = z ∧
          ∃ t ∈ Ioo 0 (D.width / S.framing.natAbs), Circle.exp w.arg = c * Circle.exp t) ∧
      (∀ c ∈ D.corners, ∀ t ∈ Ioo 0 (D.width / S.framing.natAbs), ∀ r ∈ Ioo (0 : ℝ) 1,
        S.tube (D.first * c ^ S.framing, (r : ℂ) * (c * Circle.exp t : Circle)) ∈
          p '' (univ ×ˢ {0})) ∧
      (∀ x θ g, g ≠ 0 → ‖g‖ < 1 →
        p (x, 0) = S.tube (D.first * Circle.exp g.arg ^ S.framing,
          g * Circle.exp ((S.framing.natAbs : ℝ)⁻¹ * θ)) →
        ∀ᶠ v in 𝓝 (θ, g), v.2 ≠ 0 ∧ ∀ q, p q = S.tube (D.first * Circle.exp v.2.arg ^ S.framing,
          v.2 * Circle.exp ((S.framing.natAbs : ℝ)⁻¹ * v.1)) →
            (0 ≤ q.2 ↔ 0 ≤ (v.2 / g).arg)) ∧
      closure (p '' (univ ×ˢ {0})) ⊆ p '' (univ ×ˢ {0}) ∪ coreCircle S.tube ∪
        ((coreCircle S.tube)ᶜ ∩ {x | Q.side (S.map x) = 0}) ∧
      (fun x => P.collar (D.face.disc x, 0)) '' ball 0 1 ⊆ p '' (univ ×ˢ {0}) := by
  have hn := S.framing_ne_zero
  set n := S.framing with hndef
  set s : ℝ := (n.sign : ℝ) with hsdef
  set N : ℝ := (n.natAbs : ℝ) with hNdef
  have hN : 0 < N := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hs : s = 1 ∨ s = -1 := by rcases sign_eq S with h | h <;> simp [s, n, h]
  have hnN : (n : ℝ) = s * N := by
    simp only [s, N]
    rw [← Int.cast_natCast n.natAbs, ← Int.cast_mul, Int.sign_mul_natAbs]
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  obtain ⟨p₀, hp₀, hP⟩ := D.face.exists_plane S.seifert.1.isOpenEmbedding P.collar_isOpenEmbedding
  have hp0 : (fun q : ℂ × ℝ => p₀ (q.1, s * q.2)) '' (univ ×ˢ {0}) = p₀ '' (univ ×ˢ {0}) :=
    image_congr <| by rintro ⟨x, t⟩ ⟨-, rfl : t = 0⟩; simp
  have hplane : ∀ x z w, ‖w‖ < 1 → p₀ (x, s * 0) = S.tube (z, w) → ∃ c ∈ D.corners,
      D.first * c ^ n = z ∧ ∃ t ∈ Ioo 0 (D.width / N), w ≠ 0 ∧
        Circle.exp w.arg = c * Circle.exp t := fun x z w hw h => by
    obtain ⟨c, hc, hz, r, hr, t, ht, rfl⟩ :=
      mem_sectors_cycleAngles.1 (hP.plane_tube x z w hw (by simpa using h)).2
    exact ⟨c, hc, hz, t, ht, mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero _),
      by rw [Complex.arg_real_mul _ hr, Circle.exp_arg]⟩
  refine ⟨fun q => p₀ (q.1, s * q.2),
    hp₀.comp (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ s hs0).isOpenEmbedding),
    fun x => ?_, fun x z w hw h => ?_, fun c hc t ht r hr => ?_, fun x θ g hg0 hg h => ?_,
    hp0 ▸ hP.closure_plane, hp0 ▸ hP.disc_subset⟩
  · rintro ⟨z, hz⟩
    obtain ⟨_, _, _, _, _, hne, _⟩ := hplane x z 0 (by simp) hz.symm
    exact hne rfl
  · obtain ⟨c, hc, hz, t, ht, -, he⟩ := hplane x z w hw h
    exact ⟨c, hc, hz, t, ht, he⟩
  · rw [hp0]
    exact hP.tube_plane _ (Finset.mem_image_of_mem _ hc) _
      (mem_sectors_cycleAngles.2 ⟨c, hc, rfl, r, hr.1, t, ht, rfl⟩)
      (by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          exact hr.2)
  have hlim : ContinuousAt (fun v : ℝ × ℂ => ((D.first * Circle.exp v.2.arg ^ n,
      v.2 * Circle.exp (N⁻¹ * v.1)) : Circle × ℂ)) (θ, g) :=
    (continuousAt_const.mul ((PropertyR.continuousAt_expArg hg0).zpow n)).prodMk (by fun_prop)
  have harg : ContinuousAt (fun v : ℝ × ℂ => (v.2 / g).arg) (θ, g) :=
    ContinuousAt.comp (Complex.continuousAt_arg (by simp [hg0])) (by fun_prop)
  filter_upwards [hlim.eventually (hP.plane_side x _ _
      (by rwa [norm_mul, Circle.norm_coe, mul_one]) (by simpa using h)),
    harg.abs.eventually_lt continuousAt_const
      (show |(g / g).arg| < π / N by simp [hg0, div_pos Real.pi_pos hN]),
    continuous_snd.continuousAt.eventually_ne hg0] with v hv hva hv0
  refine ⟨hv0, fun q hq => ?_⟩
  obtain ⟨hv1, hv2⟩ := hv (q.1, s * q.2) hq
  set a := (v.2 / g).arg
  have hna : ((((D.first * Circle.exp v.2.arg ^ n : Circle) : ℂ)) /
      ((D.first * Circle.exp g.arg ^ n : Circle) : ℂ)).arg = (n : ℝ) * a := by
    have hexpa : Circle.exp v.2.arg = Circle.exp a * Circle.exp g.arg := by
      refine eq_mul_of_div_eq ?_
      rw [← Circle.exp_arg (Circle.exp v.2.arg / Circle.exp g.arg), Circle.coe_div,
        PropertyR.arg_div_exp_arg hv0 hg0]
    rw [← Circle.coe_div, hexpa, mul_zpow, mul_div_mul_left_eq_div, mul_div_cancel_right,
      ← Circle.exp_intCast_mul]
    have h1 : |(n : ℝ) * a| < π := by
      rw [hnN, abs_mul, abs_mul, abs_of_pos hN, show |s| = 1 by rcases hs with h | h <;> simp [h]]
      linarith [(lt_div_iff₀ hN).1 hva]
    exact Circle.arg_exp (abs_lt.1 h1).1 (abs_lt.1 h1).2.le
  rw [hna, hnN] at hv1 hv2
  simp only at hv1 hv2
  rcases hs with h | h <;> simp only [h, one_mul, neg_mul, neg_nonneg, neg_eq_zero] at hv1 hv2
  · exact hv1.trans (mul_nonneg_iff_of_pos_left hN)
  · constructor
    · intro h0
      rcases h0.eq_or_lt with h0 | h0
      · have : N * a = 0 := hv2.1 h0.symm
        exact ((mul_eq_zero.1 this).resolve_left hN.ne').ge
      · by_contra h1
        linarith [hv1.2 (mul_neg_of_pos_of_neg hN (not_le.1 h1)).le]
    · intro h0
      rcases (mul_nonneg hN.le h0).eq_or_lt with h1 | h1
      · exact (hv2.2 h1.symm).ge
      · by_contra h2
        linarith [hv1.1 (not_le.1 h2).le]

/-- **No cycle.** In a surgery pair no level of the knot holds a Scharlemann cycle against a level
of the dual knot. -/
theorem SurgeryPair.isEmpty_scharlemannCycle (P : SphereLevel S.tube)
    (Q : SphereLevel S.dualTube) : IsEmpty (S.ScharlemannCycle P Q) := by
  classical
  refine ⟨fun D => ?_⟩
  set n := S.framing with hndef
  set N : ℝ := (n.natAbs : ℝ) with hNdef
  have hN : 0 < N := Nat.cast_pos.2 (Int.natAbs_pos.2 S.framing_ne_zero)
  set σ := axisTube S D.first with hσdef
  obtain ⟨p, hp, hoff, hplane, hray, hside, hpcl, hdisc⟩ := exists_cyclePlane D
  obtain ⟨F, hF, hFcore, hF0, hFq, hFcl⟩ := PropertyR.exists_pushed_face
    S.isOpen_compl_coreCircle S.isOpenEmbedding_map
    (σ := σ) (S.image_map.trans (congrArg compl (coreCircle_axisTube D.first).symm)) hp hoff hpcl
  -- a point of the face in the handle, read in the tube
  have hread : ∀ x u w, ‖w‖ < 1 → F (x, 0) = σ (u, w) → w ≠ 0 ∧ ∃ c ∈ D.corners,
      ∃ θ ∈ Ioo 0 D.width, u = Circle.exp θ ∧ Circle.exp w.arg = c * Circle.exp (θ / N) ∧
        p (x, 0) = S.tube (D.first * c ^ n, w) := by
    intro x u w hw h
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact disjoint_left.1 hFcore ⟨(x, 0), rfl⟩ ⟨u, h.symm⟩
    have hp' := S.injOn_map (hoff x) (notMem_coreCircle _ hw0)
      ((hF0 x).symm.trans (h.trans (axisTube_eq_map D.first u hw0)))
    obtain ⟨c, hcC, hcz, t, ht, harg⟩ := hplane x _ w hw hp'
    refine ⟨hw0, c, hcC, N * t,
      ⟨mul_pos hN ht.1, by linarith [(lt_div_iff₀ hN).1 ht.2]⟩, ?_,
      by rw [harg, mul_div_cancel_left₀ _ hN.ne'], hcz ▸ hp'⟩
    rw [harg, mul_zpow, mul_assoc D.first, mul_right_inj, mul_comm (c ^ n), ← mul_assoc,
      eq_comm, mul_eq_right, mul_eq_one_iff_eq_inv, ← zpow_neg] at hcz
    have he := exp_zpow_neg S.framing_ne_zero (N * t)
    rw [mul_div_cancel_left₀ _ hN.ne'] at he
    rw [he] at hcz
    rcases sign_eq S with h | h <;> simpa [h, Circle.exp_neg, n] using hcz
  have hreadChart : ∀ x θ g, θ ∈ Ioo 0 D.width → ‖g‖ < 1 →
      F (x, 0) = twistedChart σ N⁻¹ (θ, g) → g ≠ 0 ∧ Circle.exp g.arg ∈ D.corners ∧
        p (x, 0) = S.tube (D.first * Circle.exp g.arg ^ n, g * Circle.exp (N⁻¹ * θ)) := by
    intro x θ g hθ hg h
    obtain ⟨hw, c, hcC, θ', hθ', hu, harg, hp'⟩ :=
      hread x _ _ (by rwa [norm_mul, Circle.norm_coe, mul_one]) h
    obtain rfl := eq_of_exp_eq D.width_lt (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hθ') hu
    have hg0 : g ≠ 0 := left_ne_zero_of_mul hw
    rw [exp_arg_mul hg0, inv_mul_eq_div, mul_left_inj] at harg
    exact ⟨hg0, harg ▸ hcC, harg ▸ hp'⟩
  have hQ : ∀ x, x ∈ Q.collar '' (univ ×ˢ {0}) ↔ Q.side x = 0 := fun x => by
    rw [Q.side_eq_zero_iff]
    exact ⟨fun ⟨⟨y, t⟩, ⟨_, ht⟩, e⟩ => ⟨y, (show t = 0 from ht) ▸ e⟩,
      fun ⟨y, hy⟩ => ⟨(y, 0), ⟨mem_univ _, rfl⟩, hy⟩⟩
  have hwall : ∀ θ v, ‖v‖ ≤ 1 → (σ (Circle.exp θ, v) ∈ Q.collar '' (univ ×ˢ {0}) ↔
      D.first * Circle.exp (-((n.sign : ℝ) * θ)) ∈ Q.points) := fun θ v hv => by
    rw [hQ, hσdef, axisTube_exp, Q.tube_mem_iff _ _ hv]
  have hedge : ∀ c ∈ D.corners, ∀ ε > 0, ∃ θ ∈ Ioo (D.width - ε) D.width, ∃ θ' ∈ Ioo 0 (0 + ε),
      ∃ r ∈ Ioo (0 : ℝ) 1, ∃ r' ∈ Ioo (0 : ℝ) 1,
        JoinedIn (F '' (univ ×ˢ {0}) ∩ Q.collar '' (univ ×ˢ {0}ᶜ))
          (twistedChart σ N⁻¹ (θ, (r : ℂ) * (c : ℂ)))
          (twistedChart σ N⁻¹ (θ', (r' : ℂ) * (D.next c : ℂ))) := by
    intro c hcC ε hε
    obtain ⟨α, β, hα, hβ, hαβ⟩ := D.edge c hcC
    have hw : 0 < D.width / N := div_pos D.width_pos hN
    have hq : ∀ c ∈ D.corners, D.first * c ^ n ∈ D.corners.image (fun c => D.first * c ^ n) ∧
        ((Complex.arg (c : ℂ), Complex.arg (c : ℂ) + D.width / N) : ℝ × ℝ) ∈
          cycleAngles n D.first D.width D.corners (D.first * c ^ n) := fun c hc =>
      ⟨Finset.mem_image_of_mem _ hc,
        Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, rfl⟩, rfl⟩⟩
    obtain ⟨φ, hφ, φ', hφ', r, hr, r', hr', γ, hγ⟩ := D.face.exists_edge_path
      S.seifert.1.isOpenEmbedding P.collar_isOpenEmbedding
      (U := (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range Q.collar)
      (S.contMDiffOn_map.continuousOn.isOpen_inter_preimage S.isOpen_compl_coreCircle
        Q.collar_isOpenEmbedding.isOpen_range)
      (fun t ht => ⟨(hαβ t ht).1,
        let ⟨y, hy⟩ := (Q.side_eq_zero_iff _).1 (hαβ t ht).2; ⟨(y, 0), hy⟩⟩)
      (hq c hcC).1 (hq c hcC).2 rfl (hq _ (D.next_mem c hcC)).1 (hq _ (D.next_mem c hcC)).2 rfl
      (lt_add_of_pos_right _ hw) (lt_add_of_pos_right _ hw)
      (by rw [hα, Circle.exp_add, Circle.exp_arg])
      (by rw [hβ, Circle.exp_arg]) (div_pos hε hN)
    refine ⟨N * (φ - Complex.arg (c : ℂ)), ⟨?_, ?_⟩, N * (φ' - Complex.arg (D.next c : ℂ)),
      ⟨mul_pos hN (sub_pos.2 hφ'.1), ?_⟩, r, hr, r', hr', ?_⟩
    · have := mul_lt_mul_of_pos_left hφ.1 hN
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hN.ne', mul_div_cancel₀ _ hN.ne'] at this
      linarith
    · have := mul_lt_mul_of_pos_left hφ.2 hN
      rw [mul_add, mul_div_cancel₀ _ hN.ne'] at this
      linarith
    · have := mul_lt_mul_of_pos_left hφ'.2 hN
      rw [mul_add, mul_div_cancel₀ _ hN.ne'] at this
      linarith
    have hch : ∀ (c : Circle) (r φ : ℝ), 0 < r →
        twistedChart σ N⁻¹ (N * (φ - Complex.arg (c : ℂ)), (r : ℂ) * (c : ℂ)) =
          S.map (S.tube (D.first * c ^ n, (r : ℂ) * Circle.exp φ)) := fun c r φ hr => by
      rw [hσdef, hNdef,
        twistedChart_eq_map _ _ (mul_ne_zero (mod_cast hr.ne') (Circle.coe_ne_zero _)),
        Complex.arg_real_mul _ hr, Circle.exp_arg, ← hNdef, inv_mul_cancel_left₀ hN.ne',
        Circle.exp_sub, Circle.exp_arg, Circle.coe_div, mul_assoc,
        mul_div_cancel₀ _ (Circle.coe_ne_zero c)]
    rw [hch _ _ _ hr.1, hch _ _ _ hr'.1]
    refine ⟨γ.map' (S.contMDiffOn_map.continuousOn.mono
      (range_subset_iff.2 fun t => (hγ t).2.1.1)), fun t => ⟨?_, ?_⟩⟩
    · obtain ⟨⟨x, u⟩, ⟨-, rfl : u = 0⟩, e⟩ := hdisc (hγ t).1
      exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, (hF0 x).trans (congrArg S.map e)⟩
    · obtain ⟨⟨hγU, ⟨y, u⟩, hyu⟩, hA⟩ := (hγ t).2
      refine ⟨(y, u), ⟨mem_univ _, fun hu : u = 0 => hA ⟨hγU, ?_⟩⟩, hyu⟩
      subst hu
      exact (Q.side_eq_zero_iff _).2 ⟨y, hyu⟩
  let H : HandleCycle σ N⁻¹ 0 D.width D.corners (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    { isOpenEmbedding_tube := isOpenEmbedding_axisTube D.first
      lo_lt_hi := D.width_pos
      hi_lt := by simpa using D.width_lt
      one_lt_card := D.one_lt_card
      wall := Q.collar
      isOpenEmbedding_wall := Q.collar_isOpenEmbedding
      isClosed_wall := ((isCompact_univ.prod isCompact_singleton).image
        Q.collar_isOpenEmbedding.continuous).isClosed
      lo_mem := fun v hv => (hwall _ v hv).2 (by simpa using D.first_mem)
      hi_mem := fun v hv => (hwall _ v hv).2 D.last_mem
      gap := fun θ hθ v hv h => D.gap θ hθ ((hwall _ v hv).1 h)
      face := F
      isOpenEmbedding_face := hF
      disjoint_core := hFcore
      face_gap := fun x u w hw h =>
        let ⟨_, _, _, θ, hθ, hu, _⟩ := hread x u w hw h
        ⟨θ, hθ, hu.symm⟩
      face_ray := fun x θ g hθ hg h => (hreadChart x θ g hθ hg h).2.1
      ray_face := fun c hcC θ hθ r hr => by
        obtain ⟨⟨x, t⟩, ⟨-, rfl : t = 0⟩, e⟩ := hray c hcC (θ / N)
          ⟨div_pos hθ.1 hN, div_lt_div_of_pos_right hθ.2 hN⟩ r hr
        refine ⟨(x, 0), ⟨mem_univ _, rfl⟩, ?_⟩
        rw [hF0, e, hσdef, hNdef,
          twistedChart_eq_map _ _ (mul_ne_zero (mod_cast hr.1.ne') (Circle.coe_ne_zero _)),
          Complex.arg_real_mul _ hr.1, Circle.exp_arg, inv_mul_eq_div, Circle.coe_mul, mul_assoc]
      face_side := fun x θ g hθ hg h => by
        obtain ⟨hg0, -, hx⟩ := hreadChart x θ g hθ hg h
        filter_upwards [hside x θ g hg0 hg hx] with v ⟨hv0, hv⟩ q hq
        obtain ⟨q', hq', he, hle, -⟩ := hFq q
        rw [hle, hv q' (S.injOn_map hq'
          (notMem_coreCircle _ (mul_ne_zero hv0 (Circle.coe_ne_zero _)))
          (he.symm.trans (hq.trans (twistedChart_eq_map D.first v.1 hv0))))]
      closure_face := hFcl.trans (union_subset_union_right _ (by
        rintro _ ⟨y, ⟨⟨-, hy⟩, -⟩, rfl⟩
        exact (hQ _).2 hy))
      next := D.next
      next_mem := D.next_mem
      next_ne := D.next_ne
      edge := hedge }
  obtain ⟨T⟩ := H.nonempty_scharlemannFace
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : NeZero D.corners.card := ⟨by have := D.one_lt_card; omega⟩
  obtain ⟨x₀, a, ha, -⟩ := T.exists_isOfFinOrder_ne_one
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
  exact ha (by rw [Subsingleton.elim b 1]; rfl)

end Canon.GordonLuecke

end

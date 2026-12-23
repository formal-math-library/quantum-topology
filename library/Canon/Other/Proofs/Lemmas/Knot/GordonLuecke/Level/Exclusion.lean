import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.RayDisc
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Setting
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.CoreHeight
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Exclusion
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Extrema

/-!
# Exclusion of high and low discs in the traces of the levels of the dual knot

For a thin knot other than the unknot of a surgery pair, a high and a low disc at one regular
level cannot lie in the traces of different heights of the dual sphere, as they would meet only on
the knot. Next to an extremum a ray of the normal discs is carried to a single longitude of the
tube about the dual knot; as each height is taken at finitely many points of the dual knot, the
small disc there may be chosen, for each height of the dual sphere, off the points carried to it,
uniformly in that height and with a margin for small slides along the two cores. Where such discs
avoid the heights by a margin no disc in such a trace is of the opposite kind.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.IsSlidMap`
* `Canon.GordonLuecke.SurgeryPair.LowDiscsAvoid`
* `Canon.GordonLuecke.SurgeryPair.HighDiscsAvoid`

## Main results

* `Canon.GordonLuecke.SurgeryPair.not_isLow_of_isHigh`
* `Canon.GordonLuecke.SurgeryPair.eventually_exists_highDisc`
* `Canon.GordonLuecke.SurgeryPair.eventually_exists_lowDisc`
* `Canon.GordonLuecke.SurgeryPair.HighDiscsAvoid.not_isLow`
* `Canon.GordonLuecke.SurgeryPair.LowDiscsAvoid.not_isHigh`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition

variable {S : SurgeryPair}

variable (S) in
/-- A map that differs from the map of the pair by a slide of size at most `δ` along the core of
the tube about the dual knot. -/
def IsSlidMap (δ : ℝ) (M : SphereThree → SphereThree) : Prop :=
  ∀ (z : Circle) (w : ℂ), w ≠ 0 → ∃ a : ℝ, |a| ≤ δ ∧
    M (S.tube (z, w)) = S.dualTube (z * Circle.exp a * Circle.exp w.arg ^ (-S.framing), w)

variable (S) in
/-- For each height of the dual sphere some low disc at the level `a` keeps, off the knot, the
height of its image at least `η` away from it. -/
def LowDiscsAvoid (η a : ℝ) : Prop :=
  ∀ b : ℝ, ∃ D : LevelDisc S.knot a, D.IsLow ∧
    ∀ x ∈ D.disc, x ∉ coreCircle S.tube → η ≤ |(S.map x).1 3 - b|

variable (S) in
/-- For each height of the dual sphere some high disc at the level `a` keeps, off the knot, the
height of its image at least `η` away from it. -/
def HighDiscsAvoid (η a : ℝ) : Prop :=
  ∀ b : ℝ, ∃ D : LevelDisc S.knot a, D.IsHigh ∧
    ∀ x ∈ D.disc, x ∉ coreCircle S.tube → η ≤ |(S.map x).1 3 - b|

/-- A height is taken at finitely many points of the core of the tube about the dual knot. -/
theorem finite_dual_level (h : HasSimpleCriticalPoints (height S.dual)) (b : ℝ) :
    {z : Circle | (S.dualTube (z, 0)).1 3 = b}.Finite := by
  refine Finite.of_finite_image (f := fun z => S.dualTube (z, (0 : ℂ)))
    (((finite_level h b).image fun t => toSphereThree (S.dual.curve t)).subset ?_)
    fun z _ w _ e => congrArg Prod.fst (S.dual_seifert.1.isOpenEmbedding.injective e)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, hpz⟩ : S.dualTube (z, 0) ∈ toSphereThree '' range S.dual.curve := by
    rw [← Knot.image_eq_range]
    exact S.dual_seifert.1.range_core.subset (⟨z, rfl⟩ : _ ∈ range fun w : Circle =>
      S.dualTube (w, 0))
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨t', ht', e⟩ :=
    (show Periodic S.dual.curve 1 from S.dual.1.periodic _).exists_mem_Ico₀ one_pos t
  refine ⟨t', ⟨ht', ?_⟩, ?_⟩
  · show (toSphereThree (S.dual.curve t')).1 3 = b
    rw [← e, hpz]
    exact hz
  · show toSphereThree (S.dual.curve t') = _
    rw [← e, hpz]

private theorem eventually_exists_extremalDisc (hdual : HasSimpleCriticalPoints (height S.dual))
    {σ θ₀ : ℝ} (hσ : σ ^ 2 = 1) (hpole : (S.tube (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1)
    (hd : deriv (fun t => tubeHeight S.tube (t, 0)) θ₀ = 0)
    (hdd : 0 < σ * deriv (deriv fun t => tubeHeight S.tube (t, 0)) θ₀) :
    ∃ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : ℝ,
      ∃ D : LevelDisc S.knot (tubeHeight S.tube (θ₀, 0) + σ * ε),
        (∀ z ∈ halfCircle, 0 < z.im →
          σ * (D.thick (z, 0)).1 3 < σ * (tubeHeight S.tube (θ₀, 0) + σ * ε)) ∧
        ∀ M, S.IsSlidMap δ M →
        ∀ x ∈ D.disc, x ∉ coreCircle S.tube → δ ≤ |(M x).1 3 - b| := by
  obtain ⟨δ, hδ, h⟩ := eventually_exists_rayDisc S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.seifert.1.range_core
    S.dual_seifert.1.isOpenEmbedding.continuous (neg_ne_zero.2 S.framing_ne_zero)
    (finite_dual_level hdual) hσ hpole hd hdd
  refine ⟨δ, hδ, h.mono fun ε hε b => ?_⟩
  obtain ⟨D, hD, hoff⟩ := hε b
  refine ⟨D, hD, fun M hM x hx hxc => ?_⟩
  obtain ⟨z, w, hw, rfl, ha⟩ := hoff x hx hxc
  obtain ⟨a, ha', e⟩ := hM z w hw
  rw [e]
  exact ha a ha'

/-- The angle of an extremum of the height on the knot, with what the discs next to it need. -/
private theorem exists_extremum (hK : HasGenericHeight S.knot) {t : ℝ} {σ : ℝ}
    (hd : deriv (height S.knot) t = 0) (hdd : 0 < σ * deriv (deriv (height S.knot)) t) :
    ∃ θ₀, tubeHeight S.tube (θ₀, 0) = height S.knot t ∧
      (S.tube (Circle.exp θ₀, 0)).1 3 ^ 2 ≠ 1 ∧
      deriv (fun s => tubeHeight S.tube (s, 0)) θ₀ = 0 ∧
      0 < σ * deriv (deriv fun s => tubeHeight S.tube (s, 0)) θ₀ := by
  obtain ⟨θ₀, hθ, h0, c, hc, h2⟩ := exists_angle_of_critical S.seifert.1.isOpenEmbedding
    S.seifert.1.isLocalDiffeomorph S.seifert.1.range_core hd
  have he : (S.tube (Circle.exp θ₀, 0)).1 3 = height S.knot t :=
    congrArg (fun x : SphereThree => x.1 3) hθ
  refine ⟨θ₀, he, fun h => ?_, h0, ?_⟩
  · rw [he, height_eq, sq_eq_one_iff] at h
    have hn : 0 < ‖S.knot.curve t‖ ^ 2 := pow_pos (norm_pos_iff.2 (hK.curve_ne_zero t)) 2
    rcases h with h | h
    · linarith [div_pos two_pos (show 0 < ‖S.knot.curve t‖ ^ 2 + 1 by linarith)]
    · have : 2 / (‖S.knot.curve t‖ ^ 2 + 1) < 2 :=
        div_lt_self two_pos (show 1 < ‖S.knot.curve t‖ ^ 2 + 1 by linarith)
      linarith
  · rw [h2, ← mul_assoc] at hdd
    exact pos_of_mul_pos_left hdd hc.le

/-- Just below a maximum of the knot there is, for each height of the dual sphere, a high disc
that slid maps carry, off the knot, a distance away from that height. -/
theorem eventually_exists_highDisc (hK : HasGenericHeight S.knot)
    (hdual : HasSimpleCriticalPoints (height S.dual)) {t : ℝ} (hd : deriv (height S.knot) t = 0)
    (hdd : deriv (deriv (height S.knot)) t < 0) :
    ∃ δ > 0, ∀ᶠ a in 𝓝[<] height S.knot t, ∀ b : ℝ, ∃ D : LevelDisc S.knot a, D.IsHigh ∧
      ∀ M, S.IsSlidMap δ M →
        ∀ x ∈ D.disc, x ∉ coreCircle S.tube → δ ≤ |(M x).1 3 - b| := by
  obtain ⟨θ₀, hθ, hpole, h0, h2⟩ := exists_extremum hK (σ := -1) hd (by linarith)
  set m := height S.knot t
  have hto : Tendsto (fun a => m - a) (𝓝[<] m) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,
      eventually_nhdsWithin_of_forall fun a ha => mem_Ioi.2 (sub_pos.2 (mem_Iio.1 ha))⟩
    simpa using (((continuous_const (y := m)).fun_sub
      continuous_id).tendsto m).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, h⟩ := eventually_exists_extremalDisc hdual neg_one_sq hpole h0 h2
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hto.eventually h] with a ha b
  rw [hθ, show m + -1 * (m - a) = a by ring] at ha
  obtain ⟨D, hD, hoff⟩ := ha b
  exact ⟨D, fun z hz him => by linarith [hD z hz him], hoff⟩

/-- Just above a minimum of the knot there is, for each height of the dual sphere, a low disc
that slid maps carry, off the knot, a distance away from that height. -/
theorem eventually_exists_lowDisc (hK : HasGenericHeight S.knot)
    (hdual : HasSimpleCriticalPoints (height S.dual)) {t : ℝ} (hd : deriv (height S.knot) t = 0)
    (hdd : 0 < deriv (deriv (height S.knot)) t) :
    ∃ δ > 0, ∀ᶠ a in 𝓝[>] height S.knot t, ∀ b : ℝ, ∃ D : LevelDisc S.knot a, D.IsLow ∧
      ∀ M, S.IsSlidMap δ M →
        ∀ x ∈ D.disc, x ∉ coreCircle S.tube → δ ≤ |(M x).1 3 - b| := by
  obtain ⟨θ₀, hθ, hpole, h0, h2⟩ := exists_extremum hK (σ := 1) hd (by linarith)
  set m := height S.knot t
  have hto : Tendsto (fun a => a - m) (𝓝[>] m) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,
      eventually_nhdsWithin_of_forall fun a ha => mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 ha))⟩
    simpa using ((continuous_id.fun_sub
      (continuous_const (y := m))).tendsto m).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, h⟩ := eventually_exists_extremalDisc hdual (one_pow 2) hpole h0 h2
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hto.eventually h] with a ha b
  rw [hθ, show m + 1 * (a - m) = a by ring] at ha
  obtain ⟨D, hD, hoff⟩ := ha b
  exact ⟨D, fun z hz him => by simpa using hD z hz him, hoff⟩

/-- A disc in the trace of a height of the dual sphere and one with no point carried there meet
only on the knot. -/
private theorem inter_subset {a b : ℝ} {D D' : LevelDisc S.knot a}
    (hD : ∀ x ∈ D.disc, x ∉ coreCircle S.tube → (S.map x).1 3 ≠ b)
    (hD' : D'.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b}) :
    D.disc ∩ D'.disc ⊆ S.knot.1.sphereImage := fun x hx => by
  by_contra hxK
  exact hD x hx.1 (fun hc => hxK (S.seifert.1.range_core.subset hc))
    ((hD' hx.2).resolve_left hxK)

/-- A thin knot other than the unknot has no high and low disc at a regular level in the traces of
two heights of the dual sphere. -/
theorem not_isLow_of_isHigh (hK : IsThin S.knot) (hunk : ¬ IsUnknotInSphere S.knot.1.sphereImage)
    {a b b' : ℝ} (ha : a ∉ height S.knot '' critical S.knot) (hb : b ≠ b')
    {D D' : LevelDisc S.knot a} (hD : D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b})
    (hD' : D'.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b'}) (hhigh : D.IsHigh) :
    ¬ D'.IsLow := fun hlow =>
  hK.not_subset_sphereImage hunk ha hhigh hlow fun _ hx =>
    (hD hx.1).elim id fun e => (hD' hx.2).elim id fun e' => absurd (e.symm.trans e') hb

/-- Where high discs avoid the heights of the dual sphere no disc in such a trace is low. -/
theorem HighDiscsAvoid.not_isLow {η a : ℝ} (h : S.HighDiscsAvoid η a) (hη : 0 < η)
    (hK : IsThin S.knot) (hunk : ¬ IsUnknotInSphere S.knot.1.sphereImage)
    (ha : a ∉ height S.knot '' critical S.knot) {b : ℝ} {D : LevelDisc S.knot a}
    (hD : D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b}) : ¬ D.IsLow := fun hlow =>
  let ⟨_, hE, hoff⟩ := h b
  hK.not_subset_sphereImage hunk ha hE hlow (inter_subset (fun x hx hc e => (hoff x hx hc).not_gt
    (by rw [e, sub_self, abs_zero]; exact hη)) hD)

/-- Where low discs avoid the heights of the dual sphere no disc in such a trace is high. -/
theorem LowDiscsAvoid.not_isHigh {η a : ℝ} (h : S.LowDiscsAvoid η a) (hη : 0 < η)
    (hK : IsThin S.knot) (hunk : ¬ IsUnknotInSphere S.knot.1.sphereImage)
    (ha : a ∉ height S.knot '' critical S.knot) {b : ℝ} {D : LevelDisc S.knot a}
    (hD : D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b}) : ¬ D.IsHigh := fun hhigh =>
  let ⟨_, hE, hoff⟩ := h b
  hK.not_subset_sphereImage hunk ha hhigh hE ((inter_comm _ _).subset.trans
    (inter_subset (fun x hx hc e => (hoff x hx hc).not_gt
      (by rw [e, sub_self, abs_zero]; exact hη)) hD))

end Canon.GordonLuecke.SurgeryPair

end

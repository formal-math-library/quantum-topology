/-
A move which fills one puncture of a short periodic isotopy.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Translate

/-!
# Filling one puncture

An isotopy defined over the coordinates away from the points of a separated subgroup, short there
and standing still from a height on, is extended from a sphere about the origin by plain isotopy
extension: there is a flow supported in a larger ball, the identity from a greater height on,
which is the isotopy near the sphere.

## Main definitions

* `Topology.punctured Γ r`: the coordinates at distance more than `r` from `Γ`.
* `Topology.EuclideanFactor.IsPeriodicShort`.

## Main results

* `Topology.EuclideanFactor.IsPeriodicShort.exists_shell_flow`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology

variable {V : Type} [NormedAddCommGroup V]

/-- The coordinates at distance more than `r` from the points of `Γ`. -/
def punctured (Γ : AddSubgroup V) (r : ℝ) : Set V := {v | ∀ γ ∈ Γ, r < dist v γ}

/-- Away from separated points is an open condition. -/
theorem isOpen_punctured {Γ : AddSubgroup V} {p r : ℝ}
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖) (hr : 2 * r < p) : IsOpen (punctured Γ r) := by
  refine isOpen_iff_mem_nhds.2 fun v hv => ?_
  by_cases hnear : ∃ γ ∈ Γ, dist v γ < p / 2
  · obtain ⟨γ, hγ, hd⟩ := hnear
    refine Filter.mem_of_superset (inter_mem (ball_mem_nhds v (show (0 : ℝ) < p / 2 - r by linarith))
      (ball_mem_nhds v (show (0 : ℝ) < dist v γ - r by linarith [hv γ hγ]))) fun w hw γ' hγ' => ?_
    rcases eq_or_ne γ' γ with rfl | hne
    · linarith [mem_ball.1 hw.2, dist_triangle_left v γ' w]
    · have h1 := hΓ (γ' - γ) (Γ.sub_mem hγ' hγ) (sub_ne_zero.2 hne)
      rw [← dist_eq_norm] at h1
      linarith [mem_ball.1 hw.1, dist_triangle_left γ' γ v, dist_triangle_left v γ' w]
  · push Not at hnear
    refine Filter.mem_of_superset (ball_mem_nhds v (show (0 : ℝ) < p / 2 - r by linarith))
      fun w hw γ' hγ' => ?_
    linarith [mem_ball.1 hw, hnear γ' hγ', dist_triangle_left v γ' w]

theorem punctured_mono {Γ : AddSubgroup V} {r r' : ℝ} (h : r ≤ r') :
    punctured Γ r' ⊆ punctured Γ r :=
  fun _ hv γ hγ => h.trans_lt (hv γ hγ)

/-- A point near one of the points is away from the other points. -/
theorem mem_punctured_of_dist {Γ : AddSubgroup V} {p r : ℝ}
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖) {v γ₀ : V} (hγ₀ : γ₀ ∈ Γ) (h₁ : r < dist v γ₀)
    (h₂ : r + dist v γ₀ < p) : v ∈ punctured Γ r := fun γ hγ => by
  rcases eq_or_ne γ γ₀ with rfl | hne
  · exact h₁
  · have h := hΓ (γ - γ₀) (Γ.sub_mem hγ hγ₀) (sub_ne_zero.2 hne)
    rw [← dist_eq_norm] at h
    linarith [dist_triangle_left γ γ₀ v]

/-- Away from the points is unchanged by their translations. -/
theorem add_mem_punctured {Γ : AddSubgroup V} {r : ℝ} {v γ : V} (hγ : γ ∈ Γ)
    (hv : v ∈ punctured Γ r) : v + γ ∈ punctured Γ r := fun γ' hγ' => by
  have h := hv (γ' - γ) (Γ.sub_mem hγ' hγ)
  rwa [← dist_add_right v (γ' - γ) γ, sub_add_cancel] at h

variable [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable (P : EuclideanFactor V Y)

/-- Away from the points of `Γ` the isotopy and its inverse are defined at all times and move the
coordinate by less than `η`; it stands still from the height `h` on and commutes with the
translations by `Γ`. -/
structure IsPeriodicShort (J : PartialFamily (ℝ × E) Y) (Γ : AddSubgroup V) (a η h : ℝ) :
    Prop where
  /-- It starts at the identity. -/
  startsAtId : J.StartsAtId
  /-- It is defined. -/
  mem_source : ∀ τ e, ∀ y ∈ P.over (punctured Γ a), ((τ, e), y) ∈ J.source
  /-- Its inverse is defined. -/
  mem_target : ∀ τ e, ∀ y ∈ P.over (punctured Γ a), ((τ, e), y) ∈ J.target
  /-- It keeps the part. -/
  mem_domain : ∀ τ e, ∀ y ∈ P.over (punctured Γ a), J.fn ((τ, e), y) ∈ P.domain
  /-- Its inverse keeps the part. -/
  symm_mem_domain : ∀ τ e, ∀ y ∈ P.over (punctured Γ a), J.symm.fn ((τ, e), y) ∈ P.domain
  /-- It is short. -/
  dist_lt : ∀ τ e, ∀ y ∈ P.over (punctured Γ a),
    dist (P.coord (J.fn ((τ, e), y))) (P.coord y) < η
  /-- Its inverse is short. -/
  symm_dist_lt : ∀ τ e, ∀ y ∈ P.over (punctured Γ a),
    dist (P.coord (J.symm.fn ((τ, e), y))) (P.coord y) < η
  /-- It stands still from the height `h` on. -/
  eq_of_le_height : ∀ τ e, ∀ y ∈ P.over (punctured Γ a), h ≤ P.height y → J.fn ((τ, e), y) = y
  /-- It is periodic. -/
  fn_shift : ∀ τ e, ∀ γ ∈ Γ, ∀ y ∈ P.over (punctured Γ a),
    J.fn ((τ, e), P.shift γ y) = P.shift γ (J.fn ((τ, e), y))

variable {P} {J : PartialFamily (ℝ × E) Y} {Γ : AddSubgroup V} {p a η h : ℝ}

/-- **One puncture is filled**: near the sphere of radius `2 a` about the origin the isotopy, with
bent time, is a flow which is the identity outside the ball of radius `3 a`, from any height
greater than `h` on, and on the fibres which the isotopy does not move. -/
theorem IsPeriodicShort.exists_shell_flow [ProperSpace V] [FiniteDimensional ℝ E]
    (hJ : P.IsPeriodicShort J Γ a η h) {O : Set Y.carrier} (hIE : IsotopyExtensionIn Y O)
    (hO : P.domain ⊆ O) (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖) (hη : η ≤ a / 2) (ha : 0 < a)
    (hap : 6 * a < p) {h' : ℝ} (hh : h < h') {K : Set E} (hK : IsCompact K)
    (hJK : ∀ e ∉ K, J.TrivialAt e) :
    ∃ Φ : PartialFamily (ℝ × E) Y, Φ.IsMove ∧ Φ.StartsAtId ∧
      (∀ z, z.2 ∉ P.block (closedBall 0 (3 * a)) h' → Φ.fn z = z.2) ∧
      (∀ e, J.TrivialAt e → Φ.TrivialAt e) ∧
      ∀ (e : E), ∀ y ∈ P.over (sphere 0 (2 * a)), ∀ᶠ w in 𝓝 (e, y), ∀ σ : ℝ,
        Φ.fn ((σ, w.1), w.2) = J.fn ((Real.smoothTransition σ, w.1), w.2) := by
  classical
  -- the isotopy continued by the identity above the height `h`
  let Hp : Set Y.carrier := P.domain ∩ P.height ⁻¹' Ioi h
  have hHp : IsOpen Hp := P.continuousOn_height.isOpen_inter_preimage P.isOpen_domain isOpen_Ioi
  let D₁ : Set Y.carrier := P.over (punctured Γ (3 * a / 2))
  have hD₁ : IsOpen D₁ := isOpen_over (isOpen_punctured hΓ (by linarith))
  have hD₁a : D₁ ⊆ P.over (punctured Γ a) := over_mono (punctured_mono (by linarith))
  let T₁ : Set ((ℝ × E) × Y.carrier) := univ ×ˢ P.over (punctured Γ a) ∩
    J.symm.fn ⁻¹' D₁
  have hT₁ : IsOpen T₁ := (J.symm.continuousOn_fn.mono fun z hz =>
    hJ.mem_target z.1.1 z.1.2 z.2 hz.2).isOpen_inter_preimage
      (isOpen_univ.prod (isOpen_over (isOpen_punctured hΓ (by linarith)))) hD₁
  have hfix : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.over (punctured Γ a) → z.2 ∈ Hp →
      J.fn z = z.2 ∧ J.symm.fn z = z.2 := by
    intro z hz hzH
    have h1 := hJ.eq_of_le_height z.1.1 z.1.2 z.2 hz (le_of_lt (show h < P.height z.2 from hzH.2))
    refine ⟨h1, ?_⟩
    have h2 := J.symm_fn_fn (hJ.mem_source z.1.1 z.1.2 z.2 hz)
    rwa [h1] at h2
  let f : (ℝ × E) × Y.carrier → Y.carrier := fun z => if z.2 ∈ Hp then z.2 else J.fn z
  let g : (ℝ × E) × Y.carrier → Y.carrier := fun z => if z.2 ∈ Hp then z.2 else J.symm.fn z
  let S : Set ((ℝ × E) × Y.carrier) := univ ×ˢ D₁ ∪ univ ×ˢ Hp
  let T : Set ((ℝ × E) × Y.carrier) := T₁ ∪ univ ×ˢ Hp
  have hfH : EqOn f Prod.snd (univ ×ˢ Hp) := fun z hz => if_pos hz.2
  have hgH : EqOn g Prod.snd (univ ×ˢ Hp) := fun z hz => if_pos hz.2
  have hfD : EqOn f J.fn (univ ×ˢ D₁) := fun z hz => by
    by_cases hzH : z.2 ∈ Hp
    · exact (if_pos hzH).trans (hfix z (hD₁a hz.2) hzH).1.symm
    · exact if_neg hzH
  have hgT : EqOn g J.symm.fn T₁ := fun z hz => by
    by_cases hzH : z.2 ∈ Hp
    · exact (if_pos hzH).trans (hfix z hz.1.2 hzH).2.symm
    · exact if_neg hzH
  have hf : ∀ z ∈ S, (z.1, f z) ∈ T ∧ g (z.1, f z) = z.2 := by
    intro z hz
    by_cases hzH : z.2 ∈ Hp
    · simp only [f, if_pos hzH]
      exact ⟨Or.inr ⟨trivial, hzH⟩, if_pos hzH⟩
    obtain ⟨⟨τ, e⟩, y⟩ := z
    have hy : y ∈ D₁ := hz.elim (fun h => h.2) fun h => absurd h.2 hzH
    have hd := hJ.dist_lt τ e y (hD₁a hy)
    have hx : J.fn ((τ, e), y) ∈ P.over (punctured Γ a) := ⟨hJ.mem_domain τ e y (hD₁a hy),
      fun γ hγ => by linarith [hy.2 γ hγ, dist_triangle_left (P.coord y) γ (P.coord (J.fn ((τ, e), y))), hd]⟩
    have hback : J.symm.fn ((τ, e), J.fn ((τ, e), y)) = y :=
      J.symm_fn_fn (hJ.mem_source τ e y (hD₁a hy))
    have hxH : J.fn ((τ, e), y) ∉ Hp := fun hH => by
      have h1 := (hfix ((τ, e), J.fn ((τ, e), y)) hx hH).2
      rw [hback] at h1
      exact hzH (by rw [h1]; exact hH)
    simp only [f, g, if_neg hzH, if_neg hxH]
    exact ⟨Or.inl ⟨⟨trivial, hx⟩, by rw [mem_preimage, hback]; exact hy⟩, hback⟩
  have hg : ∀ z ∈ T, (z.1, g z) ∈ S ∧ f (z.1, g z) = z.2 := by
    intro z hz
    by_cases hzH : z.2 ∈ Hp
    · simp only [g, if_pos hzH]
      exact ⟨Or.inr ⟨trivial, hzH⟩, if_pos hzH⟩
    obtain ⟨hy, hyD⟩ : z ∈ T₁ := hz.resolve_right fun h => hzH h.2
    have hback : J.fn (z.1, J.symm.fn z) = z.2 :=
      J.fn_symm_fn (hJ.mem_target z.1.1 z.1.2 z.2 hy.2)
    have hxH : J.symm.fn z ∉ Hp := fun hH => by
      have h1 := (hfix (z.1, J.symm.fn z) (hD₁a hyD) hH).1
      rw [hback] at h1
      exact hzH (h1 ▸ hH)
    simp only [f, g, if_neg hzH, if_neg hxH]
    exact ⟨Or.inl ⟨trivial, hyD⟩, hback⟩
  let J' : PartialFamily (ℝ × E) Y := PartialFamily.ofMaps f g S T
    ((isOpen_univ.prod hD₁).union (isOpen_univ.prod hHp)) (hT₁.union (isOpen_univ.prod hHp)) hf hg
    (((J.continuousOn_fn.mono fun z hz => hJ.mem_source z.1.1 z.1.2 z.2 (hD₁a hz.2)).congr
      hfD).union_of_isOpen (continuousOn_snd.congr hfH) (isOpen_univ.prod hD₁)
      (isOpen_univ.prod hHp))
    (((J.symm.continuousOn_fn.mono fun z hz => hJ.mem_target z.1.1 z.1.2 z.2 hz.1.2).congr
      hgT).union_of_isOpen (continuousOn_snd.congr hgH) hT₁ (isOpen_univ.prod hHp))
    (.of_eventuallyEq fun z hz => hz.elim
      (fun h => ⟨_, _, (isOpen_univ.prod hD₁).mem_nhds h, hfD,
        J.smooth.mono fun w hw => hJ.mem_source w.1.1 w.1.2 w.2 (hD₁a hw.2)⟩)
      fun h => ⟨_, _, (isOpen_univ.prod hHp).mem_nhds h, hfH, isConicallySmoothFamilyOn_snd _⟩)
    (.of_eventuallyEq fun z hz => hz.elim
      (fun h => ⟨_, _, hT₁.mem_nhds h, hgT,
        J.symm.smooth.mono fun w hw => hJ.mem_target w.1.1 w.1.2 w.2 hw.1.2⟩)
      fun h => ⟨_, _, (isOpen_univ.prod hHp).mem_nhds h, hgH, isConicallySmoothFamilyOn_snd _⟩)
  have hJ'0 : J'.StartsAtId := fun e y hy => by
    by_cases hyH : y ∈ Hp
    · exact if_pos hyH
    · exact (if_neg hyH).trans (hJ.startsAtId e y
        (hJ.mem_source 0 e y (hD₁a (hy.elim (fun h => h.2) fun h => absurd h.2 hyH))))
  have hJ'K : ∀ e, J.TrivialAt e → J'.TrivialAt e := fun e he τ y hy => by
    by_cases hyH : y ∈ Hp
    · exact if_pos hyH
    · exact (if_neg hyH).trans (he τ y
        (hJ.mem_source τ e y (hD₁a (hy.elim (fun h => h.2) fun h => absurd h.2 hyH))))
  have hh₁ : h < (h + h') / 2 := by linarith
  set h₁ := (h + h') / 2 with h₁_def
  have hsphere : ∀ y ∈ P.over (sphere 0 (2 * a)), y ∈ D₁ := fun y hy => ⟨hy.1,
    mem_punctured_of_dist hΓ Γ.zero_mem (by rw [mem_sphere.1 hy.2]; linarith)
      (by rw [mem_sphere.1 hy.2]; linarith)⟩
  let A : Set ((E) × Y.carrier) :=
    univ ×ˢ (P.block (closedBall 0 (3 * a)) h' ∩ P.height ⁻¹' Ici h₁)
  have hA : IsClosed A := isClosed_univ.prod
    ((P.continuousOn_height.mono (block_subset_domain _ _)).preimage_isClosed_of_isClosed
      (isClosed_block (isCompact_closedBall 0 (3 * a)) h') isClosed_Ici)
  have hfixA : J'.FixedNear A := fun z hz => by
    filter_upwards [(hHp.preimage continuous_snd).mem_nhds
      (show z.2 ∈ Hp from ⟨hz.2.1.1, hh₁.trans_le hz.2.2⟩)] with w hw τ
    exact ⟨Or.inr ⟨trivial, hw⟩, if_pos hw⟩
  obtain ⟨Φ, hΦ⟩ := hIE.exists_flows (H := J') (C := K ×ˢ P.block (sphere 0 (2 * a)) h₁)
    (W := univ ×ˢ (P.over (ball 0 (3 * a)) ∩ P.height ⁻¹' Iio h')) hJ'0
    (hK.prod (P.isCompact_block _ (isCompact_sphere 0 (2 * a)) h₁))
    (isOpen_univ.prod (isOpen_below isOpen_ball h')) (fun z hz => ⟨trivial, hO hz.2.1.1⟩) hA hfixA
    (by
      rintro ⟨e, y⟩ ⟨-, hy⟩ τ -
      have hy' : y ∈ D₁ := hsphere y ⟨hy.1, hy.2.1⟩
      refine ⟨Or.inl ⟨trivial, hy'⟩, trivial, ?_⟩
      show f ((τ, e), y) ∈ _
      have hfy : f ((τ, e), y) = J.fn ((τ, e), y) := hfD ⟨trivial, hy'⟩
      rw [hfy]
      have hd := hJ.dist_lt τ e y (hD₁a hy')
      have hy2 := mem_sphere_zero_iff_norm.1 hy.2.1
      refine ⟨⟨hJ.mem_domain τ e y (hD₁a hy'), mem_ball_zero_iff.2 ?_⟩, ?_⟩
      · rw [dist_eq_norm] at hd
        linarith [norm_sub_norm_le (P.coord (J.fn ((τ, e), y))) (P.coord y)]
      · rw [mem_preimage, mem_Iio]
        by_contra hge
        push Not at hge
        have hT : ((τ, e), f ((τ, e), y)) ∈ T := (hf _ (Or.inl ⟨trivial, hy'⟩)).1
        have hH : J.fn ((τ, e), y) ∈ Hp :=
          ⟨hJ.mem_domain τ e y (hD₁a hy'), hh.trans_le hge⟩
        have h1 := (hf ((τ, e), y) (Or.inl ⟨trivial, hy'⟩)).2
        rw [hfy, show g ((τ, e), J.fn ((τ, e), y)) = J.fn ((τ, e), y) from if_pos hH] at h1
        rw [h1] at hge
        linarith [hy.2.2])
  have hout : ∀ z : (ℝ × E) × Y.carrier, z.2 ∉ P.block (closedBall 0 (3 * a)) h₁ →
      Φ.clamp.fn z = z.2 := by
    intro z hz
    rw [PartialFamily.clamp_fn]
    by_cases hzW : z.2 ∈ P.over (ball 0 (3 * a)) ∩ P.height ⁻¹' Iio h'
    · have hzb : z.2 ∈ P.block (closedBall 0 (3 * a)) h' :=
        ⟨hzW.1.1, ball_subset_closedBall hzW.1.2, le_of_lt (show P.height z.2 < h' from hzW.2)⟩
      have hge : h₁ ≤ P.height z.2 :=
        le_of_not_ge fun hle => hz ⟨hzb.1, hzb.2.1, hle⟩
      exact (hΦ.fixed _ (z.1.2, z.2) ⟨trivial, hzb, hge⟩).self_of_nhds
    · exact hΦ.eq_self _ (z.1.2, z.2) fun h => hzW h.2
  refine ⟨Φ.clamp, hΦ.isMove.pullback _, hΦ.startsAtId.clamp, fun z hz => hout z fun hz' => hz
    (block_mono subset_rfl (by linarith) hz'), fun e he => (hΦ.trivial e (hJ'K e he)).clamp,
    fun e y hy => ?_⟩
  have hy' := hsphere y hy
  have hev : ∀ᶠ w in 𝓝 (e, y), w.2 ∈ D₁ :=
    (continuous_snd.tendsto (e, y)).eventually (hD₁.mem_nhds hy')
  by_cases heK : e ∈ K
  · by_cases hyh : P.height y ≤ h₁
    · filter_upwards [hev, hΦ.exact_near (e, y) ⟨heK, hy.1, hy.2, hyh⟩] with w hw hw' σ
      rw [PartialFamily.clamp_fn]
      exact ((hw' _ ⟨Real.smoothTransition.nonneg σ, Real.smoothTransition.le_one σ⟩).2).trans
        (hfD ⟨trivial, hw⟩)
    · push Not at hyh
      filter_upwards [hev, (continuous_snd.tendsto (e, y)).eventually
        ((P.continuousOn_height.isOpen_inter_preimage P.isOpen_domain isOpen_Ioi).mem_nhds
          (show y ∈ P.domain ∩ P.height ⁻¹' Ioi h₁ from ⟨hy.1, hyh⟩))] with w hw hw' σ
      rw [hout ((σ, w.1), w.2) fun hb => (show h₁ < P.height w.2 from hw'.2).not_ge hb.2.2]
      exact (hJ.eq_of_le_height _ _ _ (hD₁a hw) (hh₁.trans hw'.2).le).symm
  · filter_upwards [hev, (continuous_fst.tendsto (e, y)).eventually
      (hK.isClosed.isOpen_compl.mem_nhds heK)] with w hw hw' σ
    rw [PartialFamily.clamp_fn, hΦ.trivial w.1 (hJ'K _ (hJK _ hw')) _ _ (hΦ.isMove.mem_source _),
      hJK _ hw' _ _ (hJ.mem_source _ _ _ (hD₁a hw))]

end EuclideanFactor

end Topology

/-
The chain of edge moves: a set that agrees with a union of arcs near their ends is moved onto it
by crosscut moves in the discs of line charts along the arcs.
-/
import Canon.Lemmas.MarkedSurface.Moves.RoundDisc
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.MarkedSurface.DiskTangle.Alexander
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.ArcChain

/-!
# The chain of edge moves

Let `L` be a union of finitely many arcs `Z j`, and let each arc come with a line chart `φ j` of
`L` whose closed unit disc, the *edge disc*, is disjoint from the other edge discs.  Let a
homeomorphism `τ` carry `L` to a set that agrees with `L` on an open set `U` around the ends of
the diameters of the edge discs, and each arc `Z j` into the union of `U` and the open edge disc
of `φ j`.  Then `L` comes from `τ '' L` by crosscut moves, one in each edge disc.

## Main results

* `Jordan.IsArc.inter_of_inter_diff_eq`: an arc which starts and ends outside a closed set `R`
  and meets the rim of `R` in two points meets `R` in an arc between them.
* `MarkedSurface.inter_symm_image_sphere`, `MarkedSurface.isArc_inter_symm_image_closedBall`: a
  set which is the real axis in a chart meets a round disc of the chart in its diameter.
* `MarkedSurface.isCrosscutMove_image_of_chart`: a homeomorphism supported in a round disc of a
  line chart of a set moves the set by a crosscut move in a larger round disc.
* `MarkedSurface.exists_chain_isCrosscutMove_of_discs`: the chain of crosscut moves.
-/

open Set Metric Topology

namespace Jordan

variable {X : Type*} [TopologicalSpace X]

/-- An arc whose end points lie outside a closed set `R`, which meets `R \ R'` in exactly two
points, for an open subset `R'` of `R` that the arc enters, meets `R` in an arc between the two
points. -/
theorem IsArc.inter_of_inter_diff_eq {Y R R' : Set X} {x y a b : X} (hY : IsArc Y x y)
    (hR : IsClosed R) (hR' : IsOpen R') (hRR' : R' ⊆ R) (hx : x ∉ R) (hy : y ∉ R) (hab : a ≠ b)
    (hYR : Y ∩ (R \ R') = {a, b}) (hne : (Y ∩ R').Nonempty) : IsArc (Y ∩ R) a b := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hY
  -- the statement for parameters in increasing order
  have key : ∀ a b : X, γ '' Icc 0 1 ∩ (R \ R') = {a, b} → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, γ s = a → γ t = b → s < t → IsArc (γ '' Icc 0 1 ∩ R) a b := by
    intro a b hYR s hs t ht hsa htb hst
    have haR : a ∈ R \ R' := (hYR.ge (mem_insert a {b})).2
    have hbR : b ∈ R \ R' := (hYR.ge (mem_insert_of_mem a rfl)).2
    -- a parameter other than `s`, `t` is not sent to the rim
    have hrim : ∀ r ∈ Icc (0 : ℝ) 1, r ≠ s → r ≠ t → γ r ∈ Rᶜ ∪ R' := by
      intro r hr hrs hrt
      by_contra hcon
      rw [mem_union, not_or, mem_compl_iff, not_not] at hcon
      have h1 : γ r ∈ ({a, b} : Set X) := hYR.le ⟨mem_image_of_mem γ hr, hcon.1, hcon.2⟩
      rcases h1 with h1 | h1
      · exact hrs (hinj hr hs (h1.trans hsa.symm))
      · exact hrt (hinj hr ht (h1.trans htb.symm))
    have hdisj : Disjoint Rᶜ R' := disjoint_compl_left.mono_right hRR'
    -- the image of an interval of parameters off `s`, `t` lies off `R` or in `R'`
    have hconn : ∀ I : Set ℝ, I ⊆ Icc 0 1 → IsPreconnected I → s ∉ I → t ∉ I →
        ∀ r₀ ∈ I, (γ r₀ ∈ Rᶜ → γ '' I ⊆ Rᶜ) ∧ (γ r₀ ∈ R' → γ '' I ⊆ R') := by
      intro I hI hIc hsI htI r₀ hr₀
      have himg : IsPreconnected (γ '' I) := hIc.image γ (hγ.mono hI)
      have hsub : γ '' I ⊆ Rᶜ ∪ R' := by
        rintro _ ⟨r, hr, rfl⟩
        exact hrim r (hI hr) (fun h => hsI (h ▸ hr)) (fun h => htI (h ▸ hr))
      exact ⟨fun h => himg.subset_left_of_subset_union hR.isOpen_compl hR' hdisj hsub
          ⟨γ r₀, mem_image_of_mem γ hr₀, h⟩,
        fun h => himg.subset_right_of_subset_union hR.isOpen_compl hR' hdisj hsub
          ⟨γ r₀, mem_image_of_mem γ hr₀, h⟩⟩
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => hx (by rw [h, hsa]; exact haR.1)
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hy (by rw [← h, htb]; exact hbR.1)
    have h1 : γ '' Ico 0 s ⊆ Rᶜ :=
      (hconn (Ico 0 s) (fun r hr => ⟨hr.1, hr.2.le.trans hs.2⟩) isPreconnected_Ico
        (fun h => lt_irrefl s h.2) (fun h => absurd h.2 (not_lt.2 hst.le)) 0 ⟨le_rfl, hs0⟩).1 hx
    have h3 : γ '' Ioc t 1 ⊆ Rᶜ :=
      (hconn (Ioc t 1) (fun r hr => ⟨ht.1.trans hr.1.le, hr.2⟩) isPreconnected_Ioc
        (fun h => absurd h.1 (not_lt.2 hst.le)) (fun h => lt_irrefl t h.1) 1 ⟨ht1, le_rfl⟩).1 hy
    obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀R⟩ := hne
    have hr₀s : r₀ ≠ s := fun h => haR.2 (by rw [← hsa, ← h]; exact hr₀R)
    have hr₀t : r₀ ≠ t := fun h => hbR.2 (by rw [← htb, ← h]; exact hr₀R)
    have hr₀st : r₀ ∈ Ioo s t := by
      refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
      · exact h1 (mem_image_of_mem γ ⟨hr₀.1, lt_of_le_of_ne h hr₀s⟩) (hRR' hr₀R)
      · exact h3 (mem_image_of_mem γ ⟨lt_of_le_of_ne h (Ne.symm hr₀t), hr₀.2⟩) (hRR' hr₀R)
    have h2 : γ '' Ioo s t ⊆ R' :=
      (hconn (Ioo s t) (fun r hr => ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩) isPreconnected_Ioo
        (fun h => lt_irrefl s h.1) (fun h => lt_irrefl t h.2) r₀ hr₀st).2 hr₀R
    have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1 ht.2
    have himg : γ '' Icc 0 1 ∩ R = γ '' Icc s t := by
      ext p
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hrR⟩
        refine mem_image_of_mem γ ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
        · exact h1 (mem_image_of_mem γ ⟨hr.1, h⟩) hrR
        · exact h3 (mem_image_of_mem γ ⟨h, hr.2⟩) hrR
      · rintro ⟨r, hr, rfl⟩
        refine ⟨mem_image_of_mem γ (hsub hr), ?_⟩
        rcases eq_or_lt_of_le hr.1 with h | h
        · rw [← h, hsa]
          exact haR.1
        rcases eq_or_lt_of_le hr.2 with h' | h'
        · rw [h', htb]
          exact hbR.1
        · exact hRR' (h2 (mem_image_of_mem γ ⟨h, h'⟩))
    rw [himg, ← hsa, ← htb]
    exact IsArc.of_Icc hst (hγ.mono hsub) (hinj.mono hsub)
  obtain ⟨s, hs, hsa⟩ : a ∈ γ '' Icc 0 1 := (hYR.ge (mem_insert a {b})).1
  obtain ⟨t, ht, htb⟩ : b ∈ γ '' Icc 0 1 := (hYR.ge (mem_insert_of_mem a rfl)).1
  rcases lt_trichotomy s t with hst | hst | hst
  · exact key a b hYR s hs t ht hsa htb hst
  · exact absurd (hsa.symm.trans ((congrArg γ hst).trans htb)) hab
  · exact (key b a (by rw [pair_comm]; exact hYR) t ht s hs htb hsa hst).symm

end Jordan

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### The round disc of a line chart -/

section chart

variable (e : OpenPartialHomeomorph S ℂ)

/-- The rim of a round chart disc is the round circle of the chart. -/
theorem symm_image_closedBall_diff_ball {r : ℝ} (he : closedBall 0 r ⊆ e.target) :
    e.symm '' closedBall 0 r \ e.symm '' ball 0 r = e.symm '' sphere 0 r := by
  rw [e.symm_image_eq_source_inter_preimage he,
    e.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans he),
    e.symm_image_eq_source_inter_preimage (sphere_subset_closedBall.trans he)]
  ext p
  simp only [mem_sdiff, mem_inter_iff, mem_preimage, mem_closedBall, mem_ball, mem_sphere,
    dist_zero_right, not_and, not_lt]
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 (h.2 h.1.1)⟩, fun h => ⟨⟨h.1, h.2.le⟩, fun _ => h.2.ge⟩⟩

variable {e} {L : Set S} {ρ : ℝ}

/-- A set which is the real axis in a chart meets the circle of radius `ρ` of the chart in the
two ends of the diameter. -/
theorem inter_symm_image_sphere (hρ : 0 < ρ) (he : closedBall 0 ρ ⊆ e.target)
    (hL : e '' (L ∩ e.source) = {z | z.im = 0} ∩ e.target) :
    L ∩ e.symm '' sphere 0 ρ = {e.symm ((-ρ : ℝ) : ℂ), e.symm ((ρ : ℝ) : ℂ)} := by
  rw [image_inter_source_eq_iff] at hL
  have hnorm : ∀ t : ℝ, |t| = ρ → (t : ℂ) ∈ sphere (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, ht]
  ext p
  constructor
  · rintro ⟨hpL, z, hz, rfl⟩
    have hzt : z ∈ e.target := he (sphere_subset_closedBall hz)
    have him : z.im = 0 := by
      have := (hL _ (e.map_target hzt)).1 hpL
      rwa [e.right_inv hzt] at this
    have hre : |z.re| = ρ := by
      rw [Complex.abs_re_eq_norm.2 him]
      exact mem_sphere_zero_iff_norm.1 hz
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    rcases (abs_eq hρ.le).1 hre with h | h
    · right
      rw [mem_singleton_iff, hz', h]
    · left
      rw [hz', h]
  · rintro (rfl | rfl)
    · have h1 := hnorm (-ρ) (by rw [abs_neg, abs_of_pos hρ])
      have h2 := he (sphere_subset_closedBall h1)
      exact ⟨(hL _ (e.map_target h2)).2 (by rw [e.right_inv h2]; simp), mem_image_of_mem _ h1⟩
    · have h1 := hnorm ρ (abs_of_pos hρ)
      have h2 := he (sphere_subset_closedBall h1)
      exact ⟨(hL _ (e.map_target h2)).2 (by rw [e.right_inv h2]; simp), mem_image_of_mem _ h1⟩

/-- A set which is the real axis in a chart meets the closed disc of radius `ρ` of the chart in
an arc, the diameter. -/
theorem isArc_inter_symm_image_closedBall (hρ : 0 < ρ) (he : closedBall 0 ρ ⊆ e.target)
    (hL : e '' (L ∩ e.source) = {z | z.im = 0} ∩ e.target) :
    Jordan.IsArc (L ∩ e.symm '' closedBall 0 ρ) (e.symm ((-ρ : ℝ) : ℂ))
      (e.symm ((ρ : ℝ) : ℂ)) := by
  rw [image_inter_source_eq_iff] at hL
  have hmem : ∀ t ∈ Icc (-ρ) ρ, (t : ℂ) ∈ closedBall (0 : ℂ) ρ := fun t ht => by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 ht
  have hset : L ∩ e.symm '' closedBall 0 ρ = (fun t : ℝ => e.symm (t : ℂ)) '' Icc (-ρ) ρ := by
    ext p
    constructor
    · rintro ⟨hpL, z, hz, rfl⟩
      have hzt : z ∈ e.target := he hz
      have him : z.im = 0 := by
        have := (hL _ (e.map_target hzt)).1 hpL
        rwa [e.right_inv hzt] at this
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      refine ⟨z.re, abs_le.1 ?_, congrArg e.symm hz'.symm⟩
      rw [Complex.abs_re_eq_norm.2 him]
      exact mem_closedBall_zero_iff.1 hz
    · rintro ⟨t, ht, rfl⟩
      have hzt : (t : ℂ) ∈ e.target := he (hmem t ht)
      exact ⟨(hL _ (e.map_target hzt)).2 (by rw [e.right_inv hzt]; simp),
        mem_image_of_mem _ (hmem t ht)⟩
  rw [hset]
  refine Jordan.IsArc.of_Icc (by linarith) ?_ ?_
  · exact (e.continuousOn_symm.comp Complex.continuous_ofReal.continuousOn
      fun t ht => he (hmem t ht))
  · intro s hs t ht hst
    have := e.symm.injOn (he (hmem s hs)) (he (hmem t ht)) hst
    exact_mod_cast this

/-- Every neighbourhood of the end `-1` of the diameter of the unit disc of a line chart of `L`
contains a point of `L` in the open disc. -/
theorem exists_mem_inter_symm_image_ball {U : Set S} (he : closedBall 0 1 ⊆ e.target)
    (hL : e '' (L ∩ e.source) = {z | z.im = 0} ∩ e.target) (hU : IsOpen U)
    (h : e.symm (-1) ∈ U) : ∃ p ∈ L ∩ U, p ∈ e.symm '' ball 0 1 := by
  rw [image_inter_source_eq_iff] at hL
  have h2 : (-1 : ℂ) ∈ e.target := he (by simp)
  have hc : ContinuousAt (fun s : ℝ => e.symm (s : ℂ)) (-1) := by
    have h3 : ContinuousAt e.symm (((-1 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      exact e.continuousAt_symm h2
    exact h3.comp Complex.continuous_ofReal.continuousAt
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (-1), e.symm (s : ℂ) ∈ U :=
    nhdsWithin_le_nhds (hc.preimage_mem_nhds (hU.mem_nhds (by simpa using h)))
  have hev' : ∀ᶠ s : ℝ in 𝓝[>] (-1), s ∈ Ioo (-1 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨s, hsU, hs⟩ := (hev.and hev').exists
  have hsb : (s : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hs
  have hst : (s : ℂ) ∈ e.target := he (ball_subset_closedBall hsb)
  exact ⟨_, ⟨(hL _ (e.map_target hst)).2 (by rw [e.right_inv hst]; simp), hsU⟩,
    mem_image_of_mem _ hsb⟩

end chart

/-! ### The move by a homeomorphism supported in a round disc -/

/-- **The move by a homeomorphism supported in a round disc.**  A homeomorphism supported in a
round disc of a chart in which the set `Λ` is the real axis, and whose domain contains no marked
point, moves `Λ` by a crosscut move in a larger round disc of the chart. -/
theorem isCrosscutMove_image_of_chart [T2Space S] {Λ : Set S} (e : OpenPartialHomeomorph S ℂ)
    {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') (he : closedBall 0 r' ⊆ e.target)
    (heM : e.source ∩ M = ∅) (hΛ : e '' (Λ ∩ e.source) = {z | z.im = 0} ∩ e.target)
    (g : S ≃ₜ S) (hg : ∀ y, y ∉ e.symm '' closedBall 0 r → g y = y) :
    IsCrosscutMove M (e.symm '' closedBall 0 r') (e.symm '' sphere 0 r') Λ (g '' Λ) := by
  have hr' : 0 < r' := hr.trans hrr'
  have hBs : e.symm '' closedBall 0 r' ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (he hz)
  have hB₀B : e.symm '' closedBall 0 r ⊆ e.symm '' closedBall 0 r' :=
    image_mono (closedBall_subset_closedBall hrr'.le)
  have hB₀c : IsClosed (e.symm '' closedBall 0 r) :=
    ((isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn_symm.mono
      ((closedBall_subset_closedBall hrr'.le).trans he))).isClosed
  -- the circle misses the support
  have hCB₀ : ∀ p ∈ e.symm '' sphere 0 r', p ∉ e.symm '' closedBall 0 r := by
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have := e.symm.injOn (he (closedBall_subset_closedBall hrr'.le hz'))
      (he (sphere_subset_closedBall hz)) h
    rw [this, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hz] at hz'
    exact absurd hz' (not_le.2 hrr')
  have hgmem : ∀ p, p ∈ e.symm '' closedBall 0 r → g p ∈ e.symm '' closedBall 0 r := fun p hp =>
    apply_mem_of_forall_notMem g hg hp
  -- off the support the two sets agree
  have hiff : ∀ p, p ∉ e.symm '' closedBall 0 r → (p ∈ Λ ↔ p ∈ g '' Λ) := by
    intro p hp
    constructor
    · intro h
      exact ⟨p, h, hg p hp⟩
    · rintro ⟨q, hq, rfl⟩
      by_cases hqB : q ∈ e.symm '' closedBall 0 r
      · exact absurd (hgmem q hqB) hp
      · rwa [hg q hqB]
  -- the homeomorphism preserves the large disc
  have hgB : ∀ q, g q ∈ e.symm '' closedBall 0 r' ↔ q ∈ e.symm '' closedBall 0 r' := by
    intro q
    by_cases hqB : q ∈ e.symm '' closedBall 0 r
    · exact ⟨fun _ => hB₀B hqB, fun _ => hB₀B (hgmem q hqB)⟩
    · rw [hg q hqB]
  have hΛC := inter_symm_image_sphere hr' he hΛ
  have hΛarc := isArc_inter_symm_image_closedBall hr' he hΛ
  have haC : e.symm ((-r' : ℝ) : ℂ) ∈ Λ ∩ e.symm '' sphere 0 r' := by
    rw [hΛC]
    exact mem_insert _ _
  have hbC : e.symm ((r' : ℝ) : ℂ) ∈ Λ ∩ e.symm '' sphere 0 r' := by
    rw [hΛC]
    exact mem_insert_of_mem _ rfl
  refine ⟨isDisk_symm_image_closedBall e hr' he, ⟨e, hBs⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.2 fun p hp hpM => ?_
    have : p ∈ e.source ∩ M := ⟨hBs hp, hpM⟩
    rw [heM] at this
    exact this
  · refine ⟨(e.symm '' closedBall 0 r)ᶜ, hB₀c.isOpen_compl,
      union_subset (fun p hp => hCB₀ p hp) (compl_subset_compl.2 hB₀B), ?_⟩
    ext p
    exact ⟨fun h => ⟨(hiff p h.2).1 h.1, h.2⟩, fun h => ⟨(hiff p h.2).2 h.1, h.2⟩⟩
  · refine ⟨_, _, hΛarc.ne, hΛC, hΛarc, ?_⟩
    have himg : g '' Λ ∩ e.symm '' closedBall 0 r' = g '' (Λ ∩ e.symm '' closedBall 0 r') := by
      ext p
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hqB⟩
        exact ⟨q, ⟨hq, (hgB q).1 hqB⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hqB⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, (hgB q).2 hqB⟩
    have h := hΛarc.image g.continuous.continuousOn g.injective.injOn
    rwa [← himg, hg _ (hCB₀ _ haC.2), hg _ (hCB₀ _ hbC.2)] at h
  · intro p hp hpM
    have hchart : ∀ s : ℝ, |s| = r' → ∃ e' : OpenPartialHomeomorph S ℂ,
        e.symm (s : ℂ) ∈ e'.source ∧ e' (e.symm (s : ℂ)) = 0 ∧
          e' '' (Λ ∩ e'.source) = {z | z.im = 0} ∩ e'.target ∧
          e' '' (e.symm '' sphere 0 r' ∩ e'.source) = {z | z.re = 0} ∩ e'.target := by
      intro s hs
      have hst : (s : ℂ) ∈ e.target := he (by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, hs])
      have hs0 : s ≠ 0 := fun h => by
        rw [h, abs_zero] at hs
        exact hr'.ne hs
      refine exists_chart_axes_of_line_of_sphere e hs0 hst hΛ ?_
      rw [image_inter_source_eq_iff]
      intro q hq
      rw [e.symm_image_eq_source_inter_preimage (sphere_subset_closedBall.trans he), hs]
      exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
    rw [hΛC] at hp
    rcases hp with rfl | rfl
    · exact hchart (-r') (by rw [abs_neg, abs_of_pos hr'])
    · exact hchart r' (abs_of_pos hr')
  · intro p hp hpM
    have : p ∈ e.source ∩ M := ⟨hBs (image_mono sphere_subset_closedBall hp.2), hpM⟩
    rw [heM] at this
    exact absurd this (notMem_empty p)

/-! ### The chain -/

/-- **The chain of edge moves.**  Let `L` be the union of arcs `Z j`, and `φ j` line charts of
`L` without marked points whose closed unit discs are pairwise disjoint.  Let the homeomorphism
`τ` carry `L` to a set that agrees with `L` on an open set `U`, which contains the end points of
the diameters of the discs, and each arc `Z j` into the union of `U` and the open disc of
`φ j`, its end points not into the closed disc; and let the part of `L` in `U` and in the disc
of `φ j` lie in `τ '' Z j`.  Then `L` comes from `τ '' L` by crosscut moves in the discs. -/
theorem exists_chain_isCrosscutMove_of_discs [T2Space S] {L U : Set S} (τ : S ≃ₜ S) {k : ℕ}
    (φ : Fin k → OpenPartialHomeomorph S ℂ) (Z : Fin k → Set S) (x y : Fin k → S)
    (hU : IsOpen U)
    (hφ : ∀ j, closedBall 0 1 ⊆ (φ j).target ∧ (φ j).source ∩ M = ∅ ∧
      φ j '' (L ∩ (φ j).source) = {z | z.im = 0} ∩ (φ j).target)
    (hdisj : ∀ j j', j ≠ j' → Disjoint ((φ j).symm '' closedBall 0 1)
      ((φ j').symm '' closedBall 0 1))
    (hZ : ⋃ j, Z j = L) (harc : ∀ j, Jordan.IsArc (Z j) (x j) (y j))
    (hx : ∀ j, τ (x j) ∉ (φ j).symm '' closedBall 0 1)
    (hy : ∀ j, τ (y j) ∉ (φ j).symm '' closedBall 0 1)
    (hτZ : ∀ j, τ '' Z j ⊆ U ∪ (φ j).symm '' ball 0 1)
    (hτU : τ '' L ∩ U = L ∩ U)
    (hLU : ∀ j, L ∩ U ∩ (φ j).symm '' closedBall 0 1 ⊆ τ '' Z j)
    (hends : ∀ j, (φ j).symm (-1) ∈ U ∧ (φ j).symm 1 ∈ U)
    (hcov : L ⊆ U ∪ ⋃ j, (φ j).symm '' ball 0 1) :
    ∃ Λ : ℕ → Set S, Λ 0 = τ '' L ∧ Λ k = L ∧
      ∀ i < k, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)) := by
  -- the discs
  have hRs : ∀ j, (φ j).symm '' closedBall 0 1 ⊆ (φ j).source := fun j => by
    rintro _ ⟨z, hz, rfl⟩
    exact (φ j).map_target ((hφ j).1 hz)
  have hRc : ∀ j, IsClosed ((φ j).symm '' closedBall 0 1) := fun j =>
    ((isCompact_closedBall 0 1).image_of_continuousOn
      ((φ j).continuousOn_symm.mono (hφ j).1)).isClosed
  have hR'o : ∀ j, IsOpen ((φ j).symm '' ball 0 1) := fun j =>
    (φ j).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (hφ j).1)
  have hR'R : ∀ j, (φ j).symm '' ball 0 1 ⊆ (φ j).symm '' closedBall 0 1 := fun j =>
    image_mono ball_subset_closedBall
  have hCR : ∀ j, (φ j).symm '' sphere 0 1 ⊆ (φ j).symm '' closedBall 0 1 := fun j =>
    image_mono sphere_subset_closedBall
  have hdiff := fun j => symm_image_closedBall_diff_ball (φ j) (hφ j).1
  have hLC : ∀ j, L ∩ (φ j).symm '' sphere 0 1 = {(φ j).symm (-1), (φ j).symm 1} := fun j => by
    simpa using inter_symm_image_sphere one_pos (hφ j).1 (hφ j).2.2
  have hLarc : ∀ j, Jordan.IsArc (L ∩ (φ j).symm '' closedBall 0 1) ((φ j).symm (-1))
      ((φ j).symm 1) := fun j => by
    simpa using isArc_inter_symm_image_closedBall one_pos (hφ j).1 (hφ j).2.2
  have hne : ∀ j j', j ≠ j' → ∀ p, p ∈ (φ j).symm '' closedBall 0 1 →
      p ∉ (φ j').symm '' closedBall 0 1 := fun j j' hjj' p hp hp' =>
    Set.disjoint_left.1 (hdisj j j' hjj') hp hp'
  have haL : ∀ j, (φ j).symm (-1) ∈ L ∩ (φ j).symm '' sphere 0 1 := fun j => by
    rw [hLC j]
    exact mem_insert _ _
  have hbL : ∀ j, (φ j).symm 1 ∈ L ∩ (φ j).symm '' sphere 0 1 := fun j => by
    rw [hLC j]
    exact mem_insert_of_mem _ rfl
  have hZL : ∀ j, Z j ⊆ L := fun j => hZ ▸ subset_iUnion Z j
  have hLcl : IsClosed L := hZ ▸ isClosed_iUnion_of_finite fun j => (harc j).isClosed
  have hτLcl : IsClosed (τ '' L) := τ.isClosedMap L hLcl
  -- the image of `L` lies in `U` and the open discs
  have g1 : τ '' L ⊆ U ∪ ⋃ j, (φ j).symm '' ball 0 1 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hZ ▸ hq : q ∈ ⋃ j, Z j)
    rcases hτZ j (mem_image_of_mem τ hj) with h | h
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨j, h⟩)
  have g2 : ∀ j, τ '' L ∩ (φ j).symm '' sphere 0 1 ⊆ U := by
    rintro j p ⟨hp, hpC⟩
    rcases g1 hp with h | h
    · exact h
    · obtain ⟨j', hj'⟩ := mem_iUnion.1 h
      by_cases hjj' : j' = j
      · subst hjj'
        rw [← hdiff j'] at hpC
        exact absurd hj' hpC.2
      · exact absurd (hCR j hpC) (hne j' j hjj' p (hR'R j' hj'))
  have g3 : ∀ j, τ '' L ∩ (φ j).symm '' sphere 0 1 = {(φ j).symm (-1), (φ j).symm 1} := by
    intro j
    apply Subset.antisymm
    · intro p hp
      have hpL : p ∈ L := (hτU.le ⟨hp.1, g2 j hp⟩).1
      exact (hLC j).le ⟨hpL, hp.2⟩
    · rintro p (rfl | rfl)
      · exact ⟨(hτU.ge ⟨(haL j).1, (hends j).1⟩).1, (haL j).2⟩
      · exact ⟨(hτU.ge ⟨(hbL j).1, (hends j).2⟩).1, (hbL j).2⟩
  have g5 : ∀ j, τ '' L ∩ (φ j).symm '' closedBall 0 1 =
      τ '' Z j ∩ (φ j).symm '' closedBall 0 1 := by
    intro j
    apply Subset.antisymm
    · rintro _ ⟨⟨q, hq, rfl⟩, hqR⟩
      refine ⟨?_, hqR⟩
      obtain ⟨j', hj'⟩ := mem_iUnion.1 (hZ ▸ hq : q ∈ ⋃ j, Z j)
      rcases hτZ j' (mem_image_of_mem τ hj') with h | h
      · exact hLU j ⟨hτU.le ⟨mem_image_of_mem τ hq, h⟩, hqR⟩
      · by_cases hjj' : j' = j
        · exact hjj' ▸ mem_image_of_mem τ hj'
        · exact absurd hqR (hne j' j hjj' _ (hR'R j' h))
    · exact inter_subset_inter_left _ (image_mono (hZL j))
  have g6 : ∀ j, Jordan.IsArc (τ '' L ∩ (φ j).symm '' closedBall 0 1) ((φ j).symm (-1))
      ((φ j).symm 1) := by
    intro j
    rw [g5 j]
    have hY : Jordan.IsArc (τ '' Z j) (τ (x j)) (τ (y j)) :=
      (harc j).image τ.continuous.continuousOn τ.injective.injOn
    refine hY.inter_of_inter_diff_eq (hRc j) (hR'o j) (hR'R j) (hx j) (hy j) (hLarc j).ne ?_ ?_
    · rw [hdiff j]
      apply Subset.antisymm
      · intro p hp
        exact (g3 j).le ⟨image_mono (hZL j) hp.1, hp.2⟩
      · rintro p (rfl | rfl)
        · exact ⟨hLU j ⟨⟨(haL j).1, (hends j).1⟩, hCR j (haL j).2⟩, (haL j).2⟩
        · exact ⟨hLU j ⟨⟨(hbL j).1, (hends j).2⟩, hCR j (hbL j).2⟩, (hbL j).2⟩
    · obtain ⟨p, hp, hpR⟩ := exists_mem_inter_symm_image_ball (hφ j).1 (hφ j).2.2 hU (hends j).1
      exact ⟨p, hLU j ⟨hp, hR'R j hpR⟩, hpR⟩
  -- the open set on which the image of `L` and `L` agree
  obtain ⟨U', hU'⟩ : ∃ U' : Set S, U' = U ∪ (L ∪ τ '' L)ᶜ := ⟨_, rfl⟩
  have hU'o : IsOpen U' := hU' ▸ hU.union (hLcl.union hτLcl).isOpen_compl
  have hU'iff : ∀ p ∈ U', (p ∈ τ '' L ↔ p ∈ L) := by
    intro p hp
    rw [hU'] at hp
    rcases hp with hp | hp
    · exact ⟨fun h => (hτU.le ⟨h, hp⟩).1, fun h => (hτU.ge ⟨h, hp⟩).1⟩
    · exact ⟨fun h => absurd (Or.inr h) hp, fun h => absurd (Or.inl h) hp⟩
  have g4 : ∀ j, (φ j).symm '' sphere 0 1 ⊆ U' := by
    intro j p hp
    rw [hU']
    by_cases hpL : p ∈ L
    · rcases (hLC j).le ⟨hpL, hp⟩ with rfl | rfl
      · exact Or.inl (hends j).1
      · exact Or.inl (hends j).2
    by_cases hpτ : p ∈ τ '' L
    · exact Or.inl (g2 j ⟨hpτ, hp⟩)
    · exact Or.inr fun h => h.elim hpL hpτ
  -- the chain
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → Set S, Λ = fun i =>
      {p | (p ∈ τ '' L ∧ ∀ j : Fin k, (j : ℕ) < i → p ∉ (φ j).symm '' closedBall 0 1) ∨
        ∃ j : Fin k, (j : ℕ) < i ∧ p ∈ L ∧ p ∈ (φ j).symm '' closedBall 0 1} := ⟨_, rfl⟩
  have hmem : ∀ i p, p ∈ Λ i ↔
      (p ∈ τ '' L ∧ ∀ j : Fin k, (j : ℕ) < i → p ∉ (φ j).symm '' closedBall 0 1) ∨
        ∃ j : Fin k, (j : ℕ) < i ∧ p ∈ L ∧ p ∈ (φ j).symm '' closedBall 0 1 := fun i p => by
    rw [hΛ]
    rfl
  -- a point in none of the earlier discs
  have m4 : ∀ i p, (∀ j : Fin k, (j : ℕ) < i → p ∉ (φ j).symm '' closedBall 0 1) →
      (p ∈ Λ i ↔ p ∈ τ '' L) := by
    intro i p h
    rw [hmem]
    exact ⟨fun h' => h'.elim (fun h'' => h''.1) fun ⟨j, hj, _, hpj⟩ => absurd hpj (h j hj),
      fun h' => Or.inl ⟨h', h⟩⟩
  -- a point in an earlier disc
  have m2 : ∀ i p (j : Fin k), (j : ℕ) < i → p ∈ (φ j).symm '' closedBall 0 1 →
      (p ∈ Λ i ↔ p ∈ L) := by
    intro i p j hj hpj
    rw [hmem]
    exact ⟨fun h' => h'.elim (fun h'' => absurd hpj (h''.2 j hj)) fun ⟨_, _, hpL, _⟩ => hpL,
      fun h' => Or.inr ⟨j, hj, h', hpj⟩⟩
  refine ⟨Λ, ?_, ?_, ?_⟩
  · ext p
    rw [m4 0 p fun j hj => absurd hj (Nat.not_lt_zero _)]
  · ext p
    by_cases hp : ∃ j : Fin k, p ∈ (φ j).symm '' closedBall 0 1
    · obtain ⟨j, hj⟩ := hp
      exact m2 k p j j.2 hj
    · rw [not_exists] at hp
      rw [m4 k p fun j _ => hp j]
      constructor
      · intro h
        rcases g1 h with h' | h'
        · exact (hτU.le ⟨h, h'⟩).1
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
          exact absurd (hR'R j hj) (hp j)
      · intro h
        rcases hcov h with h' | h'
        · exact (hτU.ge ⟨h, h'⟩).1
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
          exact absurd (hR'R j hj) (hp j)
  · intro i hi
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, (j₀ : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    -- in the disc of the step, before and after
    have hbefore : ∀ p ∈ (φ j₀).symm '' closedBall 0 1, (p ∈ Λ i ↔ p ∈ τ '' L) := fun p hp =>
      m4 i p fun j hj => hne j₀ j (fun h => absurd (h ▸ hj₀ : (j : ℕ) = i) hj.ne) p hp
    have hafter : ∀ p ∈ (φ j₀).symm '' closedBall 0 1, (p ∈ Λ (i + 1) ↔ p ∈ L) := fun p hp =>
      m2 (i + 1) p j₀ (hj₀ ▸ Nat.lt_succ_self _) hp
    -- outside the disc of the step
    have hout : ∀ p, p ∉ (φ j₀).symm '' closedBall 0 1 → (p ∈ Λ i ↔ p ∈ Λ (i + 1)) := by
      intro p hp
      rw [hmem, hmem]
      have hlt : ∀ j : Fin k, (j : ℕ) < i + 1 → p ∈ (φ j).symm '' closedBall 0 1 →
          (j : ℕ) < i := by
        intro j hj hpj
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) fun h => hp ?_
        have : j = j₀ := Fin.ext (h.trans hj₀.symm)
        exact this ▸ hpj
      constructor
      · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
        · exact Or.inl ⟨h1, fun j hj hpj => h2 j (hlt j hj hpj) hpj⟩
        · exact Or.inr ⟨j, hj.trans (Nat.lt_succ_self _), h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
        · exact Or.inl ⟨h1, fun j hj => h2 j (hj.trans (Nat.lt_succ_self _))⟩
        · exact Or.inr ⟨j, hlt j hj h2, h1, h2⟩
    -- the neighbourhood of the circle on which the two sets are `L`
    obtain ⟨N, hN⟩ : ∃ N : Set S, N = U' \ ⋃ j : Fin k, ⋃ (_ : j ≠ j₀),
        (φ j).symm '' closedBall 0 1 := ⟨_, rfl⟩
    have hNo : IsOpen N := hN ▸ hU'o.sdiff
      (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hRc j)
    have hNmem : ∀ p, p ∈ N ↔ p ∈ U' ∧ ∀ j : Fin k, j ≠ j₀ →
        p ∉ (φ j).symm '' closedBall 0 1 := fun p => by
      rw [hN]
      simp only [mem_sdiff, mem_iUnion, not_exists]
    have hCN : (φ j₀).symm '' sphere 0 1 ⊆ N := fun p hp =>
      (hNmem p).2 ⟨g4 j₀ hp, fun j hj => hne j₀ j hj.symm p (hCR j₀ hp)⟩
    have hNΛ : ∀ p ∈ N, (p ∈ Λ i ↔ p ∈ L) := by
      intro p hp
      rw [m4 i p fun j hj => ((hNmem p).1 hp).2 j fun h => absurd (h ▸ hj₀ : (j : ℕ) = i) hj.ne]
      exact hU'iff p ((hNmem p).1 hp).1
    have hΛC : Λ i ∩ (φ j₀).symm '' sphere 0 1 = {(φ j₀).symm (-1), (φ j₀).symm 1} := by
      rw [← g3 j₀]
      ext p
      exact ⟨fun h => ⟨(hbefore p (hCR j₀ h.2)).1 h.1, h.2⟩,
        fun h => ⟨(hbefore p (hCR j₀ h.2)).2 h.1, h.2⟩⟩
    refine ⟨(φ j₀).symm '' closedBall 0 1, (φ j₀).symm '' sphere 0 1,
      isDisk_symm_image_closedBall (φ j₀) one_pos (hφ j₀).1, ⟨φ j₀, hRs j₀⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- no marked point in the disc
      refine Set.disjoint_left.2 fun p hp hpM => ?_
      have : p ∈ (φ j₀).source ∩ M := ⟨hRs j₀ hp, hpM⟩
      rw [(hφ j₀).2.1] at this
      exact this
    · -- the two sets agree near the circle and outside the disc
      refine ⟨((φ j₀).symm '' closedBall 0 1)ᶜ ∪ N, (hRc j₀).isOpen_compl.union hNo,
        union_subset (fun p hp => Or.inr (hCN hp)) fun p hp => Or.inl hp, ?_⟩
      ext p
      have hiff : p ∈ ((φ j₀).symm '' closedBall 0 1)ᶜ ∪ N → (p ∈ Λ i ↔ p ∈ Λ (i + 1)) := by
        intro hp
        by_cases hpR : p ∈ (φ j₀).symm '' closedBall 0 1
        · have hpN : p ∈ N := hp.elim (fun h => absurd hpR h) id
          rw [hNΛ p hpN, hafter p hpR]
        · exact hout p hpR
      exact ⟨fun h => ⟨(hiff h.2).1 h.1, h.2⟩, fun h => ⟨(hiff h.2).2 h.1, h.2⟩⟩
    · -- the two arcs
      refine ⟨(φ j₀).symm (-1), (φ j₀).symm 1, (hLarc j₀).ne, hΛC, ?_, ?_⟩
      · have : Λ i ∩ (φ j₀).symm '' closedBall 0 1 = τ '' L ∩ (φ j₀).symm '' closedBall 0 1 := by
          ext p
          exact ⟨fun h => ⟨(hbefore p h.2).1 h.1, h.2⟩, fun h => ⟨(hbefore p h.2).2 h.1, h.2⟩⟩
        rw [this]
        exact g6 j₀
      · have : Λ (i + 1) ∩ (φ j₀).symm '' closedBall 0 1 =
            L ∩ (φ j₀).symm '' closedBall 0 1 := by
          ext p
          exact ⟨fun h => ⟨(hafter p h.2).1 h.1, h.2⟩, fun h => ⟨(hafter p h.2).2 h.1, h.2⟩⟩
        rw [this]
        exact hLarc j₀
    · -- transverse at the two ends of the diameter
      intro p hp hpM
      have hline := (image_inter_source_eq_iff (φ j₀)).1 (hφ j₀).2.2
      -- the chart of the edge, restricted to the set on which the current set is `L`
      have hchart : ∀ s : ℝ, |s| = 1 → (φ j₀).symm (s : ℂ) ∈ (φ j₀).symm '' sphere 0 1 →
          ∃ e' : OpenPartialHomeomorph S ℂ, (φ j₀).symm (s : ℂ) ∈ e'.source ∧
            e' ((φ j₀).symm (s : ℂ)) = 0 ∧
            e' '' (Λ i ∩ e'.source) = {z | z.im = 0} ∩ e'.target ∧
            e' '' ((φ j₀).symm '' sphere 0 1 ∩ e'.source) = {z | z.re = 0} ∩ e'.target := by
        intro s hs hsC
        have hst : (s : ℂ) ∈ (φ j₀).target := (hφ j₀).1 (by
          rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, hs])
        have hs0 : s ≠ 0 := fun h => by simp [h] at hs
        refine exists_chart_axes_of_line_of_sphere ((φ j₀).restrOpen N hNo) hs0
          ⟨hst, hCN hsC⟩ ?_ ?_
        · rw [image_inter_source_eq_iff]
          rintro q ⟨hq, hqN⟩
          rw [hNΛ q hqN]
          exact hline q hq
        · rw [image_inter_source_eq_iff]
          rintro q ⟨hq, -⟩
          rw [(φ j₀).symm_image_eq_source_inter_preimage
            (sphere_subset_closedBall.trans (hφ j₀).1), hs]
          exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
      rw [hΛC] at hp
      rcases hp with rfl | rfl
      · have h := hchart (-1) (by simp) (by simpa using (haL j₀).2)
        simpa using h
      · have h := hchart 1 (by simp) (by simpa using (hbL j₀).2)
        simpa using h
    · -- no common marked point
      intro p hp hpM
      have : p ∈ (φ j₀).source ∩ M := ⟨hRs j₀ (hCR j₀ hp.2), hpM⟩
      rw [(hφ j₀).2.1] at this
      exact absurd this (notMem_empty p)

end MarkedSurface

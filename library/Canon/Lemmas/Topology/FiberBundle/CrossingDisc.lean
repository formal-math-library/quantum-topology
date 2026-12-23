/-
Sections of a principal bundle along the boundary circles of discs that cross a subset once.
-/
import Canon.Lemmas.Gauge.PrincipalDivision
import Canon.Lemmas.Topology.DiscCone

/-!
# Extending a section over normal discs

Let `σ` be a section of a principal bundle off a subset `L` of its base, and let `L` be a slice
`T × 0` of a local product `T × ℂ`.  Whether `σ` extends from the boundary circle of a disc over
the whole disc, once it may be changed inside, depends only on the point at which the disc crosses
`L`, not on the disc.

## Main results

* `PrincipalBundle.exists_continuousOn_smul_eq`: two sections along the same map differ by a
  continuous map into the group.
* `PrincipalBundle.exists_section_of_crossing`: if `σ` extends from the boundary of the disc
  `{t} × {|z| ≤ 1}` of a local product, it extends from the boundary of every disc that meets `L`
  only in its centre, at the same point.
-/

open Bundle MulOpposite Set Metric Topology

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type*}
  [TopologicalSpace X] (P : PrincipalBundle.{u} G X)

/-- Two sections of a principal bundle along the same map, continuous on a set, differ on this set
by a continuous map into the group. -/
theorem exists_continuousOn_smul_eq {Z : Type*} [TopologicalSpace Z] {S : Set Z} {s s' : Z → P.E}
    (hs : ContinuousOn s S) (hs' : ContinuousOn s' S) (h : ∀ z ∈ S, P.proj (s z) = P.proj (s' z)) :
    ∃ d : Z → G, ContinuousOn d S ∧ ∀ z ∈ S, op (d z) • s z = s' z := by
  classical
  choose d hd using fun x : {x : P.E × P.E // P.proj x.1 = P.proj x.2} => P.exists_smul_eq x.2
  have hdc : Continuous d := P.continuous_of_smul_eq hd
  refine ⟨fun z => if hz : z ∈ S then d ⟨(s z, s' z), h z hz⟩ else 1, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : S => d ⟨(s z, s' z), h z z.2⟩ :=
      hdc.comp (Continuous.subtype_mk ((continuousOn_iff_continuous_domRestrict.1 hs).prodMk
        (continuousOn_iff_continuous_domRestrict.1 hs')) fun z => h z z.2)
    exact h1.congr fun z => by simp only [domRestrict_apply, dif_pos z.2]
  · simpa only [dif_pos hz] using hd ⟨(s z, s' z), h z hz⟩

/-- Let `σ` be a section of a principal bundle off `L`, where `L` is the slice `T × 0` of a local
product `e`.  If `σ` extends from the boundary circle of the disc `{t} × {|z| ≤ 1}` over this
disc, then it extends from the boundary circle of every disc `δ` that meets `L` in its centre
only, at the point of `t`. -/
theorem exists_section_of_crossing {L : Set X} {σ : X → P.E} (hσ : ContinuousOn σ Lᶜ)
    (hp : ∀ x ∉ L, P.proj (σ x) = x) {T : Type*} [TopologicalSpace T]
    (e : OpenPartialHomeomorph (T × ℂ) X) (he : ∀ q ∈ e.source, e q ∈ L ↔ q.2 = 0) {t : T}
    (ht : ∀ z : ℂ, ‖z‖ ≤ 1 → (t, z) ∈ e.source) {s : ℂ → P.E}
    (hs : ContinuousOn s (closedBall 0 1)) (hsp : ∀ z, ‖z‖ ≤ 1 → P.proj (s z) = e (t, z))
    (hs1 : ∀ z, ‖z‖ = 1 → s z = σ (e (t, z))) {δ : ℂ → X}
    (hδ : ContinuousOn δ (closedBall 0 1)) (h0 : δ 0 = e (t, 0))
    (hδL : ∀ z, ‖z‖ ≤ 1 → z ≠ 0 → δ z ∉ L) :
    ∃ s' : ℂ → P.E, ContinuousOn s' (closedBall 0 1) ∧ (∀ z, ‖z‖ ≤ 1 → P.proj (s' z) = δ z) ∧
      ∀ z, ‖z‖ = 1 → s' z = σ (δ z) := by
  obtain ⟨φ, hφ, hφG⟩ := P.exists_trivialization (e (t, 0))
  have hsrc0 : (t, (0 : ℂ)) ∈ e.source := ht 0 (by simp)
  -- the difference of the two sections along the punctured disc of `e`
  have hdisc : ContinuousOn (fun z : ℂ => e (t, z)) (closedBall 0 1) :=
    e.continuousOn.comp (by fun_prop) fun z hz => ht z (mem_closedBall_zero_iff.1 hz)
  have hnotL : ∀ z ∈ closedBall (0 : ℂ) 1 \ {0}, e (t, z) ∉ L := fun z hz h =>
    hz.2 ((he _ (ht z (mem_closedBall_zero_iff.1 hz.1))).1 h)
  obtain ⟨h, hh, hsh⟩ := P.exists_continuousOn_smul_eq (hs.mono sdiff_subset)
    (hσ.comp (hdisc.mono sdiff_subset) hnotL) fun z hz => by
      rw [hsp z (mem_closedBall_zero_iff.1 hz.1), Function.comp_apply, hp _ (hnotL z hz)]
  have hh1 : ∀ z : ℂ, ‖z‖ = 1 → h z = 1 := fun z hz => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 \ {0} :=
      ⟨mem_closedBall_zero_iff.2 hz.le, fun h0 => by simp [mem_singleton_iff.1 h0] at hz⟩
    exact P.eq_one_of_smul_eq ((hsh z hz').trans (hs1 z hz).symm)
  -- a box about the centre over which the bundle is trivial
  have hV : e.source ∩ e ⁻¹' φ.baseSet ∈ 𝓝 (t, (0 : ℂ)) :=
    (e.isOpen_inter_preimage φ.open_baseSet).mem_nhds ⟨hsrc0, hφ⟩
  obtain ⟨T₀, hT₀, B, hB, hTB⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hB (ball_mem_nhds (0 : ℂ) one_pos))
  have hbox : ∀ q : T × ℂ, q.1 ∈ T₀ → q.2 ∈ ball (0 : ℂ) ε → q ∈ e.source ∧ e q ∈ φ.baseSet :=
    fun q h1 h2 => hTB ⟨h1, (hεB h2).1⟩
  have hε1 : ∀ z ∈ ball (0 : ℂ) ε, ‖z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hεB hz).2
  -- the section `σ` in the trivialisation
  let F : T × ℂ → G := fun q => (φ (σ (e q))).2
  have hF : ContinuousOn F {q | q.1 ∈ T₀ ∧ q.2 ∈ ball (0 : ℂ) ε ∧ q.2 ≠ 0} := by
    have hL : ∀ q ∈ {q : T × ℂ | q.1 ∈ T₀ ∧ q.2 ∈ ball (0 : ℂ) ε ∧ q.2 ≠ 0}, e q ∉ L :=
      fun q hq h => hq.2.2 ((he q (hbox q hq.1 hq.2.1).1).1 h)
    have h1 : ContinuousOn (fun q => σ (e q)) {q | q.1 ∈ T₀ ∧ q.2 ∈ ball (0 : ℂ) ε ∧ q.2 ≠ 0} :=
      hσ.comp (e.continuousOn.mono fun q hq => (hbox q hq.1 hq.2.1).1) hL
    have h2 : ContinuousOn (fun p => (φ p).2) φ.source :=
      continuous_snd.comp_continuousOn φ.toOpenPartialHomeomorph.continuousOn
    refine h2.comp h1 fun q hq => φ.mem_source.2 ?_
    rw [hp _ (hL q hq)]
    exact (hbox q hq.1 hq.2.1).2
  -- a small disc in `δ`, in the coordinates of the box
  let q : ℂ → T × ℂ := fun z => e.symm (δ z)
  have hδ0 : ContinuousAt δ 0 := hδ.continuousAt (closedBall_mem_nhds 0 one_pos)
  have hq0 : q 0 = (t, 0) := by simp only [q, h0, e.left_inv hsrc0]
  have htgt : δ 0 ∈ e.target := h0 ▸ e.map_source hsrc0
  have hqc : ContinuousAt q 0 := (e.continuousAt_symm htgt).comp hδ0
  obtain ⟨r, hr, hrδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    (closedBall_mem_nhds (0 : ℂ) one_pos) (Filter.inter_mem (hδ0 (e.open_target.mem_nhds htgt))
      (hqc (hq0 ▸ prod_mem_nhds hT₀ (ball_mem_nhds (0 : ℂ) hε)))))
  have hr1 : r ≤ 1 := by
    have h := mem_closedBall_zero_iff.1 (hrδ (a := (r : ℂ)) (by simp [abs_of_pos hr])).1
    simpa [abs_of_pos hr] using h
  have hqr : ∀ z ∈ closedBall (0 : ℂ) r, (q z).1 ∈ T₀ ∧ (q z).2 ∈ ball (0 : ℂ) ε ∧ e (q z) = δ z :=
    fun z hz => ⟨(hrδ hz).2.2.1, (hrδ hz).2.2.2, e.right_inv (hrδ hz).2.1⟩
  have hqcont : ContinuousOn q (closedBall 0 r) :=
    e.continuousOn_symm.comp (hδ.mono (closedBall_subset_closedBall hr1)) fun z hz => (hrδ hz).2.1
  have hq2 : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → (q z).2 ≠ 0 := fun z hz hz0 h => by
    refine hδL z ((mem_closedBall_zero_iff.1 hz).trans hr1) hz0 ?_
    rw [← (hqr z hz).2.2]
    exact (he _ (hbox _ (hqr z hz).1 (hqr z hz).2.1).1).2 h
  -- the loop of values of the section on the boundary of the small disc
  have hru : ∀ (x : unitInterval) (u : Circle), ((x : ℝ) * r) • (u : ℂ) ∈ closedBall (0 : ℂ) r := by
    intro x u
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg
      (mul_nonneg x.2.1 hr.le)]
    exact mul_le_of_le_one_left hr.le x.2.2
  have hru1 : ∀ u : Circle, r • (u : ℂ) ∈ closedBall (0 : ℂ) r := fun u => by
    simpa using hru 1 u
  have hru0 : ∀ u : Circle, r • (u : ℂ) ≠ 0 := fun u => smul_ne_zero hr.ne' u.coe_ne_zero
  let w : Circle → ℂ := fun u => (q (r • (u : ℂ))).2
  have hw : Continuous w := continuous_snd.comp
    (hqcont.comp_continuous (continuous_subtype_val.const_smul r) hru1)
  have hwε : ∀ u, w u ∈ ball (0 : ℂ) ε := fun u => (hqr _ (hru1 u)).2.1
  have hw0 : ∀ u, w u ≠ 0 := fun u => hq2 _ (hru1 u) (hru0 u)
  have ht₀ : t ∈ T₀ := mem_of_mem_nhds hT₀
  let f : C(Circle, G) := ⟨fun u => F (q (r • (u : ℂ))), hF.comp_continuous
    (hqcont.comp_continuous (continuous_subtype_val.const_smul r) hru1)
      fun u => ⟨(hqr _ (hru1 u)).1, hwε u, hw0 u⟩⟩
  let f₁ : C(Circle, G) := ⟨fun u => F (t, w u), hF.comp_continuous
    (continuous_const.prodMk hw) fun u => ⟨ht₀, hwε u, hw0 u⟩⟩
  have hff₁ : f₁.Homotopic f := by
    refine ⟨⟨⟨fun p => F ((q (((p.1 : ℝ) * r) • (p.2 : ℂ))).1, w p.2), ?_⟩, fun u => ?_,
      fun u => ?_⟩⟩
    · refine hF.comp_continuous (Continuous.prodMk (continuous_fst.comp
        (hqcont.comp_continuous ?_ fun p => hru p.1 p.2)) (hw.comp continuous_snd))
        fun p => ⟨(hqr _ (hru p.1 p.2)).1, hwε p.2, hw0 p.2⟩
      fun_prop
    · simp [f₁, hq0]
    · simp [f, w]
  -- along the disc of `e` the section is a section over the whole disc times a map of the
  -- punctured disc that is `1` on the boundary
  have hsφ : ∀ z ∈ ball (0 : ℂ) ε, s z ∈ φ.source := fun z hz => φ.mem_source.2 <| by
    rw [hsp z (hε1 z hz).le]
    exact (hbox (t, z) ht₀ hz).2
  have hFt : ∀ z ∈ ball (0 : ℂ) ε, z ≠ 0 → F (t, z) = (φ (s z)).2 * h z := fun z hz hz0 => by
    have h1 := hsh z ⟨mem_closedBall_zero_iff.2 (hε1 z hz).le, hz0⟩
    simp only [F]
    rw [← hφG _ (hsφ z hz)]
    exact congrArg (fun p => (φ p).2) h1.symm
  have hcs : ContinuousOn (fun z => (φ (s z)).2) (ball (0 : ℂ) ε) := by
    have h2 : ContinuousOn (fun p => (φ p).2) φ.source :=
      continuous_snd.comp_continuousOn φ.toOpenPartialHomeomorph.continuousOn
    exact h2.comp (hs.mono fun z hz => mem_closedBall_zero_iff.2 (hε1 z hz).le) hsφ
  have hf₁ : f₁.Nullhomotopic := by
    let a : unitInterval × Circle → ℝ := fun p => 1 - (p.1 : ℝ) + (p.1 : ℝ) / ‖w p.2‖
    have ha : Continuous a := by
      refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add ?_)
      exact (continuous_subtype_val.comp continuous_fst).div
        (hw.comp continuous_snd).norm fun p => norm_ne_zero_iff.2 (hw0 p.2)
    have hnorm : ∀ p, ‖a p • w p.2‖ = (1 - (p.1 : ℝ)) * ‖w p.2‖ + p.1 := fun p => by
      have hn := norm_pos_iff.2 (hw0 p.2)
      have := p.1.2.1; have := p.1.2.2
      have hd := div_nonneg p.1.2.1 hn.le
      rw [norm_smul, Real.norm_of_nonneg (by simp only [a]; linarith)]
      simp only [a]
      field_simp
    have hmem : ∀ p, a p • w p.2 ∈ closedBall (0 : ℂ) 1 \ {0} := fun p => by
      have h := hnorm p
      have hn := norm_pos_iff.2 (hw0 p.2)
      have := hε1 _ (hwε p.2); have := p.1.2.1; have := p.1.2.2
      refine ⟨mem_closedBall_zero_iff.2 ?_, fun h0' => ?_⟩
      · rw [h]; nlinarith
      · rw [mem_singleton_iff.1 h0', norm_zero] at h; nlinarith
    have hmem' : ∀ p : unitInterval × Circle, (1 - (p.1 : ℝ)) • w p.2 ∈ ball (0 : ℂ) ε := by
      intro p
      have := mem_ball_zero_iff.1 (hwε p.2); have := norm_nonneg (w p.2)
      have := p.1.2.1; have := p.1.2.2
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    refine ⟨(φ (s 0)).2, ⟨⟨⟨fun p => (φ (s ((1 - (p.1 : ℝ)) • w p.2))).2 * h (a p • w p.2), ?_⟩,
      fun u => ?_, fun u => ?_⟩⟩⟩
    · exact (hcs.comp_continuous (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).smul (hw.comp continuous_snd)) hmem').mul
        (hh.comp_continuous (ha.smul (hw.comp continuous_snd)) hmem)
    · simp [a, f₁, hFt _ (hwε u) (hw0 u), -Complex.real_smul]
    · have hn : ‖a (1, u) • w u‖ = 1 := by simpa using hnorm (1, u)
      simp [hh1 _ hn, -Complex.real_smul]
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic (γ := f) <| by
    obtain ⟨y, hy⟩ := hf₁
    exact ⟨y, hff₁.symm.trans hy⟩
  -- so the section over the small disc can be filled in
  have hδφ : ∀ z ∈ closedBall (0 : ℂ) r, δ z ∈ φ.baseSet := fun z hz =>
    (hqr z hz).2.2 ▸ (hbox _ (hqr z hz).1 (hqr z hz).2.1).2
  have hdiv : ∀ z ∈ closedBall (0 : ℂ) r, r⁻¹ • z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr]
  classical
  let m : ℂ → G := fun z => if hz : z ∈ closedBall (0 : ℂ) r then g ⟨r⁻¹ • z, hdiv z hz⟩ else 1
  have hm : ContinuousOn m (closedBall 0 r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : closedBall (0 : ℂ) r => g ⟨r⁻¹ • (z : ℂ), hdiv z z.2⟩ :=
      g.continuous.comp ((continuous_subtype_val.const_smul r⁻¹).subtype_mk _)
    exact h1.congr fun z => by simp only [domRestrict_apply, m, dif_pos z.2]
  have hmb : ∀ z : ℂ, ‖z‖ = r → φ.toOpenPartialHomeomorph.symm (δ z, m z) = σ (δ z) := by
    intro z hz
    have hzr : z ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 hz.le
    have hz0 : z ≠ 0 := fun h => hr.ne' (by rw [← hz, h, norm_zero])
    have hu : ‖r⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), hz, inv_mul_cancel₀ hr.ne']
    have h1 : m z = f (Circle.ofNormOne (r⁻¹ • z) hu) := by
      simp only [m, dif_pos hzr]
      exact hg (Circle.ofNormOne (r⁻¹ • z) hu)
    have h2 : r • ((Circle.ofNormOne (r⁻¹ • z) hu : Circle) : ℂ) = z := by
      rw [Circle.coe_ofNormOne, smul_inv_smul₀ hr.ne']
    have h3 : P.proj (σ (δ z)) = δ z := hp _ (hδL z (hz.le.trans hr1) hz0)
    have h4 : σ (δ z) ∈ φ.source := φ.mem_source.2 (h3.symm ▸ hδφ z hzr)
    have h5 : φ (σ (δ z)) = (δ z, m z) := by
      refine Prod.ext ((φ.coe_fst h4).trans h3) ?_
      rw [h1]
      simp only [f, F, ContinuousMap.coe_mk, h2, (hqr z hzr).2.2]
    rw [← h5]
    exact φ.toOpenPartialHomeomorph.left_inv h4
  refine ⟨fun z => if ‖z‖ ≤ r then φ.toOpenPartialHomeomorph.symm (δ z, m z) else σ (δ z), ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · have hU : closedBall (0 : ℂ) 1 = closedBall 0 r ∪ closedBall 0 1 ∩ {z | r ≤ ‖z‖} := by
      ext z
      simp only [mem_closedBall_zero_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hz
        exact (le_total ‖z‖ r).imp id fun h => ⟨hz, h⟩
      · rintro (hz | hz)
        exacts [hz.trans hr1, hz.1]
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    · refine (φ.toOpenPartialHomeomorph.continuousOn_symm.comp
        ((hδ.mono (closedBall_subset_closedBall hr1)).prodMk hm) fun z hz =>
          φ.mem_target.2 (hδφ z hz)).congr fun z hz => ?_
      exact if_pos (mem_closedBall_zero_iff.1 hz)
    · refine (hσ.comp (hδ.mono inter_subset_left) fun z hz => ?_).congr fun z hz => ?_
      · refine hδL z (mem_closedBall_zero_iff.1 hz.1) fun h => ?_
        have h1 : r ≤ ‖z‖ := hz.2
        rw [h, norm_zero] at h1
        exact hr.not_ge h1
      · have h1 : r ≤ ‖z‖ := hz.2
        by_cases hzr : ‖z‖ ≤ r
        · exact (if_pos hzr).trans (hmb z (le_antisymm hzr h1))
        · exact if_neg hzr
  · by_cases hzr : ‖z‖ ≤ r
    · simp only [if_pos hzr]
      exact φ.proj_symm_apply' (hδφ z (mem_closedBall_zero_iff.2 hzr))
    · simp only [if_neg hzr]
      exact hp _ (hδL z hz fun h => hzr (by rw [h, norm_zero]; exact hr.le))
  · by_cases hzr : ‖z‖ ≤ r
    · exact (if_pos hzr).trans (hmb z (le_antisymm hzr (hz ▸ hr1)))
    · exact if_neg hzr

end PrincipalBundle

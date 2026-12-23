/-
A disc with a collar read in the plane.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Cap
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PlaneCoverSurface
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Merge
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Sphere
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Univalent
import Canon.Lemmas.RiemannSurface.InjectiveMaps

/-!
# A disc with a collar read in the plane

A surface has an embedded closed disc whose circle is the inner boundary of a round annulus
`r < |v| < 1/2` mapped holomorphically onto a collar of it.  Capped at the outer end the two make
a sphere, so they have a coordinate.  Normalised, it is nearly the parameter of the annulus: by
the bound for univalent functions it differs from `v` by at most a constant times `r`.

## Main result

* `StableMappingClass.Moduli.exists_chart_filled`
-/

open Set Function Metric Filter Topology Bornology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- **A disc with a holomorphic collar has a coordinate nearly equal to that of the collar.** -/
theorem exists_chart_filled :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M]
      (d : C(closedBall (0 : ℂ) 1, M)) (Φ : ℂ → M) (r : ℝ), Injective d → 0 < r → 2 * r < 1 →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (ring r (1 / 2)) →
      ContinuousOn Φ (closedBall 0 (1 / 2) \ ball 0 r) →
      InjOn Φ (closedBall 0 (1 / 2) \ ball 0 r) →
      d '' {w | ‖(w : ℂ)‖ = 1} = Φ '' sphere 0 r →
      range d ∩ Φ '' (closedBall 0 (1 / 2) \ ball 0 r) ⊆ Φ '' sphere 0 r →
      IsOpen (range d ∪ Φ '' ring r (1 / 2)) →
      ∃ τ : OpenPartialHomeomorph M ℂ, τ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M ∧
        τ.source = range d ∪ Φ '' ring r (1 / 2) ∧ (∃ y ∈ range d, τ y = 0) ∧
        ∀ v ∈ ring r (1 / 2), C * r < ‖v‖ → ‖τ (Φ v) - v‖ ≤ C * r := by
  classical
  obtain ⟨K, hK, hKg⟩ := exists_norm_sub_le_of_univalent
  refine ⟨16 + 2 * K, by positivity,
    fun M _ _ _ d Φ r hd hr hr2 hΦd hΦc hinj hrim hmeet hopen => ?_⟩
  have hann : ∀ v, v ∈ closedBall (0 : ℂ) (1 / 2) \ ball 0 r ↔ r ≤ ‖v‖ ∧ ‖v‖ ≤ 1 / 2 := fun v => by
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, and_comm]
  have hsub : ring r (1 / 2) ⊆ closedBall 0 (1 / 2) \ ball 0 r := fun v hv =>
    (hann v).2 ⟨hv.1.le, hv.2.le⟩
  let Y : TopologicalSpace.Opens M := ⟨range d ∪ Φ '' ring r (1 / 2), hopen⟩
  have hdY : ∀ w, d w ∈ Y := fun w => Or.inl (mem_range_self w)
  let y₀ : Y := ⟨d ⟨0, mem_closedBall_self zero_le_one⟩, hdY _⟩
  -- the outer end, seen from outside
  have hmemY : ∀ v, r ≤ ‖v‖ → ‖v‖ < 1 / 2 → Φ v ∈ Y := fun v h1 h2 => by
    rcases h1.eq_or_lt with h | h
    · obtain ⟨w, -, hw⟩ := hrim.symm.subset ⟨v, mem_sphere_zero_iff_norm.2 h.symm, rfl⟩
      exact hw ▸ hdY w
    · exact Or.inr ⟨v, ⟨h, h2⟩, rfl⟩
  have honly : ∀ v, r ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → Φ v ∈ range d → ‖v‖ = r := fun v h1 h2 h3 => by
    obtain ⟨w, hw, hwv⟩ := hmeet ⟨h3, v, (hann v).2 ⟨h1, h2⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    rw [← hinj ((hann w).2 ⟨hw.ge, hw.le.trans (by linarith)⟩) ((hann v).2 ⟨h1, h2⟩) hwv, hw]
  have hlt : ∀ v, r ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → Φ v ∈ Y → ‖v‖ < 1 / 2 := by
    rintro v h1 h2 (h3 | ⟨w, hw, hwv⟩)
    · linarith [honly v h1 h2 h3]
    · exact hinj (hsub hw) ((hann v).2 ⟨h1, h2⟩) hwv ▸ hw.2
  let Φ' : ℂ → Y := fun u => if h : Φ (r / u) ∈ Y then ⟨_, h⟩ else y₀
  have hnorm : ∀ u : ℂ, ‖(r : ℂ) / u‖ = r / ‖u‖ := fun u => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hdiv : ∀ u : ℂ, 2 * r < ‖u‖ → ‖u‖ ≤ 1 → r ≤ ‖(r : ℂ) / u‖ ∧ ‖(r : ℂ) / u‖ < 1 / 2 :=
    fun u h1 h2 => by
    have hu : 0 < ‖u‖ := by linarith
    rw [hnorm, le_div_iff₀ hu, div_lt_iff₀ hu]
    exact ⟨by nlinarith, by linarith⟩
  have hΦ'v : ∀ u : ℂ, 2 * r < ‖u‖ → ‖u‖ ≤ 1 → (Φ' u : M) = Φ (r / u) := fun u h1 h2 => by
    simp only [Φ', dif_pos (hmemY _ (hdiv u h1 h2).1 (hdiv u h1 h2).2)]
  have hring : ∀ u ∈ ring (2 * r) 1, (r : ℂ) / u ∈ ring r (1 / 2) := fun u hu => by
    have hu0 : 0 < ‖u‖ := by linarith [hu.1]
    exact ⟨by rw [hnorm, lt_div_iff₀ hu0]; nlinarith [hu.2], (hdiv u hu.1 hu.2.le).2⟩
  have hcm : ∀ u, 2 * r < ‖u‖ → ‖u‖ ≤ 1 → (u : ℂ) ≠ 0 := fun u h1 _ h => by
    rw [h, norm_zero] at h1
    linarith
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hΦ'c : ContinuousOn Φ' {u | 2 * r < ‖u‖ ∧ ‖u‖ ≤ 1} := by
    refine Topology.IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
    refine ((hΦc.comp (continuousOn_const.div continuousOn_id fun u hu => hcm u hu.1 hu.2)
      fun u hu => (hann _).2 ⟨(hdiv u hu.1 hu.2).1, (hdiv u hu.1 hu.2).2.le⟩)).congr
      fun u hu => hΦ'v u hu.1 hu.2
  have hΦ'inj : InjOn Φ' {u | 2 * r < ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv h => by
    have h' := congrArg Subtype.val h
    rw [hΦ'v u hu.1 hu.2, hΦ'v v hv.1 hv.2] at h'
    have := hinj ((hann _).2 ⟨(hdiv u hu.1 hu.2).1, (hdiv u hu.1 hu.2).2.le⟩)
      ((hann _).2 ⟨(hdiv v hv.1 hv.2).1, (hdiv v hv.1 hv.2).2.le⟩) h'
    rw [← div_div_cancel₀ (b := u) hr0, this, div_div_cancel₀ hr0]
  have hloc : ∀ u ∈ ring (2 * r) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω Φ' u := fun u hu => by
    have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓘(ℂ)) (n := ω) Y (Φ' u)
    have hcomp : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ Φ') u := by
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp 𝓘(ℂ) M
        (isLocalDiffeomorphAt_const_div hr0 (hcm u hu.1 hu.2.le))
        (isLocalDiffeomorphAt_of_injOn (isOpen_ring _ _) hΦd (hinj.mono hsub) (hring u hu))) ?_
      filter_upwards [(isOpen_ring _ _).mem_nhds hu] with v hv
      exact (hΦ'v v hv.1 hv.2.le).symm
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp 𝓘(ℂ) Y hcomp hval.localInverse_isLocalDiffeomorphAt) ?_
    have hc : ContinuousAt Φ' u := (hΦ'c u ⟨hu.1, hu.2.le⟩).continuousAt (Filter.mem_of_superset
      ((isOpen_ring _ _).mem_nhds hu) fun v hv => ⟨hv.1, hv.2.le⟩)
    filter_upwards [hc.eventually hval.localInverse_eventuallyEq_left] with v hv
    exact hv
  set s₀ : ℝ := (2 * r + 1) / 2 with hs₀
  have hs1 : 2 * r < s₀ := by linarith
  have hs2 : s₀ < 1 := by linarith
  have hs0 : 0 < s₀ := by linarith
  have hrs : r < r / s₀ ∧ r / s₀ ≤ 1 / 2 := by
    rw [lt_div_iff₀ hs0, div_le_iff₀ hs0]
    exact ⟨by nlinarith, by linarith⟩
  have hclosed : IsClosed (Φ' '' {u | 2 * r < ‖u‖ ∧ ‖u‖ ≤ s₀}) := by
    have heq : Φ' '' {u | 2 * r < ‖u‖ ∧ ‖u‖ ≤ s₀} =
        Subtype.val ⁻¹' (Φ '' (closedBall 0 (1 / 2) \ ball 0 (r / s₀))) := by
      refine Subset.antisymm ?_ fun y ⟨v, ⟨hv, hv'⟩, hvy⟩ => ?_
      · rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
        refine ⟨r / u, ⟨mem_closedBall_zero_iff.2 (hdiv u h1 (h2.trans hs2.le)).2.le, ?_⟩,
          (hΦ'v u h1 (h2.trans hs2.le)).symm⟩
        rw [mem_ball_zero_iff, not_lt, hnorm]
        exact div_le_div_of_nonneg_left hr.le (by linarith) h2
      · rw [mem_closedBall_zero_iff] at hv
        rw [mem_ball_zero_iff, not_lt] at hv'
        have hv0 : 0 < ‖v‖ := (div_pos hr hs0).trans_le hv'
        have hv2 := hlt v (hrs.1.le.trans hv') hv (hvy ▸ y.2)
        have h1 : 2 * r < ‖(r : ℂ) / v‖ := by
          rw [hnorm, lt_div_iff₀ hv0]
          nlinarith
        have h2 : ‖(r : ℂ) / v‖ ≤ s₀ := by
          rw [hnorm, div_le_iff₀ hv0]
          rw [div_le_iff₀ hs0] at hv'
          linarith
        exact ⟨r / v, ⟨h1, h2⟩, Subtype.ext ((hΦ'v _ h1 (h2.trans hs2.le)).trans
          (by rw [div_div_cancel₀ hr0, hvy]))⟩
    rw [heq]
    exact (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn (hΦc.mono
      (sdiff_subset_sdiff_right (ball_subset_ball hrs.1.le)))).isClosed.preimage
      continuous_subtype_val
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcpt : IsCompact (⋃ _ : Fin 1, Φ' '' ring (2 * r) s₀)ᶜ := by
    rw [iUnion_const, Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have heq : Subtype.val '' (Φ' '' ring (2 * r) s₀)ᶜ =
        range d ∪ Φ '' (closedBall 0 (r / s₀) \ ball 0 r) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨y, hy⟩, hyn, rfl⟩
        rcases hy with hy | ⟨v, hv, rfl⟩
        · exact Or.inl hy
        refine Or.inr ⟨v, ⟨mem_closedBall_zero_iff.2 ?_, fun h => ?_⟩, rfl⟩
        · by_contra hc
          have hv0 : 0 < ‖v‖ := hr.trans hv.1
          rw [not_le, div_lt_iff₀ hs0] at hc
          have h1 : 2 * r < ‖(r : ℂ) / v‖ := by
            rw [hnorm, lt_div_iff₀ hv0]
            nlinarith [hv.2]
          have h2 : ‖(r : ℂ) / v‖ < s₀ := by
            rw [hnorm, div_lt_iff₀ hv0]
            linarith
          exact hyn ⟨r / v, ⟨h1, h2⟩, Subtype.ext ((hΦ'v _ h1 (h2.trans hs2).le).trans
            (by rw [div_div_cancel₀ hr0]))⟩
        · exact (mem_ball_zero_iff.1 h).not_ge hv.1.le
      · rintro y (⟨w, rfl⟩ | ⟨v, ⟨hv, hv'⟩, rfl⟩)
        · refine ⟨⟨d w, hdY w⟩, ?_, rfl⟩
          rintro ⟨u, hu, he⟩
          have hu1 : ‖u‖ ≤ 1 := (hu.2.trans hs2).le
          have h := honly _ (hdiv u hu.1 hu1).1 (hdiv u hu.1 hu1).2.le
            ⟨w, (congrArg Subtype.val he).symm.trans (hΦ'v u hu.1 hu1)⟩
          rw [hnorm, div_eq_iff (by linarith [hu.1])] at h
          nlinarith [hu.2]
        · rw [mem_closedBall_zero_iff] at hv
          rw [mem_ball_zero_iff, not_lt] at hv'
          have hv2 : ‖v‖ < 1 / 2 := hv.trans_lt (by
            rw [div_lt_iff₀ hs0]
            linarith)
          refine ⟨⟨Φ v, hmemY v hv' hv2⟩, ?_, rfl⟩
          rintro ⟨u, hu, he⟩
          have hu1 : ‖u‖ ≤ 1 := (hu.2.trans hs2).le
          have h := hinj ((hann _).2 ⟨(hdiv u hu.1 hu1).1, (hdiv u hu.1 hu1).2.le⟩)
            ((hann v).2 ⟨hv', hv2.le⟩) ((hΦ'v u hu.1 hu1).symm.trans (congrArg Subtype.val he))
          rw [← h, hnorm] at hv
          exact absurd hv (not_le.2 (div_lt_div_of_pos_left hr (by linarith [hu.1]) hu.2))
    rw [heq]
    exact (isCompact_range d.continuous).union (((isCompact_closedBall _ _).diff
      isOpen_ball).image_of_continuousOn (hΦc.mono
        (sdiff_subset_sdiff_left (closedBall_subset_closedBall hrs.2))))
  obtain ⟨S, tS, cS, rS, hS, j, c, hj, hjd, hc, -, hcj, hcov, hout⟩ :=
    exists_capped (m := 1) (Y := Y) (fun _ => 2 * r) (fun _ => s₀) (fun _ => by linarith)
      (fun _ => hs1) (fun _ => hs2) (fun _ => Φ') (fun _ => hloc)
      (fun _ => hΦ'inj.mono fun u (hu : u ∈ ring (2 * r) 1) =>
        (⟨hu.1, hu.2.le⟩ : 2 * r < ‖u‖ ∧ ‖u‖ ≤ 1))
      (fun p q h => absurd (Subsingleton.elim p q) h) (fun _ => hclosed) hcpt
  obtain ⟨hc₀, hct⟩ := hc 0
  set c₀ := c 0
  -- the capped surface is two discs
  let a : C(closedBall (0 : ℂ) 1, S) :=
    ⟨fun w => j ⟨d w, hdY w⟩, hj.continuous.comp (d.continuous.subtype_mk _)⟩
  have ha : Injective a := fun v w h => hd (congrArg Subtype.val (hj.injective h))
  have hbc : ContinuousOn (fun w : closedBall (0 : ℂ) 1 => j (Φ' w)) {w | s₀ ≤ ‖(w : ℂ)‖} :=
    hj.continuous.comp_continuousOn (hΦ'c.comp continuous_subtype_val.continuousOn
      fun w hw => ⟨hs1.trans_le hw, mem_closedBall_zero_iff.1 w.2⟩)
  let b : C(closedBall (0 : ℂ) 1, S) :=
    ⟨fun w => if ‖(w : ℂ)‖ ≤ s₀ then c₀.symm w else j (Φ' w),
      continuous_if_le (by fun_prop) continuous_const
        (c₀.continuousOn_symm.comp continuous_subtype_val.continuousOn fun w hw => by
          rw [hct]
          exact mem_ball_zero_iff.2 (lt_of_le_of_lt hw hs2))
        hbc fun w hw => hcj 0 (w : ℂ) ⟨hs1.trans_eq hw.symm, hw.trans_lt hs2⟩⟩
  have hb_out : ∀ w : closedBall (0 : ℂ) 1, 2 * r < ‖(w : ℂ)‖ → b w = j (Φ' w) := fun w hw => by
    change ite _ _ _ = _
    split_ifs with h
    · exact hcj 0 w ⟨hw, h.trans_lt hs2⟩
    · rfl
  have hb_in : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 2 * r → b w = c₀.symm w ∧ b w ∉ range j :=
      fun w hw => by
    have : b w = c₀.symm w := if_pos (hw.trans hs1.le)
    exact ⟨this, this ▸ hout 0 w hw⟩
  have hb : Injective b := fun v w h => Subtype.ext <| by
    rcases le_or_gt ‖(v : ℂ)‖ (2 * r) with hv | hv <;>
      rcases le_or_gt ‖(w : ℂ)‖ (2 * r) with hw | hw
    · rw [(hb_in v hv).1, (hb_in w hw).1] at h
      refine c₀.symm.injOn ?_ ?_ h <;>
        · rw [OpenPartialHomeomorph.symm_source, hct, mem_ball_zero_iff]
          linarith
    · exact absurd ⟨_, (h.trans (hb_out w hw)).symm⟩ (hb_in v hv).2
    · exact absurd ⟨_, ((h.symm).trans (hb_out v hv)).symm⟩ (hb_in w hw).2
    · rw [hb_out v hv, hb_out w hw] at h
      exact hΦ'inj ⟨hv, mem_closedBall_zero_iff.1 v.2⟩ ⟨hw, mem_closedBall_zero_iff.1 w.2⟩
        (hj.injective h)
  obtain ⟨hca, hpa, hla⟩ := isLogTrivial_range_disc ha
  obtain ⟨hcb, hpb, hlb⟩ := isLogTrivial_range_disc hb
  have hinter : range a ∩ range b = range fun u : Circle => j (Φ' u) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨v, rfl⟩, w, hwv⟩
      rcases le_or_gt ‖(w : ℂ)‖ (2 * r) with hw | hw
      · exact absurd ⟨_, hwv.symm⟩ (hb_in w hw).2
      rw [hb_out w hw] at hwv
      have hw1 := mem_closedBall_zero_iff.1 w.2
      have h := honly _ (hdiv w hw hw1).1 (hdiv w hw hw1).2.le
        ⟨v, (congrArg Subtype.val (hj.injective hwv)).symm.trans (hΦ'v w hw hw1)⟩
      rw [hnorm, div_eq_iff (by linarith)] at h
      have : ‖(w : ℂ)‖ = 1 := by nlinarith
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 this⟩, hwv⟩
    · rintro _ ⟨u, rfl⟩
      have hu : 2 * r < ‖(u : ℂ)‖ := by rw [Circle.norm_coe]; exact hr2
      obtain ⟨w, -, hw⟩ := hrim.symm.subset ⟨(r : ℂ) / u, mem_sphere_zero_iff_norm.2 (by
        rw [hnorm, Circle.norm_coe, div_one]), rfl⟩
      exact ⟨⟨w, congrArg j (Subtype.ext (hw.trans (hΦ'v u hu (Circle.norm_coe u).le).symm))⟩,
        ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
        hb_out ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ hu⟩
  have hpre : IsPreconnected (range a ∩ range b) := by
    rw [hinter]
    have hC : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact @isPreconnected_range _ _ _ _ hC.toPreconnectedSpace _
      (hj.continuous.comp (hΦ'c.comp_continuous continuous_subtype_val
        fun u => ⟨by rw [Circle.norm_coe]; exact hr2, (Circle.norm_coe u).le⟩))
  have hab : range a ∪ range b = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases hcov.symm.subset (mem_univ x) with ⟨⟨y, hy | ⟨v, hv, rfl⟩⟩, rfl⟩ | h
    · obtain ⟨w, rfl⟩ := hy
      exact Or.inl ⟨w, rfl⟩
    · have hv0 : 0 < ‖v‖ := hr.trans hv.1
      have h1 : 2 * r < ‖(r : ℂ) / v‖ := by
        rw [hnorm, lt_div_iff₀ hv0]
        nlinarith [hv.2]
      have h2 : ‖(r : ℂ) / v‖ ≤ 1 := by
        rw [hnorm, div_le_one hv0]
        exact hv.1.le
      refine Or.inr ⟨⟨r / v, mem_closedBall_zero_iff.2 h2⟩, (hb_out _ h1).trans
        (congrArg j (Subtype.ext ((hΦ'v _ h1 h2).trans (by rw [div_div_cancel₀ hr0]))))⟩
    · obtain ⟨p, hp⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim p 0] at hp
      have hu : c₀ x ∈ ball (0 : ℂ) 1 := hct ▸ c₀.map_source hp
      refine Or.inr ⟨⟨c₀ x, ball_subset_closedBall hu⟩, ?_⟩
      rcases le_or_gt ‖c₀ x‖ (2 * r) with hw | hw
      · rw [(hb_in _ hw).1, c₀.left_inv hp]
      · rw [hb_out _ hw, ← hcj 0 _ ⟨hw, mem_ball_zero_iff.1 hu⟩, c₀.left_inv hp]
  have hgen : Surface.genus S = 0 := by
    refine genus_eq_zero_of_forall_hasLogOn fun f hf hf0 => ?_
    rw [← hab]
    exact (hla f hf.continuousOn fun x _ => hf0 x).union hca.isClosed hcb.isClosed hpre
      (hlb f hf.continuousOn fun x _ => hf0 x)
  obtain ⟨x₁, hx₁⟩ : (range a ∩ range b).Nonempty := hinter ▸ range_nonempty _
  have : ConnectedSpace S :=
    { toPreconnectedSpace := ⟨hab ▸ hpa.union x₁ hx₁.1 hx₁.2 hpb⟩
      toNonempty := ⟨x₁⟩ }
  obtain ⟨ψ, hψ, hψs, -, hlim⟩ := exists_coordinate_compl_singleton hgen (c₀.symm 0)
  have h0out : c₀.symm 0 ∉ range j := hout 0 0 (by rw [norm_zero]; positivity)
  have hjψ : ∀ y, j y ∈ ψ.source := fun y => by
    rw [hψs]
    exact fun h => h0out ⟨y, h⟩
  have hball : ∀ u ∈ ball (0 : ℂ) 1, u ∈ c₀.target := fun u hu => hct.symm ▸ hu
  have hsrc : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → c₀.symm u ∈ ψ.source := fun u hu hu0 => by
    rw [hψs]
    exact fun h => hu0 (c₀.symm.injOn (hball u hu) (hball 0 (mem_ball_self one_pos)) h)
  set F : ℂ → ℂ := fun u => ψ (c₀.symm u) - ψ (j y₀) with hF
  have hFd : DifferentiableOn ℂ F (ball 0 1 \ {0}) :=
    (mdifferentiableOn_iff_differentiableOn.1
      (((contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (n := ω) (by simp)).comp
        (((contMDiffOn_symm_of_mem_maximalAtlas hc₀).mdifferentiableOn (n := ω) (by simp)).mono
          fun u hu => hball u hu.1) fun u hu => hsrc u hu.1 hu.2)).sub_const _
  have hy₀ : ∀ u ∈ ball (0 : ℂ) 1, c₀.symm u ≠ j y₀ := fun u hu h => by
    rw [mem_ball_zero_iff] at hu
    rcases le_or_gt ‖u‖ (2 * r) with hu' | hu'
    · exact hout 0 u hu' ⟨y₀, h.symm⟩
    rw [hcj 0 u ⟨hu', hu⟩] at h
    have h1 := honly _ (hdiv u hu' hu.le).1 (hdiv u hu' hu.le).2.le
      ⟨_, (congrArg Subtype.val (hj.injective h)).symm.trans (hΦ'v u hu' hu.le)⟩
    rw [hnorm, div_eq_iff (by linarith)] at h1
    nlinarith
  have hF0 : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → F u ≠ 0 := fun u hu hu0 h =>
    hy₀ u hu (ψ.injOn (hsrc u hu hu0) (hjψ y₀) (sub_eq_zero.1 h))
  set G : ℂ → ℂ := fun u => if u = 0 then 0 else (F u)⁻¹ with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds 0 one_pos)).1 ⟨(hFd.inv fun u hu => hF0 u hu.1 hu.2).congr
        fun u hu => if_neg hu.2, ?_⟩
    rw [continuousAt_iff_punctured_nhds, hG]
    simp only [if_true]
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun u hu => (if_neg hu).symm) ?_
    refine Filter.tendsto_inv₀_cobounded.comp ?_
    have h1 : Tendsto c₀.symm (𝓝[≠] 0) (𝓝[≠] (c₀.symm 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(c₀.continuousAt_symm
        (hball 0 (mem_ball_self one_pos))).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds (0 : ℂ) one_pos)] with u hu hu'
      exact hψs.subset (hsrc u hu' hu)
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun u => norm_sub_norm_le (ψ (c₀.symm u)) (ψ (j y₀))) ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.comp (hlim.comp h1))
  have hGinj : InjOn G (ball 0 1) := fun u hu v hv h => by
    rcases eq_or_ne u 0 with hu0 | hu0 <;> rcases eq_or_ne v 0 with hv0 | hv0
    · rw [hu0, hv0]
    · simp only [hG, if_pos hu0, if_neg hv0] at h
      exact absurd h.symm (inv_ne_zero (hF0 v hv hv0))
    · simp only [hG, if_pos hv0, if_neg hu0] at h
      exact absurd h (inv_ne_zero (hF0 u hu hu0))
    · simp only [hG, if_neg hu0, if_neg hv0, inv_inj, hF, sub_left_inj] at h
      exact c₀.symm.injOn (hball u hu) (hball v hv)
        (ψ.injOn (hsrc u hu hu0) (hsrc v hv hv0) h)
  set α := deriv G 0
  have hα : α ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hGd hGinj (mem_ball_self one_pos)
  have hg := hKg (fun u => G u / α) (hGd.div_const α)
    (fun u hu v hv h => hGinj hu hv ((div_left_inj' hα).1 h))
    (by simp [hG]) (by rw [deriv_div_const, div_self hα])
  let T : M → ℂ := fun y => if h : y ∈ Y then r * α * (ψ (j ⟨y, h⟩) - ψ (j y₀)) else 0
  have hTY : ∀ y : Y, T y = r * α * (ψ (j y) - ψ (j y₀)) := fun y => dif_pos y.2
  have hTd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) T Y := fun y hy => by
    refine ((contMDiffAt_subtype_iff (n := ω) (f := T) (x := (⟨y, hy⟩ : Y))).1 ?_).mdifferentiableAt
      (by simp) |>.mdifferentiableWithinAt
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x : Y => ψ (j x)) ⟨y, hy⟩ :=
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds (hjψ _))).comp _ (hjd _).contMDiffAt
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hTY)
    exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt).comp _ h1
  have hTinj : InjOn T Y := fun y hy y' hy' h => by
    rw [hTY ⟨y, hy⟩, hTY ⟨y', hy'⟩, mul_right_inj' (mul_ne_zero hr0 hα), sub_left_inj] at h
    exact congrArg Subtype.val (hj.injective (ψ.injOn (hjψ _) (hjψ _) h))
  obtain ⟨τ, hτ, hτs, -, hτT⟩ :=
    Necks.exists_chart_of_injOn Y.isOpen hTd hTinj ⟨y₀, y₀.2⟩
  refine ⟨τ, hτ, hτs, ⟨y₀, mem_range_self _, by rw [hτT, hTY, sub_self, mul_zero]⟩, ?_⟩
  intro v hv hCv
  have hv0 : 0 < ‖v‖ := hr.trans hv.1
  set u : ℂ := (r : ℂ) / v with hu
  have hu1 : 2 * r < ‖u‖ := by
    rw [hu, hnorm, lt_div_iff₀ hv0]
    nlinarith [hv.2]
  have hu2 : ‖u‖ < 1 := by
    rw [hu, hnorm, div_lt_one hv0]
    exact hv.1
  have hu0 : u ≠ 0 := hcm u hu1 hu2.le
  have hvu : v = (r : ℂ) / u := by rw [hu, div_div_cancel₀ hr0]
  have hu16 : u ∈ ball (0 : ℂ) (1 / 16) := by
    rw [mem_ball_zero_iff, hu, hnorm, div_lt_iff₀ hv0]
    nlinarith
  have hKu : K * ‖u‖ ≤ 1 / 2 := by
    rw [hu, hnorm, ← mul_div_assoc, div_le_iff₀ hv0]
    nlinarith
  set gu := G u / α with hgu
  have hle : ‖gu - u‖ ≤ K * ‖u‖ ^ 2 := hg u hu16
  have hn : ‖u‖ / 2 ≤ ‖gu‖ := by
    have := norm_sub_norm_le u gu
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg u]
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hgn : gu ≠ 0 := norm_pos_iff.1 (by linarith)
  have hval : τ (Φ v) = r / gu := by
    rw [hτT, hvu, ← hΦ'v u hu1 hu2.le, hTY, ← hcj 0 u ⟨hu1, hu2⟩, hgu, hG]
    simp only [if_neg hu0]
    change _ * F u = _
    rw [inv_div_left, div_inv_eq_mul]
    ring
  have heq : (r : ℂ) / gu - r / u = r * (u - gu) / (gu * u) := by field_simp
  rw [hval, hvu, heq, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, div_le_iff₀ (by positivity), norm_sub_rev]
  calc r * ‖gu - u‖ ≤ r * (K * ‖u‖ ^ 2) := by gcongr
    _ = 2 * K * r * (‖u‖ / 2 * ‖u‖) := by ring
    _ ≤ (16 + 2 * K) * r * (‖gu‖ * ‖u‖) := by gcongr; linarith

end StableMappingClass.Moduli

/-
Closed curves on the sphere of a ball: bands around them and the sides of a chord on them.
-/
import Canon.Lemmas.SkeinStructure.Guts.BallCharts
import Canon.Lemmas.SkeinStructure.Guts.DiscChords
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Curves on the sphere of a ball

An injective map of an open plane set into the sphere of a ball has an open image.  A closed curve
on that sphere has a band in any neighbourhood of it.  A disc of the sphere that the curve meets
in a chord has the two sides of the chord in different parts of the rest of the sphere.

## Main results

* `SkeinStructure.Guts.exists_isOpen_inter_eq_image`: invariance of domain on the sphere.
* `SkeinStructure.Guts.exists_band`: the band.
* `SkeinStructure.Guts.chordMap_mul_pos_of_curve`: the sides of a chord.
-/

open Set Metric Topology Filter BallCut

noncomputable section

namespace SkeinStructure.Guts

/-- An injective map of an open set of the plane into the sphere has an open image. -/
theorem isOpen_image_of_injOn_sphere {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_planeChart (-(f c))
  have hne : f c ≠ -(f c) := ne_neg_of_mem_unit_sphere ℝ _
  have hV : IsOpen (U ∩ f ⁻¹' Φ.source) := hf.isOpen_inter_preimage hU Φ.open_source
  have hs : MapsTo f (U ∩ f ⁻¹' Φ.source) Φ.source := fun z hz => hz.2
  have himg := Complex.isOpen_image_of_continuousOn_of_injOn hV
    (Φ.continuousOn.comp (hf.mono inter_subset_left) hs) (Φ.injOn.comp (hinj.mono inter_subset_left) hs)
  refine mem_nhds_iff.2 ⟨_, ?_, Φ.symm.isOpen_image_of_subset_source himg (by simp [hΦt]),
    ⟨Φ (f c), ⟨c, ⟨hc, hΦ ▸ hne⟩, rfl⟩, Φ.left_inv (hΦ ▸ hne)⟩⟩
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz.1, (Φ.left_inv hz.2).symm⟩

variable {X : Type*} [TopologicalSpace X] {B T : Set X}

/-- An injective map of an open set of the plane into the sphere of a ball has a relatively open
image. -/
theorem exists_isOpen_inter_eq_image (hB : IsBallPair (ℂ × ℝ) B T) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → X} (hf : ContinuousOn f U) (hinj : InjOn f U) (hm : MapsTo f U (B ∩ T)) :
    ∃ W, IsOpen W ∧ W ∩ (B ∩ T) = f '' U := by
  obtain ⟨ι, hι, hιr⟩ := exists_sphereParam hB
  have hval : ∀ q : range ι, ι (hι.toHomeomorph.symm q) = q := fun q =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply q)
  classical
  obtain ⟨o⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨hemispherePoint 1 (by norm_num) ⟨0, by simp⟩⟩
  let g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    if hz : z ∈ U then hι.toHomeomorph.symm ⟨f z, hιr ▸ hm hz⟩ else o
  have hg : ∀ z ∈ U, ι (g z) = f z := fun z hz => by simp only [g, dif_pos hz, hval]
  have hgc : ContinuousOn g U := by
    rw [hι.isInducing.continuousOn_iff]
    exact hf.congr hg
  have hgi : InjOn g U := fun z hz w hw h => hinj hz hw (by rw [← hg z hz, h, hg w hw])
  obtain ⟨W, hW, hWg⟩ := hι.isInducing.isOpen_iff.1 (isOpen_image_of_injOn_sphere hU hgc hgi)
  refine ⟨W, hW, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx, hxT⟩
    obtain ⟨q, rfl⟩ : x ∈ range ι := hιr ▸ hxT
    obtain ⟨z, hz, rfl⟩ : q ∈ g '' U := hWg ▸ hx
    exact ⟨z, hz, (hg z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    have : g z ∈ ι ⁻¹' W := hWg.symm ▸ mem_image_of_mem g hz
    exact ⟨hg z hz ▸ this, hm hz⟩

/-- A closed curve does not fill the sphere of a ball. -/
theorem exists_notMem_range_curve (hB : IsBallPair (ℂ × ℝ) B T) {γ : Circle → X}
    (hγ : Continuous γ) (hinj : Function.Injective γ) (hγm : ∀ u, γ u ∈ B ∩ T) :
    ∃ o ∈ B ∩ T, o ∉ range γ := by
  by_contra! hall
  obtain ⟨ι, hι, hιr⟩ := exists_sphereParam hB
  let γ' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u =>
    hι.toHomeomorph.symm ⟨γ u, hιr ▸ hγm u⟩
  have hιγ : ∀ u, ι (γ' u) = γ u := fun u =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply _)
  have hc : Continuous γ' := hι.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _)
  have hb : Function.Bijective γ' := by
    refine ⟨fun u v h => hinj (by rw [← hιγ, h, hιγ]), fun q => ?_⟩
    obtain ⟨u, hu⟩ := hall (ι q) (hιr ▸ mem_range_self q)
    exact ⟨u, hι.injective (by rw [hιγ, hu])⟩
  let e : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ' hb)
  classical
  let f : ℂ → ℂ := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then (e.symm (hemispherePoint 1 (by norm_num) ⟨z, hz⟩) : ℂ)
    else 0
  have hfc : ContinuousOn f (ball 0 1) := by
    refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_hemispherePoint 1 (by norm_num)))).congr fun z => ?_
    show _ = f z
    simp only [f, dif_pos z.2]
    rfl
  have hfi : InjOn f (ball 0 1) := fun z hz w hw h => by
    simp only [f, dif_pos (ball_subset_closedBall hz), dif_pos (ball_subset_closedBall hw)] at h
    exact congrArg Subtype.val
      (injective_hemispherePoint 1 (by norm_num) (e.symm.injective (Subtype.ext h)))
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball hfc hfi
  have hsub : f '' ball 0 1 ⊆ sphere 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    simp only [f, dif_pos (ball_subset_closedBall hz), Circle.norm_coe]
  have hne : (f '' ball 0 1).Nonempty := (nonempty_ball.2 one_pos).image f
  obtain ⟨w, hw⟩ := hne
  have : w ∈ interior (sphere (0 : ℂ) 1) := interior_mono hsub (hopen.interior_eq.symm ▸ hw)
  rw [interior_sphere _ one_ne_zero] at this
  exact this

/-- The rim point of the closed disc at the radius `r`. -/
theorem smul_mem_closedBall (z : ℂ) (hz : ‖z‖ ≤ 1) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    r • z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_one₀ h1 (norm_nonneg z) hz

/-- A closed curve on the sphere of a ball is the middle of a band in any neighbourhood. -/
theorem exists_band (hB : IsBallPair (ℂ × ℝ) B T) {γ : Circle → X} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hγm : ∀ u, γ u ∈ B ∩ T) {W : Set X} (hW : IsOpen W)
    (hγW : range γ ⊆ W) :
    ∃ β : ℂ × ℝ → X, ContinuousOn β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) ∧
      InjOn β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) ∧
      MapsTo β (sphere 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) (B ∩ T ∩ W) ∧
      ∀ u : Circle, β (u, 0) = γ u := by
  obtain ⟨o, ho, hoγ⟩ := exists_notMem_range_curve hB hγ hinj hγm
  obtain ⟨f, hfc, hfi, hfm, hfb, -⟩ := exists_cap_of_ball hB hγ hinj hγm ho hoγ
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  have hin : ∀ z ∈ ball (0 : ℂ) 1, f z ∉ range γ := by
    rintro z hz ⟨u, hu⟩
    have := hfi (hcirc u) (ball_subset_closedBall hz) (by rw [hfb, hu])
    simp [← this, Circle.norm_coe] at hz
  obtain ⟨g, hgc, hgi, hgm, hgb, hgC⟩ := exists_cap_of_ball hB hγ hinj hγm (hfm h0)
    (hin 0 (mem_ball_self one_pos))
  have hsep : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, f w = g z →
      z = w ∧ ‖w‖ = 1 := by
    intro z hz w hw h
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
    · refine absurd ⟨w, mem_ball_zero_iff.2 hlt, h⟩ (hgC (f '' ball 0 1) ?_ ?_ ?_ ?_ z hz)
      · exact image_subset_iff.2 fun v hv => hfm (ball_subset_closedBall hv)
      · exact (convex_ball 0 1).isPreconnected.image f (hfc.mono ball_subset_closedBall)
      · exact mem_image_of_mem f (mem_ball_self one_pos)
      · rw [disjoint_left]
        rintro _ ⟨v, hv, rfl⟩ hγv
        exact hin v hv hγv
    · obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 heq⟩, rfl⟩
      rw [hfb, ← hgb] at h
      exact ⟨(hgi (hcirc u) hz h).symm, heq⟩
  -- the two collars at one radius
  have hG : ∀ φ : ℂ → X, ContinuousOn φ (closedBall 0 1) →
      Continuous fun p : ℝ × Circle => φ ((max 0 (1 - |p.1|)) • (p.2 : ℂ)) := by
    intro φ hφ
    refine hφ.comp_continuous (by fun_prop) fun p => smul_mem_closedBall _ (Circle.norm_coe _).le ?_ ?_
    · exact le_max_left _ _
    · exact max_le zero_le_one (by linarith [abs_nonneg p.1])
  have hev : ∀ φ : ℂ → X, ContinuousOn φ (closedBall 0 1) → (∀ u : Circle, φ u = γ u) →
      ∀ᶠ t : ℝ in 𝓝 0, ∀ u : Circle, φ ((max 0 (1 - |t|)) • (u : ℂ)) ∈ W := by
    intro φ hφ hb
    have h := (isCompact_univ (X := Circle)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun t u => φ ((max 0 (1 - |t|)) • (u : ℂ)) ∈ W) fun u _ =>
      (hG φ hφ).continuousAt.preimage_mem_nhds (hW.mem_nhds (by
        simpa [hb] using hγW (mem_range_self u)))
    simpa using h
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 ((hev f hfc hfb).and (hev g hgc hgb))
  set δ : ℝ := min r 1
  have hδ : 0 < δ := lt_min hr one_pos
  have hδr : δ ≤ r := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let β : ℂ × ℝ → X := fun p =>
    if 0 ≤ p.2 then f ((1 - δ * p.2) • p.1) else g ((1 + δ * p.2) • p.1)
  set R := sphere (0 : ℂ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hbd : ∀ p ∈ R, ‖p.1‖ = 1 ∧ -(1 / 2) ≤ δ * p.2 ∧ δ * p.2 ≤ 1 / 2 ∧ |δ * p.2| < r := by
    rintro ⟨z, t⟩ ⟨hz, ht0, ht1⟩
    refine ⟨mem_sphere_zero_iff_norm.1 hz, by nlinarith, by nlinarith, ?_⟩
    rw [abs_mul, abs_of_pos hδ]
    have : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, ht1⟩
    nlinarith
  have hpm : ∀ p ∈ R, (1 - δ * p.2) • p.1 ∈ closedBall (0 : ℂ) 1 ↔ (1 - δ * p.2 : ℝ) ≤ 1 := by
    intro p hp
    obtain ⟨hz, h1, h2, -⟩ := hbd p hp
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, hz, mul_one,
      abs_of_nonneg (by linarith)]
  refine ⟨β, ?_, ?_, ?_, fun u => by simp [β, hfb]⟩
  · have hR : R = R ∩ {p | 0 ≤ p.2} ∪ R ∩ {p | p.2 ≤ 0} := by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      exact fun p _ => le_total 0 p.2
    have hcl : IsClosed R := isClosed_sphere.prod isClosed_Icc
    rw [hR]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hcl.inter (isClosed_le continuous_const continuous_snd))
      (hcl.inter (isClosed_le continuous_snd continuous_const))
    · refine (hfc.comp (by fun_prop : ContinuousOn (fun p : ℂ × ℝ => (1 - δ * p.2) • p.1) _)
        fun p hp => (hpm p hp.1).2 (by nlinarith [show 0 ≤ p.2 from hp.2])).congr
          fun p hp => by simp [β, show 0 ≤ p.2 from hp.2]
    · refine (hgc.comp (by fun_prop : ContinuousOn (fun p : ℂ × ℝ => (1 + δ * p.2) • p.1) _)
        fun p hp => smul_mem_closedBall _ (hbd p hp.1).1.le ?_ ?_).congr fun p hp => ?_
      · linarith [(hbd p hp.1).2.1]
      · nlinarith [show p.2 ≤ 0 from hp.2]
      · rcases (show p.2 ≤ 0 from hp.2).lt_or_eq with h | h
        · simp [β, h.not_ge]
        · obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = p.1 := ⟨⟨p.1, hp.1.1⟩, rfl⟩
          simp [β, h, ← hu, hfb, hgb]
  · have hfm' : ∀ p ∈ R, 0 ≤ p.2 → (1 - δ * p.2) • p.1 ∈ closedBall (0 : ℂ) 1 := fun p hp h =>
      (hpm p hp).2 (by nlinarith)
    have hgm' : ∀ p ∈ R, p.2 < 0 → (1 + δ * p.2) • p.1 ∈ closedBall (0 : ℂ) 1 := fun p hp h =>
      smul_mem_closedBall _ (hbd p hp).1.le (by linarith [(hbd p hp).2.1]) (by nlinarith)
    have hrad : ∀ {a b : ℝ} {z w : ℂ}, 0 < a → 0 < b → ‖z‖ = 1 → ‖w‖ = 1 → a • z = b • w →
        a = b ∧ z = w := by
      intro a b z w ha hb' hz hw h
      have hn := congrArg norm h
      rw [norm_smul, norm_smul, hz, hw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha, abs_of_pos hb'] at hn
      subst hn
      exact ⟨rfl, smul_right_injective ℂ ha.ne' h⟩
    have hmix : ∀ p ∈ R, ∀ q ∈ R, 0 ≤ p.2 → q.2 < 0 →
        f ((1 - δ * p.2) • p.1) ≠ g ((1 + δ * q.2) • q.1) := by
      intro p hp q hq h h' he
      obtain ⟨e1, e2⟩ := hsep _ (hgm' q hq h') _ (hfm' p hp h) he
      rw [← e1, norm_smul, (hbd q hq).1, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [(hbd q hq).2.1])] at e2
      nlinarith
    intro p hp q hq h
    rcases le_or_gt 0 p.2 with h1 | h1 <;> rcases le_or_gt 0 q.2 with h2 | h2 <;>
      [simp only [β, if_pos h1, if_pos h2] at h;
       simp only [β, if_pos h1, if_neg h2.not_ge] at h;
       simp only [β, if_neg h1.not_ge, if_pos h2] at h;
       simp only [β, if_neg h1.not_ge, if_neg h2.not_ge] at h]
    · obtain ⟨e, e'⟩ := hrad (by linarith [(hbd p hp).2.2.1]) (by linarith [(hbd q hq).2.2.1])
        (hbd p hp).1 (hbd q hq).1 (hfi (hfm' p hp h1) (hfm' q hq h2) h)
      exact Prod.ext e' (mul_left_cancel₀ hδ.ne' (by linarith))
    · exact absurd h (hmix p hp q hq h1 h2)
    · exact absurd h.symm (hmix q hq p hp h2 h1)
    · obtain ⟨e, e'⟩ := hrad (by linarith [(hbd p hp).2.1]) (by linarith [(hbd q hq).2.1])
        (hbd p hp).1 (hbd q hq).1 (hgi (hgm' p hp h1) (hgm' q hq h2) h)
      exact Prod.ext e' (mul_left_cancel₀ hδ.ne' (by linarith))
  · intro p hp
    obtain ⟨hz, h1, h2, h3⟩ := hbd p hp
    obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = p.1 := ⟨⟨p.1, hp.1⟩, rfl⟩
    have hWp := hr' (by simpa [dist_eq_norm] using h3 : dist (δ * p.2) 0 < r)
    rcases le_or_gt 0 p.2 with h | h
    · have hd : 0 ≤ δ * p.2 := by positivity
      simp only [β, if_pos h, ← hu]
      refine ⟨hfm (hu.symm ▸ (hpm p hp).2 (by linarith)), ?_⟩
      have := hWp.1 u
      rwa [abs_of_nonneg hd, max_eq_right (by linarith)] at this
    · have hd : δ * p.2 < 0 := by nlinarith
      simp only [β, if_neg h.not_ge, ← hu]
      refine ⟨hgm (smul_mem_closedBall _ (Circle.norm_coe _).le (by linarith) (by linarith)), ?_⟩
      have := hWp.2 u
      rwa [abs_of_neg hd, sub_neg_eq_add, max_eq_right (by linarith)] at this

/-- **The sides of a chord on a curve.**  Where a closed curve on the sphere of a ball meets a
disc of that sphere in the chord from `p` to `q`, a connected set off the curve meets the disc on
one side of the chord only. -/
theorem chordMap_mul_pos_of_curve (hB : IsBallPair (ℂ × ℝ) B T) {φ : ℂ → X}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hφi : InjOn φ (closedBall 0 1))
    (hφm : MapsTo φ (closedBall 0 1) (B ∩ T)) {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : p ≠ q) {γ : Circle → X} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hγm : ∀ u, γ u ∈ B ∩ T)
    (hchord : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ range γ ↔ chordMap p q z = 0)
    {C : Set X} (hC : IsPreconnected C) (hCm : C ⊆ B ∩ T) (hCγ : Disjoint C (range γ))
    {a b : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) (hb : b ∈ closedBall (0 : ℂ) 1) (haC : φ a ∈ C)
    (hbC : φ b ∈ C) : 0 < chordMap p q a * chordMap p q b := by
  have hne : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → φ z ∈ C → chordMap p q z ≠ 0 := fun hz hzC h =>
    disjoint_left.1 hCγ hzC ((hchord _ hz).2 h)
  by_contra hle
  wlog hpos : 0 < chordMap p q a generalizing a b
  · refine this hb ha hbC haC (by rwa [mul_comm]) ?_
    rcases (hne hb hbC).lt_or_gt with h | h
    · exact absurd (mul_pos_of_neg_of_neg ((not_lt.1 hpos).lt_of_ne (hne ha haC)) h) hle
    · exact h
  have hneg : chordMap p q b < 0 := by
    rcases (hne hb hbC).lt_or_gt with h | h
    · exact h
    · exact absurd (mul_pos hpos h) hle
  -- the two halves of the disc and `C` make a connected set off the curve
  set Hp := φ '' {z ∈ closedBall (0 : ℂ) 1 | 0 < chordMap p q z}
  set Hm := φ '' {z ∈ closedBall (0 : ℂ) 1 | chordMap p q z < 0}
  have hcp : IsPreconnected Hp :=
    ((convex_closedBall (0 : ℂ) 1).inter ((convex_Ioi 0).affine_preimage (chordMap p q))
      ).isPreconnected.image φ (hφ.mono inter_subset_left)
  have hcm : IsPreconnected Hm :=
    ((convex_closedBall (0 : ℂ) 1).inter ((convex_Iio 0).affine_preimage (chordMap p q))
      ).isPreconnected.image φ (hφ.mono inter_subset_left)
  have hC' : IsPreconnected (Hp ∪ C ∪ Hm) :=
    (hcp.union (φ a) (⟨a, ⟨ha, hpos⟩, rfl⟩ : φ a ∈ Hp) haC hC).union (φ b) (Or.inr hbC)
      (⟨b, ⟨hb, hneg⟩, rfl⟩ : φ b ∈ Hm) hcm
  have hsub : Hp ∪ C ∪ Hm ⊆ B ∩ T := by
    rintro x ((⟨z, hz, rfl⟩ | hx) | ⟨z, hz, rfl⟩)
    exacts [hφm hz.1, hCm hx, hφm hz.1]
  have hd : Disjoint (Hp ∪ C ∪ Hm) (range γ) := by
    rw [disjoint_left]
    rintro x ((⟨z, hz, rfl⟩ | hx) | ⟨z, hz, rfl⟩) hxγ
    · exact hz.2.ne' ((hchord z hz.1).1 hxγ)
    · exact disjoint_left.1 hCγ hx hxγ
    · exact hz.2.ne ((hchord z hz.1).1 hxγ)
  obtain ⟨f, hfc, hfi, hfm, hfb, hfC⟩ := exists_cap_of_ball hB hγ hinj hγm (hCm haC)
    fun h => disjoint_left.1 hCγ haC h
  -- the middle of the chord has points of the cap near it
  have hM : midpoint ℝ p q ∈ ball (0 : ℂ) 1 :=
    (interior_closedBall (0 : ℂ) one_ne_zero).subset
      ((strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset
        (mem_closedBall_zero_iff.2 hp.le) (mem_closedBall_zero_iff.2 hq.le) hpq
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add, one_div]⟩)
  have hM0 : chordMap p q (midpoint ℝ p q) = 0 :=
    ((setOf_chordMap_eq_zero hp hq hpq).symm ▸ midpoint_mem_segment p q :
      midpoint ℝ p q ∈ closedBall (0 : ℂ) 1 ∩ {z | chordMap p q z = 0}).2
  obtain ⟨u, hu⟩ := (hchord _ (ball_subset_closedBall hM)).2 hM0
  obtain ⟨W, hW, hWφ⟩ := exists_isOpen_inter_eq_image hB isOpen_ball
    (hφ.mono ball_subset_closedBall) (hφi.mono ball_subset_closedBall)
    (hφm.mono_left ball_subset_closedBall)
  have hMW : γ u ∈ W := (hWφ.symm ▸ mem_image_of_mem φ hM : φ (midpoint ℝ p q) ∈ W ∩ (B ∩ T)).1
    |> (hu ▸ ·)
  have hray : Continuous fun r : ℝ => f ((max 0 (1 - |r|)) • (u : ℂ)) :=
    hfc.comp_continuous (by fun_prop) fun r =>
      smul_mem_closedBall _ (Circle.norm_coe _).le (le_max_left _ _) (max_le zero_le_one
        (by linarith [abs_nonneg r]))
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hray.continuousAt.preimage_mem_nhds
    (hW.mem_nhds (show f ((max 0 (1 - |(0 : ℝ)|)) • (u : ℂ)) ∈ W by simpa [hfb] using hMW)))
  obtain ⟨r, hr0, hr1⟩ := exists_between (lt_min hε one_pos)
  have hrε := hr1.trans_le (min_le_left _ _)
  have hr1' := hr1.trans_le (min_le_right _ _)
  have hmem := hεW (show r ∈ ball (0 : ℝ) ε by simp [abs_of_pos hr0, hrε])
  simp only [mem_preimage, abs_of_pos hr0, max_eq_right (sub_nonneg.2 hr1'.le)] at hmem
  have hz : (1 - r) • (u : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    smul_mem_closedBall _ (Circle.norm_coe _).le (by linarith) (by linarith)
  obtain ⟨w, hw, hwf⟩ : f ((1 - r) • (u : ℂ)) ∈ φ '' ball 0 1 := hWφ ▸ ⟨hmem, hfm hz⟩
  refine hfC _ hsub hC' (Or.inl (Or.inr haC)) hd _ hz (hwf ▸ ?_)
  rcases lt_trichotomy (chordMap p q w) 0 with h | h | h
  · exact Or.inr ⟨w, ⟨ball_subset_closedBall hw, h⟩, rfl⟩
  · obtain ⟨v, hv⟩ := (hchord w (ball_subset_closedBall hw)).2 h
    have he := hfi (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le : (v : ℂ) ∈ closedBall (0 : ℂ) 1) hz (by rw [hfb, hv, hwf])
    have hn := congrArg norm he
    rw [Circle.norm_coe, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at hn
    linarith
  · exact Or.inl (Or.inl ⟨w, ⟨ball_subset_closedBall hw, h⟩, rfl⟩)

end SkeinStructure.Guts

end

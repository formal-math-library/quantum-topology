import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition

/-!
# The sum of the indices of a section

Two sections whose indices agree at the exceptional points of a compact space of fibres have one
sum of indices over the regular part: near the exceptional points the second is changed to agree
with the first, and then disc after disc, each change leaving the winding around a larger disc,
hence the sum of the indices inside, as it was.

* `Manifold3.SeifertFibration.sectionIndex`: the index as a function of the point.
* `Manifold3.SeifertFibration.sectionIndex_neg`: it changes its sign with the orientation.
* `Manifold3.SeifertFibration.finsum_sectionIndex_eq`: invariance of the sum.
-/

open Set Filter Topology Metric
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {s s' : Quotient S.fibres → M} {F F' : Set (Quotient S.fibres)} {φ : ℂ × Circle → M}
  {j : ℂ → Quotient S.fibres}

/-- Every point of the space of fibres is the centre of a chart under a positive tube. -/
theorem SeifertFibration.exists_positive_chart (o : Manifold.Orientation (𝓡 3) M)
    (S : SeifertFibration M) (b : Quotient S.fibres) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (j : ℂ → Quotient S.fibres),
      S.IsTubeChart p q φ j ∧ IsPositiveAt o φ (0, 1) ∧ j 0 = b := by
  obtain ⟨p, q, φ, c, hφ, hc, hcφ, -, -, rfl⟩ :=
    S.exists_tube_chart TopManifold.boundary_eq_empty_of_chartedSpace b Filter.univ_mem
  rcases IsPositiveAt.or_conj (o := o) hφ.isOpenEmbedding (0, 1) with hpos | hpos
  · exact ⟨p, q, φ, c, ⟨hφ, hc, hcφ⟩, hpos, rfl⟩
  · refine ⟨-p, q, _, fun v => c (starRingEnd ℂ v), ⟨hφ.conj,
      hc.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding, fun a => ?_⟩,
      by simpa using hpos, by simp⟩
    have h := tubeProj_conj (p := -p) (q := q) a
    rw [neg_neg] at h
    rw [← hcφ, h]

/-- A section has an index at every point. -/
theorem SeifertFibration.exists_hasIndex (o : Manifold.Orientation (𝓡 3) M)
    (hs : S.IsSectionOn univ F s) (b : Quotient S.fibres) : ∃ d, S.HasIndex o s b d := by
  obtain ⟨p, q, φ, j, h, hpos, rfl⟩ := S.exists_positive_chart o b
  obtain ⟨δ, c, -, -, -, -, hd⟩ := h.exists_hasIndex hpos hs univ_mem
  exact ⟨_, hd⟩

open scoped Classical in
/-- The index of a section at a point, zero where it has none. -/
noncomputable def SeifertFibration.sectionIndex (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) (s : Quotient S.fibres → M) (b : Quotient S.fibres) : ℤ :=
  if h : ∃ d, S.HasIndex o s b d then h.choose else 0

/-- The index as a function is the index. -/
theorem SeifertFibration.HasIndex.sectionIndex_eq {b : Quotient S.fibres} {d : ℤ}
    (h : S.HasIndex o s b d) : S.sectionIndex o s b = d := by
  have h' : ∃ d, S.HasIndex o s b d := ⟨d, h⟩
  rw [sectionIndex, dif_pos h']
  exact h'.choose_spec.unique h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- A tube with the direction of its circle reversed has type `(-p, q)` and lies over the same
chart. -/
theorem SeifertFibration.IsTubeChart.inv {p : ℤ} {q : ℕ} (h : S.IsTubeChart p q φ j) :
    S.IsTubeChart (-p) q (φ ∘ invTorus) j := by
  refine ⟨⟨h.isTube.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap
    (Homeomorph.inv Circle).isOpenEmbedding), h.isTube.isCoprime.neg_left, h.isTube.ne_zero,
    fun a x => ?_⟩, h.isOpenEmbedding, fun a => ?_⟩
  · have key : ∀ θ, invTorus (tubeAct (-p) q θ a) = tubeAct p q θ⁻¹ (invTorus a) := fun θ => by
      simp [invTorus, tubeAct, mul_comm]
    simp only [Function.comp_apply, h.isTube.rel_iff, key]
    exact ⟨fun ⟨θ, e⟩ => ⟨θ⁻¹, by rwa [inv_inv]⟩, fun ⟨θ, e⟩ => ⟨θ⁻¹, e⟩⟩
  · rw [Function.comp_apply, ← h.fibreMk_eq]
    simp [invTorus, tubeProj]

/-- The index changes its sign with the orientation. -/
theorem SeifertFibration.HasIndex.neg {b : Quotient S.fibres} {d : ℤ} (h : S.HasIndex o s b d) :
    S.HasIndex (-o) s b (-d) := by
  obtain ⟨p, q, φ, j, δ, c, hφ, hpos, rfl, hδ, hc, hcs, rfl⟩ := h
  refine ⟨-p, q, φ ∘ invTorus, j, δ, fun v => invTorus (c v), hφ.inv, ?_, rfl, hδ,
    hc.fst.prodMk hc.snd.inv, fun v hv => ⟨?_, ?_⟩, ?_⟩
  · rw [isPositiveAt_neg_iff_inv]
    simpa [invTorus, Function.comp_def] using hpos
  · exact (show tubeProj (-p) q (invTorus (c v)) = tubeProj p q (c v) by
      simp [tubeProj, invTorus]).trans (hcs v hv).1
  · simpa [invTorus] using (hcs v hv).2
  · have hc' : ContinuousOn (fun v => (c v).2) (sphere 0 δ) := hc.snd.mono fun v hv =>
      ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hδ.ne'⟩
    have := Circle.winding_mul_zpow (g := fun _ => (1 : Circle)) hδ.le continuousOn_const hc' (-1)
    simpa [invTorus, Circle.winding_eq_zero hδ.le continuousOn_const] using this

/-- The index as a function changes its sign with the orientation. -/
theorem SeifertFibration.sectionIndex_neg (hs : S.IsSectionOn univ F s) (b : Quotient S.fibres) :
    S.sectionIndex (-o) s b = -S.sectionIndex o s b := by
  obtain ⟨d, hd⟩ := exists_hasIndex o hs b
  rw [hd.sectionIndex_eq, hd.neg.sectionIndex_eq]

/-- The index function depends only on the section near the point. -/
theorem SeifertFibration.sectionIndex_congr (hs : S.IsSectionOn univ F s) {b : Quotient S.fibres}
    (h : s' =ᶠ[𝓝[≠] b] s) : S.sectionIndex o s' b = S.sectionIndex o s b := by
  obtain ⟨d, hd⟩ := exists_hasIndex o hs b
  rw [hd.sectionIndex_eq, (hd.congr h).sectionIndex_eq]

/-- The index vanishes where the section is continuous. -/
theorem SeifertFibration.sectionIndex_eq_zero (hs : S.IsSectionOn univ F s)
    {b : Quotient S.fibres} (hb : b ∉ F) : S.sectionIndex o s b = 0 := by
  obtain ⟨p, q, φ, j, h, hpos, rfl⟩ := S.exists_positive_chart o b
  exact (h.hasIndex_zero hpos hs univ_mem hb).sectionIndex_eq

/-- The index is not zero at finitely many points only. -/
theorem SeifertFibration.support_sectionIndex_subset (hs : S.IsSectionOn univ F s) :
    Function.support (S.sectionIndex o s) ⊆ F := fun _ hb => by
  by_contra h
  exact hb (sectionIndex_eq_zero hs h)

/-- Every regular point is the centre of a positive disc of regular fibres. -/
theorem SeifertFibration.exists_isRegularDisc_isPositiveAt (o : Manifold.Orientation (𝓡 3) M)
    {b : Quotient S.fibres} (hb : b ∈ S.regularPart) :
    ∃ φ j, S.IsRegularDisc φ j ∧ j 0 = b ∧ ∀ a, IsPositiveAt o φ a := by
  obtain ⟨φ, j, h, hj0, -⟩ := S.exists_isRegularDisc hb (univ_mem (f := 𝓝 b))
  rcases IsPositiveAt.or_conj (o := o) h.isTube.isOpenEmbedding (0, 1) with hpos | hpos
  · exact ⟨φ, j, h, hj0, h.isTube.isPositiveAt_of_isPositiveAt hpos⟩
  · refine ⟨_, fun v => j (starRingEnd ℂ v), ⟨by simpa using h.isTube.conj,
      h.isOpenEmbedding.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding,
      fun a => h.fibreMk_eq _⟩, by simpa using hj0,
      h.isTube.conj.isPositiveAt_of_isPositiveAt hpos⟩

/-- In a positive disc of regular fibres the index is the winding of the coordinate. -/
theorem SeifertFibration.IsRegularDisc.exists_winding_eq (h : S.IsRegularDisc φ j)
    (hpos : ∀ a, IsPositiveAt o φ a) (hs : S.IsSectionOn univ F s) {g : ℂ → Circle}
    (hgc : ContinuousOn g (j ⁻¹' (univ \ F))) (hg : ∀ v ∈ j ⁻¹' (univ \ F), φ (v, g v) = s (j v))
    (v₀ : ℂ) :
    ∃ δ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → Circle.winding g v₀ r = S.sectionIndex o s (j v₀) := by
  let T : ℂ ≃ₜ ℂ := Homeomorph.addLeft v₀
  have h' : S.IsTubeChart 0 1 (φ ∘ Prod.map T id) (j ∘ T) :=
    ⟨⟨h.isTube.isOpenEmbedding.comp (T.isOpenEmbedding.prodMap IsOpenEmbedding.id),
      h.isTube.isCoprime, one_ne_zero, fun a x => by simp [h.isTube.rel_iff, tubeAct, Prod.map]⟩,
      h.isOpenEmbedding.comp T.isOpenEmbedding, fun a => by
        simp [tubeProj, h.fibreMk_eq, Prod.map]⟩
  have hpos' : IsPositiveAt o (φ ∘ Prod.map T id) (0, 1) := by
    refine (hpos (v₀, 1)).of_coverMap_eq fun x => ?_
    simp [coverMap, T, Prod.map]
  obtain ⟨δ, c, hδ, hsub, hc, hcs, hd⟩ := h'.exists_hasIndex hpos' hs univ_mem
  have hval : ∀ v ∈ (j ∘ T) ⁻¹' (univ \ F), (c v).2 = g (v₀ + v) := fun v hv => by
    obtain ⟨h1, h2⟩ := hcs v hv
    have h1' : (c v).1 = v := by simpa [tubeProj] using h1
    exact congrArg Prod.snd (h.isTube.isOpenEmbedding.injective (a₁ := (v₀ + (c v).1, (c v).2))
      (a₂ := (v₀ + v, g (v₀ + v))) (h2.trans (hg (v₀ + v) hv).symm))
  refine ⟨δ, hδ, fun r hr hrδ => ?_⟩
  have hj0 : (j ∘ T) 0 = j v₀ := by simp [T]
  rw [← hj0, hd.sectionIndex_eq, ← winding_snd_eq hr hrδ (hc.mono hsub)]
  have hmem : ∀ v ∈ sphere (0 : ℂ) r, v ∈ (j ∘ T) ⁻¹' (univ \ F) := fun v hv =>
    hsub ⟨(sphere_subset_closedBall.trans (closedBall_subset_closedBall hrδ)) hv,
      ne_of_mem_sphere hv hr.ne'⟩
  have hgs : ContinuousOn g (sphere v₀ r) := hgc.mono fun v hv => by
    have h1 := hmem (v - v₀) (by rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]; exact hv)
    simpa [T] using h1
  rw [Circle.winding_eq_degree hr.le hgs,
    Circle.winding_eq_degree hr.le ((hc.mono hmem).snd)]
  congr 1
  ext1 u
  have := hval _ (hmem (0 + r * u) (Circle.add_mul_mem_sphere hr.le u))
  simp only [ContinuousMap.coe_mk, zero_add] at this ⊢
  exact this.symm

/-- The winding on the boundary of a positive disc is the sum of the indices inside. -/
theorem SeifertFibration.IsRegularDisc.winding_eq_finsum (h : S.IsRegularDisc φ j)
    (hpos : ∀ a, IsPositiveAt o φ a) (hs : S.IsSectionOn univ F s) {g : ℂ → Circle}
    (hgc : ContinuousOn g (j ⁻¹' (univ \ F))) (hg : ∀ v ∈ j ⁻¹' (univ \ F), φ (v, g v) = s (j v))
    {R : ℝ} (hR : 0 ≤ R) (hRF : ∀ v ∈ sphere 0 R, j v ∉ F) :
    Circle.winding g 0 R = ∑ᶠ b ∈ j '' ball 0 R, S.sectionIndex o s b := by
  classical
  have hfin : (j ⁻¹' F ∩ ball 0 R).Finite :=
    (hs.finite.preimage h.isOpenEmbedding.injective.injOn).subset inter_subset_left
  choose δ hδ hδw using fun v₀ => h.exists_winding_eq hpos hs hgc hg v₀
  have hsep : ∀ p ∈ hfin.toFinset, ∃ ρ, 0 < ρ ∧ ρ ≤ δ p ∧ closedBall p ρ ⊆ ball 0 R ∧
      ∀ p' ∈ hfin.toFinset, p' ∈ closedBall p ρ → p' = p := by
    intro p hp
    obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
      (isOpen_ball.mem_nhds (hfin.mem_toFinset.1 hp).2)
      ((hfin.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds fun hp' => hp'.2 rfl))
    refine ⟨min ρ (δ p), lt_min hρ (hδ p), min_le_right _ _, fun x hx =>
      (hρs (closedBall_subset_closedBall (min_le_left _ _) hx)).1, fun p' hp' hp'' => ?_⟩
    by_contra hne
    exact (hρs (closedBall_subset_closedBall (min_le_left _ _) hp'')).2
      ⟨hfin.mem_toFinset.1 hp', hne⟩
  choose! ρ hρ hρδ hρR hρF using hsep
  rw [Circle.winding_eq_sum hfin.toFinset hR (hgc.mono ?_) hρ hρR hρF]
  · rw [finsum_mem_eq_sum_of_subset (t := hfin.toFinset.image j) _ ?_ ?_,
      Finset.sum_image h.isOpenEmbedding.injective.injOn]
    · exact Finset.sum_congr rfl fun p hp => hδw p (ρ p) (hρ p hp) (hρδ p hp)
    · rintro _ ⟨⟨v, hv, rfl⟩, hb⟩
      simp only [Finset.coe_image, mem_image, Finite.coe_toFinset]
      exact ⟨v, ⟨support_sectionIndex_subset hs hb, hv⟩, rfl⟩
    · simp only [Finset.coe_image, image_subset_iff, Finite.coe_toFinset]
      exact fun v hv => mem_image_of_mem j hv.2
  · rintro v ⟨hv, hvF⟩
    refine ⟨trivial, fun hF => ?_⟩
    rcases (mem_closedBall.1 hv).lt_or_eq with hlt | heq
    · exact hvF (hfin.mem_toFinset.2 ⟨hF, mem_ball.2 hlt⟩)
    · exact hRF v (mem_sphere.2 heq) hF

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- Where two sections agree on a punctured neighbourhood and are continuous they are equal. -/
theorem SeifertFibration.eq_of_eventuallyEq [T2Space M] (hj : IsOpenEmbedding j)
    (hs : S.IsSectionOn univ F s) (hs' : S.IsSectionOn univ F' s') {v : ℂ}
    (hv : j v ∉ F ∪ F') (h : s' =ᶠ[𝓝[≠] j v] s) : s' (j v) = s (j v) := by
  have := S.t2Space_fibreSpace
  rw [mem_union, not_or] at hv
  have h1 : ContinuousAt (s ∘ j) v := (hs.continuousOn.continuousAt
    ((isOpen_univ.sdiff hs.finite.isClosed).mem_nhds ⟨trivial, hv.1⟩)).comp
      hj.continuous.continuousAt
  have h2 : ContinuousAt (s' ∘ j) v := (hs'.continuousOn.continuousAt
    ((isOpen_univ.sdiff hs'.finite.isClosed).mem_nhds ⟨trivial, hv.2⟩)).comp
      hj.continuous.continuousAt
  have h3 : (s' ∘ j) =ᶠ[𝓝[≠] v] (s ∘ j) :=
    hj.continuous.continuousWithinAt.tendsto_nhdsWithin (s := {v}ᶜ) (t := {j v}ᶜ)
      (fun w hw h0 => hw (hj.injective h0)) h
  exact tendsto_nhds_unique h2.continuousWithinAt
    ((h1.continuousWithinAt.tendsto).congr' h3.symm)

/-- Inside a positive disc a section is changed to agree with another one, keeping what agreed
and keeping the sum of its indices. -/
theorem SeifertFibration.IsRegularDisc.exists_step [T2Space M] (h : S.IsRegularDisc φ j)
    (hpos : ∀ a, IsPositiveAt o φ a) (hs : S.IsSectionOn univ F s)
    (hs' : S.IsSectionOn univ F' s') {A : Set (Quotient S.fibres)} (hA : IsCompact A)
    [CompactSpace (Quotient S.fibres)]
    (hagree : ∀ b ∈ A, s' =ᶠ[𝓝[≠] b] s) :
    ∃ F'' s'', S.IsSectionOn univ F'' s'' ∧
      (∀ b ∈ A ∪ j '' closedBall 0 1, s'' =ᶠ[𝓝[≠] b] s) ∧
      ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s'' b =
        ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s' b := by
  classical
  have := S.t2Space_fibreSpace
  have hj := h.isOpenEmbedding
  set U := {b | s' =ᶠ[𝓝[≠] b] s}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun b hb => by
    obtain ⟨V, hV, hbV, hVs⟩ := mem_nhdsWithin.1 hb
    refine mem_of_superset (hV.mem_nhds hbV) fun b' hb' => ?_
    rcases eq_or_ne b' b with rfl | hne
    · exact hb
    · exact mem_of_superset (mem_nhdsWithin_of_mem_nhds
        ((hV.sdiff isClosed_singleton).mem_nhds ⟨hb', hne⟩)) fun y hy => hVs ⟨hy.1, hy.2⟩
  obtain ⟨A₂, hA₂, hAA₂, hA₂U⟩ := exists_compact_between hA hU hagree
  obtain ⟨g, hgc, hg⟩ := h.exists_coord hs
  obtain ⟨g', hgc', hg'⟩ := h.exists_coord hs'
  set Fj := j ⁻¹' (F ∪ F')
  have hFj : Fj.Finite := (hs.finite.union hs'.finite).preimage hj.injective.injOn
  have hmem : ∀ v ∉ Fj, v ∈ j ⁻¹' (univ \ F) ∧ v ∈ j ⁻¹' (univ \ F') := fun v hv =>
    ⟨⟨trivial, fun h => hv (Or.inl h)⟩, trivial, fun h => hv (Or.inr h)⟩
  have hgeq : ∀ v ∉ Fj, j v ∈ U → g' v = g v := fun v hv hvU =>
    congrArg Prod.snd (h.isTube.isOpenEmbedding.injective (a₁ := (v, g' v)) (a₂ := (v, g v))
      (((hg' v (hmem v hv).2).trans (eq_of_eventuallyEq hj hs hs' hv hvU)).trans
        (hg v (hmem v hv).1).symm))
  -- the difference, cut off outside the disc of radius `3 / 2`
  let D : ℂ → Circle := fun v => if v ∈ closedBall (0 : ℂ) (3 / 2) then g v * (g' v)⁻¹ else 1
  set W := ball (0 : ℂ) (6 / 5) ∪ j ⁻¹' U ∪ (closedBall (0 : ℂ) (3 / 2))ᶜ
  have hD : ContinuousOn D (W \ Fj) := by
    intro v hv
    refine ContinuousAt.continuousWithinAt ?_
    have hn : Fjᶜ ∈ 𝓝 v := hFj.isClosed.isOpen_compl.mem_nhds hv.2
    have hq : ContinuousAt (fun v => g v * (g' v)⁻¹) v :=
      (hgc.continuousAt (mem_of_superset hn fun w hw => (hmem w hw).1)).mul
        (hgc'.continuousAt (mem_of_superset hn fun w hw => (hmem w hw).2)).inv
    by_cases hv1 : v ∈ ball (0 : ℂ) (3 / 2)
    · exact hq.congr (eventuallyEq_of_mem (isOpen_ball.mem_nhds hv1) fun w hw =>
        (if_pos (ball_subset_closedBall hw)).symm)
    rcases hv.1 with (hv2 | hvU) | hvout
    · exact absurd (ball_subset_ball (by norm_num) hv2) hv1
    · refine continuousAt_const (y := (1 : Circle)) |>.congr ?_
      filter_upwards [hn, (hU.preimage hj.continuous).mem_nhds hvU] with w hw hwU
      simp only [D, hgeq w hw hwU, mul_inv_cancel, ite_self]
    · exact continuousAt_const (y := (1 : Circle)) |>.congr (eventuallyEq_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds hvout) fun w hw => (if_neg hw).symm)
  set Aext := closedBall (0 : ℂ) (11 / 10) ∪ (closedBall 0 2 ∩ j ⁻¹' A₂) ∪
    (closedBall 0 2 \ ball 0 (17 / 10))
  have hAext : IsCompact Aext := ((isCompact_closedBall _ _).union
    ((isCompact_closedBall _ _).inter_right (hA₂.isClosed.preimage hj.continuous))).union
      ((isCompact_closedBall _ _).diff isOpen_ball)
  have hAW : Aext ⊆ W := by
    rintro v ((hv | hv) | hv)
    · exact Or.inl (Or.inl (closedBall_subset_ball (by norm_num) hv))
    · exact Or.inl (Or.inr (hA₂U hv.2))
    · exact Or.inr fun hv' => hv.2 (closedBall_subset_ball (by norm_num) hv')
  obtain ⟨F₀, G, hF₀, hG, hGD, -⟩ := Circle.exists_extension_finite
    ((isOpen_ball.union (hU.preimage hj.continuous)).union isClosed_closedBall.isOpen_compl)
    hFj hD hAext hAW (isCompact_closedBall (0 : ℂ) 2)
  set F₁ := (F₀ ∪ Fj) ∩ closedBall 0 2
  have hF₁ : F₁.Finite := (hF₀.union hFj).subset inter_subset_left
  let g'' : ℂ → Circle := fun v => g' v * G v
  have hnot : ∀ v ∈ ball (0 : ℂ) 2 \ F₁, v ∉ Fj := fun v hv hF =>
    hv.2 ⟨Or.inr hF, ball_subset_closedBall hv.1⟩
  have hg'' : ContinuousOn g'' (ball 0 2 \ F₁) :=
    (hgc'.mono fun v hv => (hmem v (hnot v hv)).2).mul (hG.mono fun v hv =>
      ⟨ball_subset_closedBall hv.1, fun hF => hv.2 ⟨Or.inl hF, ball_subset_closedBall hv.1⟩⟩)
  -- outside the disc of radius `17 / 10` nothing is changed
  have hG1 : ∀ v, v ∈ closedBall (0 : ℂ) 2 → v ∉ ball (0 : ℂ) (17 / 10) → v ∉ Fj → G v = 1 :=
    fun v hv hv' hvF => by
      rw [hGD ⟨Or.inr ⟨hv, hv'⟩, hvF⟩]
      exact if_neg fun h => hv' (closedBall_subset_ball (by norm_num) h)
  set K₀ := j '' closedBall (0 : ℂ) (17 / 10)
  have hK₀ : IsClosed K₀ := ((isCompact_closedBall _ _).image hj.continuous).isClosed
  obtain ⟨s'', hs'', heq, hin⟩ := h.exists_glue hK₀.isOpen_compl (F := F')
    (s := s') ⟨hs'.finite, hs'.continuousOn.mono fun b hb => ⟨trivial, hb.2⟩,
      fun b hb => hs'.fibreMk_eq b ⟨trivial, hb.2⟩⟩ (O := ball 0 2) isOpen_ball hF₁ hg''
    fun v hv hvK => by
      have hv17 : v ∉ ball (0 : ℂ) (17 / 10) := fun hb => hvK.1 ⟨v, ball_subset_closedBall hb, rfl⟩
      simp only [g'', hG1 v (ball_subset_closedBall hv.1) hv17 (hnot v hv), mul_one]
      exact hg' v (hmem v (hnot v hv)).2
  rw [show K₀ᶜ ∪ j '' ball (0 : ℂ) 2 = univ from eq_univ_of_forall fun b => (em (b ∈ K₀)).elim
    (fun hb => Or.inr (image_mono (closedBall_subset_ball (by norm_num)) hb)) Or.inl] at hs''
  have hfar : ∀ b ∉ K₀, s'' =ᶠ[𝓝[≠] b] s' := fun b hb => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hK₀.isOpen_compl.mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds (((hs''.finite.sdiff (t := {b})).isClosed.isOpen_compl).mem_nhds
        fun hb' => hb'.2 rfl), self_mem_nhdsWithin] with y hy hy' hne
    exact heq ⟨hy, fun hF => hy' ⟨hF, hne⟩⟩
  refine ⟨_, s'', hs'', fun b hb => ?_, ?_⟩
  · by_cases hbj : b ∈ j '' ball (0 : ℂ) 2
    · obtain ⟨v, hv, rfl⟩ := hbj
      obtain ⟨N, hN, hvN, hNA, hNU⟩ : ∃ N : Set ℂ, IsOpen N ∧ v ∈ N ∧ N ⊆ Aext ∧
          ∀ w ∈ N, j w ∈ U ∨ w ∈ closedBall (0 : ℂ) (3 / 2) := by
        rcases hb with hb | ⟨w, hw, hwv⟩
        · exact ⟨ball 0 2 ∩ j ⁻¹' interior A₂,
            isOpen_ball.inter (isOpen_interior.preimage hj.continuous), ⟨hv, hAA₂ hb⟩,
            fun w hw => Or.inl (Or.inr ⟨ball_subset_closedBall hw.1,
              show j w ∈ A₂ from interior_subset hw.2⟩),
            fun w hw => Or.inl (hA₂U (interior_subset hw.2))⟩
        · obtain rfl := hj.injective hwv
          exact ⟨ball 0 (11 / 10), isOpen_ball, closedBall_subset_ball (by norm_num) hw,
            fun w hw => Or.inl (Or.inl (ball_subset_closedBall hw)),
            fun w hw => Or.inr (closedBall_subset_closedBall (by norm_num)
              (ball_subset_closedBall hw))⟩
      refine mem_nhdsWithin.2 ⟨j '' ((N ∩ ball 0 2) \ ((F₁ ∪ Fj) \ {v})),
        hj.isOpenMap _ ((hN.inter isOpen_ball).sdiff (hF₁.union hFj).sdiff.isClosed),
        mem_image_of_mem j ⟨⟨hvN, hv⟩, fun h => h.2 rfl⟩, ?_⟩
      rintro _ ⟨⟨w, ⟨⟨hwN, hw2⟩, hwF⟩, rfl⟩, hne⟩
      have hwv : w ≠ v := fun h => hne (by rw [h]; rfl)
      have hwFj : w ∉ Fj := fun h => hwF ⟨Or.inr h, hwv⟩
      show s'' (j w) = s (j w)
      rw [hin w hw2, ← hg w (hmem w hwFj).1]
      congr 2
      simp only [g'', hGD ⟨hNA hwN, hwFj⟩, D]
      split_ifs with hw
      · rw [mul_comm (g w), mul_inv_cancel_left]
      · rw [mul_one, hgeq w hwFj ((hNU w hwN).resolve_right hw)]
    · have hbA : b ∈ A := hb.resolve_right fun hb' =>
        hbj (image_mono (closedBall_subset_ball one_lt_two) hb')
      exact (hfar b fun hK => hbj (image_mono (closedBall_subset_ball (by norm_num)) hK)).trans
        (hagree b hbA)
  · have hT := hs'.finite.union hs''.finite
    obtain ⟨R, ⟨hR1, hR2⟩, hRT⟩ := ((Ioo_infinite (show (17 / 10 : ℝ) < 2 by norm_num)).sdiff
      ((hT.preimage hj.injective.injOn).image fun v => ‖v‖)).nonempty
    have hR0 : 0 ≤ R := by linarith
    have hsph : ∀ v ∈ sphere (0 : ℂ) R, j v ∉ F' ∪ (F' ∪ j '' F₁) := fun v hv hvT =>
      hRT ⟨v, hvT, mem_sphere_zero_iff_norm.1 hv⟩
    obtain ⟨g₂, hgc₂, hg₂⟩ := h.exists_coord hs''
    have hwind : Circle.winding g₂ 0 R = Circle.winding g' 0 R := by
      refine Circle.winding_congr hR0 fun v hv => ?_
      have hv2 : v ∈ ball (0 : ℂ) 2 := sphere_subset_closedBall.trans
        (closedBall_subset_ball hR2) hv
      have hvF : v ∈ j ⁻¹' (univ \ (F' ∪ j '' F₁)) := ⟨trivial, fun h => hsph v hv (Or.inr h)⟩
      have h17 : v ∉ closedBall (0 : ℂ) (17 / 10) := fun h => by
        rw [mem_sphere_zero_iff_norm] at hv
        rw [mem_closedBall_zero_iff, hv] at h
        linarith
      have hK : j v ∉ K₀ := fun ⟨w, hw, hwv⟩ => h17 (hj.injective hwv ▸ hw)
      refine congrArg Prod.snd (h.isTube.isOpenEmbedding.injective (a₁ := (v, g₂ v))
        (a₂ := (v, g' v)) (((hg₂ v hvF).trans (heq ⟨hK, hvF.2⟩)).trans (hg' v ?_).symm))
      exact ⟨trivial, fun h => hsph v hv (Or.inl h)⟩
    rw [h.winding_eq_finsum hpos hs'' hgc₂ hg₂ hR0 fun v hv h => hsph v hv (Or.inr h),
      h.winding_eq_finsum hpos hs' hgc' hg' hR0 fun v hv h => hsph v hv (Or.inl h)] at hwind
    have hfin : ∀ {E : Set (Quotient S.fibres)} {σ : Quotient S.fibres → M},
        S.IsSectionOn univ E σ →
        (S.regularPart ∩ Function.support (S.sectionIndex o σ)).Finite := fun hσ =>
      hσ.finite.subset (inter_subset_right.trans (support_sectionIndex_subset hσ))
    have hsub : j '' ball 0 R ⊆ S.regularPart := (image_subset_range _ _).trans h.range_subset
    rw [← finsum_mem_inter_add_sdiff' (j '' ball 0 R) (hfin hs''),
      ← finsum_mem_inter_add_sdiff' (j '' ball 0 R) (hfin hs'),
      inter_eq_self_of_subset_right hsub, hwind]
    refine congrArg _ (finsum_mem_congr rfl fun b hb =>
      sectionIndex_congr hs' (hfar b fun hK => ?_))
    exact hb.2 (image_mono (closedBall_subset_ball hR1) hK)

/-- A section is changed near finitely many exceptional points, at which its indices are those of
another one, to agree there with that one, keeping all its indices. -/
theorem SeifertFibration.exists_agree [T2Space M] [CompactSpace M]
    (hs : S.IsSectionOn univ F s) (hs' : S.IsSectionOn univ F' s')
    {T : Set (Quotient S.fibres)} (hT : T.Finite) (hTR : ∀ b ∈ T, b ∉ S.regularPart)
    (hidx : ∀ b ∈ T, S.sectionIndex o s b = S.sectionIndex o s' b) :
    ∃ F'' s'', S.IsSectionOn univ F'' s'' ∧ (∀ b ∈ T, s'' =ᶠ[𝓝[≠] b] s) ∧
      ∀ b, S.sectionIndex o s'' b = S.sectionIndex o s' b := by
  have := S.t2Space_fibreSpace
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨F', s', hs', fun b hb => absurd hb (notMem_empty b), fun _ => rfl⟩
  | @insert b T hbT _ ih =>
    obtain ⟨F₂, s₂, hs₂, hagree, hI⟩ := ih (fun y hy => hTR y (mem_insert_of_mem b hy))
      fun y hy => hidx y (mem_insert_of_mem b hy)
    obtain ⟨p, q, ψ, k, h, hpos, rfl⟩ := S.exists_positive_chart o b
    obtain ⟨δ₁, c, hδ₁, hsub₁, hc, hcs, hd⟩ := h.exists_hasIndex hpos hs univ_mem
    obtain ⟨δ₂, c₂, hδ₂, hsub₂, hc₂, hcs₂, hd₂⟩ := h.exists_hasIndex hpos hs₂ univ_mem
    obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ :=
      ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min_le_left _ _, min_le_right _ _⟩
    have hle : ∀ {δ'}, δ ≤ δ' → closedBall (0 : ℂ) δ \ {0} ⊆ closedBall 0 δ' \ {0} := fun h =>
      sdiff_subset_sdiff_left (closedBall_subset_closedBall h)
    have hr : 0 < δ / 3 := by positivity
    obtain ⟨s₃, hs₃, heq, hfar⟩ := S.exists_eqOn_of_winding_eq h hs₂ hr
      (show 2 * (δ / 3) < δ by linarith) (hc.mono ((hle h1).trans hsub₁))
      (hc₂.mono ((hle h2).trans hsub₂)) (fun v hv => hcs v (hsub₁ (hle h1 hv)))
      (fun v hv => hcs₂ v (hsub₂ (hle h2 hv))) (by
        rw [winding_snd_eq hr (by linarith : δ / 3 ≤ δ₁) (hc.mono hsub₁),
          winding_snd_eq hr (by linarith : δ / 3 ≤ δ₂) (hc₂.mono hsub₂), ← hd.sectionIndex_eq,
          ← hd₂.sectionIndex_eq, hI, hidx _ (mem_insert _ _)])
    have hout : IsClosed (k '' closedBall 0 (2 * (δ / 3))) :=
      ((isCompact_closedBall _ _).image h.isOpenEmbedding.continuous).isClosed
    have hoff : ∀ b' ∉ k '' closedBall 0 (2 * (δ / 3)), s₃ =ᶠ[𝓝[≠] b'] s₂ := fun b' hb' =>
      eventuallyEq_of_mem (mem_nhdsWithin_of_mem_nhds (hout.isOpen_compl.mem_nhds hb')) hfar
    refine ⟨_, s₃, hs₃, fun b' hb' => ?_, fun b' => ?_⟩
    · rcases mem_insert_iff.1 hb' with rfl | hb''
      · exact heq
      refine (hoff b' ?_).trans (hagree b' hb'')
      rintro ⟨v, -, rfl⟩
      rcases eq_or_ne v 0 with rfl | hv
      · exact hbT hb''
      obtain ⟨a, ha⟩ := tubeProj_surjective (p := p) h.isTube.ne_zero v
      apply hTR _ hb'
      rw [← ha, h.fibreMk_eq]
      exact h.isTube.mem_regularPart_of_ne_zero (fst_ne_zero_of_tubeProj_eq h.isTube.ne_zero ha hv)
    · rw [← hI b']
      by_cases hb' : b' ∈ k '' closedBall 0 (2 * (δ / 3))
      · rcases eq_or_ne b' (k 0) with rfl | hne
        · rw [sectionIndex_congr hs heq, hI, hidx _ (mem_insert _ _)]
        · obtain ⟨v, hv, rfl⟩ := hb'
          have hvF : k v ∉ F₂ := (hsub₂ ⟨closedBall_subset_closedBall (by linarith) hv,
            fun h0 => hne (by rw [mem_singleton_iff.1 h0])⟩).2
          rw [sectionIndex_eq_zero hs₂ hvF, sectionIndex_eq_zero hs₃ fun hmem =>
            (mem_insert_iff.1 hmem).elim hne hvF]
      · exact sectionIndex_congr hs₂ (hoff b' hb')

/-- **Invariance of the sum of the indices.**  Two sections with the same indices at the
exceptional points have the same sum of indices over the regular part. -/
theorem SeifertFibration.finsum_sectionIndex_eq [T2Space M] [CompactSpace M]
    (hs : S.IsSectionOn univ F s) (hs' : S.IsSectionOn univ F' s')
    (hexc : ∀ b ∉ S.regularPart, S.sectionIndex o s b = S.sectionIndex o s' b) :
    ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b = ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s' b := by
  have := S.t2Space_fibreSpace
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have : CompactSpace (Quotient S.fibres) := Quotient.compactSpace
  have := S.locallyCompactSpace_fibreSpace hM
  have hE : (univ \ S.regularPart).Finite := S.finite_compl_regularPart_inter hM isCompact_univ
  obtain ⟨F₁, s₁, hs₁, hagree, hI⟩ := exists_agree hs hs' hE (fun b hb => hb.2)
    fun b hb => hexc b hb.2
  rw [← finsum_mem_congr rfl fun b (_ : b ∈ S.regularPart) => hI b]
  set U := {b | s₁ =ᶠ[𝓝[≠] b] s}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun b hb => by
    obtain ⟨V, hV, hbV, hVs⟩ := mem_nhdsWithin.1 hb
    refine mem_of_superset (hV.mem_nhds hbV) fun b' hb' => ?_
    rcases eq_or_ne b' b with rfl | hne
    · exact hb
    · exact mem_of_superset (mem_nhdsWithin_of_mem_nhds
        ((hV.sdiff isClosed_singleton).mem_nhds ⟨hb', hne⟩)) fun y hy => hVs ⟨hy.1, hy.2⟩
  obtain ⟨A₀, hA₀, hEA, hAU⟩ := exists_compact_between hE.isCompact hU fun b hb => hagree b hb
  suffices hQ : ∃ K, IsCompact K ∧ (interior A₀)ᶜ ⊆ K ∧ ∀ (A : Set (Quotient S.fibres)) (F' : _)
      (s' : _), IsCompact A → S.IsSectionOn univ F' s' → (∀ b ∈ A, s' =ᶠ[𝓝[≠] b] s) →
      ∃ F'' s'', S.IsSectionOn univ F'' s'' ∧ (∀ b ∈ A ∪ K, s'' =ᶠ[𝓝[≠] b] s) ∧
        ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s'' b =
          ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s' b by
    obtain ⟨K, -, hK, hP⟩ := hQ
    obtain ⟨F₂, s₂, hs₂, hag, hsum⟩ := hP A₀ F₁ s₁ hA₀ hs₁ fun b hb => hAU hb
    rw [← hsum]
    refine finsum_mem_congr rfl fun b _ => (sectionIndex_congr hs (hag b ?_)).symm
    exact (em (b ∈ interior A₀)).imp (fun h => interior_subset h) fun h => hK h
  have hreg : (interior A₀)ᶜ ⊆ S.regularPart := fun b hb =>
    by_contra fun h => hb (hEA ⟨trivial, h⟩)
  refine isOpen_interior.isClosed_compl.isCompact.induction_on
    (p := fun K₀ => ∃ K, IsCompact K ∧ K₀ ⊆ K ∧ ∀ (A : Set (Quotient S.fibres)) (F' : _)
      (s' : _), IsCompact A → S.IsSectionOn univ F' s' → (∀ b ∈ A, s' =ᶠ[𝓝[≠] b] s) →
      ∃ F'' s'', S.IsSectionOn univ F'' s'' ∧ (∀ b ∈ A ∪ K, s'' =ᶠ[𝓝[≠] b] s) ∧
        ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s'' b =
          ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s' b) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, subset_rfl, fun A F' s' _ h hA =>
      ⟨F', s', h, by simpa using hA, rfl⟩⟩
  · rintro K₁ K₂ hK ⟨K, h1, h2, h3⟩
    exact ⟨K, h1, hK.trans h2, h3⟩
  · rintro s₁ s₂ ⟨K₁, hK₁, hs₁, h₁⟩ ⟨K₂, hK₂, hs₂, h₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset_union hs₁ hs₂, fun A F' s' hA h hag => ?_⟩
    obtain ⟨F₁, t₁, ht₁, hag₁, he₁⟩ := h₁ A F' s' hA h hag
    obtain ⟨F₂, t₂, ht₂, hag₂, he₂⟩ := h₂ (A ∪ K₁) F₁ t₁ (hA.union hK₁) ht₁ hag₁
    exact ⟨F₂, t₂, ht₂, union_assoc A K₁ K₂ ▸ hag₂, he₂.trans he₁⟩
  · intro b hb
    obtain ⟨ψ, k, hk, hk0, hkpos⟩ := exists_isRegularDisc_isPositiveAt o (hreg hb)
    refine ⟨k '' closedBall 0 1, mem_nhdsWithin_of_mem_nhds ?_, _,
      (isCompact_closedBall (0 : ℂ) 1).image hk.isOpenEmbedding.continuous, subset_rfl,
      fun A F' s' hA h hag => hk.exists_step hkpos hs h hA hag⟩
    rw [← hk0]
    exact hk.isOpenEmbedding.isOpenMap.image_mem_nhds (closedBall_mem_nhds 0 one_pos)

end Manifold3

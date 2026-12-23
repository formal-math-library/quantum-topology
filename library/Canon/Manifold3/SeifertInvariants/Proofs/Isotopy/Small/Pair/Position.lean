/-
A side disc off a curve is moved to cross a second disc on the level without bigons.
-/
import Canon.Lemmas.Surface.MinimalCrossings
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Assembly

/-!
# Position of two discs off a curve on a level

Two discs of the sides of a level `L` miss a curve `γ`. An isotopy of `L` less `γ` carries the
circle of the first to one that meets the circle of the second in finitely many crossings and has
no bigon with it off `γ`. The new circle is homotopic to the old one off `γ`, so it is null in the
side and bounds a disc there, essential and non-separating as before; the second disc stays.

## Main results

* `Manifold3.SeifertIsotopy.exists_disc_position`
* `Manifold3.SeifertIsotopy.subset_closure_sdiff_curve`
-/

open Set Function Topology Metric
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A γ : Set M}

/-- A closed curve has no inner point in a surface. -/
theorem subset_closure_sdiff_curve (hS : Port.HasPlaneCharts L) {g : Circle → L}
    (hg : Continuous g) (hgi : Injective g) (hγ : γ ∩ L = range (Subtype.val ∘ g)) :
    L ⊆ closure (L \ γ) := by
  intro x hx
  by_cases hxγ : x ∈ γ
  swap
  · exact subset_closure ⟨hx, hxγ⟩
  obtain ⟨z, hz⟩ := hγ.le ⟨hxγ, hx⟩
  obtain ⟨c, hzc, hc0, hcg⟩ := Surface.planarAt_range_circle hS hg hgi z
  rw [MarkedSurface.image_inter_source_eq_iff] at hcg
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 c.open_target 0 (hc0 ▸ c.map_source hzc)
  refine mem_closure_iff.2 fun U hU hxU => ?_
  have hlim : Filter.Tendsto (fun s : ℝ => c.symm ((s : ℂ) * Complex.I)) (𝓝[≠] 0) (𝓝 (g z)) := by
    have h1 : ContinuousAt (fun s : ℝ => c.symm ((s : ℂ) * Complex.I)) 0 :=
      ContinuousAt.comp' (c.continuousAt_symm (by simpa using hrt (mem_ball_self hr))) (by fun_prop)
    have h2 := h1.tendsto
    simp only [Complex.ofReal_zero, zero_mul] at h2
    rw [← hc0, c.left_inv hzc] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] 0, (c.symm ((s : ℂ) * Complex.I) : M) ∈ U ∧ |s| < r ∧ s ≠ 0 := by
    refine (hlim.eventually ((hU.preimage continuous_subtype_val).mem_nhds
      (show (g z : M) ∈ U from (show (g z : M) = x from hz).symm ▸ hxU))).and (Filter.Eventually.and ?_ ?_)
    · exact nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds
        (by simpa using hr))
    · exact eventually_mem_nhdsWithin
  obtain ⟨s, hsU, hsr, hs0⟩ := hev.exists
  have hst : ((s : ℂ) * Complex.I) ∈ c.target := hrt (by simpa using hsr)
  refine ⟨_, hsU, (c.symm _).2, fun h => hs0 ?_⟩
  obtain ⟨w, hw⟩ := hγ.le ⟨h, (c.symm ((s : ℂ) * Complex.I)).2⟩
  have := (hcg _ (c.map_target hst)).1 ⟨w, Subtype.ext hw⟩
  rw [c.right_inv hst] at this
  simpa using this

/-- **Position.** The disc `m` of the side `A` is replaced by one whose circle crosses that of `m'`
finitely often and has no bigon with it off `γ`. Discs bounded by null circles of the level are
given, as is the connectedness of the level less `γ` and `m`. -/
theorem exists_disc_position [SecondCountableTopology M] (hS : Port.HasPlaneCharts L) (hLA : L ⊆ A)
    (hfill : ∀ g : C(Circle, A), Injective g → (∀ z, (g z : M) ∈ L) → g.Nullhomotopic →
      ∃ D ⊆ A, IsProperDiscRel L D ∧ D ∩ L = range (Subtype.val ∘ g))
    (hγc : IsClosed γ) (hγL : γ ⊆ L) (hdense : L ⊆ closure (L \ γ)) {m m' : Set M}
    (hm : IsSideDisc L A m) (hmγ : Disjoint m γ) (hsep : IsPreconnected ((L \ γ) \ m))
    (hm' : IsProperDiscRel L m') (hm'γ : Disjoint m' γ) :
    ∃ n, IsSideDisc L A n ∧ IsPreconnected (L \ n) ∧ Disjoint n γ ∧ (n ∩ m' ∩ L).Finite ∧
      MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' m' : Set ↥(L \ γ)) (Subtype.val ⁻¹' n) ∧
      ¬ Surface.HasBigon (L \ γ) (n ∩ L) (m' ∩ L) := by
  obtain ⟨⟨⟨f, hf, hfm, hfL⟩, hess⟩, hmA⟩ := hm
  obtain ⟨f', hf', hfm', hfL'⟩ := hm'
  -- the level off the curve
  have hopen : IsOpen {y : L | (y : M) ∉ γ} := hγc.isOpen_compl.preimage continuous_subtype_val
  set ι : ↥(L \ γ) → L := fun y => ⟨y, y.2.1⟩ with hι
  have hιe : IsEmbedding ι :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  have hιo : IsOpenEmbedding ι := ⟨hιe, by
    convert hopen using 1
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2.2, fun hy => ⟨⟨y, y.2, hy⟩, rfl⟩⟩⟩
  have hS' : Port.HasPlaneCharts ↥(L \ γ) := fun y => by
    obtain ⟨c, hc⟩ := hS (ι y)
    have : Nonempty ↥(L \ γ) := ⟨y⟩
    exact ⟨(hιo.toOpenPartialHomeomorph ι).trans c, by simpa using hc⟩
  -- the two circles
  set b := boundaryLoop f hf.continuous hfL
  set b' := boundaryLoop f' hf'.continuous hfL'
  have hbγ : ∀ z, (b z : M) ∈ L \ γ := fun z =>
    ⟨(b z).2, disjoint_left.1 hmγ (hfm ▸ mem_range_self _)⟩
  have hb'γ : ∀ z, (b' z : M) ∈ L \ γ := fun z =>
    ⟨(b' z).2, disjoint_left.1 hm'γ (hfm' ▸ mem_range_self _)⟩
  set e : Circle → ↥(L \ γ) := fun z => ⟨b z, hbγ z⟩
  set e' : Circle → ↥(L \ γ) := fun z => ⟨b' z, hb'γ z⟩
  have he : Continuous e := (continuous_subtype_val.comp b.continuous).subtype_mk _
  have he' : Continuous e' := (continuous_subtype_val.comp b'.continuous).subtype_mk _
  have hei : Injective e := fun x y h => (isEmbedding_boundaryLoop hf hfL).injective
    (Subtype.ext (congrArg Subtype.val h :))
  have hei' : Injective e' := fun x y h => (isEmbedding_boundaryLoop hf' hfL').injective
    (Subtype.ext (congrArg Subtype.val h :))
  have hre : range e = Subtype.val ⁻¹' m := by
    ext y
    refine ⟨fun ⟨z, hz⟩ => hz ▸ hfm ▸ mem_range_self _, fun hy => ?_⟩
    have : (⟨y, y.2.1⟩ : L) ∈ range b :=
      (range_boundaryLoop f hf.continuous hfL).ge (hfm ▸ hy)
    obtain ⟨z, hz⟩ := this
    exact ⟨z, Subtype.ext (congrArg Subtype.val hz :)⟩
  have hre' : range e' = Subtype.val ⁻¹' m' := by
    ext y
    refine ⟨fun ⟨z, hz⟩ => hz ▸ hfm' ▸ mem_range_self _, fun hy => ?_⟩
    have : (⟨y, y.2.1⟩ : L) ∈ range b' :=
      (range_boundaryLoop f' hf'.continuous hfL').ge (hfm' ▸ hy)
    obtain ⟨z, hz⟩ := this
    exact ⟨z, Subtype.ext (congrArg Subtype.val hz :)⟩
  obtain ⟨H, hH, hH0, hfin, htr, hbig⟩ :=
    Surface.exists_isotopy_transverse_not_hasBigon hS' he hei he' hei'
  have hcont : Continuous fun p : I × Circle => H p.1 (e p.2) :=
    hH.comp (continuous_fst.prodMk (he.comp continuous_snd))
  -- the new circle is null in the side
  let g₁ : C(Circle, A) := ⟨fun z => ⟨H 1 (e z), hLA (H 1 (e z)).2.1⟩,
    (continuous_subtype_val.comp ((H 1).continuous.comp he)).subtype_mk _⟩
  have hnull : g₁.Nullhomotopic := by
    let F : C(closedBall (0 : ℂ) 1, A) :=
      ⟨fun z => ⟨f z, hmA (hfm ▸ mem_range_self z)⟩, hf.continuous.subtype_mk _⟩
    let κ : C(Circle, closedBall (0 : ℂ) 1) := ⟨_, Circle.toClosedBall.continuous⟩
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨y, hy⟩ := (Circle.nullhomotopic_of_contractibleSpace κ).comp_right F
    refine ⟨y, ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ?_) hy⟩
    exact ⟨{ toFun := fun p => ⟨H p.1 (e p.2), hLA (H p.1 (e p.2)).2.1⟩
             continuous_toFun := (continuous_subtype_val.comp hcont).subtype_mk _
             map_zero_left := fun z => Subtype.ext (by simp [hH0]; rfl)
             map_one_left := fun z => rfl }⟩
  have hg₁i : Injective g₁ := fun x y h =>
    hei ((H 1).injective (Subtype.ext (congrArg (fun w : A => (w : M)) h :)))
  obtain ⟨n, hnA, hn, hnL⟩ := hfill g₁ hg₁i (fun z => (H 1 (e z)).2.1) hnull
  have hnS : Subtype.val ⁻¹' n = H 1 '' range e := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := hnL.le ⟨hy, y.2.1⟩
      exact ⟨e z, mem_range_self z, Subtype.ext hz⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact (hnL.ge (mem_range_self z)).1
  have hnγ : Disjoint n γ := disjoint_left.2 fun x hx hxγ => by
    obtain ⟨z, hz⟩ := hnL.le ⟨hx, hγL hxγ⟩
    exact (H 1 (e z)).2.2 ((show ((H 1 (e z)) : M) = x from hz).symm ▸ hxγ)
  refine ⟨n, ⟨⟨hn, ?_⟩, hnA⟩, ?_, hnγ, ?_, hre' ▸ hnS ▸ htr, fun hb => ?_⟩
  · -- essential
    rintro ⟨ψ, hψ, hψr, hψn⟩
    let h₁ : C(Circle, L) := ⟨fun z => ι (H 1 (e z)), hιe.continuous.comp ((H 1).continuous.comp he)⟩
    have hr₁ : range h₁ = range ψ := by
      rw [hψr]
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact (hnL.ge (mem_range_self z)).1
      · intro hy
        obtain ⟨z, hz⟩ := hnL.le ⟨hy, y.2⟩
        exact ⟨z, Subtype.ext hz⟩
    have hi₁ : IsEmbedding h₁ := (h₁.continuous.isClosedEmbedding
      (hιe.injective.comp ((H 1).injective.comp hei))).isEmbedding
    obtain ⟨y, hy⟩ := Circle.nullhomotopic_of_range_eq hψ hi₁ hr₁.symm hψn
    refine hess ⟨b, isEmbedding_boundaryLoop hf hfL, by rw [range_boundaryLoop, hfm], y,
      ContinuousMap.Homotopic.trans ?_ hy⟩
    exact ⟨{ toFun := fun p => ι (H p.1 (e p.2))
             continuous_toFun := hιe.continuous.comp hcont
             map_zero_left := fun z => Subtype.ext (by simp [hι, hH0]; rfl)
             map_one_left := fun z => rfl }⟩
  · -- the level less the new circle is connected
    have h1 : IsPreconnected (range e)ᶜ := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, hre]
      convert hsep using 1
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    have h2 := (h1.image _ (H 1).continuous.continuousOn).image _
      continuous_subtype_val.continuousOn
    rw [(H 1).image_compl] at h2
    refine h2.subset_closure ?_ fun x hx => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2.1, fun h => hy (hnS.le h)⟩
    · refine mem_closure_iff.2 fun U hU hxU => ?_
      obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 (hdense hx.1) _
        (hU.inter hn.isCompact.isClosed.isOpen_compl) ⟨hxU, hx.2⟩
      exact ⟨y, hyU.1, ⟨y, hy⟩, fun h => hyU.2 (hnS.ge h), rfl⟩
  · -- finitely many common points
    refine (hfin.image Subtype.val).subset ?_
    rintro x ⟨⟨hxn, hxm⟩, hxL⟩
    refine ⟨⟨x, hxL, disjoint_left.1 hnγ hxn⟩, ⟨hnS.le hxn, hre'.ge hxm⟩, rfl⟩
  · -- no bigon
    obtain ⟨d, hdc, hdi, hdF, hup, hlo, hin, hrim⟩ := hb
    classical
    let d₀ : ℂ → ↥(L \ γ) := fun z => if h : d z ∈ L \ γ then ⟨d z, h⟩ else e 1
    have hd₀ : ∀ z ∈ closedBall (0 : ℂ) 1, (d₀ z : M) = d z := fun z hz => by
      simp only [d₀, dif_pos (hdF hz)]
    have hsph : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
      mem_closedBall_zero_iff.2 hz.le
    have hn_iff : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ n ∩ L ↔ d₀ z ∈ H 1 '' range e := fun z hz => by
      rw [← hnS, mem_preimage, hd₀ z hz]
      exact ⟨And.left, fun h => ⟨h, (hdF hz).1⟩⟩
    have hm_iff : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ m' ∩ L ↔ d₀ z ∈ range e' := fun z hz => by
      rw [hre', mem_preimage, hd₀ z hz]
      exact ⟨And.left, fun h => ⟨h, (hdF hz).1⟩⟩
    refine hbig ⟨d₀, IsInducing.subtypeVal.continuousOn_iff.2 (hdc.congr hd₀),
      fun z hz w hw h => hdi hz hw (by rw [← hd₀ z hz, ← hd₀ w hw, h]), mapsTo_univ _ _,
      fun z hz hi => (hn_iff z (hsph z hz)).1 (hup z hz hi),
      fun z hz hi => (hm_iff z (hsph z hz)).1 (hlo z hz hi),
      fun z hz h => hin z hz (h.imp (hn_iff z (ball_subset_closedBall hz)).2
        (hm_iff z (ball_subset_closedBall hz)).2),
      fun z hz hi h => hrim z hz hi
        ⟨(hn_iff z (hsph z hz)).2 h.1, (hm_iff z (hsph z hz)).2 h.2⟩⟩

end Manifold3.SeifertIsotopy

end

/-
Containment of compact sets between two approximations.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Approximation

/-!
# Containment

Let the same curves approximate two stable curves.  The image of a compact set off the special
points of the first lies in the image of a fixed core of the second: a thin rim of the second
meeting it would have a short parallel circle, which lies in a disc and bounds a piece without
special points.  Likewise a point off the special points of the first has a neighbourhood whose
image lies in the image of a small disc of the second.

## Main results

* `StableMappingClass.Moduli.IsApproximation.exists_eventually_subset`
* `StableMappingClass.Moduli.IsApproximation.exists_nhds_eventually_subset`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {α : Type*} {C C' : StableNodalCurve g n}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
  {z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ} {l : Filter α}
  {D : α → StableNodalCurve g n} {h : ∀ a, C.carrier → (D a).carrier}
  {h' : ∀ a, C'.carrier → (D a).carrier}

/-- The image of a coordinate disc off the special points is a coordinate disc of the image. -/
theorem exists_chart_image {D : StableNodalCurve g n} {h : C.carrier → D.carrier}
    {V : Set C.carrier} (hinj : InjOn h V) (hmap : ∀ x ∈ V, Filter.map h (𝓝 x) = 𝓝 (h x))
    (hfree : Disjoint (h '' V) (D.branchSet ∪ range D.mark))
    {e : OpenPartialHomeomorph C.carrier ℂ} (he : e.source ⊆ V) {a : ℂ} {R : ℝ}
    (hT : e.target = ball a R) (hne : Nonempty C.carrier) :
    ∃ φ : OpenPartialHomeomorph D.carrier ℂ, φ.source = h '' e.source ∧ φ.target = ball a R ∧
      Disjoint φ.source (D.branchSet ∪ range D.mark) := by
  obtain ⟨H, hHs, hHt, -⟩ := exists_openPartialHomeomorph_image e.open_source (hinj.mono he)
    fun x hx => hmap x (he hx)
  have hsrc : (H.symm.trans e).source = h '' e.source := by
    rw [OpenPartialHomeomorph.trans_source, H.symm_source, hHt, inter_eq_left]
    intro y hy
    exact hHs ▸ H.map_target (hHt.symm ▸ hy)
  refine ⟨H.symm.trans e, hsrc, ?_, hsrc ▸ hfree.mono_left (image_mono he)⟩
  rw [OpenPartialHomeomorph.trans_target, H.symm_target, hHs, hT, inter_eq_left]
  exact fun u hu => e.map_target (hT.symm ▸ hu)

namespace IsApproximation

/-- In a coordinate the maps are almost conformal embeddings of an open set. -/
theorem eventually_symm (H : IsApproximation C z l D h)
    {e : OpenPartialHomeomorph C.carrier ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier)
    {O : Set ℂ} (hOe : O ⊆ e.target) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hOK : e.symm '' O ⊆ openCore z ρ) :
    ∀ᶠ a in l, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h a ∘ e.symm) O ∧ InjOn (h a ∘ e.symm) O ∧
      HasDilatationLE (h a ∘ e.symm) O (1 / 2) := by
  have hem : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hes : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm e.target :=
    (contMDiffOn_real_of_mdifferentiableOn e.open_target hem.2).of_le (by exact_mod_cast le_top)
  filter_upwards [H.eventually_openCore hρ hρ1 one_half_pos] with a ha
  obtain ⟨hC, hI, hd, -, -⟩ := ha
  refine ⟨hC.comp (hes.mono hOe) fun v hv => hOK ⟨v, hv, rfl⟩,
    hI.comp (e.symm.injOn.mono hOe) fun v hv => hOK ⟨v, hv, rfl⟩, ?_⟩
  have hd0 : HasDilatationLE e.symm O 0 :=
    hasDilatationLE_of_leftInverse (g := e) le_rfl
      (fun v hv => hem.mdifferentiableAt_symm (hOe hv))
      (fun v hv => hem.mdifferentiableAt (e.map_target (hOe hv)))
      fun v hv => eventually_of_mem (e.open_target.mem_nhds (hOe hv)) fun w hw => e.right_inv hw
  have h2 := (hd.mono hOK le_rfl).comp hd0
    (fun v hv => (hes.contMDiffAt (e.open_target.mem_nhds (hOe hv))).mdifferentiableAt one_ne_zero)
    (fun v hv => (hC.contMDiffAt ((H.coordinates.isOpen_openCore hρ1).mem_nhds
      (hOK ⟨v, hv, rfl⟩))).mdifferentiableAt one_ne_zero) (by norm_num)
  norm_num at h2
  exact h2

/-- **Containment**: the image of a compact set off the special points lies in the image of a
fixed core of another curve approximated by the same curves. -/
theorem exists_eventually_subset (H : IsApproximation C z l D h)
    (H' : IsApproximation C' z' l D h') {L : Set C.carrier} (hL : IsCompact L)
    (hLs : Disjoint L (range (specialPoint C))) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ a in l, h a '' L ⊆ h' a '' core z' δ := by
  classical
  have := C.compactSpace
  have := C'.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : LocallyConnectedSpace C'.carrier := ChartedSpace.locallyConnectedSpace ℂ C'.carrier
  rcases L.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · exact ⟨1 / 2, ⟨one_half_pos, one_half_lt_one⟩, Eventually.of_forall fun a => by simp⟩
  obtain ⟨δ₀, ⟨hδ₀, hδ₀1⟩, hLδ⟩ := H.coordinates.exists_subset_openCore hL hLs
  set L₀ := core z δ₀
  have hL₀ : IsCompact L₀ := (H.coordinates.isClosed_core hδ₀1.le).isCompact
  have hN : ∀ x : C.carrier, ∃ e : OpenPartialHomeomorph C.carrier ℂ, x ∈ L₀ →
      (∃ a R, e.target = ball a R) ∧ x ∈ e.source ∧ e.source ⊆ openCore z (δ₀ / 2) := by
    intro x
    by_cases hx : x ∈ L₀
    · obtain ⟨e, R, -, -, hT, hxe, hU, -⟩ := exists_disc_off (finite_range (specialPoint C))
        (disjoint_left.1 (H.coordinates.disjoint_core_range hδ₀) hx)
        ((H.coordinates.isOpen_openCore (r := δ₀ / 2) (by linarith)).mem_nhds
          (core_subset_openCore z (half_lt_self hδ₀) hx))
      exact ⟨e, fun _ => ⟨⟨_, R, hT⟩, hxe, hU⟩⟩
    · exact ⟨chartAt ℂ x, fun h => absurd h hx⟩
  choose e he using hN
  obtain ⟨M, K, hK, hKs, hcirc⟩ := exists_short_circle
    (κ := (Fin C'.nodes × Bool) ⊕ Fin n) (finite_range (specialPoint C)) hL₀
    (H.coordinates.disjoint_core_range hδ₀)
    (N := fun x => (e x).source) fun x hx => (e x).open_source.mem_nhds (he x hx).2.1
  obtain ⟨ρK, ⟨hρK, hρK1⟩, hKρ⟩ := H.coordinates.exists_subset_openCore hK hKs
  set t₂ := Real.log (1 / 2)
  set t₁ := t₂ - max M 1
  have ht₂ : Real.exp t₂ = 1 / 2 := Real.exp_log one_half_pos
  have ht : t₁ < t₂ := sub_lt_self _ (zero_lt_one.trans_le (le_max_right M 1))
  set δ := Real.exp t₁
  have hδ : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 / 2 := ht₂ ▸ Real.exp_lt_exp.2 ht
  refine ⟨δ, ⟨hδ, by linarith⟩, ?_⟩
  set O : Set ℂ := ball 0 1 \ closedBall 0 (δ / 2)
  have hOs : ∀ s, (z' s).symm '' O ⊆ openCore z' (δ / 2) := by
    rintro s _ ⟨v, hv, rfl⟩ t ⟨w, hw, hwv⟩
    obtain ⟨rfl, rfl⟩ := H'.coordinates.eq_of_symm_eq
      (mem_closedBall_zero_iff.1 (closedBall_subset_closedBall (by linarith) hw))
      (mem_ball_zero_iff.1 hv.1).le hwv
    exact hv.2 hw
  have hev : ∀ᶠ a in l, ∀ s, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h' a ∘ (z' s).symm) O ∧
      InjOn (h' a ∘ (z' s).symm) O ∧ HasDilatationLE (h' a ∘ (z' s).symm) O (1 / 2) :=
    eventually_all.2 fun s => H'.eventually_symm (H'.coordinates.1 s).1
      (sdiff_subset.trans (ball_subset_closedBall.trans (H'.coordinates.1 s).2.2.2))
      (half_pos hδ) (by linarith) (hOs s)
  filter_upwards [hev, H.eventually_openCore hρK hρK1.le one_half_pos,
    H.eventually_openCore (half_pos hδ₀) (by linarith) one_pos,
    H.eventually_exists_isPieceSystem hδ₀ hδ₀1,
    H'.eventually_isNearlyWithinBy hδ (by linarith) one_pos,
    H'.eventually_openCore (half_pos hδ) (by linarith) one_pos]
    with a hc hhK hh0 hP hh' hh'0
  obtain ⟨piece, hpc⟩ := hP
  obtain ⟨t, htI, hrim⟩ := hcirc (h a) (openCore z ρK) (H.coordinates.isOpen_openCore hρK1.le)
    hKρ hhK.1 hhK.2.1 hhK.2.2.1 t₁ t₂ (by linarith [le_max_left M 1])
    (fun s => h' a ∘ (z' s).symm) (fun _ => O) fun s => ⟨isOpen_ball.sdiff isClosed_closedBall,
      fun v hv => ⟨closedBall_subset_ball (by linarith) hv.1, fun h => hv.2
        (closedBall_subset_ball (by linarith) h)⟩, hc s⟩
  set ρ := Real.exp t
  have hδρ : δ ≤ ρ := Real.exp_le_exp.2 htI.1
  have hρ1 : ρ < 1 := (Real.exp_le_exp.2 htI.2).trans_lt (by linarith)
  have hρ : 0 < ρ := hδ.trans_le hδρ
  obtain ⟨piece', hpc'⟩ := (hh'.of_le H'.coordinates hδ hδρ hρ1.le).exists_isPieceSystem
    H'.coordinates hρ hρ1
  have hoff : ∀ s, Disjoint (h' a '' rim (z' s) ρ) (h a '' L₀) := by
    intro s
    rcases hrim s with hd | ⟨x, hx, hsub⟩
    · rwa [image_comp] at hd
    · rw [image_comp] at hsub
      obtain ⟨⟨b, R, hT⟩, hxe, hU⟩ := he x hx
      obtain ⟨φ, hφs, hφT, hφd⟩ := exists_chart_image hh0.2.1 hh0.2.2.2.1 hh0.2.2.2.2 hU hT ⟨x⟩
      exact absurd (mem_univ s) (hpc'.cut.rim_subset_disc (three_le_ncard_specialPoint C') hφT
        hφd (hφs ▸ hsub.trans (image_mono inter_subset_left))).2
  rintro _ ⟨x, hx, rfl⟩
  refine image_mono (core_antitone hδρ) ?_
  by_contra hnot
  obtain ⟨s, hs⟩ : ∃ s, h a x ∈ piece' s := by
    obtain hy | hy := hpc'.cover.symm.subset (mem_univ (h a x))
    exacts [absurd hy hnot, mem_iUnion.1 hy]
  set c := ConnectedComponents.mk x
  have hxc : x ∈ cell z δ₀ c := ⟨openCore_subset_core z δ₀ (hLδ hx), rfl⟩
  have hpre : IsPreconnected (h a '' cell z δ₀ c) :=
    (H.coordinates.isPreconnected_cell hδ₀ hδ₀1.le c).image _
      (hpc.cut.continuousOn.mono inter_subset_left)
  have hsub : h a '' cell z δ₀ c ⊆ piece' s := by
    have hopen : IsOpen (h' a '' openCore z' ρ ∪
        ⋃ s' ∈ {s' | piece' s' ≠ piece' s}, piece' s') := by
      refine IsOpen.union (isOpen_iff_mem_nhds.2 ?_)
        (isOpen_biUnion fun s' _ => hpc'.isOpen_piece s')
      rintro _ ⟨y, hy, rfl⟩
      rw [← hh'0.2.2.2.1 y (openCore_antitone z' (by linarith) hy)]
      exact image_mem_map ((H'.coordinates.isOpen_openCore hρ1.le).mem_nhds hy)
    refine hpre.subset_left_of_subset_union (hpc'.isOpen_piece s) hopen ?_ ?_
      ⟨h a x, ⟨x, hxc, rfl⟩, hs⟩
    · refine disjoint_union_right.2 ⟨(hpc'.cut.disjoint_piece s).mono_right
        (image_mono (openCore_subset_core z' ρ)), disjoint_iUnion₂_right.2 fun s' hs' => ?_⟩
      exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hm =>
        hs' (hpc'.eq_of_meet hm))
    · rintro _ ⟨y, hy, rfl⟩
      obtain hyc | hyc := hpc'.cover.symm.subset (mem_univ (h a y))
      · obtain ⟨w, hw, hwy⟩ := hyc
        by_cases hwo : w ∈ openCore z' ρ
        · exact Or.inr (Or.inl ⟨w, hwo, hwy⟩)
        · obtain ⟨s', v, hv, rfl⟩ : ∃ s', w ∈ (z' s').symm '' closedBall 0 ρ :=
            not_forall_not.1 hwo
          refine absurd ⟨y, hy.1, rfl⟩ (disjoint_left.1 (hoff s') ⟨_, ⟨v, ?_, rfl⟩, hwy⟩)
          exact mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hv)
            (not_lt.1 fun h => hw s' ⟨v, mem_ball_zero_iff.2 h, rfl⟩))
      · obtain ⟨s', hs'⟩ := mem_iUnion.1 hyc
        by_cases heq : piece' s' = piece' s
        exacts [Or.inl (heq ▸ hs'), Or.inr (Or.inr (mem_biUnion heq hs'))]
  exact hpc.cut.not_image_cell_subset_of_isPlanarRegion (hpc'.isPlanarRegion s) c hsub

/-- **Equicontinuity**: a point off the special points has a neighbourhood whose images lie in
the images of small neighbourhoods in a fixed core of another curve approximated by the same
curves. -/
theorem exists_nhds_eventually_subset (H : IsApproximation C z l D h)
    (H' : IsApproximation C' z' l D h') {x₀ : C.carrier} (hx₀ : x₀ ∉ range (specialPoint C))
    {N' : C'.carrier → Set C'.carrier} (hN' : ∀ y, N' y ∈ 𝓝 y) :
    ∃ B ∈ 𝓝 x₀, ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ a in l, ∃ y, h a '' B ⊆ h' a '' (N' y ∩ core z' δ) := by
  classical
  have := C.compactSpace
  have := C'.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : LocallyConnectedSpace C'.carrier := ChartedSpace.locallyConnectedSpace ℂ C'.carrier
  obtain ⟨z₁, e, H₁, hz⟩ := H.exists_scale hx₀
  have he := hz.1 (Sum.inr ())
  have hedisj : ∀ {ρ : ℝ}, ρ ≤ 1 → e.symm '' closedBall 0 1 ⊆ openCore z₁ ρ := by
    rintro ρ hρ _ ⟨v, hv, rfl⟩ t hmem
    exact disjoint_left.1 (hz.2 (show Sum.inl t ≠ Sum.inr () from Sum.inl_ne_inr))
      (image_mono (closedBall_subset_closedBall hρ) hmem) ⟨v, hv, rfl⟩
  set L := e.symm '' closedBall (0 : ℂ) 1
  have hL : IsCompact L := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono he.2.2.2)
  have hLs : Disjoint L (range (specialPoint C)) :=
    (H₁.coordinates.disjoint_core_range one_half_pos).mono_left
      ((hedisj (by norm_num)).trans (openCore_subset_core z₁ _))
  obtain ⟨δ, ⟨hδ, hδ1⟩, hLδ⟩ := H.exists_eventually_subset H' hL hLs
  set L' := core z' δ
  have hL' : IsCompact L' := (H'.coordinates.isClosed_core hδ1.le).isCompact
  have hd : ∀ y : C'.carrier, ∃ e' : OpenPartialHomeomorph C'.carrier ℂ, y ∈ L' →
      (∃ b R, e'.target = ball b R) ∧ y ∈ e'.source ∧
        e'.source ⊆ N' y ∩ openCore z' (δ / 2) := by
    intro y
    by_cases hy : y ∈ L'
    · obtain ⟨e', R, -, -, hT, hye, hU, -⟩ := exists_disc_off (finite_range (specialPoint C'))
        (disjoint_left.1 (H'.coordinates.disjoint_core_range hδ) hy)
        (inter_mem (hN' y) ((H'.coordinates.isOpen_openCore (r := δ / 2) (by linarith)).mem_nhds
          (core_subset_openCore z' (half_lt_self hδ) hy)))
      exact ⟨e', fun _ => ⟨⟨_, R, hT⟩, hye, hU⟩⟩
    · exact ⟨chartAt ℂ y, fun h => absurd h hy⟩
  choose e' he' using hd
  obtain ⟨M, K, hK, hKs, hcirc⟩ := exists_short_circle (κ := Unit)
    (finite_range (specialPoint C')) hL' (H'.coordinates.disjoint_core_range hδ)
    (N := fun y => (e' y).source) fun y hy => (e' y).open_source.mem_nhds (he' y hy).2.1
  obtain ⟨ρK, ⟨hρK, hρK1⟩, hKρ⟩ := H'.coordinates.exists_subset_openCore hK hKs
  set t₂ := Real.log (1 / 2)
  set t₁ := t₂ - max M 1
  have ht₂ : Real.exp t₂ = 1 / 2 := Real.exp_log one_half_pos
  have hr : 0 < Real.exp t₁ := Real.exp_pos _
  have hr1 : Real.exp t₁ ≤ 1 / 2 :=
    ht₂ ▸ Real.exp_le_exp.2 (sub_le_self _ (zero_le_one.trans (le_max_right M 1)))
  refine ⟨e.symm '' ball 0 (Real.exp t₁), (hz.isOpen_disc (by linarith) (Sum.inr ())).mem_nhds
    ⟨0, mem_ball_self hr, ?_⟩, δ / 2, ⟨half_pos hδ, by linarith⟩, ?_⟩
  · show e.symm 0 = x₀
    rw [← he.2.2.1]
    exact e.left_inv he.2.1
  filter_upwards [hLδ, H'.eventually_openCore hρK hρK1.le one_half_pos,
    H'.eventually_openCore (half_pos hδ) (by linarith) one_pos,
    H₁.eventually_symm he.1 (ball_subset_closedBall.trans he.2.2.2) one_half_pos (by norm_num)
      ((image_mono ball_subset_closedBall).trans (hedisj (by norm_num))),
    H₁.eventually_isNearlyWithinBy hr (by linarith) one_pos] with a hLa hh'K hh'0 hc hh
  obtain ⟨t, htI, hrim⟩ := hcirc (h' a) (openCore z' ρK)
    (H'.coordinates.isOpen_openCore hρK1.le) hKρ hh'K.1 hh'K.2.1 hh'K.2.2.1 t₁ t₂
    (by linarith [le_max_left M 1]) (fun _ => h a ∘ e.symm) (fun _ => ball 0 1)
    fun _ => ⟨isOpen_ball, sdiff_subset.trans (closedBall_subset_ball (by linarith)), hc⟩
  set ρ := Real.exp t
  have hrρ : Real.exp t₁ ≤ ρ := Real.exp_le_exp.2 htI.1
  have hρ1 : ρ < 1 := (Real.exp_le_exp.2 htI.2).trans_lt (by linarith)
  obtain ⟨piece, hpc⟩ := (hh.of_le H₁.coordinates hr hrρ hρ1.le).exists_isPieceSystem
    H₁.coordinates (hr.trans_le hrρ) hρ1
  obtain hd | ⟨y, hy, hsub⟩ := hrim ()
  · rw [image_comp] at hd
    have hmem : e.symm (ρ : ℂ) ∈ e.symm '' sphere (0 : ℂ) ρ := mem_image_of_mem _
      (mem_sphere_zero_iff_norm.2 (by rw [Complex.norm_real, Real.norm_of_nonneg
        (hr.trans_le hrρ).le]))
    exact absurd (hLa (mem_image_of_mem _ (image_mono (sphere_subset_closedBall.trans
      (closedBall_subset_closedBall hρ1.le)) hmem)))
      (disjoint_left.1 hd (mem_image_of_mem _ hmem))
  rw [image_comp] at hsub
  obtain ⟨⟨b, R, hT⟩, hye, hU⟩ := he' y hy
  obtain ⟨φ, hφs, hφT, hφd⟩ := exists_chart_image hh'0.2.1 hh'0.2.2.2.1 hh'0.2.2.2.2
    (hU.trans inter_subset_right) hT ⟨y⟩
  have hin := ((hpc.cut.extend hz).rim_subset_disc
    (fun x => IsCutBy.three_le_ncard_extend (three_le_ncard_specialPoint C) x)
    hφT hφd (s := Sum.inr ()) (hφs ▸ hsub.trans (image_mono inter_subset_left))).1
  refine ⟨y, ((image_mono (image_mono (ball_subset_ball hrρ))).trans (hφs ▸ hin)).trans ?_⟩
  exact image_mono (hU.trans (inter_subset_inter_right _ (openCore_subset_core z' _)))

end IsApproximation

end StableMappingClass.Moduli

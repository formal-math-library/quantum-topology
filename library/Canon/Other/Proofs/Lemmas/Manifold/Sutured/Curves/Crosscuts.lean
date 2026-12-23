import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscChords
import Canon.Other.Proofs.Lemmas.Topology.Plane.OutermostLeaves

/-!
# The crosscuts of a one-manifold in a disc of a surface

A compact one-manifold that crosses the rim of a disc of a surface finitely often meets the disc
in finitely many disjoint crosscuts and in components that stay inside.

## Main results

* `Canon.Sutured.exists_germ_subset`, `Canon.Sutured.exists_crosscuts`
-/

noncomputable section

open Set Filter Function Metric Topology

namespace Canon

/-- An arc across the disc stays in the closed disc. -/
theorem IsDiscArc.mapsTo_Icc {u : ℝ → ℂ} (hu : IsDiscArc u) :
    MapsTo u (Icc 0 1) (closedBall 0 1) := fun t ht => by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  exacts [mem_closedBall_zero_iff.2 hu.norm_zero.le, mem_closedBall_zero_iff.2 hu.norm_one.le,
    ball_subset_closedBall (hu.mapsTo ht)]

namespace Sutured

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] {g : ℂ → Z} {A : Set Z}

/-- Near the point where a chord starts the one-manifold is in the disc along that chord only. -/
theorem exists_germ_subset (hZ : HasPlaneCharts Z) (hg : IsDiscMap g) {e : ℝ → ℂ}
    (he : IsDiscArc e) (heA : MapsTo (g ∘ e) (Icc 0 1) A)
    {c : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin 2))} (hwc : g (e 0) ∈ c.source)
    (hc0 : c (g (e 0)) = 0) (hcA : ∀ u ∈ c.source, u ∈ A ↔ c u 1 = 0)
    (haxis : ∀ v ∈ sphere (0 : ℂ) 1, g v ∈ c.source → c (g v) 0 = 0) :
    ∃ O, IsOpen O ∧ g (e 0) ∈ O ∧ ∀ u ∈ O ∩ A ∩ g '' ball 0 1, u ∈ (g ∘ e) '' Ioo 0 1 := by
  obtain ⟨K, hKo, hwK, hKc, s, hs, -, hout⟩ :=
    exists_sides_of_rim_axis hZ hg he.norm_zero hwc hc0 (eventually_nhdsWithin_of_forall haxis)
  have hcont : ContinuousOn (fun u => s * c u 0) K :=
    continuousOn_const.mul ((continuous_apply (0 : Fin 2)).comp_continuousOn
      ((PiLp.continuous_ofLp 2 _).comp_continuousOn (c.continuousOn.mono hKc)))
  have hec : ContinuousOn (g ∘ e) (Icc 0 1) :=
    hg.continuousOn.comp he.continuousOn he.mapsTo_Icc
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, (g ∘ e) t ∈ K :=
    (hec 0 (left_mem_Icc.2 zero_le_one)).preimage_mem_nhdsWithin (hKo.mem_nhds hwK)
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hK : ∀ t ∈ Icc 0 δ, g (e t) ∈ K := fun t ht => hεK ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_left (ε / 2) (1 / 2 : ℝ)], hsub ht⟩
  -- the height is positive at the end of the short piece
  have hpos : ∀ u ∈ K ∩ A, u ∈ g '' ball 0 1 → 0 < s * c u 0 := by
    rintro u ⟨huK, huA⟩ hub
    rcases lt_trichotomy (s * c u 0) 0 with h | h | h
    · exact absurd (image_mono ball_subset_closedBall hub) (hout u huK h)
    · have hcu : c u = c (g (e 0)) := by
        rw [hc0]
        ext i
        fin_cases i
        · simpa [hs] using h
        · simpa using (hcA u (hKc huK)).1 huA
      obtain ⟨v, hv, rfl⟩ := hub
      rw [hg.injOn (ball_subset_closedBall hv) (he.mapsTo_Icc (left_mem_Icc.2 zero_le_one))
        (c.injOn (hKc huK) hwc hcu)] at hv
      exact absurd he.norm_zero (mem_ball_zero_iff.1 hv).ne
    · exact h
  have hφδ : 0 < s * c (g (e δ)) 0 := hpos _ ⟨hK δ ⟨hδ.le, le_rfl⟩, heA (hsub ⟨hδ.le, le_rfl⟩)⟩
    ⟨e δ, he.mapsTo ⟨hδ, by linarith⟩, rfl⟩
  refine ⟨K ∩ (fun u => s * c u 0) ⁻¹' Iio (s * c (g (e δ)) 0),
    hcont.isOpen_inter_preimage hKo isOpen_Iio, ⟨hwK, by simpa [hc0] using hφδ⟩, ?_⟩
  rintro u ⟨⟨⟨huK, hlt⟩, huA⟩, hub⟩
  have h0 := hpos u ⟨huK, huA⟩ hub
  obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (f := fun t => s * c (g (e t)) 0) hδ.le
    (hcont.comp (hec.mono hsub) hK)
    (show s * c u 0 ∈ Icc _ _ from ⟨by simpa [hc0] using h0.le, le_of_lt hlt⟩)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [hc0, PiLp.zero_apply, mul_zero] at htu
    linarith
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), by linarith [ht.2]⟩, ?_⟩
  refine c.injOn (hKc (hK t ht)) (hKc huK) ?_
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hs htu
  · exact ((hcA _ (hKc (hK t ht))).1 (heA (hsub ht))).trans ((hcA u (hKc huK)).1 huA).symm

/-- A compact one-manifold that crosses the rim of a disc finitely often meets the disc in
finitely many disjoint crosscuts and in components inside. -/
theorem exists_crosscuts (hZ : HasPlaneCharts Z) (hg : IsDiscMap g) (hA : IsCompact A)
    (hArcs : HasArcs A) (hfin : {w ∈ sphere (0 : ℂ) 1 | g w ∈ A}.Finite)
    (haxes : ∀ w ∈ sphere (0 : ℂ) 1, g w ∈ A →
      ∃ c : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin 2)), g w ∈ c.source ∧ c (g w) = 0 ∧
        (∀ u ∈ c.source, u ∈ A ↔ c u 1 = 0) ∧
        ∀ v ∈ sphere (0 : ℂ) 1, g v ∈ c.source → c (g v) 0 = 0) :
    ∃ (ι : Type) (_ : Finite ι) (e : ι → ℝ → ℂ), (∀ i, IsDiscArc (e i)) ∧
      (Pairwise fun i j => Disjoint (e i '' Icc 0 1) (e j '' Icc 0 1)) ∧
      (∀ i, MapsTo (g ∘ e i) (Icc 0 1) A) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, g w ∈ A → ∃ i, w ∈ e i '' Icc 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, g z ∈ A →
        (∃ i, z ∈ e i '' Icc 0 1) ∨ connectedComponentIn A (g z) ⊆ g '' ball 0 1 := by
  classical
  set W := {w ∈ sphere (0 : ℂ) 1 | g w ∈ A}
  have hchord : ∀ w : W, ∃ e : ℝ → ℂ, IsDiscArc e ∧ e 0 = w ∧ MapsTo (g ∘ e) (Icc 0 1) A :=
    fun w => by
    obtain ⟨c, hwc, hc0, hcA, hax⟩ := haxes w w.2.1 w.2.2
    exact exists_chord_of_axes hZ hg hA hArcs (mem_sphere_zero_iff_norm.1 w.2.1) hwc hc0 hcA
      (eventually_nhdsWithin_of_forall hax)
  choose ch hch hch0 hchA using hchord
  -- the open chord is open in the one-manifold
  have hopen : ∀ e : ℝ → ℂ, IsDiscArc e → MapsTo (g ∘ e) (Icc 0 1) A →
      ∃ O, IsOpen O ∧ O ∩ A = (g ∘ e) '' Ioo 0 1 := fun e he heA => by
    set F : ℝ → A := fun t => if h : t ∈ Icc (0 : ℝ) 1 then ⟨g (e t), heA h⟩
      else ⟨g (e 0), heA (left_mem_Icc.2 zero_le_one)⟩
    have hF : ∀ t ∈ Icc (0 : ℝ) 1, (F t : Z) = g (e t) := fun t ht => by simp only [F, dif_pos ht]
    have hFc : ContinuousOn F (Ioo 0 1) := IsInducing.subtypeVal.continuousOn_iff.2
      (((hg.continuousOn.comp he.continuousOn he.mapsTo_Icc).mono Ioo_subset_Icc_self).congr
        fun t ht => hF t (Ioo_subset_Icc_self ht))
    have hFi : InjOn F (Ioo 0 1) := fun a ha b hb h => by
      have ha' := Ioo_subset_Icc_self ha
      have hb' := Ioo_subset_Icc_self hb
      exact he.injOn ha' hb' (hg.injOn (he.mapsTo_Icc ha') (he.mapsTo_Icc hb')
        (by rw [← hF a ha', ← hF b hb', h]))
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hArcs.isOpen_image isOpen_Ioo hFc hFi)
    refine ⟨O, hO, Subset.antisymm ?_ ?_⟩
    · rintro u ⟨huO, huA⟩
      obtain ⟨t, ht, htu⟩ : (⟨u, huA⟩ : A) ∈ F '' Ioo 0 1 := hOe ▸ huO
      exact ⟨t, ht, by rw [comp_apply, ← hF t (Ioo_subset_Icc_self ht), htu]⟩
    · rintro _ ⟨t, ht, rfl⟩
      have : F t ∈ Subtype.val ⁻¹' O := hOe.symm ▸ mem_image_of_mem F ht
      rw [mem_preimage, hF t (Ioo_subset_Icc_self ht)] at this
      exact ⟨this, heA (Ioo_subset_Icc_self ht)⟩
  -- two chords that meet inside have one image
  have hsame : ∀ e e' : ℝ → ℂ, IsDiscArc e → MapsTo (g ∘ e) (Icc 0 1) A → IsDiscArc e' →
      MapsTo (g ∘ e') (Icc 0 1) A → (e '' Ioo 0 1 ∩ e' '' Ioo 0 1).Nonempty →
      e '' Icc 0 1 ⊆ e' '' Icc 0 1 := fun e e' he heA he' he'A ⟨z, ⟨t₀, ht₀, e₀⟩, hz⟩ => by
    have hcl : IsClosed (e' '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn he'.continuousOn).isClosed
    obtain ⟨O, hO, hOA⟩ := hopen e' he' he'A
    have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∈ e' '' Icc 0 1 → e t ∈ e' '' Ioo 0 1 := by
      rintro t ht ⟨r, hr, hrt⟩
      refine ⟨r, ?_, hrt⟩
      have hb := mem_ball_zero_iff.1 (he.mapsTo ht)
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | h
      · rw [← hrt, he'.norm_zero] at hb
        exact absurd hb (lt_irrefl _)
      · rw [← hrt, he'.norm_one] at hb
        exact absurd hb (lt_irrefl _)
      · exact h
    have hU : IsOpen (Ioo 0 1 ∩ (g ∘ e) ⁻¹' O) :=
      ((hg.continuousOn.comp he.continuousOn he.mapsTo_Icc).mono
        Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hO
    have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, g (e t) ∈ O → e t ∈ e' '' Ioo 0 1 := fun t ht htO => by
      obtain ⟨r, hr, hrt⟩ := hOA.subset ⟨htO, heA (Ioo_subset_Icc_self ht)⟩
      exact ⟨r, hr, hg.injOn (he'.mapsTo_Icc (Ioo_subset_Icc_self hr))
        (he.mapsTo_Icc (Ioo_subset_Icc_self ht)) hrt⟩
    have hall : Ioo (0 : ℝ) 1 ⊆ Ioo 0 1 ∩ (g ∘ e) ⁻¹' O := by
      refine isPreconnected_Ioo.subset_left_of_subset_union hU
        (v := Ioo 0 1 \ e ⁻¹' (e' '' Icc 0 1)) ?_ ?_ ?_ ⟨t₀, ht₀, ht₀, ?_⟩
      · have : IsOpen (Ioo (0 : ℝ) 1 ∩ e ⁻¹' (e' '' Icc 0 1)ᶜ) :=
          (he.continuousOn.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo
            hcl.isOpen_compl
        exact this
      · exact disjoint_left.2 fun t ht ht' =>
          ht'.2 (image_mono Ioo_subset_Icc_self (hmem t ht.1 ht.2))
      · intro t ht
        by_cases h : e t ∈ e' '' Icc 0 1
        · obtain ⟨r, hr, hrt⟩ := hmid t ht h
          refine Or.inl ⟨ht, (hOA.symm.subset ⟨r, hr, ?_⟩).1⟩
          rw [comp_apply, hrt]
          rfl
        · exact Or.inr ⟨ht, h⟩
      · obtain ⟨r, hr, hrz⟩ := hz
        refine (hOA.symm.subset ⟨r, hr, ?_⟩).1
        rw [comp_apply, hrz, ← e₀]
        rfl
    have hIoo : e '' Ioo 0 1 ⊆ e' '' Icc 0 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact image_mono Ioo_subset_Icc_self (hmem t ht (hall ht).2)
    have hc : ContinuousOn e (closure (Ioo (0 : ℝ) 1)) := by
      rw [closure_Ioo zero_ne_one]
      exact he.continuousOn
    have := hc.image_closure.trans (hcl.closure_subset_iff.2 hIoo)
    rwa [closure_Ioo zero_ne_one] at this
  have hsame' : ∀ e e' : ℝ → ℂ, IsDiscArc e → MapsTo (g ∘ e) (Icc 0 1) A → IsDiscArc e' →
      MapsTo (g ∘ e') (Icc 0 1) A → (e '' Ioo 0 1 ∩ e' '' Ioo 0 1).Nonempty →
      e '' Icc 0 1 = e' '' Icc 0 1 := fun e e' he heA he' he'A h =>
    (hsame e e' he heA he' he'A h).antisymm (hsame e' e he' he'A he heA (inter_comm _ _ ▸ h))
  -- two chords that start at one point have one image
  have hstart : ∀ e e' : ℝ → ℂ, IsDiscArc e → MapsTo (g ∘ e) (Icc 0 1) A → IsDiscArc e' →
      MapsTo (g ∘ e') (Icc 0 1) A → e 0 = e' 0 →
      e '' Icc 0 1 = e' '' Icc 0 1 := fun e e' he heA he' he'A h00 => by
    obtain ⟨c, hwc, hc0, hcA, hax⟩ := haxes (e 0) (mem_sphere_zero_iff_norm.2 he.norm_zero)
      (heA (left_mem_Icc.2 zero_le_one))
    obtain ⟨O, hO, hwO, hOsub⟩ := exists_germ_subset hZ hg he heA hwc hc0 hcA hax
    have hev : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] 0, (g ∘ e') t ∈ O :=
      (((hg.continuousOn.comp he'.continuousOn he'.mapsTo_Icc) 0
        (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).preimage_mem_nhdsWithin
          (hO.mem_nhds (by rwa [comp_apply, ← h00]))
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    obtain ⟨t, htO, ht⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨r, hr, hrt⟩ := hOsub (g (e' t))
      ⟨⟨htO, he'A (Ioo_subset_Icc_self ht)⟩, e' t, he'.mapsTo ht, rfl⟩
    refine hsame' e e' he heA he' he'A ⟨e' t, ⟨r, hr, ?_⟩, t, ht, rfl⟩
    exact hg.injOn (he.mapsTo_Icc (Ioo_subset_Icc_self hr))
      (he'.mapsTo_Icc (Ioo_subset_Icc_self ht)) hrt
  have hend : ∀ (e : ℝ → ℂ), IsDiscArc e → MapsTo (g ∘ e) (Icc 0 1) A → ∀ z ∈ e '' Icc 0 1,
      ‖z‖ = 1 → ∃ f : ℝ → ℂ, IsDiscArc f ∧ MapsTo (g ∘ f) (Icc 0 1) A ∧ f 0 = z ∧
        f '' Icc 0 1 = e '' Icc 0 1 := by
    rintro e he heA _ ⟨t, ht, rfl⟩ hn
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
    · exact ⟨e, he, heA, rfl, rfl⟩
    · exact ⟨fun s => e (1 - s), he.reverse,
        fun s hs => heA ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp, image_reverse_Icc e⟩
    · exact absurd hn (mem_ball_zero_iff.1 (he.mapsTo ht)).ne
  have hmeet : ∀ v w : W, (ch v '' Icc 0 1 ∩ ch w '' Icc 0 1).Nonempty →
      ch v '' Icc 0 1 = ch w '' Icc 0 1 := by
    rintro v w ⟨z, hzv, hzw⟩
    have hz : ‖z‖ ≤ 1 := by
      obtain ⟨t, ht, rfl⟩ := hzv
      exact mem_closedBall_zero_iff.1 ((hch v).mapsTo_Icc ht)
    rcases hz.lt_or_eq with h | h
    · have inner : ∀ e : ℝ → ℂ, IsDiscArc e → z ∈ e '' Icc 0 1 → z ∈ e '' Ioo 0 1 := by
        rintro e he ⟨t, ht, rfl⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
        exacts [absurd he.norm_zero h.ne, absurd he.norm_one h.ne, mem_image_of_mem e ht]
      exact hsame' _ _ (hch v) (hchA v) (hch w) (hchA w)
        ⟨z, inner _ (hch v) hzv, inner _ (hch w) hzw⟩
    · obtain ⟨f, hf, hfA, hf0, hfim⟩ := hend _ (hch v) (hchA v) z hzv h
      obtain ⟨f', hf', hf'A, hf'0, hf'im⟩ := hend _ (hch w) (hchA w) z hzw h
      rw [← hfim, ← hf'im, hstart f f' hf hfA hf' hf'A (hf0.trans hf'0.symm)]
  have : Finite W := hfin.to_subtype
  let Φ : W → Set ℂ := fun w => ch w '' Icc 0 1
  refine ⟨range Φ, inferInstance, fun S => ch S.2.choose, fun S => hch _, fun S T hST => ?_,
    fun S => hchA _, fun w hw hwA => ?_, fun z hz hzA => ?_⟩
  · exact disjoint_left.2 fun x hx hx' => hST (Subtype.ext (S.2.choose_spec.symm.trans
      ((hmeet _ _ ⟨x, hx, hx'⟩).trans T.2.choose_spec)))
  · refine ⟨⟨Φ ⟨w, hw, hwA⟩, mem_range_self _⟩, ?_⟩
    show w ∈ Φ _
    rw [(mem_range_self (f := Φ) ⟨w, hw, hwA⟩).choose_spec]
    exact ⟨0, left_mem_Icc.2 zero_le_one, hch0 _⟩
  · by_contra! hcon
    obtain ⟨hout, hC⟩ := hcon
    obtain ⟨u₁, hu₁, hu₁b⟩ := not_subset.1 hC
    set U := g '' ball 0 1 \ ⋃ w : W, (g ∘ ch w) '' Icc 0 1
    have hUo : IsOpen U := (hg.isOpen_image_ball hZ).sdiff
      (isClosed_iUnion_of_finite fun w => (isCompact_Icc.image_of_continuousOn
        (hg.continuousOn.comp (hch w).continuousOn (hch w).mapsTo_Icc)).isClosed)
    -- about every other point of the one-manifold there is nothing of the uncovered part
    have hoff : ∀ u ∈ A, u ∉ U → ∃ O, IsOpen O ∧ u ∈ O ∧ O ∩ A ∩ U = ∅ := fun u huA huU => by
      by_cases hub : u ∈ g '' closedBall 0 1
      swap
      · refine ⟨(g '' closedBall 0 1)ᶜ, hg.isCompact_image.isClosed.isOpen_compl, hub, ?_⟩
        rw [eq_empty_iff_forall_notMem]
        exact fun y ⟨⟨hy, _⟩, hyU⟩ => hy (image_mono ball_subset_closedBall hyU.1)
      obtain ⟨v, hv, rfl⟩ := hub
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
      · obtain ⟨w, t, ht, htv⟩ : ∃ w : W, g v ∈ (g ∘ ch w) '' Icc 0 1 := by
          by_contra! hno
          exact huU ⟨mem_image_of_mem g (mem_ball_zero_iff.2 h), by simpa using hno⟩
        have htI : t ∈ Ioo (0 : ℝ) 1 := by
          have e1 := hg.injOn ((hch w).mapsTo_Icc ht) hv htv
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
          exacts [absurd (e1 ▸ (hch w).norm_zero) h.ne, absurd (e1 ▸ (hch w).norm_one) h.ne, ht]
        obtain ⟨O, hO, hOA⟩ := hopen _ (hch w) (hchA w)
        refine ⟨O, hO, (hOA.symm.subset ⟨t, htI, htv⟩).1, ?_⟩
        rw [eq_empty_iff_forall_notMem]
        exact fun y ⟨hy, hyU⟩ => hyU.2 (mem_iUnion.2 ⟨w,
          image_mono Ioo_subset_Icc_self (hOA.subset hy)⟩)
      · set w : W := ⟨v, mem_sphere_zero_iff_norm.2 h, huA⟩
        obtain ⟨c, hwc, hc0, hcA, hax⟩ := haxes v w.2.1 huA
        have hv0 : ch w 0 = v := hch0 w
        obtain ⟨O, hO, hwO, hOsub⟩ := exists_germ_subset hZ hg (hch w) (hchA w)
          (by rwa [hv0]) (by rwa [hv0]) hcA hax
        refine ⟨O, hO, by rwa [hv0] at hwO, ?_⟩
        rw [eq_empty_iff_forall_notMem]
        exact fun y ⟨hy, hyU⟩ => hyU.2 (mem_iUnion.2 ⟨w,
          image_mono Ioo_subset_Icc_self (hOsub y ⟨hy, hyU.1⟩)⟩)
    choose! O hO huO hOU using hoff
    have hzU : g z ∈ U := by
      refine ⟨mem_image_of_mem g hz, fun hmem => ?_⟩
      obtain ⟨w, t, ht, htz⟩ := mem_iUnion.1 hmem
      refine hout ⟨Φ w, mem_range_self w⟩ ?_
      show z ∈ Φ _
      rw [(mem_range_self (f := Φ) w).choose_spec]
      exact ⟨t, ht, hg.injOn ((hch w).mapsTo_Icc ht) (ball_subset_closedBall hz) htz⟩
    obtain ⟨y, hyC, hyU, hyV⟩ := isPreconnected_connectedComponentIn (F := A) (x := g z) U
      (⋃ u ∈ A \ U, O u) hUo (isOpen_biUnion fun u hu => hO u hu.1 hu.2)
      (fun y hy => (em (y ∈ U)).imp id fun hyU =>
        mem_biUnion ⟨connectedComponentIn_subset _ _ hy, hyU⟩
          (huO y (connectedComponentIn_subset _ _ hy) hyU))
      ⟨g z, mem_connectedComponentIn hzA, hzU⟩
      ⟨u₁, hu₁, mem_biUnion ⟨connectedComponentIn_subset _ _ hu₁, fun hh => hu₁b hh.1⟩
        (huO u₁ (connectedComponentIn_subset _ _ hu₁) fun hh => hu₁b hh.1)⟩
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hyV
    exact eq_empty_iff_forall_notMem.1 (hOU u hu.1 hu.2) y
      ⟨⟨hyu, connectedComponentIn_subset _ _ hyC⟩, hyU⟩

end Sutured

end Canon

end

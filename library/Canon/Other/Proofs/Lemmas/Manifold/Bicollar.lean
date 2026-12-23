import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocalAtTarget

/-!
# Bicollars

The two sides of a bicollared subset, and local bicollars under open embeddings and unions.
-/

noncomputable section

open Set Topology

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {S : Set M}

theorem IsTwoSided.isLocallyBicollared (h : IsTwoSided S) : IsLocallyBicollared S := by
  obtain ⟨c, hc, hc₀⟩ := h
  intro x
  exact ⟨univ, isOpen_univ, mem_univ x,
    c ∘ (Homeomorph.Set.univ S).prodCongr (Homeomorph.refl _),
    hc.comp (Homeomorph.isOpenEmbedding _), fun u => hc₀ u.1⟩

theorem isLocallyBicollared_empty : IsLocallyBicollared (∅ : Set M) := fun x => x.2.elim

/-- A bicollar may be cut down to any neighbourhood of one of its middle points. -/
theorem exists_bicollar_subset {U : Set S} {c : U × Ioo (-1 : ℝ) 1 → M} (hU : IsOpen U)
    (hc : IsOpenEmbedding c) (hc₀ : ∀ u : U, c (u, ⟨0, by simp⟩) = u.1) {x : S} (hx : x ∈ U)
    {W : Set M} (hW : IsOpen W) (hxW : (x : M) ∈ W) :
    ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ ∃ d : V × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding d ∧
      (∀ v : V, d (v, ⟨0, by simp⟩) = v.1) ∧ range d ⊆ W := by
  have hpre : IsOpen (c ⁻¹' W) := hW.preimage hc.continuous
  obtain ⟨A, B, hA, hB, hxA, hB0, hAB⟩ := isOpen_prod_iff.1 hpre ⟨x, hx⟩ ⟨0, by simp⟩
    (by simpa [hc₀] using hxW)
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB _ hB0
  have hr : 0 < min ε 1 := lt_min hε one_pos
  let sc : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t => ⟨min ε 1 * (t : ℝ), by
    have h1 := t.2.1; have h2 := t.2.2; have h3 := min_le_right ε (1 : ℝ)
    constructor <;> nlinarith⟩
  have hsc : IsOpenEmbedding sc := by
    refine (isOpen_Ioo.isOpenEmbedding_subtypeVal (X := ℝ)).of_comp_iff sc |>.1 ?_
    exact (Homeomorph.mulLeft₀ _ hr.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  let V : Set S := Subtype.val '' A
  have hVU : V ⊆ U := by
    rintro _ ⟨a, -, rfl⟩
    exact a.2
  refine ⟨V, hU.isOpenEmbedding_subtypeVal.isOpenMap _ hA, ⟨_, hxA, rfl⟩,
    fun p => c (inclusion hVU p.1, sc p.2), hc.comp ((hU.isOpenEmbedding_subtypeVal.of_comp_iff _
      |>.1 (hU.isOpenEmbedding_subtypeVal.isOpenMap _ hA).isOpenEmbedding_subtypeVal).prodMap hsc),
    fun v => ?_, ?_⟩
  · have : sc ⟨0, by simp⟩ = ⟨0, by simp⟩ := Subtype.ext (by simp [sc])
    simp only [this]
    exact hc₀ _
  · rintro _ ⟨⟨v, t⟩, rfl⟩
    obtain ⟨a, ha, hav⟩ := v.2
    have hva : inclusion hVU v = a := Subtype.ext hav.symm
    refine hAB ⟨hva ▸ ha, hεB ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have ht : |(t : ℝ)| < 1 := abs_lt.2 t.2
    simp only [sc, sub_zero, abs_mul, abs_of_pos hr]
    nlinarith [min_le_left ε (1 : ℝ), abs_nonneg (t : ℝ)]

/-- Local bicollars pull back along open embeddings. -/
theorem IsLocallyBicollared.preimage (h : IsLocallyBicollared S) {f : N → M}
    (hf : IsOpenEmbedding f) : IsLocallyBicollared (f ⁻¹' S) := by
  intro x
  obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := h ⟨f x, x.2⟩
  obtain ⟨V, hV, hxV, d, hd, hd₀, hdr⟩ :=
    exists_bicollar_subset hU hc hc₀ hxU hf.isOpen_range (mem_range_self x.1)
  let e : f ⁻¹' S → S := S.restrictPreimage f
  have he : IsOpenEmbedding e := hf.restrictPreimage S
  refine ⟨e ⁻¹' V, hV.preimage he.continuous, hxV,
    fun p => (hdr (mem_range_self (V.restrictPreimage e p.1, p.2))).choose, ?_, fun u => ?_⟩
  · refine (hf.of_comp_iff _).1 ?_
    convert hd.comp ((he.restrictPreimage V).prodMap IsOpenEmbedding.id) using 1
    exact funext fun p => (hdr (mem_range_self (V.restrictPreimage e p.1, p.2))).choose_spec
  · refine hf.injective ?_
    rw [(hdr (mem_range_self (V.restrictPreimage e u, _))).choose_spec, hd₀]
    rfl

/-- Local bicollars push forward along open embeddings. -/
theorem IsLocallyBicollared.image (h : IsLocallyBicollared S) {f : M → N}
    (hf : IsOpenEmbedding f) : IsLocallyBicollared (f '' S) := by
  rintro ⟨_, x, hx, rfl⟩
  obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := h ⟨x, hx⟩
  let φ : S ≃ₜ f '' S := hf.isEmbedding.homeomorphImage S
  refine ⟨φ '' U, φ.isOpenMap _ hU, ⟨_, hxU, rfl⟩,
    f ∘ c ∘ (φ.image U).symm.prodCongr (Homeomorph.refl _),
    hf.comp (hc.comp (Homeomorph.isOpenEmbedding _)), fun u => ?_⟩
  obtain ⟨w, rfl⟩ := (φ.image U).surjective u
  simp only [Function.comp_apply, Homeomorph.coe_prodCongr, Prod.map_apply,
    Homeomorph.symm_apply_apply, Homeomorph.refl_apply, id_eq, hc₀]
  rfl

/-- Being locally bicollared can be checked on open pieces of the space. -/
theorem IsLocallyBicollared.of_pieces (h : ∀ x : S, ∃ (X : Type*) (_ : TopologicalSpace X)
    (f : X → M), IsOpenEmbedding f ∧ (x : M) ∈ range f ∧ IsLocallyBicollared (f ⁻¹' S)) :
    IsLocallyBicollared S := by
  rintro ⟨x, hx⟩
  obtain ⟨X, _, f, hf, ⟨a, ha⟩, hb⟩ := h ⟨x, hx⟩
  obtain ⟨U, hU, haU, c, hc, hc₀⟩ := hb ⟨a, show f a ∈ S from ha ▸ hx⟩
  let ψ : U ≃ₜ S.restrictPreimage f '' U := (hf.restrictPreimage S).isEmbedding.homeomorphImage U
  refine ⟨_, (hf.restrictPreimage S).isOpenMap _ hU, ⟨_, haU, Subtype.ext ha⟩,
    f ∘ c ∘ ψ.symm.prodCongr (Homeomorph.refl _),
    hf.comp (hc.comp (Homeomorph.isOpenEmbedding _)), fun u => ?_⟩
  obtain ⟨w, rfl⟩ := ψ.surjective u
  simp only [Function.comp_apply, Homeomorph.coe_prodCongr, Prod.map_apply,
    Homeomorph.symm_apply_apply, Homeomorph.refl_apply, id_eq, hc₀]
  rfl

/-- A union of two disjoint closed, locally bicollared subsets is locally bicollared. -/
theorem IsLocallyBicollared.union {A B : Set M} (hA : IsLocallyBicollared A)
    (hB : IsLocallyBicollared B) (hcA : IsClosed A) (hcB : IsClosed B) (hd : Disjoint A B) :
    IsLocallyBicollared (A ∪ B) := by
  have key : ∀ {C D : Set M}, IsLocallyBicollared C → IsClosed D → Disjoint C D →
      ∀ T, T = C ∪ D → ∀ x : T, (x : M) ∈ C → ∃ U : Set T, IsOpen U ∧ x ∈ U ∧
        ∃ c : U × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ ∀ u : U, c (u, ⟨0, by simp⟩) = u.1 := by
    rintro C D hC hD hCD T rfl x hx
    obtain ⟨U, hU, hxU, c, hc, hc₀⟩ := hC ⟨x, hx⟩
    have hi : IsOpenEmbedding (inclusion (subset_union_left : C ⊆ C ∪ D)) := by
      refine ⟨.inclusion _, ?_⟩
      rw [range_inclusion]
      have : {y : (C ∪ D : Set M) | (y : M) ∈ C} = Subtype.val ⁻¹' Dᶜ := by
        ext y
        exact ⟨fun h => disjoint_left.1 hCD h, fun h => y.2.resolve_right h⟩
      rw [this]
      exact hD.isOpen_compl.preimage continuous_subtype_val
    let ψ : U ≃ₜ inclusion (subset_union_left : C ⊆ C ∪ D) '' U :=
      hi.isEmbedding.homeomorphImage U
    refine ⟨_, hi.isOpenMap _ hU, ⟨_, hxU, rfl⟩, c ∘ ψ.symm.prodCongr (Homeomorph.refl _),
      hc.comp (Homeomorph.isOpenEmbedding _), fun u => ?_⟩
    obtain ⟨w, rfl⟩ := ψ.surjective u
    simp only [Function.comp_apply, Homeomorph.coe_prodCongr, Prod.map_apply,
      Homeomorph.symm_apply_apply, Homeomorph.refl_apply, id_eq, hc₀]
    rfl
  intro x
  rcases x.2 with hx | hx
  · exact key hA hcB hd _ rfl x hx
  · exact key hB hcA hd.symm _ (union_comm A B) x hx

/-- A bicollared subset divides a neighbourhood of itself into two disjoint open sides, and
each of its points is adherent to both. -/
theorem IsTwoSided.exists_sides (h : IsTwoSided S) :
    ∃ U A B : Set M, IsOpen U ∧ S ⊆ U ∧ IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      A ∪ B = U \ S ∧ S ⊆ closure A ∧ S ⊆ closure B := by
  obtain ⟨c, hc, hc₀⟩ := h
  have hval : Continuous fun p : S × Ioo (-1 : ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hopen : IsOpenMap fun p : S × Ioo (-1 : ℝ) 1 => (p.2 : ℝ) :=
    isOpen_Ioo.isOpenMap_subtype_val.comp isOpenMap_snd
  have hS : ∀ p, c p ∈ S ↔ (p.2 : ℝ) = 0 := by
    intro p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have := congrArg (fun q => (q.2 : ℝ)) (hc.injective (hc₀ ⟨c p, hp⟩))
      simpa using this.symm
    · have : p = (p.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hp)
      rw [this, hc₀]
      exact p.1.2
  refine ⟨range c, c '' {p | 0 < (p.2 : ℝ)}, c '' {p | (p.2 : ℝ) < 0}, hc.isOpen_range,
    fun x hx => ⟨_, hc₀ ⟨x, hx⟩⟩, hc.isOpenMap _ (isOpen_lt continuous_const hval),
    hc.isOpenMap _ (isOpen_lt hval continuous_const), ?_, ?_, ?_, ?_⟩
  · rw [disjoint_image_iff hc.injective, Set.disjoint_left]
    intro p hp hp'
    exact lt_asymm (a := (p.2 : ℝ)) hp' hp
  · ext y
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨mem_range_self p, fun h => (ne_of_gt hp) ((hS p).1 h)⟩
      · exact ⟨mem_range_self p, fun h => (ne_of_lt hp) ((hS p).1 h)⟩
    · rintro ⟨⟨p, rfl⟩, hp⟩
      rcases lt_trichotomy (p.2 : ℝ) 0 with h | h | h
      · exact Or.inr ⟨p, h, rfl⟩
      · exact absurd ((hS p).2 h) hp
      · exact Or.inl ⟨p, h, rfl⟩
  all_goals intro x hx
  · refine image_closure_subset_closure_image hc.continuous
      ⟨(⟨x, hx⟩, ⟨0, by simp⟩), ?_, hc₀ ⟨x, hx⟩⟩
    change _ ∈ closure ((fun p : S × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) ⁻¹' Ioi 0)
    rw [← hopen.preimage_closure_eq_closure_preimage hval, closure_Ioi]
    simp
  · refine image_closure_subset_closure_image hc.continuous
      ⟨(⟨x, hx⟩, ⟨0, by simp⟩), ?_, hc₀ ⟨x, hx⟩⟩
    change _ ∈ closure ((fun p : S × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) ⁻¹' Iio 0)
    rw [← hopen.preimage_closure_eq_closure_preimage hval, closure_Iio]
    simp

/-- A point of a bicollared subset has a neighbourhood inside which no smaller neighbourhood stays
preconnected when the subset is removed. -/
theorem IsTwoSided.exists_not_isPreconnected_diff (h : IsTwoSided S) {x : M} (hx : x ∈ S) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ V ∈ 𝓝 x, V ⊆ U → ¬ IsPreconnected (V \ S) := by
  obtain ⟨U, A, B, hU, hSU, hA, hB, hd, hAB, hxA, hxB⟩ := h.exists_sides
  refine ⟨U, hU, hSU hx, fun V hV hVU hconn => ?_⟩
  obtain ⟨a, haV, haA⟩ := mem_closure_iff_nhds.1 (hxA hx) V hV
  obtain ⟨b, hbV, hbB⟩ := mem_closure_iff_nhds.1 (hxB hx) V hV
  have hsub : V \ S ⊆ A ∪ B := by
    rw [hAB]; exact sdiff_subset_sdiff_left hVU
  have hnS : ∀ y ∈ A ∪ B, y ∉ S := by
    rw [hAB]; exact fun y hy => hy.2
  obtain ⟨y, -, hyA, hyB⟩ := hconn A B hA hB hsub ⟨a, ⟨haV, hnS a (Or.inl haA)⟩, haA⟩
    ⟨b, ⟨hbV, hnS b (Or.inr hbB)⟩, hbB⟩
  exact Set.disjoint_left.1 hd hyA hyB

/-- A bicollared subset has no interior points. -/
theorem IsTwoSided.interior_eq_empty (h : IsTwoSided S) : interior S = ∅ := by
  rw [← subset_empty_iff]
  intro x hx
  obtain ⟨U, hU, hxU, hV⟩ := h.exists_not_isPreconnected_diff (interior_subset hx)
  refine hV (interior S ∩ U) ((isOpen_interior.inter hU).mem_nhds ⟨hx, hxU⟩) inter_subset_right ?_
  have : (interior S ∩ U) \ S = ∅ := by
    rw [sdiff_eq_empty]; exact inter_subset_left.trans interior_subset
  rw [this]
  exact isPreconnected_empty

/-- A subset crossed by a twisted band is not two-sided. The band is given by an open map from
`E × (-1, 1)` that meets the subset exactly in the middle level and repeats after a translation
of `E` with the levels reversed. -/
theorem not_isTwoSided_of_twist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E × Ioo (-1 : ℝ) 1 → M) (hg : Continuous g) (hgo : IsOpenMap g)
    (hgS : ∀ q, g q ∈ S ↔ (q.2 : ℝ) = 0) (v : E)
    (htwist : ∀ e (s s' : Ioo (-1 : ℝ) 1), (s' : ℝ) = -s → g (e + v, s') = g (e, s)) :
    ¬ IsTwoSided S := by
  intro h
  obtain ⟨U, A, B, hU, hSU, hA, hB, hd, hAB, hSA, hSB⟩ := h.exists_sides
  have hnS : ∀ y ∈ A ∪ B, y ∉ S := by
    rw [hAB]; exact fun y hy => hy.2
  let up : Set M → Set E := fun C => {e | ∃ ε > 0, ∀ q : E × Ioo (-1 : ℝ) 1,
    dist q.1 e < ε → 0 < (q.2 : ℝ) → (q.2 : ℝ) < ε → g q ∈ C}
  have hup : ∀ C, IsOpen (up C) := fun C => Metric.isOpen_iff.2 fun e ⟨ε, hε, he⟩ =>
    ⟨ε / 2, half_pos hε, fun e' he' => ⟨ε / 2, half_pos hε, fun q hq h0 h1 => he q (by
      have := dist_triangle q.1 e' e
      rw [Metric.mem_ball] at he'
      linarith) h0 (by linarith)⟩⟩
  have key : ∀ e, (e ∈ up A ∧ e + v ∈ up B) ∨ (e ∈ up B ∧ e + v ∈ up A) := by
    intro e
    have hmem : g (e, ⟨0, by simp⟩) ∈ S := (hgS _).2 rfl
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 ((hU.preimage hg).mem_nhds (hSU hmem))
    let ε : ℝ := min δ 1
    have hε : 0 < ε := lt_min hδ one_pos
    have half : ∀ J : Set ℝ, IsPreconnected J → (∀ s ∈ J, |s| < ε ∧ s ≠ 0) →
        (∀ q : E × Ioo (-1 : ℝ) 1, dist q.1 e < ε → (q.2 : ℝ) ∈ J → g q ∈ A) ∨
        ∀ q : E × Ioo (-1 : ℝ) 1, dist q.1 e < ε → (q.2 : ℝ) ∈ J → g q ∈ B := by
      intro J hJ hJε
      have hsub : J ⊆ range (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) := fun s hs => by
        have := (hJε s hs).1.trans_le (min_le_right δ 1)
        rw [abs_lt] at this
        exact ⟨⟨s, this⟩, rfl⟩
      let R : Set (E × Ioo (-1 : ℝ) 1) := Metric.ball e ε ×ˢ (Subtype.val ⁻¹' J)
      have hR : IsPreconnected (g '' R) :=
        ((convex_ball e ε).isPreconnected.prod (IsInducing.subtypeVal.isPreconnected_image.1 (by
          rwa [image_preimage_eq_of_subset hsub]))).image _ hg.continuousOn
      have hRAB : g '' R ⊆ A ∪ B := by
        rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
        rw [hAB]
        refine ⟨hδU ?_, fun hq => (hJε _ hq2).2 ((hgS q).1 hq)⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq]
        exact ⟨(Metric.mem_ball.1 hq1).trans_le (min_le_left _ _),
          by simpa using (hJε _ hq2).1.trans_le (min_le_left _ _)⟩
      rcases hR.subset_or_subset hA hB hd hRAB with h' | h'
      · exact Or.inl fun q hq hqJ => h' (mem_image_of_mem _ ⟨hq, hqJ⟩)
      · exact Or.inr fun q hq hqJ => h' (mem_image_of_mem _ ⟨hq, hqJ⟩)
    have both : ∀ C D : Set M, Disjoint C D → S ⊆ closure D → (∀ y ∈ D, y ∉ S) →
        (∀ q : E × Ioo (-1 : ℝ) 1, dist q.1 e < ε → (q.2 : ℝ) ∈ Ioo 0 ε → g q ∈ C) →
        (∀ q : E × Ioo (-1 : ℝ) 1, dist q.1 e < ε → (q.2 : ℝ) ∈ Ioo (-ε) 0 → g q ∈ C) →
        False := by
      intro C D hCD hD hDS hu hl
      obtain ⟨_, ⟨q, hq, rfl⟩, hqD⟩ := mem_closure_iff_nhds.1 (hD hmem) _
        (hgo.image_mem_nhds (Metric.ball_mem_nhds _ hε))
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Real.dist_eq] at hq
      simp only [sub_zero, abs_lt] at hq
      rcases lt_trichotomy (q.2 : ℝ) 0 with h0 | h0 | h0
      · exact Set.disjoint_left.1 hCD (hl q hq.1 ⟨hq.2.1, h0⟩) hqD
      · exact hDS _ hqD ((hgS q).2 h0)
      · exact Set.disjoint_left.1 hCD (hu q hq.1 ⟨h0, hq.2.2⟩) hqD
    have shift : ∀ C : Set M,
        (∀ q : E × Ioo (-1 : ℝ) 1, dist q.1 e < ε → (q.2 : ℝ) ∈ Ioo (-ε) 0 → g q ∈ C) →
        e + v ∈ up C := by
      intro C hC
      refine ⟨ε, hε, fun q hq h0 h1 => ?_⟩
      let s : Ioo (-1 : ℝ) 1 := ⟨-(q.2 : ℝ), by constructor <;> linarith [q.2.2.1, q.2.2.2]⟩
      have := hC (q.1 - v, s) (by simpa [← dist_add_right (q.1 - v) e v] using hq)
        ⟨by simpa [s] using h1, by simpa [s] using h0⟩
      rwa [← htwist (q.1 - v) s q.2 (by simp [s]), sub_add_cancel] at this
    rcases half (Ioo 0 ε) isPreconnected_Ioo fun s hs =>
        ⟨by rw [abs_of_pos hs.1]; exact hs.2, hs.1.ne'⟩ with hu | hu <;>
      rcases half (Ioo (-ε) 0) isPreconnected_Ioo fun s hs =>
        ⟨by rw [abs_of_neg hs.2]; linarith [hs.1], hs.2.ne⟩ with hl | hl
    · exact (both A B hd hSB (fun y hy => hnS y (Or.inr hy)) hu hl).elim
    · exact Or.inl ⟨⟨ε, hε, fun q hq h0 h1 => hu q hq ⟨h0, h1⟩⟩, shift B hl⟩
    · exact Or.inr ⟨⟨ε, hε, fun q hq h0 h1 => hu q hq ⟨h0, h1⟩⟩, shift A hl⟩
    · exact (both B A hd.symm hSA (fun y hy => hnS y (Or.inl hy)) hu hl).elim
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ : (up A).Nonempty ∧ (up B).Nonempty := by
    rcases key 0 with h | h
    · exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
    · exact ⟨⟨_, h.2⟩, ⟨_, h.1⟩⟩
  obtain ⟨e, -, ⟨ε, hε, h1⟩, ε', hε', h2⟩ := isPreconnected_univ (up A) (up B) (hup A) (hup B)
    (fun e _ => (key e).imp And.left And.left) ⟨a, mem_univ a, ha⟩ ⟨b, mem_univ b, hb⟩
  let t : ℝ := min (min ε ε') 1 / 2
  have ht : 0 < t := half_pos (lt_min (lt_min hε hε') one_pos)
  have ht1 : t < 1 := by
    have := min_le_right (min ε ε') 1
    change min (min ε ε') 1 / 2 < 1
    linarith
  have htε : t < ε ∧ t < ε' := by
    change min (min ε ε') 1 / 2 < ε ∧ min (min ε ε') 1 / 2 < ε'
    constructor <;>
      linarith [min_le_left (min ε ε') 1, min_le_left ε ε', min_le_right ε ε',
        lt_min (lt_min hε hε') one_pos]
  exact Set.disjoint_left.1 hd (h1 (e, ⟨t, by linarith, ht1⟩) (by simpa using hε) ht htε.1)
    (h2 (e, ⟨t, by linarith, ht1⟩) (by simpa using hε') ht htε.2)

end Canon

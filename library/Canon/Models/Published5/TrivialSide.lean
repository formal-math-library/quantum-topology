/-
Discs that a boundary pattern meets in a cone.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.Radial
import Canon.Lemmas.Published5.DiscSides
import Canon.Models.Published5.PatternGraph

/-!
# Trivial sides without a cone

Let a curve cross a boundary pattern in at most three points, and let it bound a disc.  The pattern
meets the disc in a cone as soon as it has no closed curve and at most one vertex in the disc.

## Main results

* `Published5.isTrivialSide_of_subsingleton_vertices`
-/

open Set Topology MarkedSurface

namespace Published5

variable {S : Type*} [TopologicalSpace S] [T2Space S] {P B C : Set S}

/-- A vertex of a boundary pattern has valence three: if finitely many arcs from the vertex, which
meet in the vertex only, make up the pattern near it, there are three. -/
theorem IsBoundaryPattern.card_eq_three (hP : IsBoundaryPattern P) {ι : Type*} {v : S} {y : ι → S}
    {ρ : ι → Set S} (hv : v ∈ vertices P) (t : Finset ι)
    (hρ : ∀ i ∈ t, Jordan.IsArc (ρ i) v (y i)) (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ρ i ∩ ρ j ⊆ {v})
    {U : Set S} (hU : IsOpen U) (hvU : v ∈ U) (hPU : P ∩ U = (⋃ i ∈ t, ρ i) ∩ U) : t.card = 3 := by
  obtain ⟨dirs, hc, hn, e, he, he0, hP'⟩ := (hP.2 v hv.1).resolve_left hv.2
  obtain ⟨D, hDc, hDn, hD⟩ := exists_star_biUnion ⟨e, he, he0⟩ t hρ hd
  obtain ⟨e', he', he0', hP''⟩ : ∃ e' : OpenPartialHomeomorph S ℂ, v ∈ e'.source ∧ e' v = 0 ∧
      e' '' (P ∩ e'.source) = MarkedSurface.star D ∩ e'.target := by
    obtain ⟨e₁, he₁, he₁0, hP₁⟩ := hD
    refine ⟨e₁.restrOpen U hU, ⟨he₁, hvU⟩, he₁0,
      (image_inter_source_eq_iff _).2 fun x hx => ?_⟩
    have hx' : x ∈ e₁.source ∧ x ∈ U := hx
    have hxU := Set.ext_iff.1 hPU x
    have h := (image_inter_source_eq_iff e₁).1 hP₁ x hx'.1
    exact ⟨fun hxP => h.1 (hxU.1 ⟨hxP, hx'.2⟩).1, fun hxD => (hxU.2 ⟨h.2 hxD, hx'.2⟩).1⟩
  rw [← hDc, ← hc]
  exact (card_eq_of_charts hn hDn e e' he he0 hP' he' he0' hP'').symm

/-- A boundary pattern transverse to the boundary circle of a disc is a tangle in the disc. -/
theorem isDiskTangle (hP : IsBoundaryPattern P) (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hPC : Transverse ∅ P C) (hfin : (P ∩ C).Finite) : IsDiskTangle (vertices P) B C P ∅ where
  disk := hB
  isOpen := hBo
  closed := hP.1.isClosed
  finite_corners := finite_empty
  finite_inter := hfin
  crosses x hx _ := hPC.1 x hx (notMem_empty x)
  diagram := ⟨P, hP.isCurveDiagram, rfl⟩

omit [T2Space S] in
/-- A curve transverse to a boundary pattern avoids its vertices. -/
theorem notMem_vertices_of_transverse (hPC : Transverse ∅ P C) {x : S} (hx : x ∈ C) :
    x ∉ vertices P := fun hv => by
  obtain ⟨e, he, he0, hP, -⟩ := hPC.1 x ⟨hv.1, hx⟩ (notMem_empty x)
  exact hv.2 ⟨e, he, he0, hP⟩

/-- **Trivial sides.**  A disc is a trivial side of its boundary circle if the circle crosses the
boundary pattern in at most three points and the pattern has no closed curve and at most one vertex
in the disc. -/
theorem isTrivialSide_of_subsingleton_vertices (hP : IsBoundaryPattern P) (hB : IsDisk B C)
    (hBo : IsOpen (B \ C)) (hPC : Transverse ∅ P C) (hcard : (P ∩ C).encard ≤ 3)
    (hloop : ∀ J ⊆ P ∩ B, ¬ Jordan.IsJordanCurve J) (hv : (vertices P ∩ B).Subsingleton) :
    IsTrivialSide P C B := by
  classical
  have hPCfin : (P ∩ C).Finite := finite_of_encard_le_coe hcard
  have htangle := isDiskTangle hP hB hBo hPC hPCfin
  have hc : tangleCrossings (vertices P) B C P = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨-, hxv, hx⟩ := hx
    obtain ⟨e, hxe, hx0, he⟩ := id hx
    refine IsBoundaryPattern.not_isCrossing x ⟨?_, hxv, hx⟩
    exact ((image_inter_source_eq_iff e).1 he x hxe).2 (hx0 ▸ Or.inl rfl)
  have hl : tangleLoops (vertices P) B C P = ∅ := eq_empty_iff_forall_notMem.2 fun J hJ =>
    hloop J (fun x hx => ⟨(hJ.2.1 hx).1, (hJ.2.1 hx).2.1⟩) hJ.1
  obtain ⟨𝒜, hfin, hsub, hcov, hpair, hshape⟩ := htangle.exists_finite_arcs hc hl (by simp)
  rw [union_empty] at hcov
  have hCv : ∀ x ∈ C, x ∉ vertices P := fun x hx => notMem_vertices_of_transverse hPC hx
  -- every strand is an arc
  have harc : ∀ σ ∈ 𝒜, ∃ u v, Jordan.IsArc σ u v ∧ σ ∩ (C ∪ vertices P) = {u, v} := by
    intro σ hσ
    rcases hshape σ hσ with ⟨u, v, h, huv, -⟩ | ⟨hJ, -⟩
    · exact ⟨u, v, h, huv⟩
    · exact absurd hJ (hloop σ ((subset_sUnion_of_mem hσ).trans hsub))
  have hσP : ∀ σ ∈ 𝒜, σ ⊆ P ∩ B := fun σ hσ => (subset_sUnion_of_mem hσ).trans hsub
  -- every strand ends on the boundary circle
  have hend : ∀ σ ∈ 𝒜, ∃ u ∈ σ, u ∈ C := by
    intro σ hσ
    obtain ⟨u, w, h, huw⟩ := harc σ hσ
    have hu : u ∈ σ ∩ (C ∪ vertices P) := huw ▸ mem_insert u _
    have hw : w ∈ σ ∩ (C ∪ vertices P) := huw ▸ mem_insert_of_mem u rfl
    rcases hu.2 with hu' | hu'
    · exact ⟨u, hu.1, hu'⟩
    · refine ⟨w, hw.1, hw.2.resolve_right fun hw' => h.ne ?_⟩
      exact hv ⟨hu', (hσP σ hσ hu.1).2⟩ ⟨hw', (hσP σ hσ hw.1).2⟩
  rcases (vertices P ∩ B).eq_empty_or_nonempty with h0 | ⟨v, hvP, hvB⟩
  · rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨σ, hσ⟩
    · -- the pattern misses the disc
      obtain ⟨f, hf, rfl, hfC⟩ := hB
      refine ⟨f, ∅, hf, rfl, hfC, by simp, Set.ext fun z => ?_⟩
      refine iff_of_false (fun hz => ?_) (by simp [MarkedSurface.star])
      simpa using hcov (show f z ∈ P ∩ range f from ⟨hz, mem_range_self z⟩)
    · -- the pattern cuts the disc in one arc
      have hno : ∀ x ∈ B, x ∉ vertices P := fun x hxB hx => notMem_empty x (h0 ▸ ⟨hx, hxB⟩)
      have hends : ∀ σ ∈ 𝒜, ∃ u w, Jordan.IsArc σ u w ∧ σ ∩ C = {u, w} := by
        intro σ hσ
        obtain ⟨u, w, h, huw⟩ := harc σ hσ
        refine ⟨u, w, h, huw ▸ ?_⟩
        rw [inter_union_distrib_left, eq_comm, union_eq_left]
        exact fun x hx => absurd hx.2 (hno x (hσP σ hσ hx.1).2)
      obtain ⟨u, w, h, huw⟩ := hends σ hσ
      have huC : u ∈ σ ∩ C := huw ▸ mem_insert u _
      have hwC : w ∈ σ ∩ C := huw ▸ mem_insert_of_mem u rfl
      have hall : ∀ σ' ∈ 𝒜, σ' = σ := by
        intro σ' hσ'
        by_contra hne
        obtain ⟨u', w', h', huw'⟩ := hends σ' hσ'
        have hu' : u' ∈ σ' ∩ C := huw' ▸ mem_insert u' _
        have hw' : w' ∈ σ' ∩ C := huw' ▸ mem_insert_of_mem u' rfl
        have hd : ∀ x ∈ σ', ∀ z ∈ σ, x ≠ z := fun x hx z hz hxz =>
          hno x (hσP σ' hσ' hx).2 (hpair σ' hσ' σ hσ hne ⟨hx, hxz ▸ hz⟩)
        have h4 : ({u', w', u, w} : Set S).encard = 4 := by
          rw [encard_insert_of_notMem, encard_insert_of_notMem, encard_pair h.ne]
          · norm_num
          · simp [hd w' hw'.1 u huC.1, hd w' hw'.1 w hwC.1]
          · simp [h'.ne, hd u' hu'.1 u huC.1, hd u' hu'.1 w hwC.1]
        have hle : ({u', w', u, w} : Set S).encard ≤ (P ∩ C).encard := by
          refine encard_le_encard ?_
          rintro x (rfl | rfl | rfl | rfl)
          exacts [⟨(hσP σ' hσ' hu'.1).1, hu'.2⟩, ⟨(hσP σ' hσ' hw'.1).1, hw'.2⟩,
            ⟨(hσP σ hσ huC.1).1, huC.2⟩, ⟨(hσP σ hσ hwC.1).1, hwC.2⟩]
        exact absurd ((h4 ▸ hle).trans hcard) (by decide)
      obtain ⟨p, hp, hpu, hpw⟩ := h.exists_mem_ne
      obtain ⟨A₁, A₂, h₁, h₂, hun, hint⟩ := h.exists_split hp hpu hpw
      have hpC : p ∉ C := fun hpC => by
        have : p ∈ σ ∩ C := ⟨hp, hpC⟩
        rw [huw] at this
        exact this.elim hpu hpw
      have hA₁ : A₁ ⊆ σ := hun ▸ subset_union_left
      have hA₂ : A₂ ⊆ σ := hun ▸ subset_union_right
      -- each half ends on the circle in one point
      have h₁C : A₁ ∩ C = {u} := by
        refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨h₁.left_mem, huC.2⟩)
        refine (huw.le ⟨hA₁ hx.1, hx.2⟩).resolve_right fun hxw => hpC ?_
        have : w ∈ A₁ ∩ A₂ := ⟨hxw ▸ hx.1, h₂.right_mem⟩
        rw [hint] at this
        exact this ▸ hwC.2
      have h₂C : A₂ ∩ C = {w} := by
        refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨h₂.right_mem, hwC.2⟩)
        refine (huw.le ⟨hA₂ hx.1, hx.2⟩).resolve_left fun hxu => hpC ?_
        have : u ∈ A₁ ∩ A₂ := ⟨h₁.left_mem, hxu ▸ hx.1⟩
        rw [hint] at this
        exact this ▸ huC.2
      have hPB : P ∩ B = ⋃ i, ![A₁, A₂] i := by
        rw [(eq_singleton_iff_unique_mem.2 ⟨hσ, hall⟩ : 𝒜 = {σ}), sUnion_singleton] at hsub hcov
        rw [hcov.antisymm hsub, ← hun]
        ext x
        simp [Fin.exists_fin_two]
      obtain ⟨f, dirs, hf, hfB, hfC, -, hdirs, hfP⟩ := hB.exists_radial (K₀ := P)
        ⟨(hσP σ hσ hp).2, hpC⟩ 2 ![A₁, A₂] ![u, w]
        (Fin.forall_fin_two.2 ⟨h₁.symm, h₂⟩) (Fin.forall_fin_two.2 ⟨h₁C, h₂C⟩)
        (Fin.forall_fin_two.2 ⟨fun x hx => (hσP σ hσ (hA₁ hx)).2,
          fun x hx => (hσP σ hσ (hA₂ hx)).2⟩)
        (fun i j hij => by
          fin_cases i <;> fin_cases j
          exacts [absurd rfl hij, hint, (inter_comm _ _).trans hint, absurd rfl hij]) hPB
      exact ⟨f, dirs, hf, hfB, hfC, hdirs, hfP⟩
  · -- the pattern has a vertex in the disc
    have hvC : v ∉ C := fun h => hCv v h hvP
    have hstar : ∀ σ ∈ 𝒜, v ∈ σ → ∃ y, Jordan.IsArc σ v y ∧ σ ∩ C = {y} := by
      intro σ hσ hvσ
      have key : ∀ u w, Jordan.IsArc σ u w → σ ∩ (C ∪ vertices P) = {u, w} → v = u →
          ∃ y, Jordan.IsArc σ v y ∧ σ ∩ C = {y} := by
        rintro u w h huw rfl
        have hw : w ∈ σ ∩ (C ∪ vertices P) := huw ▸ mem_insert_of_mem v rfl
        have hwC : w ∈ C := hw.2.resolve_right fun hw' => h.ne (hv ⟨hvP, hvB⟩
          ⟨hw', (hσP σ hσ hw.1).2⟩)
        refine ⟨w, h, Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨hw.1, hwC⟩)⟩
        exact (huw.le ⟨hx.1, Or.inl hx.2⟩).resolve_left fun hxv => hvC (hxv ▸ hx.2)
      obtain ⟨u, w, h, huw⟩ := harc σ hσ
      rcases huw.le ⟨hvσ, Or.inr hvP⟩ with hvu | hvw
      · exact key u w h huw hvu
      · exact key w u h.symm (pair_comm u w ▸ huw) hvw
    have : Nonempty S := ⟨v⟩
    choose! y hy hyC using hstar
    have hyσ : ∀ σ ∈ 𝒜, v ∈ σ → y σ ∈ σ ∩ C := fun σ hσ h => (hyC σ hσ h).ge rfl
    let 𝒱 : Finset (Set S) := hfin.toFinset.filter (v ∈ ·)
    have h𝒱 : ∀ σ, σ ∈ 𝒱 ↔ σ ∈ 𝒜 ∧ v ∈ σ := fun σ => by simp [𝒱]
    have hmeet : ∀ σ ∈ 𝒜, ∀ σ' ∈ 𝒜, σ ≠ σ' → σ ∩ σ' ⊆ {v} := fun σ hσ σ' hσ' hne x hx =>
      hv ⟨hpair σ hσ σ' hσ' hne hx, (hσP σ hσ hx.1).2⟩ ⟨hvP, hvB⟩
    -- three strands leave the vertex
    have h3 : 𝒱.card = 3 := by
      have hcl : IsClosed (⋃ σ ∈ 𝒜 \ {σ | v ∈ σ}, σ) :=
        (hfin.subset sdiff_subset).isClosed_biUnion fun σ hσ => by
          obtain ⟨u, w, h, -⟩ := harc σ hσ.1
          exact h.isClosed
      refine hP.card_eq_three ⟨hvP.1, hvP.2⟩ 𝒱 (y := y) (ρ := id)
        (fun σ hσ => hy σ ((h𝒱 σ).1 hσ).1 ((h𝒱 σ).1 hσ).2)
        (fun σ hσ σ' hσ' => hmeet σ ((h𝒱 σ).1 hσ).1 σ' ((h𝒱 σ').1 hσ').1)
        (hBo.inter hcl.isOpen_compl) ⟨⟨hvB, hvC⟩, ?_⟩ ?_
      · simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun σ hσ hvσ => hσ.2 hvσ
      · ext x
        constructor
        · rintro ⟨hxP, hxB, hx⟩
          obtain ⟨σ, hσ, hxσ⟩ := hcov ⟨hxP, hxB.1⟩
          refine ⟨mem_iUnion₂.2 ⟨σ, (h𝒱 σ).2 ⟨hσ, by_contra fun hvσ => hx ?_⟩, hxσ⟩, hxB, hx⟩
          exact mem_iUnion₂.2 ⟨σ, ⟨hσ, hvσ⟩, hxσ⟩
        · rintro ⟨hx, hxU⟩
          obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
          exact ⟨(hσP σ ((h𝒱 σ).1 hσ).1 hxσ).1, hxU⟩
    -- there is no other strand
    have hall : ∀ σ ∈ 𝒜, v ∈ σ := by
      intro σ hσ
      by_contra hvσ
      obtain ⟨u, huσ, huC⟩ := hend σ hσ
      have hinj : InjOn y 𝒱 := by
        intro τ hτ τ' hτ' h
        by_contra hne
        obtain ⟨h1, h2⟩ := (h𝒱 τ).1 hτ
        obtain ⟨h1', h2'⟩ := (h𝒱 τ').1 hτ'
        have := hmeet τ h1 τ' h1' hne ⟨(hyσ τ h1 h2).1, h ▸ (hyσ τ' h1' h2').1⟩
        exact hvC (this ▸ (hyσ τ h1 h2).2)
      have hu : u ∉ y '' 𝒱 := by
        rintro ⟨τ, hτ, rfl⟩
        obtain ⟨h1, h2⟩ := (h𝒱 τ).1 hτ
        have := hmeet τ h1 σ hσ (fun h => hvσ (h ▸ h2)) ⟨(hyσ τ h1 h2).1, huσ⟩
        exact hvC (this ▸ huC)
      have h4 : (insert u (y '' 𝒱)).encard = 4 := by
        rw [encard_insert_of_notMem hu, hinj.encard_image, encard_coe_eq_coe_finsetCard, h3]
        norm_num
      have hle : (insert u (y '' 𝒱)).encard ≤ (P ∩ C).encard := by
        refine encard_le_encard (insert_subset ⟨(hσP σ hσ huσ).1, huC⟩ ?_)
        rintro _ ⟨τ, hτ, rfl⟩
        obtain ⟨h1, h2⟩ := (h𝒱 τ).1 hτ
        exact ⟨(hσP τ h1 (hyσ τ h1 h2).1).1, (hyσ τ h1 h2).2⟩
      exact absurd ((h4 ▸ hle).trans hcard) (by decide)
    let g : Fin 3 ≃ 𝒱 := (𝒱.equivFinOfCardEq h3).symm
    have hg : ∀ i, (g i : Set S) ∈ 𝒜 ∧ v ∈ (g i : Set S) := fun i => (h𝒱 _).1 (g i).2
    obtain ⟨f, dirs, hf, hfB, hfC, -, hdirs, hfP⟩ := hB.exists_radial (K₀ := P) ⟨hvB, hvC⟩ 3
      (fun i => g i) (fun i => y (g i)) (fun i => hy _ (hg i).1 (hg i).2)
      (fun i => hyC _ (hg i).1 (hg i).2) (fun i x hx => (hσP _ (hg i).1 hx).2)
      (fun i j hij => Subset.antisymm
        (hmeet _ (hg i).1 _ (hg j).1 fun h => hij (g.injective (Subtype.ext h)))
        (singleton_subset_iff.2 ⟨(hg i).2, (hg j).2⟩)) (by
        ext x
        constructor
        · intro hx
          obtain ⟨σ, hσ, hxσ⟩ := hcov hx
          refine mem_iUnion.2 ⟨g.symm ⟨σ, (h𝒱 σ).2 ⟨hσ, hall σ hσ⟩⟩, ?_⟩
          rwa [g.apply_symm_apply]
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.1 hx
          exact hσP _ (hg i).1 hi)
    exact ⟨f, dirs, hf, hfB, hfC, hdirs, hfP⟩

omit [T2Space S] in
/-- A pattern that misses a curve misses its trivial sides. -/
theorem IsTrivialSide.disjoint (h : IsTrivialSide P C B) (hd : Disjoint P C) : Disjoint P B := by
  obtain ⟨e, dirs, -, rfl, rfl, hdirs, heP⟩ := h
  rw [disjoint_left]
  rintro _ hx ⟨z, rfl⟩
  obtain ⟨u, hu, -⟩ : (z : ℂ) ∈ MarkedSurface.star dirs := heP.le hx
  let w : Metric.closedBall (0 : ℂ) 1 := ⟨u, mem_closedBall_zero_iff.2 (hdirs u hu).le⟩
  have hw : (w : ℂ) ∈ MarkedSurface.star dirs := ⟨u, hu, 1, zero_le_one, by simp [w]⟩
  exact disjoint_left.1 hd (heP.ge hw) ⟨w, hdirs u hu, rfl⟩

omit [T2Space S] in
/-- A pattern has no closed curve in a trivial side. -/
theorem IsTrivialSide.not_isJordanCurve (h : IsTrivialSide P C B) {J : Set S} (hJ : J ⊆ P ∩ B) :
    ¬ Jordan.IsJordanCurve J := by
  rintro ⟨γ, hγ, hγi, rfl⟩
  obtain ⟨e, dirs, he, rfl, -, hdirs, heP⟩ := h
  choose g hg using fun z => (hJ (mem_range_self z)).2
  have hgγ : e ∘ g = γ := funext hg
  have hgc : Continuous g := he.isInducing.continuous_iff.2 (hgγ ▸ hγ)
  refine not_forall_mem_star hdirs (continuous_subtype_val.comp hgc) (fun z w hzw => hγi ?_)
    fun z => heP.le (show e (g z) ∈ P from hg z ▸ (hJ (mem_range_self z)).1)
  rw [← hg z, ← hg w, Subtype.ext hzw]

omit [T2Space S] in
/-- The inside of a trivial side is a planar chart in which the pattern is a star. -/
theorem IsTrivialSide.exists_chart (h : IsTrivialSide P C B) (hBo : IsOpen (B \ C)) :
    ∃ (dirs : Finset ℂ) (e : OpenPartialHomeomorph S ℂ), (∀ u ∈ dirs, ‖u‖ = 1) ∧
      e.source = B \ C ∧ (∃ x ∈ e.source, e x = 0) ∧
      e '' (P ∩ e.source) = MarkedSurface.star dirs ∩ e.target ∧ (P ∩ C).encard = dirs.card := by
  obtain ⟨e, dirs, he, rfl, rfl, hdirs, heP⟩ := h
  let j : Metric.ball (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 :=
    inclusion Metric.ball_subset_closedBall
  have hj : IsEmbedding j := IsEmbedding.inclusion _
  have hr : range (e ∘ j) = range e \ e '' {z | ‖(z : ℂ)‖ = 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rintro ⟨w, hw, hwz⟩
      have hwz' : (w : ℂ) = z := congrArg Subtype.val (he.injective hwz)
      have hw' : ‖(w : ℂ)‖ = 1 := hw
      exact (mem_ball_zero_iff.1 z.2).ne (hwz' ▸ hw')
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).lt_of_ne
        fun h => hz ⟨z, h, rfl⟩)⟩, rfl⟩
  have hi : IsOpenEmbedding (e ∘ j) := ⟨he.comp hj, hr ▸ hBo⟩
  have : Nonempty (Metric.ball (0 : ℂ) 1) := ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩
  let E : OpenPartialHomeomorph S ℂ := (hi.toOpenPartialHomeomorph (e ∘ j)).symm.trans
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
  have ht : (hi.toOpenPartialHomeomorph (e ∘ j)).target = range (e ∘ j) :=
    hi.toOpenPartialHomeomorph_target (e ∘ j)
  have hE : ∀ z, (e ∘ j) z ∈ E.source ∧ E ((e ∘ j) z) = z := fun z =>
    ⟨⟨ht.ge (mem_range_self z), mem_univ _⟩,
      congrArg Subtype.val (hi.toOpenPartialHomeomorph_left_inv (e ∘ j))⟩
  have hEs : E.source = range (e ∘ j) := Subset.antisymm (fun x hx => ht.le hx.1) (by
    rintro _ ⟨z, rfl⟩
    exact (hE z).1)
  refine ⟨dirs, E, hdirs, hEs.trans hr, ⟨_, hE ⟨0, Metric.mem_ball_self one_pos⟩⟩, ?_, ?_⟩
  · refine (image_inter_source_eq_iff E).2 fun y hy => ?_
    obtain ⟨w, rfl⟩ := hEs.le hy
    rw [(hE w).2]
    exact Set.ext_iff.1 heP (j w)
  · have h1 : P ∩ e '' {z | ‖(z : ℂ)‖ = 1} = e '' (Subtype.val ⁻¹' dirs) := by
      ext x
      constructor
      · rintro ⟨hx, z, hz, rfl⟩
        obtain ⟨u, hu, t, ht, hzt⟩ : (z : ℂ) ∈ MarkedSurface.star dirs := heP.le hx
        have hz1 : ‖(z : ℂ)‖ = 1 := hz
        rw [hzt, norm_mul, hdirs u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at hz1
        rw [hz1, Complex.ofReal_one, one_mul] at hzt
        exact ⟨z, show (z : ℂ) ∈ dirs from hzt ▸ hu, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨heP.ge ⟨z, hz, 1, zero_le_one, by simp⟩, z, hdirs z hz, rfl⟩
    rw [h1, he.injective.encard_image, ← Subtype.val_injective.encard_image,
      image_preimage_eq_of_subset, encard_coe_eq_coe_finsetCard]
    rw [Subtype.range_coe]
    exact fun u hu => mem_closedBall_zero_iff.2 (hdirs u hu).le

omit [T2Space S] in
/-- A pattern has at most one vertex inside a trivial side. -/
theorem IsTrivialSide.subsingleton_vertices (h : IsTrivialSide P C B) (hBo : IsOpen (B \ C)) :
    (vertices P ∩ (B \ C)).Subsingleton := by
  obtain ⟨dirs, e, hdirs, hes, -, he, -⟩ := h.exists_chart hBo
  intro x hx y hy
  have hxe := hes.ge hx.2
  have hye := hes.ge hy.2
  exact e.injOn hxe hye ((apply_eq_zero_of_mem_vertices hdirs e he hx.1 hxe).trans
    (apply_eq_zero_of_mem_vertices hdirs e he hy.1 hye).symm)

omit [T2Space S] in
/-- A boundary pattern crosses a curve with a trivial side in no, two or three points. -/
theorem IsTrivialSide.encard_inter (h : IsTrivialSide P C B) (hP : IsBoundaryPattern P)
    (hBo : IsOpen (B \ C)) :
    (P ∩ C).encard = 0 ∨ (P ∩ C).encard = 2 ∨ (P ∩ C).encard = 3 := by
  obtain ⟨dirs, e, hdirs, -, ⟨x, hx, hx0⟩, he, hc⟩ := h.exists_chart hBo
  rcases dirs.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · exact Or.inl (by simpa using hc)
  have hxP : x ∈ P := ((image_inter_source_eq_iff e).1 he x hx).2
    ⟨u, hu, 0, le_rfl, by simp [hx0]⟩
  refine Or.inr ((hP.2 x hxP).imp ?_ ?_)
  · rintro ⟨e', hx', hx0', he'⟩
    rw [line_eq_rays] at he'
    rw [hc, card_eq_of_charts hdirs (by simp) e e' hx hx0 he hx' hx0' he',
      Finset.card_pair (by norm_num)]
    rfl
  · rintro ⟨dirs', hc', hn, e', hx', hx0', he'⟩
    rw [hc, card_eq_of_charts hdirs hn e e' hx hx0 he hx' hx0' he', hc']
    rfl

end Published5

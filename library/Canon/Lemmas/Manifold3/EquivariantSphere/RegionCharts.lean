/-
Coordinates on the rim of a tetrahedron adapted to a region.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.FillPieces
import Canon.Lemmas.Manifold3.EquivariantSphere.FlatCharts

/-!
# Regions in coordinates

The inside of a region is open in the rim.  At a point of its curve the rim has coordinates in
which the trace is a line and the region the half plane on one of its sides.  Off the marker the
rim has coordinates in every open set.

## Main results

* `EquivariantSphere.exists_rim_plane`: coordinates in an open set of the rim.
* `EquivariantSphere.exists_inner_chart`: coordinates inside a region.
* `EquivariantSphere.IsTrace.exists_side_of_chart`, `EquivariantSphere.IsTrace.exists_side_chart`:
  coordinates at the curve of a region.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {τ c : Set (V → ℝ)} {s : Finset V} {x z q : V → ℝ}

/-- The inside of a region is the rim less the closure of the side of the marker. -/
theorem notMem_closure_component (hz : z ∈ rim s) (hzc : z ∉ c)
    (hzK : z ∉ connectedComponentIn (rim s \ c) q) :
    z ∉ closure (connectedComponentIn (rim s \ c) q) := fun hcl => hzK <| by
  by_cases hq : q ∈ rim s \ c
  · have hA : IsPreconnected (insert z (connectedComponentIn (rim s \ c) q)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hcl subset_closure)
    exact hA.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hq))
      (insert_subset (show z ∈ rim s \ c from ⟨hz, hzc⟩) (connectedComponentIn_subset _ _))
      (mem_insert _ _)
  · rw [connectedComponentIn_eq_empty hq, closure_empty] at hcl
    exact hcl.elim

/-- The side of the marker is the complement of the region. -/
theorem rim_sdiff_region (s : Finset V) (c : Set (V → ℝ)) (q : V → ℝ) :
    rim s \ region s c q = connectedComponentIn (rim s \ c) q := by
  rw [region, sdiff_sdiff_cancel_left ((connectedComponentIn_subset _ _).trans sdiff_subset)]

/-- **Coordinates in an open set of the rim.** -/
theorem exists_rim_plane (hs : s.card = 4) {q' : V → ℝ} (hq : q' ∈ rim s) (hz : z ∈ rim s)
    (hne : z ≠ q') {W : Set (rim s)} (hW : IsOpen W) (hzW : ⟨z, hz⟩ ∈ W) :
    ∃ g : ℝ × ℝ → rim s, IsOpenEmbedding g ∧ g 0 = ⟨z, hz⟩ ∧ range g ⊆ W := by
  obtain ⟨ψ, hψ, hrange, -⟩ := exists_rim_chart hs hq
  have hmem : ∀ w, ψ w ∈ rim s := fun w => (hrange.le (mem_range_self w)).1
  have hopen : IsOpenEmbedding fun w => (⟨ψ w, hmem w⟩ : rim s) := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val hψ, ?_⟩
    have : range (fun w => (⟨ψ w, hmem w⟩ : rim s)) = {⟨q', hq⟩}ᶜ := by
      ext w
      have hw : (w : V → ℝ) ∈ range ψ ↔ (w : V → ℝ) ≠ q' := by simp [hrange, w.2]
      simp only [mem_range, Subtype.ext_iff, mem_compl_iff, mem_singleton_iff] at hw ⊢
      exact hw
    rw [this]
    exact isOpen_compl_singleton
  obtain ⟨w₀, hw₀⟩ : z ∈ range ψ := hrange.ge ⟨hz, hne⟩
  let A : ℝ × ℝ ≃ₜ ℂ :=
    Complex.equivRealProdCLM.symm.toHomeomorph.trans (Homeomorph.addLeft w₀)
  set g₀ := (fun w => (⟨ψ w, hmem w⟩ : rim s)) ∘ A
  have hg₀ : IsOpenEmbedding g₀ := hopen.comp A.isOpenEmbedding
  have h0 : g₀ 0 = ⟨z, hz⟩ := Subtype.ext (by simp [g₀, A, hw₀])
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hW.preimage hg₀.continuous) 0 (h0 ▸ hzW :)
  obtain ⟨σ, hσ, -, hσ0, hbd⟩ := exists_shrink_line hδ
  refine ⟨g₀ ∘ Prod.map σ σ, hg₀.comp (hσ.prodMap hσ), ?_, ?_⟩
  · simp [Prod.map, hσ0, Prod.mk_zero_zero, h0]
  · rintro _ ⟨p, rfl⟩
    exact hsub (by simp [Prod.norm_def, hbd])

/-- **Coordinates inside a region.** -/
theorem exists_inner_chart (hs : s.card = 4) (hq : q ∈ rim s \ c)
    (hz : z ∈ region s c q) (hzc : z ∉ c) :
    ∃ g : ℝ × ℝ → rim s, IsOpenEmbedding g ∧ (g 0 : V → ℝ) = z ∧
      ∀ p, (g p : V → ℝ) ∈ region s c q := by
  obtain ⟨g, hg, h0, hW⟩ := exists_rim_plane hs hq.1 hz.1
    (fun h => hz.2 (by rw [h]; exact mem_connectedComponentIn hq))
    (isClosed_closure.isOpen_compl.preimage continuous_subtype_val)
    (show (⟨z, hz.1⟩ : rim s) ∈ Subtype.val ⁻¹' (closure (connectedComponentIn (rim s \ c) q))ᶜ
      from notMem_closure_component hz.1 hzc hz.2)
  exact ⟨g, hg, by rw [h0], fun p =>
    ⟨(g p).2, fun h => hW (mem_range_self p) (subset_closure h)⟩⟩

/-- **The sides of a curve**: in coordinates around a point of the curve in which the trace is the
horizontal axis, the region is a half plane above or below it. -/
theorem IsTrace.exists_side_of_chart (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hx : x ∈ τ ∩ rim s) (hq : q ∈ rim s \ τ) (hz : z ∈ curveAt τ s x) {φ : ℝ × ℝ → rim s}
    (hφ : IsOpenEmbedding φ) (hφ0 : (φ 0 : V → ℝ) = z)
    (hφτ : ∀ p, (φ p : V → ℝ) ∈ τ ↔ p.2 = 0) :
    (∀ p, p.2 = 0 → (φ p : V → ℝ) ∈ curveAt τ s x) ∧ ∃ e : ℝ ≃ₜ ℝ, e 0 = 0 ∧
      ∀ p : ℝ × ℝ, (φ (p.1, e p.2) : V → ℝ) ∈ region s (curveAt τ s x) q ↔ 0 ≤ p.2 := by
  have hzτ := curveAt_subset _ _ _ hz
  set K := connectedComponentIn (rim s \ curveAt τ s x) q
  have hline : ∀ p : ℝ × ℝ, p.2 = 0 → (φ p : V → ℝ) ∈ curveAt τ s x := fun p hp => by
    have hP : IsPreconnected ((fun p => (φ p : V → ℝ)) '' (univ ×ˢ {(0 : ℝ)})) :=
      (convex_univ.prod (convex_singleton _)).isPreconnected.image _
        (continuous_subtype_val.comp hφ.continuous).continuousOn
    rw [curveAt_eq_of_mem_curveAt hz]
    exact hP.subset_connectedComponentIn ⟨0, ⟨mem_univ _, rfl⟩, hφ0⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨(hφτ w).2 hw.2, (φ w).2⟩) ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  -- the two open half planes
  have half : ∀ u : Set ℝ, Convex ℝ u → (0 : ℝ) ∉ u →
      (∀ p : ℝ × ℝ, p.2 ∈ u → (φ p : V → ℝ) ∈ K) ∨
        ∀ p : ℝ × ℝ, p.2 ∈ u → (φ p : V → ℝ) ∉ K := by
    intro u hu h0
    refine or_iff_not_imp_right.2 fun h => ?_
    push Not at h
    obtain ⟨p, hp, hpK⟩ := h
    intro w hw
    have hP : IsPreconnected ((fun p => (φ p : V → ℝ)) '' (univ ×ˢ u)) :=
      (convex_univ.prod hu).isPreconnected.image _
        (continuous_subtype_val.comp hφ.continuous).continuousOn
    show _ ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq hpK]
    exact hP.subset_connectedComponentIn (mem_image_of_mem _ ⟨mem_univ _, hp⟩)
      (by
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨(φ v).2, fun hc => h0 ((hφτ v).1 (curveAt_subset _ _ _ hc).1 ▸ hv.2)⟩)
      (mem_image_of_mem _ ⟨mem_univ _, hw⟩)
  -- each side is met near the point
  obtain ⟨U, hU, hUe⟩ : ∃ U : Set (V → ℝ), IsOpen U ∧ Subtype.val ⁻¹' U = range φ :=
    isOpen_induced_iff.1 hφ.isOpen_range
  have hzU : z ∈ U := by
    rw [← hφ0]
    exact (hUe.superset (mem_range_self 0) :)
  obtain ⟨v, hvK⟩ : ∃ v : ℝ × ℝ, (φ v : V → ℝ) ∈ K := by
    have h := hτ.curveAt_subset_closure hT hs hx hq hz
    rw [rim_sdiff_region] at h
    obtain ⟨w, hwU, hwK⟩ := mem_closure_iff.1 h U hU hzU
    obtain ⟨v, hv⟩ := hUe.subset
      (show (⟨w, (connectedComponentIn_subset _ _ hwK).1⟩ : rim s) ∈ Subtype.val ⁻¹' U from hwU)
    exact ⟨v, by rw [hv]; exact hwK⟩
  obtain ⟨w, hwK, hw0⟩ : ∃ w : ℝ × ℝ, (φ w : V → ℝ) ∉ K ∧ w.2 ≠ 0 := by
    obtain ⟨d, hd, hdr, hdc⟩ := hτ.exists_region_disc hT hs hx hq
    have hdense : range d ⊆ closure (range d \ curveAt τ s x) :=
      hdc ▸ range_subset_closure_inside hd
    obtain ⟨w', hwU, hwd, hwc⟩ :=
      mem_closure_iff.1 (hdense (hdr.superset (curveAt_subset_region _ _ _ _ hz))) U hU hzU
    have hwR := hdr.subset hwd
    obtain ⟨w, hw⟩ := hUe.subset (show (⟨w', hwR.1⟩ : rim s) ∈ Subtype.val ⁻¹' U from hwU)
    exact ⟨w, by rw [hw]; exact hwR.2, fun h => hwc (by have := hline w h; rwa [hw] at this)⟩
  have hv0 : v.2 ≠ 0 := fun h => (connectedComponentIn_subset _ _ hvK).2 (hline v h)
  refine ⟨hline, ?_⟩
  have hsign : ∀ {ε : ℝ}, ε ≠ 0 → (∀ p : ℝ × ℝ, ε * p.2 < 0 → (φ p : V → ℝ) ∈ K) →
      (∀ p : ℝ × ℝ, 0 < ε * p.2 → (φ p : V → ℝ) ∉ K) →
      ∀ p : ℝ × ℝ, (φ p : V → ℝ) ∈ region s (curveAt τ s x) q ↔ 0 ≤ ε * p.2 := by
    intro ε hε hneg hpos p
    rcases lt_trichotomy 0 (ε * p.2) with h | h | h
    · exact iff_of_true ⟨(φ p).2, hpos p h⟩ h.le
    · exact iff_of_true (curveAt_subset_region _ _ _ _
        (hline p ((mul_eq_zero.1 h.symm).resolve_left hε))) h.le
    · exact iff_of_false (fun hR => hR.2 (hneg p h)) h.not_ge
  rcases half (Ioi 0) (convex_Ioi 0) (lt_irrefl (0 : ℝ)) with hp | hp <;>
    rcases half (Iio 0) (convex_Iio 0) (lt_irrefl (0 : ℝ)) with hn | hn
  · rcases hw0.lt_or_gt with h | h
    exacts [absurd (hn w h) hwK, absurd (hp w h) hwK]
  · refine ⟨Homeomorph.neg ℝ, neg_zero, fun p => ?_⟩
    have hs := hsign (ε := -1) (by norm_num) (fun p h => hp p (by simp only [mem_Ioi]; linarith))
      (fun p h => hn p (by simp only [mem_Iio]; linarith)) (p.1, -p.2)
    simpa using hs
  · refine ⟨Homeomorph.refl ℝ, rfl, fun p => ?_⟩
    have hs := hsign (ε := 1) one_ne_zero (fun p h => hn p (by simpa using h))
      (fun p h => hp p (by simpa using h)) p
    simpa using hs
  · rcases hv0.lt_or_gt with h | h
    exacts [absurd hvK (hn v h), absurd hvK (hp v h)]

/-- **Coordinates at the curve of a region**: the trace is the line and the region the upper half
plane. -/
theorem IsTrace.exists_side_chart (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hx : x ∈ τ ∩ rim s) (hq : q ∈ rim s \ τ) (hz : z ∈ curveAt τ s x) :
    ∃ φ : ℝ × ℝ → rim s, IsOpenEmbedding φ ∧ (φ 0 : V → ℝ) = z ∧
      (∀ p, (φ p : V → ℝ) ∈ τ ↔ p.2 = 0) ∧
      (∀ p, p.2 = 0 → (φ p : V → ℝ) ∈ curveAt τ s x) ∧
      ∀ p, (φ p : V → ℝ) ∈ region s (curveAt τ s x) q ↔ 0 ≤ p.2 := by
  obtain ⟨φ, hφ, hφ0, hφτ⟩ := hτ.exists_chart hT hs (curveAt_subset _ _ _ hz)
  obtain ⟨hline, e, he0, heR⟩ := hτ.exists_side_of_chart hT hs hx hq hz hφ hφ0 hφτ
  have he : ∀ {b : ℝ}, e b = 0 ↔ b = 0 := fun {b} =>
    ⟨fun h => e.injective (h.trans he0.symm), fun h => h ▸ he0⟩
  refine ⟨fun p => φ (p.1, e p.2),
    hφ.comp ((Homeomorph.refl ℝ).prodCongr e).isOpenEmbedding, ?_, fun p => (hφτ _).trans he,
    fun p hp => hline _ (he.2 hp), heR⟩
  simpa [he0, Prod.mk_zero_zero] using hφ0

end EquivariantSphere

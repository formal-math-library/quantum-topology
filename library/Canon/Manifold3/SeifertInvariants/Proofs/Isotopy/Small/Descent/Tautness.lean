/-
A top circle in position against least discs is taut.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.DividingPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.NullLoop

/-!
# Tautness of the top circle

A least bottom circle is crossed transversally by the circle of an essential disc, and no segment
of that circle is null at a spot. With the dividing circle in position no passage across a strip is
then a loop, so the circle is taut in the frame of the two discs.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_tautCircle`
-/

open Set Function Filter Topology MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}

/-- A passage that ends at a spot ends at a crossing with the bottom circle. -/
theorem LevelFrame.IsPassage.mem_of_spot {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ}
    {u w : ℝ} {c : ℝ → ℂ} (h : F.IsPassage γ k u w c) {τ : ℝ} (hτ : τ = u ∨ τ = w)
    (hs : c τ ∈ spots) : (γ τ : M) ∈ D := by
  by_contra hD
  have hτI : τ ∈ Icc u w := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  have : (𝓝[Ioo u w] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo h.lt.ne]; exact hτI)
  have hlim := F.tendsto_torusPoint_of_lift (γ := fun t => (γ t : M)) (l := 𝓝[Ioo u w] τ)
    (((h.continuousOn τ hτI).mono Ioo_subset_Icc_self).tendsto)
    (eventually_of_mem self_mem_nhdsWithin fun t ht => ⟨h.notMem_spots ht, h.lift t ht⟩)
  have hmaps : ∀ t ∈ Ioo u w, (γ t : M) ∈ L \ D := fun t ht =>
    h.lift t ht ▸ F.chart_mem (h.notMem_spots ht)
  have hcont : Tendsto (fun t => F.torusPoint (γ t)) (𝓝[Ioo u w] τ)
      (𝓝 (F.torusPoint (γ τ))) :=
    (F.continuousOn_torusPoint _ ⟨(γ τ).2, hD⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_subtype_val.comp γ.continuous).continuousWithinAt.tendsto,
        eventually_of_mem self_mem_nhdsWithin hmaps⟩)
  obtain ⟨z, hz, hze⟩ := F.image_chart.ge ⟨(γ τ).2, hD⟩
  have heq := tendsto_nhds_unique hlim hcont
  rw [← hze, F.torusPoint_chart hz] at heq
  exact hz (mem_spots_of_class hs heq)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {F E : Set M}

/-- **Tautness.** The circle of an essential disc in position against least framed discs is taut
in a frame of theirs. -/
theorem LevelBlocks.exists_tautCircle (X : LevelBlocks o L A A')
    (Φ : LevelFrame L A A' D F X.α X.β) (hDF : X.IsFramed D F) (hE : IsEssentialDiscRel L E)
    (hleast : ∀ D₂ F₂, X.IsFramed D₂ F₂ → (D ∩ E ∩ L).encard ≤ (D₂ ∩ E ∩ L).encard)
    (htr : Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' F))
    (htri : ∀ x : L, (x : M) ∈ F → (x : M) ∈ D → (x : M) ∉ E) (hess : Φ.HasEssentialPieces E)
    {γ : ℝ → M} (hγ : Continuous γ) (hper : Periodic γ 1) (hrange : range γ = E ∩ L)
    (hinj : ∀ x, InjOn γ (Ico x (x + 1))) {p : ℝ} (hp : γ p ∈ D) :
    ∃ γ' : C(ℝ, L), (fun t => (γ' t : M)) = γ ∧ Φ.IsTautCircle γ' := by
  have hD : IsEssentialDiscRel L D := hDF.1.1.1
  have hleast' : ∀ k : M ≃ₜ M, k '' L = L → (∀ H : Set M × Set M, X.IsFramed H.1 H.2 →
      X.IsFramed (k '' H.1) (k '' H.2)) → (D ∩ E ∩ L).encard ≤ (k '' D ∩ E ∩ L).encard :=
    fun k _ hk => hleast _ _ (hk (D, F) hDF)
  obtain ⟨hfin, htrD⟩ := X.transverse_of_least hD hE hleast'
  have hmem : ∀ t, γ t ∈ E ∩ L := fun t => hrange.le (mem_range_self t)
  let γ' : C(ℝ, L) := ⟨fun t => ⟨γ t, (hmem t).2⟩, hγ.subtype_mk _⟩
  have hK : range γ' = Subtype.val ⁻¹' E := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨t, rfl⟩
      exact (hmem t).1
    · obtain ⟨t, ht⟩ := hrange.ge (⟨hx, x.2⟩ : (x : M) ∈ E ∩ L)
      exact ⟨t, Subtype.ext ht⟩
  have hcross : LevelFrame.IsCrossingCircle (D := D) γ' :=
    { planeCharts := X.hasPlaneCharts
      isClosed_disc := hD.1.isCompact.isClosed
      periodic := fun t => Subtype.ext (hper t)
      injOn := fun x hx y hy h => by
        simpa using hinj 0 (by simpa using hx) (by simpa using hy) (congrArg Subtype.val h)
      finite := by
        rw [hK, ← preimage_inter]
        refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
        rwa [Subtype.image_preimage_coe, inter_comm L, inter_comm E]
      cross := fun t ht => by
        rw [hK]
        exact htrD.1 (γ' t) ⟨(hmem t).1, ht⟩ (notMem_empty _) }
  refine ⟨γ', rfl, ⟨hcross, fun t ht => ?_, fun t ht ht' => htri (γ' t) ht' ht (hmem t).1,
    ⟨p, hp⟩, fun k u w c hpass heq => ?_,
    fun i hi G h1 h2 h3 h4 h5 a b hpiece hab => hess i hi G h1 h2 h3 h4 h5 _ a b hpiece
      hγ.continuousOn ((hinj a).mono (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right hab)))
      fun t _ => (hmem t).1⟩⟩
  · rw [hK]
    exact htr.1 (γ' t) ⟨(hmem t).1, ht⟩ (notMem_empty _)
  · -- a passage that is a loop is null at a spot or runs over a period
    have hoff : ∀ t ∈ Ioo u w, γ t ∉ D := fun t ht =>
      ((hpass.lift t ht) ▸ Φ.chart_mem (hpass.notMem_spots ht)).2
    by_cases hs : c u ∈ spots
    · exact X.ne_of_segment_of_least Φ hD hE hleast' (e := ⟨γ, hγ⟩) hper (by simpa using hinj 0)
        hrange hpass.lt (hpass.mem_of_spot (.inl rfl) hs)
        (hpass.mem_of_spot (.inr rfl) (heq ▸ hs)) hoff hpass.continuousOn hs
        (fun t ht => ⟨hpass.notMem_spots ht, hpass.lift t ht⟩) heq
    · have he : γ' u = γ' w := Subtype.ext <| by
        rw [hpass.eq_chart_end (.inl rfl) hs, hpass.eq_chart_end (.inr rfl) (heq ▸ hs), heq]
      have hlong : u + 1 ≤ w := by
        by_contra hlt
        exact hpass.lt.ne (hcross.eq_of_abs_lt he
          (abs_lt.2 ⟨by linarith [hpass.lt], by linarith⟩))
      -- a crossing of the bottom circle in every period
      have h0 := Int.floor_le (p - u)
      have h1 := Int.lt_floor_add_one (p - u)
      have hq : γ (p - ⌊p - u⌋) ∈ D := by
        rwa [show p - (⌊p - u⌋ : ℝ) = p - ⌊p - u⌋ * 1 by simp, hper.sub_int_mul_eq]
      rcases h0.eq_or_lt with h0 | h0
      · rw [show p - (⌊p - u⌋ : ℝ) = u by linarith] at hq
        have hu : γ u = Φ.chart (c u) := hpass.eq_chart_end (.inl rfl) hs
        exact (Φ.chart_mem hs).2 (hu ▸ hq)
      · exact hoff _ ⟨by linarith, by linarith⟩ hq

end Manifold3.SeifertIsotopy

end

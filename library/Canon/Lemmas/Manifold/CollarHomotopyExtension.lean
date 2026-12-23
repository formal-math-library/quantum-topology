/-
Extending a homotopy of the boundary of a manifold to the manifold.
-/
import Canon.Lemmas.Manifold.ProperCollarTwist

/-!
# Homotopy extension along a collar

Let `κ : [0, ∞) × N → W` be a collar whose parts `κ ([0, R] × N)` are closed; the manifold `N` need
not be compact.  A proper homotopy of the restriction of a proper map `F` of `W` to the boundary
`N` extends to a proper homotopy of `F`: the collar is drawn out beyond the boundary, where the map
is continued by the homotopy.

## Main results

* `Manifold.exists_homotopy_of_collar`.
-/

open Set Topology Function

namespace Manifold

variable {N W X : Type*} [TopologicalSpace N] [TopologicalSpace W] [TopologicalSpace X]

/-- A map on a collar is continued beyond the boundary by a homotopy of its boundary values. -/
private theorem exists_continuation {κ : EuclideanHalfSpace 1 × N → X} (hκ : Continuous κ)
    {H : C(unitInterval × N, X)} (h0 : ∀ x, H (0, x) = κ (halfLineMk 0, x)) :
    ∃ Θ : ℝ × N → X, Continuous Θ ∧ (∀ u x, 0 ≤ u → Θ (u, x) = κ (halfLineMk u, x)) ∧
      ∀ (t : unitInterval) x, Θ (-t, x) = H (t, x) := by
  classical
  refine ⟨fun p => if 0 ≤ p.1 then κ (halfLineMk p.1, p.2) else
    H (projIcc 0 1 zero_le_one (-p.1), p.2), ?_, fun u x hu => if_pos hu, fun t x => ?_⟩
  · refine Continuous.if_le ?_ ?_ continuous_const continuous_fst fun p hp => ?_
    · exact hκ.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
    · exact H.continuous.comp ((continuous_projIcc.comp continuous_fst.neg).prodMk continuous_snd)
    · rw [← hp, neg_zero, projIcc_left]
      exact (h0 _).symm
  · rcases t.2.1.eq_or_lt with h | h
    · have ht : t = 0 := Subtype.ext h.symm
      simp [ht, h0]
    · dsimp only
      rw [if_neg (by linarith), neg_neg, projIcc_val]

/-- **Homotopy extension along a collar.**  A proper homotopy of the restriction of a proper map to
the boundary extends to a proper homotopy of the map.  Its end runs back along the homotopy in the
collar, and beyond takes values of the map only. -/
theorem exists_homotopy_of_collar [T2Space X] [WeaklyLocallyCompactSpace X]
    {κ : EuclideanHalfSpace 1 × N → W} (hκ : IsOpenEmbedding κ)
    (hcl : ∀ R, IsClosed (κ '' {p | halfLineCoord p.1 ≤ R})) {F : C(W, X)}
    (hF : IsProperMap F) {H : C(unitInterval × N, X)} (hH : IsProperMap H)
    (h0 : ∀ x, H (0, x) = F (κ (halfLineMk 0, x))) :
    ∃ K : C(unitInterval × W, X), IsProperMap K ∧ (∀ w, K (0, w) = F w) ∧
      (∀ t x, K (t, κ (halfLineMk 0, x)) = H (t, x)) ∧
      (∀ (s : unitInterval) x, K (1, κ (halfLineMk s, x)) = H (unitInterval.symm s, x)) ∧
      ∀ w ∉ κ '' {p | halfLineCoord p.1 ≤ 1}, K (1, w) ∈ range F := by
  obtain ⟨Θ, hΘ, hΘF, hΘH⟩ := exists_continuation (F.continuous.comp hκ.continuous) h0
  -- the place to which a point of the collar is moved
  set u : unitInterval → ℝ → ℝ := fun t s => s - t * max 0 (min 1 (2 - s)) with hu
  have hucont : Continuous (uncurry u) := by
    simp only [hu]
    fun_prop
  have hu2 : ∀ t s, 2 ≤ s → u t s = s := fun t s hs => by
    simp only [hu]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, sub_zero]
  have hu1 : ∀ t s, s ≤ 1 → u t s = s - t := fun t s hs => by
    simp only [hu]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  have hule : ∀ t s, u t s ≤ s := fun t s =>
    sub_le_self s (mul_nonneg t.2.1 (le_max_left _ _))
  have hneg : ∀ t s, 0 ≤ s → -1 ≤ u t s := fun t s hs => by
    have h1 : max 0 (min 1 (2 - s)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h2 := mul_le_mul t.2.2 h1 (le_max_left _ _) zero_le_one
    simp only [hu]
    linarith
  have hpos : ∀ s, 1 < s → 0 ≤ u 1 s := fun s hs => by
    have h1 : max 0 (min 1 (2 - s)) ≤ s := max_le (by linarith) ((min_le_left _ _).trans hs.le)
    simp only [hu, Icc.coe_one, one_mul]
    linarith
  set G : unitInterval → W → X := fun t =>
    extend κ (fun q => Θ (u t (halfLineCoord q.1), q.2)) F
  have hGκ : ∀ t q, G t (κ q) = Θ (u t (halfLineCoord q.1), q.2) := fun t q =>
    hκ.injective.extend_apply _ _ q
  have hGF : ∀ t w, w ∉ κ '' {p | halfLineCoord p.1 ≤ 2} → G t w = F w := fun t w hw => by
    by_cases h : w ∈ range κ
    · obtain ⟨q, rfl⟩ := h
      have hq : 2 < halfLineCoord q.1 := not_le.1 fun h => hw ⟨q, h, rfl⟩
      rw [hGκ, hu2 t _ hq.le, hΘF _ _ (by linarith), halfLineMk_coord]
      rfl
    · exact extend_apply' _ _ _ h
  have hcont : Continuous (uncurry G) := by
    refine continuous_iff_continuousAt.2 fun ⟨t, w⟩ => ?_
    by_cases hw : w ∈ range κ
    · obtain ⟨q, rfl⟩ := hw
      refine (IsOpenEmbedding.id.prodMap hκ).continuousAt_iff (x := (t, q)).1
        (Continuous.continuousAt ?_)
      refine (hΘ.comp ((hucont.comp (continuous_fst.prodMk (continuous_halfLineCoord.comp
        (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd))).congr
          fun p => (hGκ _ _).symm
    · refine (F.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [((hcl 2).isOpen_compl.preimage continuous_snd).mem_nhds
        (x := (t, w)) fun ⟨q, _, h⟩ => hw ⟨q, h⟩] with p hp
      exact (hGF p.1 p.2 hp).symm
  refine ⟨⟨uncurry G, hcont⟩, isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun C hC => ?_⟩, ?_, ?_,
    ?_, ?_⟩
  · have hL : IsCompact (κ ⁻¹' (F ⁻¹' C ∩ κ '' {q | halfLineCoord q.1 ≤ 2})) :=
      hκ.isInducing.isCompact_preimage' ((hF.isCompact_preimage hC).inter_right (hcl 2))
        (inter_subset_right.trans (image_subset_range _ _))
    refine (isCompact_univ.prod ((hF.isCompact_preimage hC).union
      (((isCompact_halfLineCoord_le 2).prod ((hL.image continuous_snd).union
        ((hH.isCompact_preimage hC).image continuous_snd))).image
          hκ.continuous))).of_isClosed_subset (hC.isClosed.preimage hcont) ?_
    rintro ⟨t, w⟩ hw
    refine ⟨mem_univ _, ?_⟩
    by_cases hw2 : w ∈ κ '' {q | halfLineCoord q.1 ≤ 2}
    · obtain ⟨q, hq, rfl⟩ := hw2
      refine Or.inr ⟨q, ⟨hq, ?_⟩, rfl⟩
      have hC' : Θ (u t (halfLineCoord q.1), q.2) ∈ C := hGκ t q ▸ hw
      rcases le_total 0 (u t (halfLineCoord q.1)) with h | h
      · rw [hΘF _ _ h] at hC'
        exact Or.inl ⟨_, ⟨hC', _, (halfLineCoord_mk_of_nonneg h).trans_le ((hule t _).trans hq),
          rfl⟩, rfl⟩
      · have ht : -u t (halfLineCoord q.1) ∈ unitInterval :=
          ⟨by linarith, by linarith [hneg t _ (halfLineCoord_nonneg q.1)]⟩
        exact Or.inr ⟨(⟨_, ht⟩, q.2), by rwa [mem_preimage, ← hΘH, neg_neg], rfl⟩
    · exact Or.inl (show F w ∈ C from hGF t w hw2 ▸ hw)
  · intro w
    by_cases hw : w ∈ range κ
    · obtain ⟨q, rfl⟩ := hw
      exact (hGκ 0 q).trans ((congrArg (fun s => Θ (s, q.2)) (by simp [hu])).trans
        ((hΘF _ _ (halfLineCoord_nonneg q.1)).trans (by rw [halfLineMk_coord]; rfl)))
    · exact hGF 0 w fun h => hw (image_subset_range _ _ h)
  · intro t x
    refine (hGκ t _).trans ?_
    rw [halfLineCoord_mk_of_nonneg le_rfl, hu1 t 0 zero_le_one, zero_sub, hΘH]
  · intro s x
    refine (hGκ 1 _).trans ?_
    rw [halfLineCoord_mk_of_nonneg s.2.1, hu1 1 s s.2.2, ← hΘH]
    simp
  · intro w hw
    by_cases h : w ∈ range κ
    · obtain ⟨q, rfl⟩ := h
      have hq : 1 < halfLineCoord q.1 := not_le.1 fun h => hw ⟨q, h, rfl⟩
      exact ⟨_, ((hGκ 1 q).trans (hΘF _ _ (hpos _ hq))).symm⟩
    · exact ⟨w, (hGF 1 w fun h' => h (image_subset_range _ _ h')).symm⟩

end Manifold

/-
The parts of the tubes where the explicit field of a current is replaced.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndField
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff

/-!
# The patches of a current

A current contains cylinders over closed orbits with multiplicities, and has ends with many sheets
at these orbits. Its normal section describes it in the remaining part. We cover the product of the
line with the three-manifold by this part and by parts of the tubes about the orbits, the patches.

## Main definitions

* `SeibergWitten.VortexEnd.patch`: the patches.

## Main results

* `SeibergWitten.VortexEnd.mem_simpleRegion_iff`: the points of a tube where the current is simple.
* `SeibergWitten.VortexEnd.exists_patchCutoff`: cut-off functions for the patches.
-/

open Set SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ}
  {S r a : ℝ}

/-- Functions with bounded derivatives have bounded gradients. -/
theorem _root_.SeibergWitten.VortexSurface.HasBoundedDerivs.exists_norm_pathGradient_le
    {χ : ℝ → Y → ℝ} (h : HasBoundedDerivs e χ) : ∃ L, ∀ t y, ‖pathGradient e χ t y‖ ≤ L := by
  choose C hC using fun k => h.exists_norm_le [k]
  obtain ⟨M, hM⟩ := Finite.exists_le C
  exact ⟨4 * M, fun t y => norm_pathGradient_le fun k => (hC k t y).trans (hM k)⟩

/-- Functions with bounded derivatives change at a bounded speed. -/
theorem _root_.SeibergWitten.VortexSurface.HasBoundedDerivs.exists_abs_pathDeriv_le
    {χ : ℝ → Y → ℝ} (h : HasBoundedDerivs e χ) :
    ∃ K, ∀ t y x, |VortexSurface.pathDeriv e χ t y x| ≤ K * ‖x‖ := by
  choose C hC using fun k => h.exists_norm_le [k]
  refine ⟨∑ k, C k, fun t y x => ?_⟩
  rw [pathDeriv_eq_sum, Finset.sum_mul, ← Real.norm_eq_abs]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_smul, mul_comm]
  refine mul_le_mul (hC k t y) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC k t y))
  simpa [norm_unit] using abs_real_inner_le_norm (VortexSurface.unit k) x

/-- Smaller tubes are inside larger ones. -/
theorem _root_.SeibergWitten.VortexLine.LinearTube.image_subset (T : LinearTube e) {a b : ℝ}
    (h : a ≤ b) : T.image a ⊆ T.image b :=
  image_mono fun p (hp : ‖p.2‖ < a) => hp.trans_le h

/-- The parts where a current is simple grow when the removed tubes become smaller. -/
theorem simpleRegion_subset {S' r' a' : ℝ} (hS : S ≤ S') (hr : r' ≤ r) (ha : a' ≤ a) :
    simpleRegion T k m m' S r a ⊆ simpleRegion T k m m' S' r' a' := fun p hp i => by
  have h := (T i).image_subset (mul_le_mul_of_nonneg_right ha (T i).radius_pos.le)
  exact ⟨fun h1 h2 => (hp i).1 h1 ((T i).image_subset hr h2),
    fun h1 h2 h3 => (hp i).2.1 h1 (by linarith) (h h3),
    fun h1 h2 h3 => (hp i).2.2 h1 (by linarith) (h h3)⟩

/-- The points of a tube where a current is simple. -/
theorem mem_simpleRegion_iff
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {s : ℝ} {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (hr : ∀ j, r ≤ (T j).radius)
    (ha : a ≤ 1) : (s, T i p) ∈ simpleRegion T k m m' S r a ↔ (1 < k i → r ≤ ‖p.2‖) ∧
      (1 < m i → s < -S → a * (T i).radius ≤ ‖p.2‖) ∧
      (1 < m' i → S < s → a * (T i).radius ≤ ‖p.2‖) := by
  have ha' (j : ι) : a * (T j).radius ≤ (T j).radius :=
    mul_le_of_le_one_left (T j).radius_pos.le ha
  have h1 {j : ι} {x : ℝ} (hx : x ≤ (T j).radius) :
      T i p ∉ (T j).image x ↔ (j = i → x ≤ ‖p.2‖) := by
    rcases eq_or_ne j i with rfl | hij
    · rw [(T j).apply_mem_image hp hx, not_lt]
      simp
    · refine iff_of_true ?_ fun h => absurd h hij
      rintro ⟨p', hp', h⟩
      exact disjoint_left.1 (hd hij) ⟨p', hp'.trans_le hx, h⟩ ⟨p, hp, rfl⟩
  simp only [simpleRegion, mem_ofPred_eq, h1 (hr _), h1 (ha' _)]
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · simpa using h i
  · refine ⟨fun h2 h3 => ?_, fun h2 h3 h4 => ?_, fun h2 h3 h4 => ?_⟩ <;> subst_vars
    exacts [h.1 h2, h.2.1 h2 h3, h.2.2 h2 h3]

/-- The simple region does not get smaller towards the time zero. -/
theorem mem_simpleRegion_of_abs_le {S' r' a' s t : ℝ} {y : Y} (hS0 : 0 ≤ S') (hS : S ≤ S')
    (hr : r' ≤ r) (ha : a' ≤ a) (h : (t, y) ∈ simpleRegion T k m m' S r a) (hs : |s| ≤ |t|)
    (hst : 0 ≤ s * t) : (s, y) ∈ simpleRegion T k m m' S' r' a' := fun i => by
  have hi := mul_le_mul_of_nonneg_right ha (T i).radius_pos.le
  refine ⟨fun h1 h2 => (h i).1 h1 ((T i).image_subset hr h2),
    fun h1 (h2 : s < _) h3 => (h i).2.1 h1 ?_ ((T i).image_subset hi h3),
    fun h1 (h2 : _ < s) h3 => (h i).2.2 h1 ?_ ((T i).image_subset hi h3)⟩
  · have h4 : s < 0 := by linarith
    rw [abs_of_neg h4, abs_of_nonpos (nonpos_of_mul_nonneg_right hst h4)] at hs
    linarith
  · have h4 : 0 < s := by linarith
    rw [abs_of_pos h4, abs_of_nonneg (nonneg_of_mul_nonneg_right hst h4)] at hs
    linarith

/-- The parts of the tubes about multiple zeros of a section with the multiplicities `k` along the
cores and `m`, `m'` at the ends: the tubes of radius `r` about multiple cores between the times `-R`
and `R`, and the part `a` of the tubes with many sheets before the time `-S` and after `S`. -/
def patch (T : ι → LinearTube e) (k m m' : ι → ℕ) (R S r a : ℝ) :
    {i // 1 < k i} ⊕ {i // 1 < m i} ⊕ {i // 1 < m' i} → Set (ℝ × Y)
  | .inl i => {p | |p.1| < R ∧ p.2 ∈ (T i).image r}
  | .inr (.inl i) => {p | p.1 < -S ∧ p.2 ∈ (T i).image (a * (T i).radius)}
  | .inr (.inr i) => {p | S < p.1 ∧ p.2 ∈ (T i).image (a * (T i).radius)}

/-- The points of the tubes. -/
theorem exists_mem_image_of_mem_patch {R : ℝ} (hr : ∀ i, r ≤ (T i).radius) (ha : a ≤ 1)
    {j : {i // 1 < k i} ⊕ {i // 1 < m i} ⊕ {i // 1 < m' i}} {p : ℝ × Y}
    (hp : p ∈ patch T k m m' R S r a j) : ∃ i, p.2 ∈ (T i).image (T i).radius := by
  have h (i : ι) : a * (T i).radius ≤ (T i).radius :=
    mul_le_of_le_one_left (T i).radius_pos.le ha
  rcases j with i | i | i
  exacts [⟨i, (T i).image_subset (hr i) hp.2⟩, ⟨i, (T i).image_subset (h i) hp.2⟩,
    ⟨i, (T i).image_subset (h i) hp.2⟩]

/-- **Cut-off functions for the patches** of a current. -/
theorem exists_patchCutoff [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hkm : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i) {R : ℝ} (hS : 0 ≤ S) (hR : S + 1 ≤ R) (hr : 0 < r)
    (hrT : ∀ i, 2 * r ≤ (T i).radius) :
    ∃ χ : {i // 1 < k i} ⊕ {i // 1 < m i} ⊕ {i // 1 < m' i} → ℝ → Y → ℝ,
      (∀ j, HasBoundedDerivs e (χ j)) ∧ (∀ j t y, χ j t y ∈ Icc 0 1) ∧
      (∀ j, ∀ p ∉ patch T k m m' R (S - 1) (2 * r) (2 / 3) j,
        ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 0) ∧
      (∀ p ∉ simpleRegion T k m m' S r (1 / 2), ∃ j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ j q.1 q.2 = 1) ∧
      ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ j t t' y, S + 1 ≤ t → S + 1 ≤ t' →
        χ j (ς * t) y = χ j (ς * t') y := by
  have hend (i : ι) (ς : ℝ) (hς : ς = 1 ∨ ς = -1) : ∃ χ : ℝ → Y → ℝ, HasBoundedDerivs e χ ∧
      (∀ t y, χ t y ∈ Icc 0 1) ∧ (∀ p : ℝ × Y, (S - 1 < ς * p.1 →
        p.2 ∉ (T i).image (2 / 3 * (T i).radius)) → ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 0) ∧
      (∀ p : ℝ × Y, S - 1 / 3 < ς * p.1 → p.2 ∈ (T i).image (1 / 2 * (T i).radius) →
        ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 1) ∧
      ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t t' y, S + 1 ≤ t → S + 1 ≤ t' → χ (ς * t) y = χ (ς * t') y := by
    have h0 := (T i).radius_pos
    obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_endCutoff he (T := T i) (r := 1 / 2 * (T i).radius)
      (r' := 3 / 5 * (T i).radius) (by linarith) (by linarith)
      (by linarith : S - 2 / 3 < S - 1 / 3) hς
    refine ⟨χ, h1, h2, fun p hp => h5 p ?_, fun p hp hp' => h4 p hp.le hp',
      fun ς' hς' t t' y ht ht' => ?_⟩
    · rcases le_or_gt (ς * p.1) (S - 1) with h6 | h6
      · exact .inl (by linarith)
      · exact .inr fun h7 => hp h6 ((T i).image_subset (by linarith) h7)
    · rcases eq_or_ne ς ς' with rfl | h6
      · have h7 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
        exact h3 _ _ _ (by rw [← mul_assoc, h7]; linarith) (by rw [← mul_assoc, h7]; linarith)
      · have h7 : ς * ς' = -1 := by
          rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl <;> simp at h6 ⊢
        rw [(h5 (ς' * t, y) (.inl (by rw [← mul_assoc, h7]; linarith))).self_of_nhds,
          (h5 (ς' * t', y) (.inl (by rw [← mul_assoc, h7]; linarith))).self_of_nhds]
  have h (j : {i // 1 < k i} ⊕ {i // 1 < m i} ⊕ {i // 1 < m' i}) : ∃ χ : ℝ → Y → ℝ,
      HasBoundedDerivs e χ ∧ (∀ t y, χ t y ∈ Icc 0 1) ∧
      (∀ p ∉ patch T k m m' R (S - 1) (2 * r) (2 / 3) j, ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 0) ∧
      (∀ p ∈ patch T k m m' (S + 1 / 3) (S - 1 / 3) r (1 / 2) j,
        ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 1) ∧
      ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ t t' y, S + 1 ≤ t → S + 1 ≤ t' → χ (ς * t) y = χ (ς * t') y := by
    rcases j with i | i | i
    · obtain ⟨χ, h1, h2, h3, h4⟩ := exists_coreCutoff he (T := T i) (r := r) (r' := 3 / 2 * r)
        (by linarith) (by linarith [hrT i]) (by linarith : S + 1 / 3 < S + 2 / 3)
      refine ⟨χ, h1, h2, fun p hp => h4 p ?_, fun p hp => h3 p hp.1.le hp.2,
        fun ς hς t t' y ht ht' => ?_⟩
      · rcases lt_or_ge |p.1| R with h5 | h5
        · exact .inr fun h6 => hp ⟨h5, (T i).image_subset (by linarith) h6⟩
        · exact .inl (by linarith)
      · have h5 {t : ℝ} (ht : S + 1 ≤ t) : χ (ς * t) y = 0 := by
          refine (h4 (ς * t, y) (.inl ?_)).self_of_nhds
          have h6 : |ς| = 1 := by rcases hς with rfl | rfl <;> norm_num
          rw [abs_mul, h6, one_mul]
          linarith [le_abs_self t]
        rw [h5 ht, h5 ht']
    · obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hend i (-1) (.inr rfl)
      exact ⟨χ, h1, h2, fun p hp => h3 p fun h6 h7 => hp ⟨by linarith, h7⟩,
        fun p hp => h4 p (by linarith [hp.1]) hp.2, h5⟩
    · obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hend i 1 (.inl rfl)
      exact ⟨χ, h1, h2, fun p hp => h3 p fun h6 h7 => hp ⟨by linarith, h7⟩,
        fun p hp => h4 p (by linarith [hp.1]) hp.2, h5⟩
  choose χ h1 h2 h3 h4 h5 using h
  refine ⟨χ, h1, h2, h3, fun p hp => ?_, fun ς hς j => h5 j ς hς⟩
  suffices h6 : ∃ j, p ∈ patch T k m m' (S + 1 / 3) (S - 1 / 3) r (1 / 2) j from
    h6.imp fun j hj => h4 j p hj
  simp only [simpleRegion, mem_ofPred_eq, not_forall, not_and_or, not_not] at hp
  obtain ⟨i, ⟨h6, h7⟩ | ⟨h6, h7, h8⟩ | ⟨h6, h7, h8⟩⟩ := hp
  · by_cases h8 : |p.1| < S + 1 / 3
    · exact ⟨.inl ⟨i, h6⟩, h8, h7⟩
    · have h9 : p.2 ∈ (T i).image (1 / 2 * (T i).radius) :=
        (T i).image_subset (by linarith [hrT i]) h7
      rcases le_abs.1 (not_lt.1 h8) with h10 | h10
      · exact ⟨.inr (.inr ⟨i, (hkm i h6).2⟩), by linarith, h9⟩
      · exact ⟨.inr (.inl ⟨i, (hkm i h6).1⟩), by linarith, h9⟩
  · exact ⟨.inr (.inl ⟨i, h6⟩), by linarith, h8⟩
  · exact ⟨.inr (.inr ⟨i, h6⟩), by linarith, h8⟩

end SeibergWitten.VortexEnd

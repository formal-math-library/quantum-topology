/-
Near the apexes a level of the capped space cuts off a copy of the manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Projective
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.CapSpace
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel

/-!
# Levels near the apexes

A piecewise affine function on the capped space which is one at the apexes and less elsewhere is
affine on the segments to the apexes near these.  So a level close to one meets each of these
segments once, at a ratio of height to depth which is piecewise affine on the boundary, and the
part below the level goes by the projection from the apexes onto the manifold with a thin collar
on top, hence piecewise affinely onto the manifold.

## Main results

* `NormalSurfaces.Haken.Capping.exists_levelBijection`.
-/

open Set Geometry Canon Canon.Ends Canon.TriangleSurface

namespace NormalSurfaces.Haken.Capping

noncomputable section

open scoped Classical

/-- An affine function of a combination of two points. -/
theorem affine_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E →ᴬ[ℝ] ℝ)
    {a c : ℝ} (h : a + c = 1) (x y : E) : g (a • x + c • y) = a * g x + c * g y :=
  Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] ℝ)) h

variable {N : ℕ} [NeZero N] {F : Set (Finset (Fin N))}

/-- A higher point of a segment is a combination of a lower one and the apex. -/
theorem capPoint_combo (b : Fin N → ℝ) {s : ℝ} (hs : s < 1) (r : ℝ) :
    capPoint F b r =
      ((1 - r) / (1 - s)) • capPoint F b s + ((r - s) / (1 - s)) • apexMap F b := by
  have : 1 - s ≠ 0 := by linarith
  rw [capPoint, capPoint, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  congr 2
  · field_simp
  · field_simp
    ring

variable (hX : IsPLManifoldSet 3 (spanComplex F).space)
include hX

/-- Near the apexes a function affine on a subdivision rises along the segments to the apexes. -/
theorem exists_rising {φ : (Fin (N + N) → ℝ) → ℝ}
    {K₁ : SimplicialComplex ℝ (Fin (N + N) → ℝ)} (hK₁ : K₁.faces.Finite)
    (hsub : IsSubdivision K₁ (capComplex F))
    (G : Finset (Fin (N + N) → ℝ) → (Fin (N + N) → ℝ) →ᴬ[ℝ] ℝ)
    (hG : ∀ s ∈ K₁.faces, EqOn φ (G s) (convexHull ℝ ↑s))
    (hφc : ContinuousOn φ (capComplex F).space)
    (hone : ∀ a ∈ apexes F, φ a = 1)
    (hlt : ∀ x ∈ (capComplex F).space, x ∉ apexes F → φ x < 1) :
    ∃ t₀ < (1 : ℝ), (∀ b ∈ (spanComplex F).space, φ (capPoint F b 0) ≤ t₀) ∧
      ∀ b ∈ (spanComplex F).space, ∀ s ∈ Ico (0 : ℝ) 1,
        (s ≠ 0 → b ∈ plBoundary 3 (spanComplex F).space) → t₀ < φ (capPoint F b s) →
        b ∈ plBoundary 3 (spanComplex F).space ∧
        ∃ u ∈ K₁.faces,
          G u (apexMap F b) = 1 ∧ ∀ r ∈ Icc s 1, φ (capPoint F b r) = G u (capPoint F b r) := by
  set X := (spanComplex F).space
  set V := hK₁.toFinset.biUnion id
  have hV : ∀ {s}, s ∈ K₁.faces → ∀ w ∈ s, w ∈ V ∧ w ∈ (capComplex F).space := fun {s} hs w hw =>
    ⟨Finset.mem_biUnion.2 ⟨s, hK₁.mem_toFinset.2 hs, hw⟩,
      hsub.space_eq ▸ K₁.convexHull_subset_space hs (subset_convexHull ℝ _ hw)⟩
  obtain ⟨t₁, ht₁, hV₁⟩ : ∃ t₁ < (1 : ℝ), ∀ w ∈ V, w ∉ apexes F → φ w ≤ t₁ := by
    rcases (V.filter (· ∉ apexes F)).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun w hw hw' =>
        absurd (h ▸ Finset.mem_filter.2 ⟨hw, hw'⟩) (Finset.notMem_empty w)⟩
    · obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image _ φ h
      obtain ⟨hw, hw'⟩ := Finset.mem_filter.1 hw
      obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.1 hw
      exact ⟨φ w, hlt w (hV (hK₁.mem_toFinset.1 hs) w hws).2 hw',
        fun u hu hu' => hmax u (Finset.mem_filter.2 ⟨hu, hu'⟩)⟩
  have hbase : ∀ b ∈ X, capPoint F b 0 ∈ (capComplex F).space ∧
      capPoint F b 0 ∉ apexes F := fun b hb => by
    have h : capPoint F b 0 ∈ (capComplex F).space :=
      (mem_space_capComplex hX).2 ⟨b, hb, 0, ⟨le_rfl, zero_le_one⟩, fun h => absurd rfl h, rfl⟩
    exact ⟨h, fun ha => by simpa [height_capPoint hb] using (mem_apexes_iff_height hX h).1 ha⟩
  obtain ⟨t₂, ht₂, hX₂⟩ : ∃ t₂ < (1 : ℝ), ∀ b ∈ X, φ (capPoint F b 0) ≤ t₂ := by
    rcases X.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun b hb => absurd hb (by simp [h])⟩
    · have hc : ContinuousOn (fun b => φ (capPoint F b 0)) X :=
        hφc.comp (by unfold capPoint; fun_prop) fun b hb => (hbase b hb).1
      obtain ⟨b, hb, hmax⟩ := (finite_faces_spanComplex.isCompact_biUnion fun s _ =>
        s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).exists_isMaxOn h hc
      exact ⟨_, hlt _ (hbase b hb).1 (hbase b hb).2, fun u hu => hmax hu⟩
  refine ⟨max t₁ t₂, max_lt ht₁ ht₂, fun b hb => (hX₂ b hb).trans (le_max_right _ _),
    fun b hb s hs hbd hφ => ?_⟩
  have hx : capPoint F b s ∈ (capComplex F).space :=
    (mem_space_capComplex hX).2 ⟨b, hb, s, Ico_subset_Icc_self hs, hbd, rfl⟩
  obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 (hsub.space_eq.symm ▸ hx)
  have hg := hG u hu
  obtain ⟨v, hvu, hv⟩ : ∃ v ∈ u, v ∈ apexes F := by
    by_contra! h
    obtain ⟨w, hw, hw1, e⟩ := Finset.mem_convexHull'.1 hxu
    have hle : G u (capPoint F b s) ≤ t₁ := by
      rw [← e, affine_sum_smul (G u) hw1]
      calc ∑ v ∈ u, w v • G u v ≤ ∑ v ∈ u, w v • t₁ := Finset.sum_le_sum fun v hv =>
            smul_le_smul_of_nonneg_left ((hg (subset_convexHull ℝ _ hv)).symm.trans_le
              (hV₁ v (hV hu v hv).1 (h v hv))) (hw v hv)
        _ = t₁ := by rw [← Finset.sum_smul, hw1, one_smul]
    exact absurd hφ (not_lt.2 ((hg hxu).trans_le (hle.trans (le_max_left _ _))))
  obtain ⟨f, hf, huf⟩ := hsub.exists_face u hu
  have hvf : v ∈ f := Finset.singleton_subset_iff.1 (face_subset_of_mem
    (singleton_mem_capComplex hv) hf (by rw [openFace_singleton]; rfl)
    (huf (Finset.mem_coe.2 hvu)))
  obtain ⟨-, T, hT, hfT⟩ := mem_faces_capComplex.1 hf
  obtain ⟨side, hside, rfl, hvs⟩ := exists_side_of_height hT (hfT hvf)
    ((mem_apexes_iff_height hX (hV hu v hvu).2).1 hv)
  obtain ⟨y, hy, r, -, e⟩ := exists_of_mem_cap hside
    (convexHull_mono (Finset.coe_subset.2 hfT)
      (convexHull_min huf (convex_convexHull ℝ _) hxu))
  have hyb : y ∈ plBoundary 3 X := (mem_plBoundary_iff_sides hX).2 ⟨side, hside, hy⟩
  have hsr : s = r := by rw [← height_capPoint hb s, e, height_capPoint hyb.1]
  have hby : b = y := by
    rw [← base_capPoint hb hs.2.ne, e, base_capPoint hyb.1 (hsr ▸ hs.2.ne)]
  subst hby
  obtain ⟨z, hz⟩ := Finset.card_pos.1
    (show 0 < side.card by rw [(mem_boundaryTriangles.1 hside).1]; norm_num)
  have hvb : apexMap F b = v := (apexMap_eq hside hz hy).trans (hvs z hz)
  refine ⟨hyb, u, hu, ?_, fun r hr => hg ?_⟩
  · rw [hvb, ← hg (subset_convexHull ℝ _ hvu)]
    exact hone v hv
  · have hd : 0 < 1 - s := by linarith [hs.2]
    rw [capPoint_combo b hs.2 r, hvb]
    exact convex_convexHull ℝ _ hxu (subset_convexHull ℝ _ hvu)
      (div_nonneg (by linarith [hr.2]) hd.le) (div_nonneg (by linarith [hr.1]) hd.le)
      (by field_simp; ring)

/-- A level which the segments to the apexes rise through meets each of them once. -/
private theorem exists_levelTime {φ : (Fin (N + N) → ℝ) → ℝ} {t : ℝ}
    {G : Finset (Fin (N + N) → ℝ) → (Fin (N + N) → ℝ) →ᴬ[ℝ] ℝ}
    (hφc : ContinuousOn φ (capComplex F).space)
    (hone : ∀ a ∈ apexes F, φ a = 1)
    (hlt : ∀ x ∈ (capComplex F).space, x ∉ apexes F → φ x < 1)
    (hbase : ∀ b ∈ (spanComplex F).space, φ (capPoint F b 0) < t) (ht1 : t < 1)
    (hrise : ∀ b ∈ plBoundary 3 (spanComplex F).space, ∀ s ∈ Ico (0 : ℝ) 1,
      t ≤ φ (capPoint F b s) → ∃ u, G u (apexMap F b) = 1 ∧
        ∀ r ∈ Icc s 1, φ (capPoint F b r) = G u (capPoint F b r))
    {b : Fin N → ℝ} (hb : b ∈ plBoundary 3 (spanComplex F).space) :
    ∃ τ ∈ Ioo (0 : ℝ) 1, φ (capPoint F b τ) = t ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (φ (capPoint F b s) ≤ t ↔ s ≤ τ) ∧ (φ (capPoint F b s) = t ↔ s = τ) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, capPoint F b s ∈ (capComplex F).space :=
    fun s hs => (mem_space_capComplex hX).2 ⟨b, hb.1, s, hs, fun _ => hb, rfl⟩
  have htop : φ (capPoint F b 1) = 1 := hone _ <|
    (mem_apexes_iff_height hX (hmem 1 ⟨zero_le_one, le_rfl⟩)).2 (height_capPoint hb.1 1)
  have hless : ∀ s ∈ Ico (0 : ℝ) 1, φ (capPoint F b s) < 1 := fun s hs =>
    hlt _ (hmem s (Ico_subset_Icc_self hs)) fun ha => hs.2.ne <| by
      rw [← height_capPoint hb.1 s]
      exact (mem_apexes_iff_height hX (hmem s (Ico_subset_Icc_self hs))).1 ha
  have hrise' : ∀ s ∈ Ico (0 : ℝ) 1, t ≤ φ (capPoint F b s) → ∀ r ∈ Ioc s 1,
      φ (capPoint F b s) < φ (capPoint F b r) := by
    intro s hs hts r hr
    obtain ⟨u, hg1, hg⟩ := hrise b hb s hs hts
    have hd : 0 < 1 - s := by linarith [hs.2]
    rw [hg r ⟨hr.1.le, hr.2⟩, capPoint_combo b hs.2 r, affine_combo (G u) (by field_simp; ring),
      hg s ⟨le_rfl, hs.2.le⟩, hg1]
    have h1 : G u (capPoint F b s) < 1 := hg s ⟨le_rfl, hs.2.le⟩ ▸ hless s hs
    have h2 : 0 < (r - s) / (1 - s) := div_pos (by linarith [hr.1]) hd
    have h3 : (1 - r) / (1 - s) = 1 - (r - s) / (1 - s) := by field_simp; ring
    rw [h3]
    nlinarith
  have hc : ContinuousOn (fun s => φ (capPoint F b s)) (Icc 0 1) :=
    hφc.comp (by unfold capPoint; fun_prop) hmem
  obtain ⟨τ, ⟨h0, h1⟩, e⟩ := intermediate_value_Ioo zero_le_one hc
    (show t ∈ Ioo _ _ from ⟨hbase b hb.1, ht1.trans_eq htop.symm⟩)
  refine ⟨τ, ⟨h0, h1⟩, e, fun s hs => ?_⟩
  have hgt : τ < s → t < φ (capPoint F b s) := fun h => e.symm.trans_lt
    (hrise' _ ⟨h0.le, h1⟩ e.ge s ⟨h, hs.2⟩)
  have hle : s < τ → φ (capPoint F b s) < t := fun h => lt_of_not_ge fun hts =>
    (e.le.trans hts).not_gt (hrise' s ⟨hs.1, h.trans h1⟩ hts _ ⟨h, h1.le⟩)
  rcases lt_trichotomy s τ with h | h | h
  · exact ⟨iff_of_true (hle h).le h.le, iff_of_false (hle h).ne h.ne⟩
  · subst h
    exact ⟨iff_of_true e.le le_rfl, iff_of_true e rfl⟩
  · exact ⟨iff_of_false (hgt h).not_ge h.not_ge, iff_of_false (hgt h).ne' h.ne'⟩

/-- The ratio at a level depends continuously on the point of the boundary. -/
private theorem continuousOn_levelRatio {φ : (Fin (N + N) → ℝ) → ℝ} {t : ℝ}
    {τ : (Fin N → ℝ) → ℝ} (hφc : ContinuousOn φ (capComplex F).space)
    (hbase : ∀ b ∈ (spanComplex F).space, φ (capPoint F b 0) < t)
    (hτ : ∀ b ∈ plBoundary 3 (spanComplex F).space, τ b ∈ Ioo (0 : ℝ) 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, φ (capPoint F b s) = t ↔ s = τ b) :
    ContinuousOn (fun b => τ b / (1 - τ b)) (plBoundary 3 (spanComplex F).space) := by
  set bd := plBoundary 3 (spanComplex F).space
  let ρ : (Fin N → ℝ) → ℝ := fun b => τ b / (1 - τ b)
  set L := {x ∈ (capComplex F).space | φ x = t}
  have hL : IsCompact L := by
    have hS : IsCompact (capComplex F).space := (finite_faces_capComplex F).isCompact_biUnion
      fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    exact hS.of_isClosed_subset
      (hφc.preimage_isClosed_of_isClosed hS.isClosed isClosed_singleton) fun x hx => hx.1
  let down : (Fin (N + N) → ℝ) → (Fin N → ℝ) × ℝ :=
    fun x => (base N x, height N x / (1 - height N x))
  have hLpt : ∀ x ∈ L, ∃ b ∈ bd, x = capPoint F b (τ b) := by
    rintro x ⟨hx, hxt⟩
    obtain ⟨b, hb, s, hs, hbd, rfl⟩ := (mem_space_capComplex hX).1 hx
    have hbd' : b ∈ bd := hbd fun h0 => by
      subst h0
      linarith [hbase b hb]
    exact ⟨b, hbd', by rw [((hτ b hbd').2 s hs).1 hxt]⟩
  have himg : (fun b => (b, ρ b)) '' bd = down '' L := by
    ext p
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨⟨h0, h1⟩, h⟩ := hτ b hb
      exact ⟨_, ⟨(mem_space_capComplex hX).2 ⟨b, hb.1, _, ⟨h0.le, h1.le⟩, fun _ => hb, rfl⟩,
          (h _ ⟨h0.le, h1.le⟩).2 rfl⟩,
        by simp [down, ρ, base_capPoint hb.1 h1.ne, height_capPoint hb.1]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨b, hb, rfl⟩ := hLpt x hx
      exact ⟨b, hb, by simp [down, ρ, base_capPoint hb.1 (hτ b hb).1.2.ne, height_capPoint hb.1]⟩
  have hdc : ContinuousOn down L := fun x hx => ContinuousAt.continuousWithinAt <| by
    obtain ⟨b, hb, rfl⟩ := hLpt x hx
    have : 1 - height N (capPoint F b (τ b)) ≠ 0 := by
      rw [height_capPoint hb.1]
      linarith [(hτ b hb).1.2]
    simp only [down, base]
    fun_prop (disch := assumption)
  have hc := continuousOn_of_leftInvOn (g := fun b => (b, ρ b))
    (hL.image_of_continuousOn hdc) (f := Prod.fst) continuousOn_fst fun p hp => by
      obtain ⟨b, -, rfl⟩ := himg.superset hp
      rfl
  exact (continuous_snd.comp_continuousOn hc).mono fun b hb =>
    ⟨_, himg.subset (mem_image_of_mem _ hb), rfl⟩

/-- A level near one meets each segment to an apex once. -/
theorem exists_levelHeight {φ : (Fin (N + N) → ℝ) → ℝ}
    {K₁ : SimplicialComplex ℝ (Fin (N + N) → ℝ)} (hK₁ : K₁.faces.Finite)
    (hsub : IsSubdivision K₁ (capComplex F))
    (haff : ∀ s ∈ K₁.faces, ∃ g : (Fin (N + N) → ℝ) →ᴬ[ℝ] ℝ, EqOn φ g (convexHull ℝ ↑s))
    (hφc : ContinuousOn φ (capComplex F).space)
    (hone : ∀ a ∈ apexes F, φ a = 1)
    (hlt : ∀ x ∈ (capComplex F).space, x ∉ apexes F → φ x < 1) :
    ∃ t₀ < (1 : ℝ), ∀ t, t₀ < t → t < 1 → ∃ ρ : (Fin N → ℝ) → ℝ,
      (∀ b ∈ (spanComplex F).space, φ (capPoint F b 0) < t) ∧
      (∀ b ∈ plBoundary 3 (spanComplex F).space, 0 ≤ ρ b ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        (φ (capPoint F b s) ≤ t ↔ s ≤ ρ b * (1 - s)) ∧
        (φ (capPoint F b s) = t ↔ s = ρ b * (1 - s))) ∧
      IsPiecewiseAffineOn ρ (plBoundary 3 (spanComplex F).space) := by
  set X := (spanComplex F).space
  set bd := plBoundary 3 X
  choose! G hG using haff
  obtain ⟨t₀, ht₀, hX₀, hrise⟩ := exists_rising hX hK₁ hsub G hG hφc hone hlt
  refine ⟨t₀, ht₀, fun t htt ht1 => ?_⟩
  have hbase : ∀ b ∈ X, φ (capPoint F b 0) < t := fun b hb => (hX₀ b hb).trans_lt htt
  have hlevel : ∀ b : Fin N → ℝ, ∃ τ : ℝ, b ∈ bd → τ ∈ Ioo (0 : ℝ) 1 ∧
      φ (capPoint F b τ) = t ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        (φ (capPoint F b s) ≤ t ↔ s ≤ τ) ∧ (φ (capPoint F b s) = t ↔ s = τ) := fun b => by
    by_cases hb : b ∈ bd
    · obtain ⟨τ, hτ⟩ := exists_levelTime hX hφc hone hlt hbase ht1 (fun b hb s hs hts => by
        obtain ⟨-, u, -, hu⟩ := hrise b hb.1 s hs (fun _ => hb) (htt.trans_le hts)
        exact ⟨u, hu⟩) hb
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose τ hτ using hlevel
  let ρ : (Fin N → ℝ) → ℝ := fun b => τ b / (1 - τ b)
  refine ⟨ρ, hbase, fun b hb => ?_, continuousOn_levelRatio hX hφc hbase
    (fun b hb => ⟨(hτ b hb).1, fun s hs => ((hτ b hb).2.2 s hs).2⟩), fun b₀ _ => ?_⟩
  · obtain ⟨⟨h0, h1⟩, -, h⟩ := hτ b hb
    have hd : 0 < 1 - τ b := by linarith
    refine ⟨div_nonneg h0.le hd.le, fun s hs => ⟨(h s hs).1.trans ?_, (h s hs).2.trans ?_⟩⟩
    · simp only [ρ, div_mul_eq_mul_div, le_div_iff₀ hd]
      constructor <;> intro h <;> nlinarith
    · simp only [ρ, div_mul_eq_mul_div, eq_div_iff hd.ne']
      constructor <;> intro h <;> linarith
  · -- on each face the ratio is affine
    refine ⟨bd, self_mem_nhdsWithin, _,
      hK₁.image fun u => (1 - t)⁻¹ • (ContinuousAffineMap.const ℝ (Fin N → ℝ) t -
        (G u).comp (lowMap N).toContinuousAffineMap), fun b hb => ?_⟩
    obtain ⟨⟨h0, h1⟩, e, -⟩ := hτ b hb
    obtain ⟨-, u, hu, hg1, hg⟩ := hrise b hb.1 (τ b) ⟨h0.le, h1⟩ (fun _ => hb) (e.symm ▸ htt)
    refine ⟨_, mem_image_of_mem _ hu, ?_⟩
    have h := hg (τ b) ⟨le_rfl, h1.le⟩
    rw [e, capPoint, affine_combo (G u) (by ring), hg1, mul_one] at h
    simp only [ρ, ContinuousAffineMap.coe_smul, Pi.smul_apply, ContinuousAffineMap.coe_sub,
      Pi.sub_apply, ContinuousAffineMap.coe_const, Function.const_apply,
      ContinuousAffineMap.comp_apply, ContinuousLinearMap.coe_toContinuousAffineMap, smul_eq_mul]
    rw [inv_mul_eq_div, div_eq_div_iff (by linarith) (by linarith)]
    linear_combination -h

omit hX in
/-- The part of a space below a level of a function affine on its faces is triangulated. -/
private theorem exists_complex_sublevel {φ : (Fin (N + N) → ℝ) → ℝ}
    {K₁ : SimplicialComplex ℝ (Fin (N + N) → ℝ)} (hK₁ : K₁.faces.Finite)
    (hsub : IsSubdivision K₁ (capComplex F))
    (haff : ∀ s ∈ K₁.faces, ∃ g : (Fin (N + N) → ℝ) →ᴬ[ℝ] ℝ, EqOn φ g (convexHull ℝ ↑s)) (t : ℝ) :
    ∃ M : SimplicialComplex ℝ (Fin (N + N) → ℝ),
      M.faces.Finite ∧ M.space = {x ∈ (capComplex F).space | φ x ≤ t} := by
  obtain ⟨M, hM, hMs, -, -⟩ :=
    exists_triangulation_superlevel hK₁ (fun x => -φ x) (-t) (S := ∅) finite_empty
  refine ⟨M, hM, ?_⟩
  rw [hMs]
  ext x
  simp only [mem_ofPred_eq, ← hsub.space_eq]
  refine and_congr_right fun hx => ?_
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨a, ha⟩ := haff s hs
  rw [vertexMap_eq_affine hs hxs (g := -a) fun v hv => by
    simp [ha (subset_convexHull ℝ _ hv)], ha hxs]
  simp

omit hX in
/-- The points whose ratio of height to depth is at most a bound go onto the collar of that
height, each point to its base and its ratio. -/
private theorem image_ratio_eq_raised {κ : ℝ} (hκ : 0 < κ) {Z : Set (Fin (N + N) → ℝ)}
    {ρ δ : (Fin N → ℝ) → ℝ}
    (hδ : ∀ b, δ b = if b ∈ plBoundary 3 (spanComplex F).space then κ * ρ b else 0)
    (hZ : ∀ x ∈ Z, ∃ b ∈ (spanComplex F).space, ∃ s ∈ Ico (0 : ℝ) 1, x = capPoint F b s ∧
      s ≤ (if b ∈ plBoundary 3 (spanComplex F).space then ρ b else 0) * (1 - s))
    (hmem : ∀ b ∈ (spanComplex F).space, ∀ s ∈ Ico (0 : ℝ) 1,
      (s ≠ 0 → b ∈ plBoundary 3 (spanComplex F).space ∧ s ≤ ρ b * (1 - s)) → capPoint F b s ∈ Z)
    {q : (Fin (N + N) → ℝ) → (Fin N → ℝ) × ℝ}
    (hq : ∀ b ∈ (spanComplex F).space, ∀ s, s ≠ 1 → q (capPoint F b s) = (b, κ * (s / (1 - s)))) :
    q '' Z = raised (spanComplex F).space δ := by
  set bd := plBoundary 3 (spanComplex F).space
  ext ⟨b, r⟩
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨b', hb', s, hs, rfl, hle⟩ := hZ x hx
    rw [hq b' hb' s hs.2.ne, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hd : 0 < 1 - s := by linarith [hs.2]
    refine ⟨hb', mul_nonneg hκ.le (div_nonneg hs.1 hd.le), ?_⟩
    rw [← div_le_iff₀ hd] at hle
    refine (mul_le_mul_of_nonneg_left hle hκ.le).trans_eq ?_
    rw [hδ]
    split_ifs <;> simp
  · rintro ⟨hb : b ∈ (spanComplex F).space, h0 : 0 ≤ r, hr : r ≤ δ b⟩
    rw [hδ] at hr
    have h0' : 0 ≤ r / κ := div_nonneg h0 hκ.le
    set s := r / κ / (1 + r / κ)
    have hs : s ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg h0' (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    have hsr : s / (1 - s) = r / κ := by
      have key : ∀ u : ℝ, 0 ≤ u → u / (1 + u) / (1 - u / (1 + u)) = u := fun u hu => by
        have : (1 : ℝ) + u ≠ 0 := by linarith
        rw [one_sub_div this, add_sub_cancel_right, div_div_div_cancel_right₀ this, div_one]
      exact key _ h0'
    refine ⟨capPoint F b s, hmem b hb s hs fun h => ?_,
      by rw [hq b hb s hs.2.ne, hsr, mul_div_cancel₀ _ hκ.ne']⟩
    have hbd : b ∈ bd := by
      by_contra hb'
      rw [if_neg hb'] at hr
      exact h (by simp [s, le_antisymm hr h0])
    refine ⟨hbd, ?_⟩
    rw [if_pos hbd] at hr
    rw [← div_le_iff₀ (by linarith [hs.2]), hsr, div_le_iff₀ hκ]
    linarith

/-- **The part below a level near the apexes is a copy of the manifold.** -/
theorem exists_levelBijection {φ : (Fin (N + N) → ℝ) → ℝ}
    (hφ : IsPiecewiseAffineOn φ (capComplex F).space) (hone : ∀ a ∈ apexes F, φ a = 1)
    (hlt : ∀ x ∈ (capComplex F).space, x ∉ apexes F → φ x < 1) :
    ∃ t₀ < (1 : ℝ), ∀ t, t₀ < t → t < 1 →
      ∃ (ψ : (Fin (N + N) → ℝ) → Fin N → ℝ) (ψi : (Fin N → ℝ) → Fin (N + N) → ℝ),
        IsPiecewiseAffineBijOn ψ {x ∈ (capComplex F).space | φ x ≤ t} (spanComplex F).space ∧
        IsPiecewiseAffineBijOn ψi (spanComplex F).space {x ∈ (capComplex F).space | φ x ≤ t} := by
  set X := (spanComplex F).space
  set bd := plBoundary 3 X
  have hK := finite_faces_spanComplex (F := F)
  obtain ⟨K₁, hK₁, hsub, haff⟩ := exists_subdivision_affineOn (finite_faces_capComplex F) hφ
  obtain ⟨t₀, ht₀, hlevel⟩ := exists_levelHeight hX hK₁ hsub haff hφ.1 hone hlt
  refine ⟨t₀, ht₀, fun t htt ht1 => ?_⟩
  obtain ⟨ρ, hbase, hρ, hρpa⟩ := hlevel t htt ht1
  have hA : IsCompact bd := isCompact_plBoundary hX
  obtain ⟨C, hC⟩ : ∃ C, ∀ b ∈ bd, ρ b ≤ C := by
    obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hρpa.1
    exact ⟨C, fun b hb => (le_abs_self _).trans (hC b hb)⟩
  obtain ⟨ε, hε, hpush⟩ := exists_collar_push (n := 2) hK hA (subset_refl _) isOpen_univ
    (subset_univ _)
  set κ := ε / (max C 0 + 1)
  have hκ : 0 < κ := by positivity
  let δ : (Fin N → ℝ) → ℝ := fun b => if b ∈ bd then κ * ρ b else 0
  have hδ : IsHeight 2 X bd δ := by
    refine ⟨fun b => ?_, fun b hb => if_neg hb,
      ((isPiecewiseAffineOn_continuousAffineMap (κ • ContinuousAffineMap.id ℝ ℝ) univ).comp hρpa
        (mapsTo_univ _ _)).congr fun b hb => ?_⟩
    · simp only [δ]
      split_ifs with hb
      exacts [mul_nonneg hκ.le (hρ b hb).1, le_rfl]
    · exact if_pos hb
  have hle : ∀ b, δ b ≤ ε := fun b => by
    simp only [δ]
    split_ifs with hb
    · calc κ * ρ b ≤ κ * (max C 0 + 1) := mul_le_mul_of_nonneg_left
            (by linarith [hC b hb, le_max_left C 0]) hκ.le
        _ = ε := div_mul_cancel₀ _ (by positivity)
    · exact hε.le
  obtain ⟨g, hg, -, -⟩ := hpush δ hδ hle
  -- the part below the level
  set Z := {x ∈ (capComplex F).space | φ x ≤ t}
  obtain ⟨M, hM, (hMZ : M.space = Z)⟩ := exists_complex_sublevel hK₁ hsub haff t
  have hZ : ∀ x ∈ Z, ∃ b ∈ X, ∃ s ∈ Ico (0 : ℝ) 1, x = capPoint F b s ∧
      s ≤ (if b ∈ bd then ρ b else 0) * (1 - s) := by
    rintro x ⟨hx, hxt⟩
    obtain ⟨b, hb, s, hs, hbd, rfl⟩ := exists_capPoint hX ⟨hx, fun h => by
      rw [hone x (Finset.mem_coe.1 h)] at hxt
      linarith⟩
    refine ⟨b, hb, s, hs, rfl, ?_⟩
    split_ifs with hb'
    · exact ((hρ b hb').2 s (Ico_subset_Icc_self hs)).1.1 hxt
    · have : s = 0 := by
        by_contra h
        exact hb' (hbd h)
      simp [this]
  -- the projection from the apexes
  let ℓ : (Fin (N + N) → ℝ) →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ _ 1 - (height N).toContinuousAffineMap
  let A : (Fin (N + N) → ℝ) →ᴬ[ℝ] (Fin N → ℝ) × ℝ :=
    ((lowPart N).prod (κ • height N)).toContinuousAffineMap
  let q : (Fin (N + N) → ℝ) → (Fin N → ℝ) × ℝ := fun x => (ℓ x)⁻¹ • A x
  have hq : ∀ b ∈ X, ∀ s, s ≠ 1 → q (capPoint F b s) = (b, κ * (s / (1 - s))) := fun b hb s hs => by
    have h := base_capPoint hb hs
    rw [base, height_capPoint hb] at h
    simp only [q, ℓ, A, ContinuousAffineMap.coe_sub, Pi.sub_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply, height_capPoint hb,
      Prod.smul_mk, h, smul_eq_mul]
    ring_nf
  have hinj : InjOn q M.space := by
    rw [hMZ]
    intro x hx y hy he
    obtain ⟨b, hb, s, hs, rfl, -⟩ := hZ x hx
    obtain ⟨b', hb', s', hs', rfl, -⟩ := hZ y hy
    rw [hq b hb s hs.2.ne, hq b' hb' s' hs'.2.ne, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have he' := mul_left_cancel₀ hκ.ne' he
    rw [div_eq_div_iff (by linarith [hs.2]) (by linarith [hs'.2])] at he'
    rw [show s = s' by linarith]
  have himg : q '' M.space = raised X δ := by
    rw [hMZ]
    refine image_ratio_eq_raised hκ (fun b => rfl) hZ (fun b hb s hs h => ?_) hq
    rcases eq_or_ne s 0 with rfl | h0
    · exact ⟨(mem_space_capComplex hX).2 ⟨b, hb, 0, ⟨le_rfl, zero_le_one⟩,
        fun h => absurd rfl h, rfl⟩, (hbase b hb).le⟩
    · exact ⟨(mem_space_capComplex hX).2 ⟨b, hb, s, Ico_subset_Icc_self hs, fun _ => (h h0).1, rfl⟩,
        ((hρ b (h h0).1).2 s (Ico_subset_Icc_self hs)).1.2 (h h0).2⟩
  have hproj := isPiecewiseAffineBijOn_projective hM ℓ A (fun x hx => by
    obtain ⟨b, hb, s, hs, rfl, -⟩ := hZ x (hMZ ▸ hx)
    simp [ℓ, height_capPoint hb, hs.2]) (fun x _ => rfl) hinj
  rw [himg] at hproj
  have hψ := hg.comp hproj
  obtain ⟨ψi, hψi, -⟩ := exists_symm_space hM hψ
  rw [hMZ] at hψ hψi
  exact ⟨_, ψi, hψ, hψi⟩

end

end NormalSurfaces.Haken.Capping

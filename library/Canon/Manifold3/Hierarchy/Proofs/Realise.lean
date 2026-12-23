/-
A compact smooth surface in a 3-manifold as flat discs in the space of a list of tetrahedra.
-/
import Canon.Manifold3.Hierarchy.Proofs.Realise.SlabTriangulation

/-!
# Realising a surface by flat discs

A compact smooth 3-manifold with a surface and a slab is the space of a list of tetrahedra, with
the surface as the middle discs of numbers of discs and the manifold outside the slab of half
width one as their cut complement: a product layer is inserted at the surface in a triangulation
adapted to the slab.

## Main results

* `NormalSurfaces.Haken.exists_flatRealisation`.
-/

noncomputable section

open Set Function Topology Manifold3 Canon NormalSurfaces.Retriangulate
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (D : CutFrame S)

open scoped Classical in
/-- The point of the slab over that of a given one, with a given level cut off at `±5/2`. -/
def slabPoint (p : M) (t : ℝ) : M :=
  if h : D.retr p ∈ S then
    D.slab (⟨D.retr p, h⟩, ⟨max (-(5 / 2)) (min (5 / 2) t),
      lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) ((min_le_left _ _).trans_lt (by norm_num))⟩)
  else p

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Over a point of the slab the point keeps the foot and takes the level. -/
theorem slabPoint_slab {s : S} {u : Ioo (-3 : ℝ) 3} {t : ℝ} (ht : |t| ≤ 5 / 2) :
    ∃ t' : Ioo (-3 : ℝ) 3, (t' : ℝ) = t ∧ slabPoint D (D.slab (s, u)) t = D.slab (s, t') := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  refine ⟨⟨t, by linarith, by linarith⟩, rfl, ?_⟩
  rw [slabPoint, dif_pos (show D.retr (D.slab (s, u)) ∈ S by rw [D.retr_slab]; exact s.2)]
  exact congrArg D.slab (Prod.ext (Subtype.ext (D.retr_slab _))
    (Subtype.ext (by simp only [min_eq_right h2, max_eq_right h1])))

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The level of the point. -/
theorem level_slabPoint {p : M} (hp : p ∈ range D.slab) {t : ℝ} (ht : |t| ≤ 5 / 2) :
    slabPoint D p t ∈ range D.slab ∧ D.level (slabPoint D p t) = t := by
  obtain ⟨⟨s, u⟩, rfl⟩ := hp
  obtain ⟨t', ht', e⟩ := slabPoint_slab D (s := s) (u := u) ht
  exact e ▸ ⟨mem_range_self _, (D.level_slab _).trans ht'⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- With its own level the point is the given one. -/
theorem slabPoint_level {p : M} (hp : p ∈ range D.slab) {t : ℝ} (ht : D.level p = t)
    (h : |t| ≤ 5 / 2) : slabPoint D p t = p := by
  obtain ⟨⟨s, u⟩, rfl⟩ := hp
  obtain ⟨t', ht', e⟩ := slabPoint_slab D (s := s) (u := u) h
  rw [D.level_slab] at ht
  rw [e, show t' = u from Subtype.ext (ht'.trans ht.symm)]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Two points over the slab are equal only for equal levels and points over the same foot. -/
theorem slabPoint_inj {p q : M} (hp : p ∈ range D.slab) (hq : q ∈ range D.slab) {t u : ℝ}
    (ht : |t| ≤ 5 / 2) (hu : |u| ≤ 5 / 2) (e : slabPoint D p t = slabPoint D q u) :
    t = u ∧ (D.level p = D.level q → p = q) := by
  obtain ⟨⟨s, a⟩, rfl⟩ := hp
  obtain ⟨⟨r, b⟩, rfl⟩ := hq
  obtain ⟨t', rfl, et⟩ := slabPoint_slab D (s := s) (u := a) ht
  obtain ⟨u', rfl, eu⟩ := slabPoint_slab D (s := r) (u := b) hu
  have he := Prod.ext_iff.1 (D.isOpenEmbedding.injective (et.symm.trans (e.trans eu)))
  refine ⟨congrArg Subtype.val he.2, fun hlev => ?_⟩
  rw [D.level_slab, D.level_slab] at hlev
  rw [show s = r from he.1, show a = b from Subtype.ext hlev]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Changing the level continuously is continuous on the slab. -/
theorem continuousOn_slabPoint {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (fun p => slabPoint D p (f (D.level p))) (range D.slab) := by
  rintro _ ⟨q, rfl⟩
  refine (D.isOpenEmbedding.continuousAt_iff.1 (Continuous.continuousAt ?_)).continuousWithinAt
  let G : S × Ioo (-3 : ℝ) 3 → M := fun q =>
    D.slab (q.1, ⟨max (-(5 / 2)) (min (5 / 2) (f q.2)), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) ((min_le_left _ _).trans_lt (by norm_num))⟩)
  rw [show (fun p => slabPoint D p (f (D.level p))) ∘ D.slab = G from funext fun q => by
    simp only [Function.comp_apply, G, slabPoint,
      dif_pos (show D.retr (D.slab q) ∈ S by rw [D.retr_slab]; exact q.1.2), D.retr_slab,
      D.level_slab, Subtype.coe_eta]]
  exact D.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _))

/-- The level in the inserted layer, from `-3/2` to `3/2`, at `±1` for `1/2 ± 1/8`. -/
def bandLevel (τ : ℝ) : ℝ :=
  max (-1 + 4 / 3 * (τ - 3 / 8)) (min (8 * τ - 4) (1 + 4 / 3 * (τ - 5 / 8)))

/-- The level increases. -/
theorem strictMono_bandLevel : StrictMono bandLevel := fun a b hab =>
  max_lt_max (by linarith) (min_lt_min (by linarith) (by linarith))

/-- The levels at the heights of the layer that are used. -/
theorem bandLevel_values :
    bandLevel 0 = -(3 / 2) ∧ bandLevel (3 / 8) = -1 ∧ bandLevel (1 / 2) = 0 ∧
      bandLevel (5 / 8) = 1 ∧ bandLevel 1 = 3 / 2 := by
  norm_num [bandLevel]

/-- The level runs through the interval between the levels at two heights. -/
theorem image_bandLevel (a b : ℝ) :
    bandLevel '' Icc a b = Icc (bandLevel a) (bandLevel b) ∧
      bandLevel '' Ioo a b = Ioo (bandLevel a) (bandLevel b) := by
  have hc : Continuous bandLevel := by unfold bandLevel; fun_prop
  rcases le_or_gt a b with h | h
  · exact ⟨hc.continuousOn.image_Icc_of_monotoneOn h (strictMono_bandLevel.monotone.monotoneOn _),
      hc.continuousOn.image_Ioo_of_strictMonoOn h (strictMono_bandLevel.strictMonoOn _)⟩
  · simp [h.le, not_le.2 h, not_le.2 (strictMono_bandLevel h),
      strictMono_bandLevel.monotone h.le]

variable [T2Space M] [CompactSpace M]

/-- The levels of the layer stay between `-3/2` and `3/2`. -/
theorem bandLevel_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    bandLevel τ ∈ Icc (-(3 / 2)) (3 / 2) ∧ |bandLevel τ| ≤ 5 / 2 := by
  have hv := bandLevel_values
  have h0 := strictMono_bandLevel.monotone hτ.1
  have h1 := strictMono_bandLevel.monotone hτ.2
  rw [hv.1] at h0
  rw [hv.2.2.2.2] at h1
  exact ⟨⟨h0, h1⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the surface is in the slab, at level zero. -/
theorem level_of_mem_surface {z : M} (hz : z ∈ S) : z ∈ range D.slab ∧ D.level z = 0 :=
  mem_levelSet_iff.1 ((levelSet_zero (D := D)).symm ▸ hz)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of level zero of the slab is in the surface. -/
theorem mem_surface_of_level {z : M} (hz : z ∈ range D.slab) (h : D.level z = 0) : z ∈ S :=
  levelSet_zero (D := D) ▸ mem_levelSet_iff.2 ⟨hz, h⟩

/-- The map of the upper side: the levels zero to two go to `3/2` to two. -/
def upperPush (p : M) : M :=
  slabPoint D p (3 / 2 + D.level p / 4)

open scoped Classical in
/-- The map of the lower side: the levels minus two to zero go to minus two to `-3/2`. -/
def lowerPush (p : M) : M :=
  if p ∈ levelSet D (Icc (-2) 0) then slabPoint D p (D.level p / 4 - 3 / 2) else p

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The level of the upper map. -/
theorem level_upperPush {p : M} (hp : p ∈ levelSet D (Icc 0 2)) :
    |3 / 2 + D.level p / 4| ≤ 5 / 2 ∧
      upperPush D p ∈ range D.slab ∧ D.level (upperPush D p) = 3 / 2 + D.level p / 4 := by
  obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hp
  have hb : |3 / 2 + D.level p / 4| ≤ 5 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨hb, level_slabPoint D hr hb⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The level of the lower map. -/
theorem level_lowerPush {p : M} (hp : p ∈ levelSet D (Icc (-2) 0)) :
    |D.level p / 4 - 3 / 2| ≤ 5 / 2 ∧
      lowerPush D p ∈ range D.slab ∧ D.level (lowerPush D p) = D.level p / 4 - 3 / 2 := by
  obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hp
  have hb : |D.level p / 4 - 3 / 2| ≤ 5 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [lowerPush, if_pos hp]
  exact ⟨hb, level_slabPoint D hr hb⟩

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Outside the levels between minus two and two the lower map is the identity. -/
theorem lowerPush_eq_self {p : M} (hp : p ∈ (levelSet D (Ioo (-2) 2))ᶜ) : lowerPush D p = p := by
  simp only [lowerPush]
  split_ifs with hA
  · obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hA
    have : D.level p = -2 := le_antisymm (le_of_not_gt fun h =>
      hp (mem_levelSet_iff.2 ⟨hr, h, by linarith⟩)) h0
    exact slabPoint_level D hr (by rw [this]; norm_num) (abs_le.2 ⟨by linarith, by linarith⟩)
  · rfl

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The lower side is the levels minus two to zero and the outside of minus two to two. -/
theorem lowerPush_cases {p : M} (hp : p ∈ (levelSet D (Ioo 0 2))ᶜ) :
    p ∈ levelSet D (Icc (-2) 0) ∨
      p ∈ (levelSet D (Ioo (-2) 2))ᶜ ∧ lowerPush D p = p := by
  by_cases hA : p ∈ levelSet D (Icc (-2) 0)
  · exact .inl hA
  refine .inr ⟨fun h => ?_, by simp only [lowerPush, if_neg hA]⟩
  obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 h
  rcases le_or_gt (D.level p) 0 with h' | h'
  exacts [hA (mem_levelSet_iff.2 ⟨hr, h0.le, h'⟩), hp (mem_levelSet_iff.2 ⟨hr, h', h2⟩)]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The lower map is continuous on the lower side. -/
theorem continuousOn_lowerPush (hS : IsClosed S) :
    ContinuousOn (lowerPush D) (levelSet D (Ioo 0 2))ᶜ := by
  have hBc : IsClosed (levelSet D (Ioo (-2) 2))ᶜ := (isOpen_levelSet isOpen_Ioo).isClosed_compl
  have hAc : IsClosed (levelSet D (Icc (-2) 0)) :=
    (isCompact_levelSet_Icc hS (by norm_num) (by norm_num)).isClosed
  refine (ContinuousOn.union_of_isClosed ?_ ?_ hAc hBc).mono
    fun p hp => (lowerPush_cases D hp).imp id And.left
  · exact ((continuousOn_slabPoint D (f := fun t => t / 4 - 3 / 2) (by fun_prop)).mono
      (image_subset_range _ _)).congr fun p hp => if_pos hp
  · exact continuousOn_id.congr fun p hp => lowerPush_eq_self D hp

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
open scoped Classical in
/-- The layer over the surface is continuous. -/
theorem continuousOn_bandPoint :
    ContinuousOn (fun q : M × ℝ => slabPoint D q.1 (bandLevel q.2)) (S ×ˢ univ) := by
  let G : S × ℝ → M := fun q =>
    D.slab (q.1, ⟨max (-(5 / 2)) (min (5 / 2) (bandLevel q.2)), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) ((min_le_left _ _).trans_lt (by norm_num))⟩)
  have hG : Continuous G := D.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
    (Continuous.subtype_mk (by unfold bandLevel; fun_prop) _))
  have hGeq : ∀ r : S × ℝ, slabPoint D r.1 (bandLevel r.2) = G r := fun r => by
    have hr : D.retr r.1 = r.1 := by
      conv_lhs => rw [← D.slab_zero r.1, D.retr_slab]
    simp only [slabPoint, G, hr, Subtype.coe_eta]
    exact dif_pos r.1.2
  rw [continuousOn_iff_continuous_domRestrict]
  have : Continuous fun q : ↥(S ×ˢ (univ : Set ℝ)) => G (⟨q.1.1, q.2.1⟩, q.1.2) :=
    hG.comp (by fun_prop)
  exact this.congr fun q => (hGeq (⟨q.1.1, q.2.1⟩, q.1.2)).symm

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The lower map is injective on the lower side. -/
theorem injOn_lowerPush : InjOn (lowerPush D) (levelSet D (Ioo 0 2))ᶜ := fun p hp q hq e => by
  have hin : ∀ x ∈ levelSet D (Icc (-2) 0), ∀ y ∈ (levelSet D (Ioo (-2) 2))ᶜ,
      lowerPush D x = lowerPush D y → x = y := fun x hx y hy e' => by
    obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hx
    rw [lowerPush_eq_self D hy] at e'
    have h3 := (level_lowerPush D hx).2
    rw [e'] at h3
    have : D.level x = -2 := le_antisymm (le_of_not_gt fun h => hy (mem_levelSet_iff.2
      ⟨h3.1, by linarith [h3.2], by linarith [h3.2]⟩)) h0
    rw [← e']
    exact (lowerPush_eq_self D fun h => by linarith [(mem_levelSet_iff.1 h).2.1]).symm
  rcases lowerPush_cases D hp with hpA | ⟨hpB, hpe⟩ <;>
    rcases lowerPush_cases D hq with hqA | ⟨hqB, hqe⟩
  · simp only [lowerPush, if_pos hpA, if_pos hqA] at e
    obtain ⟨h1, h2⟩ := slabPoint_inj D (image_subset_range _ _ hpA) (image_subset_range _ _ hqA)
      (level_lowerPush D hpA).1 (level_lowerPush D hqA).1 e
    exact h2 (by linarith)
  · exact hin p hpA q hqB e
  · exact (hin q hqA p hpB e.symm).symm
  · rwa [hpe, hqe] at e

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The two sides and the layer fill the manifold. -/
theorem layer_cover (z : M) :
    z ∈ upperPush D '' levelSet D (Icc 0 2) ∨ z ∈ lowerPush D '' (levelSet D (Ioo 0 2))ᶜ ∨
      z ∈ (fun q : M × ℝ => slabPoint D q.1 (bandLevel q.2)) '' S ×ˢ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ levelSet D (Ioo (-2) 2)
  swap
  · exact .inr (.inl ⟨z, fun h => hz (levelSet_mono (Ioo_subset_Ioo (by norm_num) le_rfl) h),
      lowerPush_eq_self D hz⟩)
  obtain ⟨⟨s, t⟩, ⟨h0, h2⟩, rfl⟩ := hz
  have hat : ∀ u : ℝ, |u| ≤ 2 → ∃ u' : Ioo (-3 : ℝ) 3, (u' : ℝ) = u ∧
      slabPoint D (D.slab (s, u')) t = D.slab (s, t) := fun u hu => by
    obtain ⟨h1, h3⟩ := abs_le.1 hu
    refine ⟨⟨u, by linarith, by linarith⟩, rfl, ?_⟩
    obtain ⟨t', ht', e⟩ := slabPoint_slab D (s := s) (u := ⟨u, by linarith, by linarith⟩)
      (t := (t : ℝ)) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [e, show t' = t from Subtype.ext ht']
  rcases le_or_gt (3 / 2 : ℝ) t with ht | ht
  · obtain ⟨u, hu, e⟩ := hat (4 * (t - 3 / 2)) (abs_le.2 ⟨by linarith, by linarith⟩)
    refine .inl ⟨D.slab (s, u), ⟨(s, u), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · rw [hu]; linarith
    · rw [hu]; linarith
    · simp only [upperPush, D.level_slab, hu]
      rwa [show 3 / 2 + 4 * ((t : ℝ) - 3 / 2) / 4 = t by ring]
  rcases le_or_gt (t : ℝ) (-(3 / 2)) with ht' | ht'
  · obtain ⟨u, hu, e⟩ := hat (4 * (t + 3 / 2)) (abs_le.2 ⟨by linarith, by linarith⟩)
    have hA : D.slab (s, u) ∈ levelSet D (Icc (-2) 0) :=
      ⟨(s, u), ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩, rfl⟩
    refine .inr (.inl ⟨D.slab (s, u), fun h => ?_, ?_⟩)
    · linarith [(mem_levelSet_iff.1 h).2.1, (mem_levelSet_iff.1 hA).2.2]
    · simp only [lowerPush]
      rw [if_pos hA, D.level_slab, hu, show 4 * ((t : ℝ) + 3 / 2) / 4 - 3 / 2 = t by ring, e]
  · obtain ⟨τ, hτ, hτe⟩ := (image_bandLevel 0 1).1.superset
      (show (t : ℝ) ∈ Icc (bandLevel 0) (bandLevel 1) by
        rw [bandLevel_values.1, bandLevel_values.2.2.2.2]; exact ⟨ht'.le, ht.le⟩)
    obtain ⟨u, hu, e⟩ := hat 0 (by norm_num)
    refine .inr (.inr ⟨(D.slab (s, u), τ), ⟨?_, hτ⟩, ?_⟩)
    · rw [show u = ⟨0, by norm_num⟩ from Subtype.ext hu, D.slab_zero]
      exact s.2
    · show slabPoint D (D.slab (s, u)) (bandLevel τ) = D.slab (s, t)
      rw [hτe, e]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The sides and the layer over a triangulation adapted to a slab form a layering. -/
theorem isLayering_slab (hS : IsClosed S) {n : ℕ} {inS : Fin n → Bool}
    {Tp Tm Tr : Finset (Finset (Fin n))} {P : (Fin n → ℝ) → M}
    (hp4 : ∀ t ∈ Tp, t.card = 4) (hm4 : ∀ t ∈ Tm, t.card = 4)
    (hr3 : ∀ u ∈ Tr, u.card = 3 ∧ ∀ v ∈ u, inS v = true)
    (hsub : supportedWeights Tr ⊆ supportedWeights Tp ∩ supportedWeights Tm)
    (hun : ∀ w ∈ supportedWeights Tp ∩ supportedWeights Tm, w ∉ supportedWeights Tr →
      ∀ v, w v ≠ 0 → inS v = false)
    (hc : ContinuousOn P (supportedWeights Tp ∪ supportedWeights Tm))
    (hi : InjOn P (supportedWeights Tp ∪ supportedWeights Tm))
    (hPp : P '' supportedWeights Tp = levelSet D (Icc 0 2))
    (hPm : P '' supportedWeights Tm = (levelSet D (Ioo 0 2))ᶜ)
    (hPr : P '' supportedWeights Tr = S) :
    IsLayering inS Tp Tm Tr P (upperPush D) (lowerPush D)
      (fun q => slabPoint D q.1 (bandLevel q.2)) := by
  refine
    { card_plus := hp4, card_minus := hm4, marked := hr3, subset_both := hsub, unmarked := hun
      continuousOn := hc, injOn := hi, continuousOn_upper := ?_, continuousOn_lower := ?_
      continuousOn_layer := ?_, upper_eq := ?_, lower_eq := ?_, side_eq := ?_
      injOn_layer := ?_, injOn_upper := ?_, injOn_lower := ?_, upper_notMem := ?_
      lower_notMem := ?_, eq_of_eq := ?_, cover := ?_ } <;> simp only [hPp, hPm, hPr]
  · exact (continuousOn_slabPoint D (f := fun t => 3 / 2 + t / 4) (by fun_prop)).mono
      (image_subset_range _ _)
  · exact continuousOn_lowerPush D hS
  · exact (continuousOn_bandPoint D).mono (prod_mono subset_rfl (subset_univ _))
  · intro p hp
    simp only [upperPush, (level_of_mem_surface D hp).2, bandLevel_values.2.2.2.2, zero_div,
      add_zero]
  · intro p hp
    simp only [lowerPush]
    have hp' := level_of_mem_surface D hp
    rw [if_pos (show p ∈ levelSet D (Icc (-2) 0) from
      mem_levelSet_iff.2 ⟨hp'.1, by rw [hp'.2]; norm_num, hp'.2.le⟩)]
    simp only [(level_of_mem_surface D hp).2, bandLevel_values.1, zero_div, zero_sub]
  · intro p hp hp' hpS
    obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hp
    have hne : D.level p ≠ 0 := fun h => hpS (mem_surface_of_level D hr h)
    have e : D.level p = 2 := le_antisymm h2 (le_of_not_gt fun h =>
      hp' (mem_levelSet_iff.2 ⟨hr, lt_of_le_of_ne h0 hne.symm, h⟩))
    simp only [upperPush, lowerPush]
    rw [slabPoint_level D hr (by rw [e]; norm_num) (abs_le.2 ⟨by linarith, by linarith⟩),
      if_neg fun hA : p ∈ levelSet D (Icc (-2) 0) => by linarith [(mem_levelSet_iff.1 hA).2.2]]
  · rintro ⟨p, σ⟩ ⟨hp, hσ⟩ ⟨q, τ⟩ ⟨hq, hτ⟩ e
    have hp' := level_of_mem_surface D hp
    have hq' := level_of_mem_surface D hq
    obtain ⟨h1, h2⟩ := slabPoint_inj D hp'.1 hq'.1 (bandLevel_mem (τ := σ) hσ).2
      (bandLevel_mem (τ := τ) hτ).2 e
    exact Prod.ext (h2 (hp'.2.trans hq'.2.symm)) (strictMono_bandLevel.injective h1)
  · intro p hp q hq e
    obtain ⟨h1, h2⟩ := slabPoint_inj D (image_subset_range _ _ hp) (image_subset_range _ _ hq)
      (level_upperPush D hp).1 (level_upperPush D hq).1 e
    exact h2 (by linarith)
  · exact injOn_lowerPush D
  · rintro p hp hpS ⟨⟨q, τ⟩, ⟨hq, hτ⟩, e⟩
    obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hp
    have h := (slabPoint_inj D (level_of_mem_surface D hq).1 hr (bandLevel_mem hτ).2
      (level_upperPush D hp).1 e).1
    have := (bandLevel_mem hτ).1.2
    exact hpS (mem_surface_of_level D hr (le_antisymm (by linarith) h0))
  · rintro p hp hpS ⟨⟨q, τ⟩, ⟨hq, hτ⟩, e⟩
    have hb := bandLevel_mem hτ
    have hlev := level_slabPoint D (level_of_mem_surface D hq).1 hb.2
    change slabPoint D q (bandLevel τ) = lowerPush D p at e
    rcases lowerPush_cases D hp with hpA | ⟨hpB, hpe⟩
    · obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hpA
      rw [e, (level_lowerPush D hpA).2.2] at hlev
      exact hpS (mem_surface_of_level D hr (le_antisymm h2 (by linarith [hlev.2, hb.1.1])))
    · rw [show lowerPush D p = p from hpe] at e
      rw [e] at hlev
      exact hpB (mem_levelSet_iff.2 ⟨hlev.1, by linarith [hlev.2, hb.1.1],
        by linarith [hlev.2, hb.1.2]⟩)
  · intro p hp q hq hpS _ e
    obtain ⟨hr, h0, h2⟩ := mem_levelSet_iff.1 hp
    have hne : D.level p ≠ 0 := fun h => hpS (mem_surface_of_level D hr h)
    have hpos : 0 < D.level p := lt_of_le_of_ne h0 hne.symm
    have hlev := (level_upperPush D hp).2
    change upperPush D p = lowerPush D q at e
    rw [e] at hlev
    rcases lowerPush_cases D hq with hqA | ⟨hqB, hqe⟩
    · linarith [(level_lowerPush D hqA).2.2.symm.trans hlev.2, (mem_levelSet_iff.1 hqA).2.2]
    · rw [show lowerPush D q = q from hqe] at e hlev
      have h2' : D.level p = 2 := le_antisymm h2 (le_of_not_gt fun h => hqB
        (mem_levelSet_iff.2 ⟨hlev.1, by linarith [hlev.2], by linarith [hlev.2]⟩))
      rw [← e]
      exact (slabPoint_level D hr (by rw [h2']; norm_num)
        (abs_le.2 ⟨by linarith, by linarith⟩)).symm
  · exact layer_cover D

/-- **A compact smooth surface with a slab is realised by flat discs.**  The manifold is the space
of a list of tetrahedra so that the surface is the middle discs of numbers of discs and the
manifold outside the slab of half width one their cut complement. -/
theorem exists_flatRealisation (hS : IsCompact S) (D : CutFrame S) :
    ∃ (d : ℕ × List (List ℕ)) (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ) (h : M ≃ₜ tetrahedraSpace d),
      IsTetrahedronList d ∧
      (∀ t b, cornerLabel (tetraList d) (t : Fin (tetraList d).length) (b : Fin 4) = V t b) ∧
      IsLabelledNumbers V y ∧
      (Subtype.val ∘ h) '' S =
        ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' flatBand y t {0} ∧
      (Subtype.val ∘ h) '' (D.slab '' {p | |(p.2 : ℝ)| < 1})ᶜ = cutComplement V y := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have hlen : (tetraList ((0 : ℕ), ([] : List (List ℕ)))).length = 0 := by simp [tetraList]
    have hd : IsTetrahedronList ((0 : ℕ), ([] : List (List ℕ))) := fun l hl => by simp at hl
    have : IsEmpty (tetrahedraSpace ((0 : ℕ), ([] : List (List ℕ)))) :=
      ⟨fun x => by obtain ⟨-, l, hl, -⟩ := mem_space_iff_support.1 x.2; simp at hl⟩
    obtain ⟨V, hlab, hinj, hrange, -, -⟩ := exists_memberLabels hd
    have : IsEmpty (Fin (tetraList ((0 : ℕ), ([] : List (List ℕ)))).length) := by
      rw [hlen]; infer_instance
    refine ⟨_, V, signCoords fun _ _ => false, Homeomorph.empty, hd, hlab,
      isLabelledNumbers_signCoords _ hinj hrange fun t => isEmptyElim t, ?_, ?_⟩ <;>
      simp [cutComplement, eq_empty_of_isEmpty]
  obtain ⟨n, inS, Tp, Tm, Tr, P, hp4, hm4, hr3, hsub, hun, hc, hi, hPp, hPm, hPr⟩ :=
    exists_slabTriangulation hS.isClosed D
  obtain ⟨d, V, y, e, hd, hlab, hlabelled, hband, hcut⟩ := exists_layer_realisation
    (isLayering_slab D hS.isClosed hp4 hm4 hr3 hsub hun hc hi hPp hPm hPr)
  have himage : ∀ T : Set ℝ, (∀ t ∈ T, |bandLevel t| ≤ 5 / 2) →
      (fun q : M × ℝ => slabPoint D q.1 (bandLevel q.2)) '' ((P '' supportedWeights Tr) ×ˢ T) =
        levelSet D (bandLevel '' T) := by
    intro T hT
    rw [hPr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨p, τ⟩, ⟨hp, hτ⟩, rfl⟩
      obtain ⟨hr, hl⟩ := level_slabPoint D (t := bandLevel τ)
        (show p ∈ range D.slab from ⟨_, D.slab_zero ⟨p, hp⟩⟩) (hT τ hτ)
      exact mem_levelSet_iff.2 ⟨hr, τ, hτ, hl.symm⟩
    · rintro _ ⟨⟨s, t⟩, ⟨τ, hτ, hτe⟩, rfl⟩
      refine ⟨((s : M), τ), ⟨s.2, hτ⟩, ?_⟩
      obtain ⟨t', ht', e'⟩ := slabPoint_slab D (s := s) (u := ⟨0, by norm_num⟩) (hT τ hτ)
      rw [D.slab_zero] at e'
      show slabPoint D s (bandLevel τ) = D.slab (s, t)
      rw [e', show t' = t from Subtype.ext (ht'.trans hτe)]
  have hv := bandLevel_values
  rw [himage _ fun t ht => by rw [mem_singleton_iff.1 ht, hv.2.2.1]; norm_num,
    image_singleton, hv.2.2.1, levelSet_zero] at hband
  rw [himage _ fun t ht => abs_le.2
      ⟨by linarith [strictMono_bandLevel ht.1, hv.2.1],
        by linarith [strictMono_bandLevel ht.2, hv.2.2.2.1]⟩,
    (image_bandLevel _ _).2, hv.2.1, hv.2.2.2.1] at hcut
  refine ⟨d, V, y, e, hd, hlab, hlabelled, hband, ?_⟩
  rw [← hcut]
  simp only [levelSet, mem_Ioo, abs_lt]

end NormalSurfaces.Haken

import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Attach

/-!
# Retractions onto the part away from the ends

Let bands be chosen round the ends of a surface. Each compact subset of the part outside the discs
at the ends, with the bands, is fixed by a map of the whole surface into that part: shift it out of
the discs along the bands, retract each punctured disc onto its circle, and shift back.

## Main results

* `EndSystem.exists_retraction`.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

namespace IsEndBand

variable {q : {z : ℂ // z ≠ 0} → F} {e : ℝ × ℝ → F} {G : ℂ → ℂ}

/-- The punctured disc retracts onto the core. -/
theorem exists_retraction (hq : IsEndCoordinate q) (hb : IsEndBand q e G) :
    ∃ ρ : F → F, ContinuousOn ρ (endSet q G (closedBall 0 1)) ∧
      MapsTo ρ (endSet q G (closedBall 0 1)) (e '' {x | x.2 = 0}) ∧
      ∀ x ∈ e '' {x | x.2 = 0}, ρ x = x := by
  classical
  let ι := (hb.isClosedEmbedding_disc hq).isEmbedding.toHomeomorph
  let rad : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} → {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} := fun z =>
    ⟨(‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ), smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 z.2.1)) z.2.1,
      by simp [z.2.1]⟩
  have hrad : Continuous rad :=
    (((continuous_norm.comp continuous_subtype_val).inv₀
      fun z => norm_ne_zero_iff.2 z.2.1).smul continuous_subtype_val).subtype_mk _
  refine ⟨fun x => if hx : x ∈ range hb.disc then hb.disc (rad (ι.symm ⟨x, hx⟩)) else x, ?_, ?_, ?_⟩
  · rw [← hb.range_disc, continuousOn_iff_continuous_domRestrict]
    refine ((hb.isClosedEmbedding_disc hq).continuous.comp (hrad.comp ι.symm.continuous)).congr
      fun x => ?_
    simp [domRestrict, x.2]
  · intro x hx
    rw [← hb.range_disc] at hx
    simp only [hx, dite_true]
    rw [hb.image_core, ← hb.disc_mem sphere_subset_closedBall]
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (by
      simp [rad, (ι.symm ⟨x, hx⟩).2.1]))
  · intro x hx
    rw [hb.image_core, ← hb.disc_mem sphere_subset_closedBall] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hz' : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    simp only [mem_range_self, dite_true]
    rw [show ι.symm ⟨hb.disc z, mem_range_self z⟩ = z from ι.symm_apply_apply z]
    exact congrArg hb.disc (Subtype.ext (by simp [rad, hz']))

end IsEndBand

/-- A self-map of the line that is the identity outside `[-1, n + 1]` and sends `0` to `n`. -/
def lineShift (n s : ℝ) : ℝ := max s (min (n + (n + 1) * s) (n + s / (n + 1)))

/-- The inverse of `lineShift`. -/
def lineUnshift (n y : ℝ) : ℝ := min y (max ((y - n) / (n + 1)) ((n + 1) * (y - n)))

lemma lineShift_lineUnshift {n : ℝ} (hn : 0 ≤ n) (y : ℝ) : lineShift n (lineUnshift n y) = y := by
  have h0 : (0 : ℝ) < n + 1 := by linarith
  rcases le_or_gt y (-1) with h1 | h1
  · have : lineUnshift n y = y := min_eq_left (le_max_of_le_left (by
      rw [le_div_iff₀ h0]; nlinarith))
    rw [this]
    exact max_eq_left (min_le_of_left_le (by nlinarith))
  rcases le_or_gt y n with h2 | h2
  · have hm := mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hn (show (0 : ℝ) ≤ n + 2 by linarith))
    have h : lineUnshift n y = (y - n) / (n + 1) := by
      rw [lineUnshift, max_eq_left, min_eq_right]
      · rw [div_le_iff₀ h0]; nlinarith
      · rw [le_div_iff₀ h0]; nlinarith
    rw [h, lineShift, min_eq_left, mul_div_cancel₀ _ h0.ne', max_eq_right]
    · linarith
    · rw [div_le_iff₀ h0]; nlinarith
    · rw [mul_div_cancel₀ _ h0.ne', div_div, add_le_add_iff_left, le_div_iff₀ (by positivity)]
      nlinarith
  rcases le_or_gt y (n + 1) with h3 | h3
  · have hm := mul_nonneg (sub_pos.2 h2).le (mul_nonneg hn (show (0 : ℝ) ≤ n + 2 by linarith))
    have h : lineUnshift n y = (n + 1) * (y - n) := by
      rw [lineUnshift, max_eq_right, min_eq_right]
      · nlinarith
      · rw [div_le_iff₀ h0]; nlinarith [mul_nonneg hn (sub_pos.2 h2).le]
    rw [h, lineShift, min_eq_right, mul_div_cancel_left₀ _ h0.ne', max_eq_right] <;>
      first | linarith | (try rw [mul_div_cancel_left₀ _ h0.ne']); nlinarith
  · have : lineUnshift n y = y := min_eq_left (le_max_of_le_right (by nlinarith))
    rw [this]
    exact max_eq_left (min_le_of_right_le (by
      rw [← le_sub_iff_add_le', div_le_iff₀ h0]; nlinarith))

lemma lineUnshift_neg {n y : ℝ} (hn : 0 ≤ n) (hy : y < n) : lineUnshift n y < 0 :=
  (min_le_right _ _).trans_lt (max_lt (div_neg_of_neg_of_pos (by linarith) (by linarith))
    (mul_neg_of_pos_of_neg (by linarith) (by linarith)))

lemma lineShift_eq_self {n s : ℝ} (hn : 0 ≤ n) (hs : s ∉ Icc (-1) (n + 1)) :
    lineShift n s = s := by
  have h0 : (0 : ℝ) < n + 1 := by linarith
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with h | h
  · exact max_eq_left (min_le_of_left_le (by nlinarith))
  · exact max_eq_left (min_le_of_right_le (by
      rw [← le_sub_iff_add_le', div_le_iff₀ h0]; nlinarith))

lemma lineUnshift_eq_self {n y : ℝ} (hn : 0 ≤ n) (hy : y ∉ Icc (-1) (n + 1)) :
    lineUnshift n y = y := by
  have h0 : (0 : ℝ) < n + 1 := by linarith
  simp only [mem_Icc, not_and_or, not_le] at hy
  rcases hy with h | h
  · exact min_eq_left (le_max_of_le_left (by rw [le_div_iff₀ h0]; nlinarith))
  · exact min_eq_left (le_max_of_le_right (by nlinarith))

namespace EndSystem

variable {ι : Type} (D : EndSystem F ι)

open Classical in
/-- A reparametrisation of the heights of all bands, extended by the identity. -/
def bandMap (τ : ℝ → ℝ) (x : F) : F :=
  if h : ∃ p : ι × (ℝ × ℝ), D.band p.1 p.2 = x then
    D.band h.choose.1 (h.choose.2.1, τ h.choose.2.2) else x

lemma bandMap_apply (τ : ℝ → ℝ) (i : ι) (p : ℝ × ℝ) :
    D.bandMap τ (D.band i p) = D.band i (p.1, τ p.2) := by
  have h : ∃ r : ι × (ℝ × ℝ), D.band r.1 r.2 = D.band i p := ⟨(i, p), rfl⟩
  rw [bandMap, dif_pos h]
  have hmem : D.band h.choose.1 h.choose.2 ∈ range (D.coord i) := by
    rw [h.choose_spec]
    exact (D.isEndBand i).range_subset (mem_range_self p)
  have hi : h.choose.1 = i :=
    D.eq_of_mem_range ((D.isEndBand _).range_subset (mem_range_self h.choose.2)) hmem
  obtain ⟨h₂, m, h₁⟩ := (D.isEndBand i).isAnnularBand.injective_mod _ _ (hi ▸ h.choose_spec)
  rw [hi, h₂, h₁, (D.isEndBand i).isAnnularBand.apply_add_int]

lemma bandMap_of_notMem (τ : ℝ → ℝ) {x : F} (hx : ∀ i, x ∉ range (D.band i)) :
    D.bandMap τ x = x :=
  dif_neg fun ⟨p, hp⟩ => hx p.1 ⟨p.2, hp⟩

lemma continuous_bandMap [Finite ι] [T2Space F] {τ : ℝ → ℝ} (hτ : Continuous τ) {a b : ℝ}
    (hid : ∀ s ∉ Icc a b, τ s = s) : Continuous (D.bandMap τ) := by
  set C := ⋃ i, D.band i '' (Icc (0 : ℝ) 1 ×ˢ Icc a b)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (D.isEndBand i).isAnnularBand.contMDiff.continuous
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ i, x ∈ range (D.band i)
  · obtain ⟨i, p, rfl⟩ := hx
    have hloc := isLocalDiffeomorph_of_bijective_mfderiv (D.isEndBand i).isAnnularBand.contMDiff
      (D.isEndBand i).isAnnularBand.bijective_mfderiv
    rw [ContinuousAt, ← hloc.isLocalHomeomorph.map_nhds_eq p, Filter.tendsto_map'_iff,
      funext fun y => show (D.bandMap τ ∘ D.band i) y = D.band i (y.1, τ y.2) from
        D.bandMap_apply τ i y, D.bandMap_apply]
    exact ((D.isEndBand i).isAnnularBand.contMDiff.continuous.comp
      (continuous_fst.prodMk (hτ.comp continuous_snd))).continuousAt
  · refine continuousAt_id.congr (Filter.mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds
      fun h => hx ((mem_iUnion.1 h).imp fun i hi => image_subset_range _ _ hi)) fun y hy => ?_)
    show y = D.bandMap τ y
    by_cases hye : ∃ i, y ∈ range (D.band i)
    · obtain ⟨i, ⟨t, s⟩, rfl⟩ := hye
      have hs : s ∉ Icc a b := fun hs => hy (mem_iUnion.2 ⟨i, (Int.fract t, s),
        ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hs⟩, by
          rw [← (D.isEndBand i).isAnnularBand.apply_add_int (Int.fract t) s ⌊t⌋,
            Int.fract_add_floor]⟩)
      rw [D.bandMap_apply, hid s hs]
    · exact (D.bandMap_of_notMem τ fun i hi => hye ⟨i, hi⟩).symm

variable [Fintype ι]

lemma mapsTo_bandMap_inner (τ : ℝ → ℝ) : MapsTo (D.bandMap τ) D.inner D.inner := fun x hx => by
  by_cases h : ∃ i, x ∈ range (D.band i)
  · obtain ⟨i, p, rfl⟩ := h
    rw [D.bandMap_apply]
    exact D.range_band_subset_inner i (mem_range_self _)
  · rwa [D.bandMap_of_notMem τ fun i hi => h ⟨i, hi⟩]

/-- A compact subset of the outer part with the bands is fixed by a map of the surface into that
part. -/
theorem exists_retraction [T2Space F] {C : Set F} (hC : IsCompact C) (hsub : C ⊆ D.inner) :
    ∃ r : C(F, D.inner), ∀ x ∈ C, (r x : F) = x := by
  classical
  let E : ι → Set F := fun i => endSet (D.coord i) (D.param i) (closedBall 0 1)
  have hcl : ∀ i, IsClosed (E i) := fun i =>
    (D.isEndBand i).isClosed_endSet (D.isEndCoordinate i)
  have hmem : ∀ i p, D.band i p ∈ E i ↔ 0 ≤ p.2 := fun i p =>
    ⟨fun h => not_lt.1 fun hlt =>
      disjoint_left.1 (D.isEndBand i).disjoint_lower ⟨p, hlt, rfl⟩ h,
    fun h => (D.isEndBand i).upper_subset ⟨p, h, rfl⟩⟩
  choose ρ hρc hρm hρid using fun i => (D.isEndBand i).exists_retraction (D.isEndCoordinate i)
  let r₀ : F → F := fun x => if h : ∃ i, x ∈ E i then ρ h.choose x else x
  have hr₀ : ∀ i, ∀ x ∈ E i, r₀ x = ρ i x := fun i x hx => by
    have h : ∃ i, x ∈ E i := ⟨i, hx⟩
    simp only [r₀, dif_pos h]
    rw [D.eq_of_mem_range (D.endSet_subset_range _ _ h.choose_spec) (D.endSet_subset_range _ _ hx)]
  -- the outer part is the union of the core and the discs
  let K : Option ι → Set F := fun o =>
    o.elim (⋃ i, endSet (D.coord i) (D.param i) (ball 0 1))ᶜ E
  have hcore : ∀ x ∈ K none, r₀ x = x := fun x hx => by
    by_cases h : ∃ i, x ∈ E i
    · obtain ⟨i, hi⟩ := h
      rw [hr₀ i x hi]
      refine hρid i x ?_
      simp only [E, IsEndBand.endSet_closedBall] at hi
      rw [(D.isEndBand i).image_core]
      exact hi.resolve_left fun hb => hx (mem_iUnion_of_mem i hb)
    · simp only [r₀, dif_neg h]
  have hr₀c : Continuous r₀ := by
    refine (locallyFinite_of_finite K).continuous ?_ (fun o => ?_) fun o => ?_
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases h : x ∈ ⋃ i, endSet (D.coord i) (D.param i) (ball 0 1)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact ⟨some i, image_mono (preimage_mono (image_mono ball_subset_closedBall)) hi⟩
      · exact ⟨none, h⟩
    · cases o with
      | none => exact D.isCompact_core.isClosed
      | some i => exact hcl i
    · cases o with
      | none => exact continuousOn_id.congr hcore
      | some i => exact (hρc i).congr (hr₀ i)
  have hr₀m : ∀ x, r₀ x ∈ D.inner := fun x => by
    by_cases h : ∃ i, x ∈ E i
    · obtain ⟨i, hi⟩ := h
      rw [hr₀ i x hi]
      exact D.range_band_subset_inner i (image_subset_range _ _ (hρm i hi))
    · simp only [r₀, dif_neg h]
      exact Or.inl (by simpa [E] using h)
  -- the compact set meets each band at bounded height
  let U : ℕ → Set F := fun n => (⋃ i, E i)ᶜ ∪ ⋃ i, D.band i '' {x | x.2 < n}
  have hUo : ∀ n, IsOpen (U n) := fun n => (isClosed_iUnion_of_finite hcl).isOpen_compl.union
    (isOpen_iUnion fun i => (isLocalDiffeomorph_of_bijective_mfderiv
      (D.isEndBand i).isAnnularBand.contMDiff
      (D.isEndBand i).isAnnularBand.bijective_mfderiv).isOpenMap _
        (isOpen_lt continuous_snd continuous_const))
  have hUmono : Monotone U := fun a b hab => union_subset_union_right _ (iUnion_mono fun i =>
    image_mono fun x (hx : x.2 < a) => show x.2 < b from hx.trans_le (Nat.cast_le.2 hab))
  obtain ⟨n, hn⟩ := hC.elim_directed_cover U hUo (fun x hx => by
    rcases hsub hx with h | h
    · exact mem_iUnion.2 ⟨0, Or.inl h⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 h
      obtain ⟨m, hm⟩ := exists_nat_gt p.2
      exact mem_iUnion.2 ⟨m, Or.inr (mem_iUnion.2 ⟨i, p, hm, rfl⟩)⟩) hUmono.directed_le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc₁ : Continuous (D.bandMap (lineShift n)) :=
    D.continuous_bandMap (by unfold lineShift; fun_prop) fun s hs => lineShift_eq_self hn0 hs
  have hc₂ : Continuous (D.bandMap (lineUnshift n)) :=
    D.continuous_bandMap (by unfold lineUnshift; fun_prop) fun s hs => lineUnshift_eq_self hn0 hs
  refine ⟨⟨fun x => ⟨D.bandMap (lineShift n) (r₀ (D.bandMap (lineUnshift n) x)),
    D.mapsTo_bandMap_inner _ (hr₀m _)⟩, (hc₁.comp (hr₀c.comp hc₂)).subtype_mk _⟩, fun x hx => ?_⟩
  show D.bandMap (lineShift n) (r₀ (D.bandMap (lineUnshift n) x)) = x
  by_cases hb : ∃ i, x ∈ range (D.band i)
  · obtain ⟨i, p, rfl⟩ := hb
    have hp : p.2 < n := by
      rcases hn hx with h | h
      · exact lt_of_lt_of_le (not_le.1 fun h0 => h (mem_iUnion_of_mem i ((hmem i p).2 h0))) hn0
      · obtain ⟨j, r, hr, hrp⟩ := mem_iUnion.1 h
        obtain rfl : i = j := D.eq_of_mem_range ((D.isEndBand i).range_subset (mem_range_self p))
          (hrp ▸ (D.isEndBand j).range_subset (mem_range_self r))
        exact ((D.isEndBand i).isAnnularBand.injective_mod _ _ hrp).1 ▸ (show r.2 < n from hr)
    have hout : ∀ j, D.band i (p.1, lineUnshift n p.2) ∉ E j := fun j hj => by
      obtain rfl : i = j := D.eq_of_mem_range ((D.isEndBand i).range_subset (mem_range_self _))
        (D.endSet_subset_range _ _ hj)
      exact (lineUnshift_neg hn0 hp).not_ge ((hmem i _).1 hj)
    have : r₀ (D.band i (p.1, lineUnshift n p.2)) = D.band i (p.1, lineUnshift n p.2) :=
      dif_neg fun ⟨j, hj⟩ => hout j hj
    rw [D.bandMap_apply, this, D.bandMap_apply, lineShift_lineUnshift hn0]
  · have hout : ¬∃ j, x ∈ E j := fun ⟨j, hj⟩ => by
      rcases hn hx with h | h
      · exact h (mem_iUnion_of_mem j hj)
      · obtain ⟨i, r, -, hr⟩ := mem_iUnion.1 h
        exact hb ⟨i, r, hr⟩
    have hid : ∀ τ, D.bandMap τ x = x := fun τ => D.bandMap_of_notMem τ fun i hi => hb ⟨i, hi⟩
    rw [hid, show r₀ x = x from dif_neg hout, hid]

end EndSystem

end Canon

end

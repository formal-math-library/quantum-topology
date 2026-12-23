/-
The ends, the free stretches and the heights of a relative framed link of the dented thickened
surface, for the walk of a cocore.
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.Defs
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Relative.OffCocores

/-!
# Margins of a relative framed link over the disc of the dent

Let `D` be an embedding of the plane in a surface `F` and `(b, a)` a parametrisation of a
relative framed link of the dented thickened surface `Skein.Dent.dented D`.  This file collects
four facts used when the cocore of the dent walks past the link, narrowed by the tapers
`(η, Skein.taperFun δ₀ η)`.

## Main results

* `Skein.Dent.exists_end_margin`: if the framed points lie below the height `3/4`, the
  rectangles do not lie over the open disc near their two ends.
* `Skein.Dent.exists_forall_disjoint_narrowSet_taperFun`: a closed set over the open disc which
  misses the centre lines misses the narrowed links for all small widths.
* `Skein.Dent.height_mem_Ioo_of_mem`: over the open disc the link lies strictly between the
  ceiling of the dent and the top face.
* `Skein.Dent.exists_contDiff_forall_mem_Ioo`: a smooth function on an open set of the plane
  with values in an open interval agrees on a compact subset with a smooth function on the
  plane with values in that interval.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace Dent

/-- A compact set of real numbers which does not contain the number `x` stays at a positive
distance from `x`. -/
private theorem exists_pos_forall_le_abs_sub {T : Set ℝ} (hT : IsCompact T) {x : ℝ}
    (hx : x ∉ T) : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ T, δ ≤ |y - x| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl x hx
  refine ⟨δ, hδ, fun y hy => ?_⟩
  by_contra hlt
  exact hball (Metric.mem_ball.2 (by rw [Real.dist_eq]; exact not_le.1 hlt)) hy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {D : EuclideanSpace ℝ (Fin 2) → F}

/-- Near their two ends the rectangles of a relative framed link of the dented thickened
surface, with framed points below the height `3/4`, do not lie over the open disc. -/
theorem exists_end_margin [T2Space F] [IsManifold J ∞ F] {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4)
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ j s t, 0 ≤ s → s ≤ 1 → (s ≤ δ₀ ∨ 1 - δ₀ ≤ s) →
      |t| ≤ 1 → (a j (s, t)).1 ∉ D '' Metric.ball 0 1 := by
  obtain ⟨-, -, hsm, -, -, -, hbd, hend, -⟩ := h
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  -- the parameters of the rectangles at the heights from `3/4`
  set Kh : Set (ℝ × ℝ) := ⋃ j, R ∩ (fun p : ℝ × ℝ => ((a j p).2 : ℝ)) ⁻¹' Ici (3 / 4) with hKh
  have hcont : ∀ j, ContinuousOn (fun p : ℝ × ℝ => ((a j p).2 : ℝ)) R := fun j =>
    (continuous_subtype_val.comp continuous_snd).comp_continuousOn (hsm j).continuousOn
  have hKc : IsCompact Kh := isCompact_iUnion fun j =>
    hRc.of_isClosed_subset ((hcont j).preimage_isClosed_of_isClosed hRc.isClosed isClosed_Ici)
      inter_subset_left
  -- the two ends lie below the height `3/4`
  have hlow : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      ((a j (0, t)).2 : ℝ) < 3 / 4 ∧ ((a j (1, t)).2 : ℝ) < 3 / 4 := by
    intro j t ht
    obtain ⟨i, i', hii⟩ := hend j
    rw [(hii t ht).1, (hii t ht).2]
    exact ⟨hc i (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, hc i' t ht⟩
  have h0 : (0 : ℝ) ∉ Prod.fst '' Kh := by
    rintro ⟨⟨s, t⟩, hq, hs⟩
    obtain ⟨j, hqR, hqK⟩ := mem_iUnion.1 hq
    have hs' : s = 0 := hs
    subst hs'
    have hge : (3 / 4 : ℝ) ≤ ((a j (0, t)).2 : ℝ) := hqK
    linarith [(hlow j t hqR.2).1]
  have h1 : (1 : ℝ) ∉ Prod.fst '' Kh := by
    rintro ⟨⟨s, t⟩, hq, hs⟩
    obtain ⟨j, hqR, hqK⟩ := mem_iUnion.1 hq
    have hs' : s = 1 := hs
    subst hs'
    have hge : (3 / 4 : ℝ) ≤ ((a j (1, t)).2 : ℝ) := hqK
    linarith [(hlow j t hqR.2).2]
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := exists_pos_forall_le_abs_sub (hKc.image continuous_fst) h0
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_pos_forall_le_abs_sub (hKc.image continuous_fst) h1
  have hδ : min (min σ₀ σ₁ / 2) (1 / 4) < min σ₀ σ₁ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self (lt_min hσ₀ hσ₁))
  refine ⟨min (min σ₀ σ₁ / 2) (1 / 4), lt_min (half_pos (lt_min hσ₀ hσ₁)) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun j s t hs0 hs1 hs ht hmem => ?_⟩
  have hp : ((s, t) : ℝ × ℝ) ∈ R := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
  have hge : (3 / 4 : ℝ) ≤ ((a j (s, t)).2 : ℝ) := by
    rcases mem_dent_iff.1 (hbd j _ hp).1 with h2 | h2
    · exact absurd hmem h2
    · exact h2
  have hq : ((s, t) : ℝ × ℝ) ∈ Kh := mem_iUnion.2 ⟨j, hp, hge⟩
  have e0 := hσ₀' s ⟨_, hq, rfl⟩
  have e1 := hσ₁' s ⟨_, hq, rfl⟩
  rw [sub_zero, abs_of_nonneg hs0] at e0
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs1)] at e1
  rcases hs with hs | hs
  · linarith [min_le_left σ₀ σ₁]
  · linarith [min_le_right σ₀ σ₁]

/-- A closed set over the open disc which misses the centre lines of a relative framed link of
the dented thickened surface misses its narrowings by the tapers `(η, taperFun δ₀ η)` for all
small `η`, if the rectangles do not lie over the open disc at the parameters up to `δ₀` and
from `1 - δ₀`. -/
theorem exists_forall_disjoint_narrowSet_taperFun [T2Space F] [IsManifold J ∞ F] {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hend : ∀ j s t, 0 ≤ s → s ≤ 1 → (s ≤ δ₀ ∨ 1 - δ₀ ≤ s) → |t| ≤ 1 →
      (a j (s, t)).1 ∉ D '' Metric.ball 0 1)
    {Z : Set (F × unitInterval)} (hZ : IsClosed Z) (hZD : ∀ x ∈ Z, x.1 ∈ D '' Metric.ball 0 1)
    (hcore : Disjoint (relCoreSet b a) Z) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ η, 0 < η → η ≤ η₀ →
      Disjoint (narrowSet η (taperFun δ₀ η) b a) Z := by
  set R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  -- the parameters sent into `Z`
  set Kb : Set (ℝ × ℝ) := ⋃ i, R ∩ b i ⁻¹' Z with hKb
  set Ka : Set (ℝ × ℝ) := ⋃ j, R ∩ a j ⁻¹' Z with hKa
  have hKbc : IsCompact Kb := isCompact_iUnion fun i =>
    hRc.inter_right (hZ.preimage (h.1.1 i).continuous)
  have hKac : IsCompact Ka := isCompact_iUnion fun j =>
    hRc.of_isClosed_subset
      ((h.2.2.1 j).continuousOn.preimage_isClosed_of_isClosed hRc.isClosed hZ) inter_subset_left
  -- the centre lines are not sent into `Z`
  have h0b : (0 : ℝ) ∉ Prod.snd '' Kb := by
    rintro ⟨⟨s, t⟩, hq, ht⟩
    obtain ⟨i, -, hqZ⟩ := mem_iUnion.1 hq
    have ht0 : t = 0 := ht
    subst ht0
    exact disjoint_left.1 hcore (Or.inl ⟨i, s, rfl⟩) hqZ
  have h0a : (0 : ℝ) ∉ Prod.snd '' Ka := by
    rintro ⟨⟨s, t⟩, hq, ht⟩
    obtain ⟨j, hqR, hqZ⟩ := mem_iUnion.1 hq
    have ht0 : t = 0 := ht
    subst ht0
    exact disjoint_left.1 hcore (Or.inr ⟨j, s, hqR.1.1, hqR.1.2, rfl⟩) hqZ
  obtain ⟨δb, hδb, hδb'⟩ := exists_pos_forall_le_abs_sub (hKbc.image continuous_snd) h0b
  obtain ⟨δa, hδa, hδa'⟩ := exists_pos_forall_le_abs_sub (hKac.image continuous_snd) h0a
  refine ⟨min (min (δb / 2) (δa / 2)) 1, lt_min (lt_min (half_pos hδb) (half_pos hδa)) one_pos,
    min_le_right _ _, fun η hη hηle => disjoint_left.2 fun x hx hxZ => ?_⟩
  have hη1 : η ≤ 1 := hηle.trans (min_le_right _ _)
  have hηb : η < δb := lt_of_le_of_lt
    (hηle.trans ((min_le_left _ _).trans (min_le_left _ _))) (half_lt_self hδb)
  have hηa : η < δa := lt_of_le_of_lt
    (hηle.trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hδa)
  have htap : IsTaper η (taperFun δ₀ η) := isTaper_taperFun hη hη1
  rw [mem_narrowSet_iff htap] at hx
  rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · -- a point of a closed band
    have hfr : b i (Int.fract s, t) = b i (s, t) := by
      have h' := apply_add_int_of_periodic (f := b i) (h.1.2.1 i) (-⌊s⌋) s t
      rw [← h', Int.fract]
      push_cast
      ring_nf
    have hq : ((Int.fract s, t) : ℝ × ℝ) ∈ Kb :=
      mem_iUnion.2 ⟨i, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        abs_le.1 (ht.trans hη1)⟩, by
          change b i (Int.fract s, t) ∈ Z
          rwa [hfr]⟩
    have h1 := hδb' t ⟨_, hq, rfl⟩
    rw [sub_zero] at h1
    linarith
  · -- a point of a rectangle
    have hw1 : taperFun δ₀ η s ≤ 1 := htap.width_le_one s ⟨hs0, hs1⟩
    rcases le_or_gt s δ₀ with hs | hs
    · exact hend j s t hs0 hs1 (Or.inl hs) (ht.trans hw1) (hZD _ hxZ)
    rcases le_or_gt (1 - δ₀) s with hs' | hs'
    · exact hend j s t hs0 hs1 (Or.inr hs') (ht.trans hw1) (hZD _ hxZ)
    rw [taperFun_eq hδ₀ hs.le hs'.le] at ht
    have hq : ((s, t) : ℝ × ℝ) ∈ Ka :=
      mem_iUnion.2 ⟨j, ⟨⟨hs0, hs1⟩, abs_le.1 (ht.trans hη1)⟩, hxZ⟩
    have h1 := hδa' t ⟨_, hq, rfl⟩
    rw [sub_zero] at h1
    linarith

/-- Over the open disc a relative framed link of the dented thickened surface, with framed
points below the height `3/4`, lies strictly between the ceiling of the dent and the top
face. -/
theorem height_mem_Ioo_of_mem [T2Space F] [IsManifold J ∞ F] (hD : Continuous D) {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4)
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a) {x : F × unitInterval}
    (hx : x ∈ bandSet b ∪ arcSet a) (hxD : x.1 ∈ D '' Metric.ball 0 1) :
    (x.2 : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := by
  obtain ⟨v, hv, hvx⟩ := hxD
  obtain ⟨δ, hδ, -, hgap⟩ := exists_height_gap hD h hc (mem_ball_zero_iff.1 hv)
  have hlow : 3 / 4 < (x.2 : ℝ) := by
    have h1 := hgap x hx ⟨v, mem_closedBall_zero_iff.2 le_rfl, hvx⟩
    linarith
  refine ⟨hlow, lt_of_le_of_ne x.2.2.2 fun htop => ?_⟩
  -- a point at the height `1` is not an interior point of the thickened surface
  have hbdy : ¬ (J.prod (𝓡∂ 1)).IsInteriorPoint x := by
    intro hint
    have h1 : x ∈ (J.prod (𝓡∂ 1)).interior (F × unitInterval) := hint
    rw [ModelWithCorners.interior_prod] at h1
    have h2 : (𝓡∂ 1).IsInteriorPoint x.2 := h1.2
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h2
    have h3 : x.2 ∈ (𝓡∂ 1).boundary unitInterval := by
      rw [boundary_Icc]
      exact Or.inr (Subtype.ext htop)
    exact h2 h3
  obtain ⟨hb, -, -, -, -, -, hbd, hend, -⟩ := h
  rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · exact hbdy (hb.2.2.2.2 i s t ht)
  · have hp : ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
    have hfr : a j (s, t) ∈ regionBoundary (J.prod (𝓡∂ 1)) (dented D) :=
      Or.inr ⟨(hbd j _ hp).1,
        (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_left hbdy⟩
    obtain ⟨i, i', hii⟩ := hend j
    rcases ((hbd j _ hp).2.1 hfr : s = 0 ∨ s = 1) with rfl | rfl
    · rw [(hii t (abs_le.1 ht)).1] at hlow
      linarith [hc i (-t) ⟨by linarith [(abs_le.1 ht).2], by linarith [(abs_le.1 ht).1]⟩]
    · rw [(hii t (abs_le.1 ht)).2] at hlow
      linarith [hc i' t (abs_le.1 ht)]

/-- A smooth function on an open set of the plane with values in an open interval agrees on a
compact subset with a smooth function on the plane with values in that interval. -/
theorem exists_contDiff_forall_mem_Ioo {V S : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    (hS : IsCompact S) (hSV : S ⊆ V) {τ₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hτ₀ : ContDiffOn ℝ ∞ τ₀ V) {lo hi : ℝ} (hlt : lo < hi) (hval : ∀ v ∈ V, τ₀ v ∈ Ioo lo hi) :
    ∃ τ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ τ ∧ (∀ v, τ v ∈ Ioo lo hi) ∧
      ∀ v ∈ S, τ v = τ₀ v := by
  -- a cut-off equal to `1` near `S` and vanishing near the complement of `V`
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (n := ⊤) hV.isClosed_compl hS.isClosed
    (disjoint_compl_left.mono_right hSV)
  have hfsm : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  set mid : ℝ := (lo + hi) / 2 with hmid
  refine ⟨fun v => mid + f v * (τ₀ v - mid), ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ V
    · exact contDiffAt_const.add
        (hfsm.contDiffAt.mul ((hτ₀.contDiffAt (hV.mem_nhds hv)).sub contDiffAt_const))
    · have h0 : ∀ᶠ y in 𝓝 v, f y = 0 := hf0.filter_mono (nhds_le_nhdsSet hv)
      refine (contDiffAt_const (c := mid)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hy]
  · by_cases hv : v ∈ V
    · obtain ⟨h1, h2⟩ := hval v hv
      obtain ⟨h3, h4⟩ := hf v
      have e : mid + f v * (τ₀ v - mid) = (1 - f v) * mid + f v * τ₀ v := by ring
      change mid + f v * (τ₀ v - mid) ∈ Ioo lo hi
      rw [e]
      constructor
      · have h5 := mul_nonneg (sub_nonneg.2 h4) (by rw [hmid]; linarith : (0 : ℝ) ≤ mid - lo)
        have h6 := mul_nonneg h3 (sub_nonneg.2 h1.le)
        rcases eq_or_lt_of_le h3 with h7 | h7
        · rw [← h7]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hmid]
          linarith
        · have h8 := mul_pos h7 (sub_pos.2 h1)
          nlinarith
      · have h5 := mul_nonneg (sub_nonneg.2 h4) (by rw [hmid]; linarith : (0 : ℝ) ≤ hi - mid)
        rcases eq_or_lt_of_le h3 with h7 | h7
        · rw [← h7]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hmid]
          linarith
        · have h8 := mul_pos h7 (sub_pos.2 h2)
          nlinarith
    · have h0 : f v = 0 := hf0.self_of_nhdsSet v hv
      simp only [h0, zero_mul, add_zero]
      rw [hmid]
      constructor <;> linarith
  · have h1 : f v = 1 := hf1.self_of_nhdsSet v hv
    simp [h1]

end Dent

end Skein

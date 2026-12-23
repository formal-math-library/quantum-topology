/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.RibbonImplant
import Canon.Lemmas.Skein.BigonWallMove

/-!
# Moving a ribbon of a tangle in a chart

Let a boundary tangle of a thickened surface be, in the image `q '' Ω` of an open set of the
thickened plane under a chart `q`, the ribbon at the time `0` of a ribbon move
(`Skein.IsRibbonMove`).  Then the tangle with the moving part of the ribbon replaced by that at
the time `1` is a boundary tangle isotopic to it.  The tangle is known in `q '' Ω` as a set
only: the isotopy is the image of any parametrisation under the maps of an ambient push
(`Skein.IsRibbonPush`), so that no normal form of the parametrisation is needed, and the base
curve of the ribbon may be any embedded regular curve.

## Main results

* `Skein.IsTangleParam.comp_of_fix_boundary`: a smooth map which on the bands of a boundary
  tangle is an injective immersion and moves interior points only, to interior points, carries
  the parametrisation to a parametrisation of a boundary tangle.
* `Skein.StatedTangle.exists_isotopicB_of_isRibbonMove`: the isotopy form.
* `Skein.IsRibbonMove.inter_image_eq`: the picture after the move.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n k : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ} {ar : Fin k → ℝ × ℝ → S × ℝ}

/-- A smooth map of the thickened surface which on the bands of a boundary tangle is injective
with injective differential, and which moves points of the bands only if they are interior
points, to interior points, carries the parametrisation to a parametrisation of a boundary
tangle. -/
theorem IsTangleParam.comp_of_fix_boundary (h : IsTangleParam I X cl ar) {F : S × ℝ → S × ℝ}
    (hF : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ F)
    (hinj : InjOn F (bandSystemSet cl ar))
    (hder : ∀ x ∈ bandSystemSet cl ar,
      Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F x))
    (hbd : ∀ x ∈ bandSystemSet cl ar, F x ≠ x →
      (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint x ∧ (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (F x)) :
    IsTangleParam I X (fun i => F ∘ cl i) (fun j => F ∘ ar j) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, he, hup, hht⟩ := h
  have hsub1 : bandSet cl ⊆ bandSystemSet cl ar := subset_union_left
  have hsub2 : arcBandSet ar ⊆ bandSystemSet cl ar := subset_union_right
  have hmem : ∀ j, ∀ p ∈ bandRect, ar j p ∈ bandSystemSet cl ar := fun j p hp =>
    hsub2 (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  have hfix : ∀ x ∈ bandSystemSet cl ar, x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → F x = x := by
    intro x hx hxb
    by_contra hne
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hbd x hx hne).1 hxb
  have hiff : ∀ x ∈ bandSystemSet cl ar, (F x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) := by
    intro x hx
    by_cases hne : F x = x
    · rw [hne]
    · obtain ⟨hi1, hi2⟩ := hbd x hx hne
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hi1 hi2
      exact iff_of_false hi2 hi1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      F (ar j (t, s)) = ar j (t, s) := by
    intro j t ht s hs
    have hp : (t, s) ∈ bandRect := by
      rcases ht with rfl | rfl
      · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    exact hfix _ (hmem j _ hp) ((h5 j (t, s) hp).2 ht)
  refine ⟨⟨h1.comp_of_injOn hF (hinj.mono hsub1) (fun x hx => hder x (hsub1 hx)) fun x hx => ?_,
      fun j => hF.comp_contMDiffOn (h2 j), fun j p hp => ?_,
      fun j j' p hp p' hp' heq => h4 j j' p hp p' hp' (hinj (hmem j p hp) (hmem j' p' hp') heq),
      fun j p hp => (hiff _ (hmem j p hp)).trans (h5 j p hp), ?_⟩, ?_, ?_, ?_⟩
  · have hx' : (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint x := by
      obtain ⟨i, s, t, ht, rfl⟩ := hx
      exact h1.2.2.2.2 i s t ht
    by_cases hne : F x = x
    · rw [hne]
      exact hx'
    · exact (hbd x (hsub1 hx) hne).2
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) F (ar j p) :=
      hF.mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hd (((h2 j).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hder _ (hmem j p hp)).comp (h3 j p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', heq⟩
    rw [hinj (hsub2 hy') (hsub1 hy) heq] at hy'
    exact Set.disjoint_left.1 h6 hy hy'
  · intro j t ht s hs
    show (F (ar j (t, s))).1 ∈ X ∧ (F (ar j (t, s))).1 = (F (ar j (t, 0))).1
    rw [hend j t ht s hs, hend j t ht 0 h0]
    exact he j t ht s hs
  · intro j t ht
    refine (hup j t ht).congr fun s hs => ?_
    show (ar j (t, s)).2 = (F (ar j (t, s))).2
    rw [hend j t ht s hs]
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    have hpb' := (hiff p hp).1 hpb
    have hqb' := (hiff q hq).1 hqb
    rw [hfix p hp hpb'] at hpq hheight ⊢
    rw [hfix q hq hqb'] at hpq hheight ⊢
    exact hht p hp q hq hpb' hqb' hpq hheight

/-- A smooth map of the thickened surface which fixes the boundary points of the bands of a
boundary tangle does not move its labelled ends. -/
theorem IsTangleParam.bandEnds_comp_of_fix {L : Type*} (h : IsTangleParam I X cl ar)
    {F : S × ℝ → S × ℝ}
    (hfix : ∀ x ∈ bandSystemSet cl ar, x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → F x = x)
    (σ : Fin k → Bool → L) : bandEnds (fun j => F ∘ ar j) σ = bandEnds ar σ := by
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      F (ar j (t, s)) = ar j (t, s) := by
    intro j t ht s hs
    have hp : (t, s) ∈ bandRect := by
      rcases ht with rfl | rfl
      · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    exact hfix _ (subset_union_right (mem_iUnion.2 ⟨j, _, hp, rfl⟩))
      ((h.1.2.2.2.2.1 j (t, s) hp).2 ht)
  funext l
  ext p
  simp only [bandEnds, mem_ofPred_eq, comp_apply]
  refine exists_congr fun j => exists_congr fun s => and_congr_right fun hs => ?_
  rw [hend j 0 (Or.inl rfl) s hs, hend j 1 (Or.inr rfl) s hs]

variable {Ω : Set (EuclideanSpace ℝ (Fin 2) × ℝ)} {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
  {m : ℝ → ℝ → ℝ} {A a b B : ℝ} {q : EuclideanSpace ℝ (Fin 2) × ℝ → S × ℝ}
  {W L : Set (ℝ × ℝ × ℝ)} {Ψ : ℝ → S × ℝ → S × ℝ} {B₀ : Set (S × ℝ)}

/-- The image of a point at which a map from the thickened plane is a local diffeomorphism is an
interior point. -/
theorem isInteriorPoint_of_isLocalDiffeomorphAt {y : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hy : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ q y) :
    (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (q y) :=
  (hy.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint

/-- If a set is the ribbon in the image of the region, a point of the region whose image lies
in the set is a point of the ribbon. -/
theorem mem_ribbon_of_image_mem {M : Type*} {q : EuclideanSpace ℝ (Fin 2) × ℝ → M}
    {B₀ : Set M} (hinj : InjOn q Ω) (hpic : B₀ ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω))
    {y : EuclideanSpace ℝ (Fin 2) × ℝ} (hy : y ∈ Ω) (hqy : q y ∈ B₀) :
    y ∈ ribbon (γ 0) (m 0) := by
  have h1 : q y ∈ q '' (ribbon (γ 0) (m 0) ∩ Ω) := hpic ▸ ⟨hqy, y, hy, rfl⟩
  obtain ⟨y', hy', heq⟩ := h1
  rw [← hinj hy'.2 hy heq]
  exact hy'.1

/-- If a set is the ribbon in the image of the region, it contains the moving part of the
ribbon. -/
theorem IsRibbonMove.image_moving_subset {M : Type*}
    {q : EuclideanSpace ℝ (Fin 2) × ℝ → M} {B₀ : Set M} (h : IsRibbonMove Ω γ m A a b B)
    (hpic : B₀ ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω)) :
    q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) ⊆ B₀ := by
  rintro _ ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩
  have h0 := h.mem 0 ⟨le_rfl, zero_le_one⟩ τ hτ σ hσ
  have h1 : q (ribbonMap (γ 0) (m 0) (τ, σ)) ∈ q '' (ribbon (γ 0) (m 0) ∩ Ω) :=
    ⟨_, ⟨ribbonMap_mem_ribbon _ _ τ hσ, h0⟩, rfl⟩
  rw [← hpic] at h1
  exact h1.1

namespace IsRibbonPush

/-- An ambient push fixes the boundary points. -/
theorem apply_of_mem_boundary (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (hloc : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ q z) (u : ℝ) {x : S × ℝ}
    (hx : x ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) : Ψ u x = x := by
  rcases hP.apply_eq_or u x with h1 | ⟨⟨y, hy, rfl⟩, -⟩
  · exact h1
  · exact absurd hx ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (isInteriorPoint_of_isLocalDiffeomorphAt (hloc y hy)))

variable [T2Space S]

/-- An ambient push is the identity near the points, off the moving part of the ribbon, of a
set which is the ribbon in the image of the region. -/
theorem eventually_apply_of_mem (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (h : IsRibbonMove Ω γ m A a b B) (hinj : InjOn q Ω)
    (hpic : B₀ ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω)) (u : ℝ) {x : S × ℝ} (hx : x ∈ B₀)
    (hxM : x ∉ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))) :
    ∀ᶠ x' in 𝓝 x, Ψ u x' = x' :=
  hP.eventually_apply_eq h u hxM fun _ hy hqy => mem_ribbon_of_image_mem hinj hpic hy (hqy ▸ hx)

/-- An ambient push fixes the points, off the moving part of the ribbon, of a set which is the
ribbon in the image of the region. -/
theorem apply_of_mem (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (h : IsRibbonMove Ω γ m A a b B) (hinj : InjOn q Ω)
    (hpic : B₀ ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω)) (u : ℝ) {x : S × ℝ} (hx : x ∈ B₀)
    (hxM : x ∉ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))) : Ψ u x = x :=
  (hP.eventually_apply_of_mem h hinj hpic u hx hxM).self_of_nhds

/-- The maps of an ambient push at the times of `[0, 1]` are injective on a set which is the
ribbon in the image of the region. -/
theorem injOn_apply (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (h : IsRibbonMove Ω γ m A a b B) (hinj : InjOn q Ω)
    (hpic : B₀ ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (Ψ u) B₀ := by
  have hAB : ∀ τ ∈ Icc a b, τ ∈ Icc A B := fun τ hτ => ⟨h.le.1.trans hτ.1, hτ.2.trans h.le.2.2⟩
  have cross : ∀ τ ∈ Icc a b, ∀ σ ∈ Icc (-1 : ℝ) 1, ∀ y ∈ B₀,
      y ∉ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) →
      q (ribbonMap (γ u) (m u) (τ, σ)) ≠ y := by
    intro τ hτ σ hσ y hy hyM heq
    have hΩu := h.mem u hu τ hτ σ hσ
    have h0 : y ∈ q '' (ribbon (γ 0) (m 0) ∩ Ω) := hpic ▸ ⟨hy, _, hΩu, heq⟩
    obtain ⟨y', hy', hqy'⟩ := h0
    obtain ⟨τ', σ', hσ', rfl⟩ := exists_eq_ribbonMap hy'.1
    have hτ'AB := h.param_mem τ' σ' hσ' hy'.2
    have hτ'ab : τ' ∉ Icc a b := fun hc => hyM ⟨_, ⟨(τ', σ'), ⟨hc, hσ'⟩, rfl⟩, hqy'⟩
    have h1 : ribbonMap (γ 0) (m 0) (τ', σ') = ribbonMap (γ u) (m u) (τ', σ') := by
      simp [ribbonMap, (h.eq_zero u τ' hτ'ab).1, (h.eq_zero u τ' hτ'ab).2]
    have h2 : ribbonMap (γ u) (m u) (τ, σ) = ribbonMap (γ u) (m u) (τ', σ') := by
      rw [← h1]
      exact hinj hΩu hy'.2 (heq.trans hqy'.symm)
    have h3 : τ = τ' := h.injOn u hu (hAB τ hτ) hτ'AB (congrArg Prod.fst h2)
    exact hτ'ab (h3 ▸ hτ)
  intro x hx y hy hxy
  by_cases hxM : x ∈ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))
  · obtain ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩ := hxM
    rw [hP.apply_ribbon hu hτ hσ] at hxy
    by_cases hyM : y ∈ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))
    · obtain ⟨_, ⟨⟨τ', σ'⟩, ⟨hτ', hσ'⟩, rfl⟩, rfl⟩ := hyM
      rw [hP.apply_ribbon hu hτ' hσ'] at hxy
      have h2 := hinj (h.mem u hu τ hτ σ hσ) (h.mem u hu τ' hτ' σ' hσ') hxy
      have h3 : τ = τ' := h.injOn u hu (hAB τ hτ) (hAB τ' hτ') (congrArg Prod.fst h2)
      subst h3
      have h4 : σ = σ' := by
        have h5 := congrArg Prod.snd h2
        simp only [ribbonMap] at h5
        linarith
      rw [h4]
    · rw [hP.apply_of_mem h hinj hpic u hy hyM] at hxy
      exact absurd hxy (cross τ hτ σ hσ y hy hyM)
  · rw [hP.apply_of_mem h hinj hpic u hx hxM] at hxy
    by_cases hyM : y ∈ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))
    · obtain ⟨_, ⟨⟨τ', σ'⟩, ⟨hτ', hσ'⟩, rfl⟩, rfl⟩ := hyM
      rw [hP.apply_ribbon hu hτ' hσ'] at hxy
      exact absurd hxy.symm (cross τ' hτ' σ' hσ' x hx hxM)
    · rwa [hP.apply_of_mem h hinj hpic u hy hyM] at hxy

/-- The image under a map of an ambient push, at a time of `[0, 1]`, of a set which is the
ribbon in the image of the region: the moving part of the ribbon is replaced by that at the
time of the map. -/
theorem image_eq (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (h : IsRibbonMove Ω γ m A a b B) (hinj : InjOn q Ω)
    (hpic : B₀ ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Ψ u '' B₀ = (B₀ \ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))) ∪
      q '' (ribbonMap (γ u) (m u) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxM : x ∈ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))
    · obtain ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩ := hxM
      rw [hP.apply_ribbon hu hτ hσ]
      exact Or.inr ⟨_, ⟨(τ, σ), ⟨hτ, hσ⟩, rfl⟩, rfl⟩
    · rw [hP.apply_of_mem h hinj hpic u hx hxM]
      exact Or.inl ⟨hx, hxM⟩
  · rintro x (⟨hx, hxM⟩ | ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩)
    · exact ⟨x, hx, hP.apply_of_mem h hinj hpic u hx hxM⟩
    · exact ⟨_, h.image_moving_subset hpic ⟨_, ⟨(τ, σ), ⟨hτ, hσ⟩, rfl⟩, rfl⟩,
        hP.apply_ribbon hu hτ hσ⟩

/-- The maps of an ambient push at the times of `[0, 1]` carry a parametrisation of a boundary
tangle which is the ribbon in the image of the region to parametrisations of boundary
tangles. -/
theorem isTangleParam_comp (hP : IsRibbonPush I Ω γ m A a b B q W L Ψ)
    (hloc : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ q z)
    (hinj : InjOn q Ω) (h : IsRibbonMove Ω γ m A a b B) (hp : IsTangleParam I X cl ar)
    (hpic : bandSystemSet cl ar ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsTangleParam I X (fun i => Ψ u ∘ cl i) (fun j => Ψ u ∘ ar j) := by
  refine hp.comp_of_fix_boundary (hP.contMDiff_apply u) (hP.injOn_apply h hinj hpic hu)
    (fun x hx => ?_) (fun x hx hne => ?_)
  · by_cases hxM : x ∈ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))
    · obtain ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩ := hxM
      have hld := hP.isLocalDiffeomorphAt_apply hloc h hu hτ hσ
      exact (hld.mfderivToContinuousLinearEquiv (by simp)).injective
    · have hev : Ψ u =ᶠ[𝓝 x] id := hP.eventually_apply_of_mem h hinj hpic u hx hxM
      rw [hev.mfderiv_eq, mfderiv_id]
      exact injective_id
  · rcases hP.apply_eq_or u x with h1 | ⟨⟨y, hy, rfl⟩, ⟨y', hy', hy'eq⟩⟩
    · exact absurd h1 hne
    · exact ⟨isInteriorPoint_of_isLocalDiffeomorphAt (hloc y hy),
        hy'eq ▸ isInteriorPoint_of_isLocalDiffeomorphAt (hloc y' hy')⟩

end IsRibbonPush

variable [T2Space S]

/-- **Moving a ribbon, isotopy form.**  A stated boundary tangle which in `q '' Ω` is the ribbon
at the time `0` of a ribbon move is isotopic to the stated tangle with the moving part of the
ribbon replaced by that at the time `1`, with the same states. -/
theorem StatedTangle.exists_isotopicB_of_isRibbonMove
    (hloc : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ q z)
    (hinj : InjOn q Ω) (h : IsRibbonMove Ω γ m A a b B)
    {L : Type*} (T : StatedTangle I X L)
    (hpic : T.1.1 ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω)) :
    ∃ T' : StatedTangle I X L, T.IsotopicB T' ∧
      T'.1.1 = (T.1.1 \ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))) ∪
        q '' (ribbonMap (γ 1) (m 1) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) ∧
      T'.1.2 = T.1.2 := by
  obtain ⟨n, k, cl, ar, σ, hp, hB, he⟩ := T.2
  rw [hB] at hpic
  obtain ⟨W, L', Ψ, hP⟩ := h.exists_isRibbonPush (I := I) hloc hinj
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hT := fun u hu => hP.isTangleParam_comp hloc hinj h hp hpic (u := u) hu
  have hiso := hp.isotopicB_comp hP.contMDiff hP.zero hT σ
  have hT0 : StatedTangle.ofParam hp σ = T := Subtype.ext (Prod.ext hB.symm he.symm)
  rw [hT0] at hiso
  refine ⟨StatedTangle.ofParam (hT 1 h11) σ, hiso, ?_, ?_⟩
  · show bandSystemSet (fun i => Ψ 1 ∘ cl i) (fun j => Ψ 1 ∘ ar j) = _
    rw [TangleStack.bandSystemSet_comp, hB]
    exact hP.image_eq h hinj hpic h11
  · show bandEnds (fun j => Ψ 1 ∘ ar j) σ = T.1.2
    rw [hp.bandEnds_comp_of_fix (fun x _ hxb => hP.apply_of_mem_boundary hloc 1 hxb) σ, he]

omit [T2Space S] in
/-- **The picture after a ribbon move.**  A set which is the old set with the moving part of the
ribbon replaced is, in `q '' Ω`, the ribbon at the time `1`, and it is the old set outside
`q '' Ω`. -/
theorem IsRibbonMove.inter_image_eq {M : Type*} {q : EuclideanSpace ℝ (Fin 2) × ℝ → M}
    (hinj : InjOn q Ω) (h : IsRibbonMove Ω γ m A a b B) {B₀ B₁ : Set M}
    (hpic : B₀ ∩ q '' Ω = q '' (ribbon (γ 0) (m 0) ∩ Ω))
    (h₁ : B₁ = (B₀ \ q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))) ∪
      q '' (ribbonMap (γ 1) (m 1) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1))) :
    B₁ ∩ q '' Ω = q '' (ribbon (γ 1) (m 1) ∩ Ω) ∧ B₁ \ q '' Ω = B₀ \ q '' Ω := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hM0 : q '' (ribbonMap (γ 0) (m 0) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) ⊆ q '' Ω := by
    rintro _ ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩
    exact ⟨_, h.mem 0 h00 τ hτ σ hσ, rfl⟩
  have hM1 : q '' (ribbonMap (γ 1) (m 1) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1)) ⊆ q '' Ω := by
    rintro _ ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩
    exact ⟨_, h.mem 1 h11 τ hτ σ hσ, rfl⟩
  have heq : ∀ τ σ, τ ∉ Icc a b →
      ribbonMap (γ 1) (m 1) (τ, σ) = ribbonMap (γ 0) (m 0) (τ, σ) := by
    intro τ σ hτ
    simp [ribbonMap, (h.eq_zero 1 τ hτ).1, (h.eq_zero 1 τ hτ).2]
  subst h₁
  constructor
  · apply Subset.antisymm
    · rintro x ⟨⟨hx, hxM⟩ | ⟨_, ⟨⟨τ, σ⟩, ⟨hτ, hσ⟩, rfl⟩, rfl⟩, hxΩ⟩
      · have h1 : x ∈ q '' (ribbon (γ 0) (m 0) ∩ Ω) := hpic ▸ ⟨hx, hxΩ⟩
        obtain ⟨y, hy, rfl⟩ := h1
        obtain ⟨τ, σ, hσ, rfl⟩ := exists_eq_ribbonMap hy.1
        have hτ : τ ∉ Icc a b := fun hc => hxM ⟨_, ⟨(τ, σ), ⟨hc, hσ⟩, rfl⟩, rfl⟩
        refine ⟨_, ⟨?_, hy.2⟩, rfl⟩
        rw [← heq τ σ hτ]
        exact ribbonMap_mem_ribbon _ _ τ hσ
      · exact ⟨_, ⟨ribbonMap_mem_ribbon _ _ τ hσ, h.mem 1 h11 τ hτ σ hσ⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨τ, σ, hσ, rfl⟩ := exists_eq_ribbonMap hy.1
      refine ⟨?_, _, hy.2, rfl⟩
      by_cases hτ : τ ∈ Icc a b
      · exact Or.inr ⟨_, ⟨(τ, σ), ⟨hτ, hσ⟩, rfl⟩, rfl⟩
      · left
        rw [heq τ σ hτ] at hy ⊢
        have h1 : q (ribbonMap (γ 0) (m 0) (τ, σ)) ∈ q '' (ribbon (γ 0) (m 0) ∩ Ω) :=
          ⟨_, ⟨ribbonMap_mem_ribbon _ _ τ hσ, hy.2⟩, rfl⟩
        rw [← hpic] at h1
        refine ⟨h1.1, ?_⟩
        rintro ⟨_, ⟨⟨τ', σ'⟩, ⟨hτ', hσ'⟩, rfl⟩, heq'⟩
        have h2 := hinj (h.mem 0 h00 τ' hτ' σ' hσ') hy.2 heq'
        have h3 : τ' = τ := h.injOn 0 h00 ⟨h.le.1.trans hτ'.1, hτ'.2.trans h.le.2.2⟩
          (h.param_mem τ σ hσ hy.2) (congrArg Prod.fst h2)
        exact hτ (h3 ▸ hτ')
  · apply Subset.antisymm
    · rintro x ⟨⟨hx, -⟩ | hx, hxΩ⟩
      · exact ⟨hx, hxΩ⟩
      · exact absurd (hM1 hx) hxΩ
    · rintro x ⟨hx, hxΩ⟩
      exact ⟨Or.inl ⟨hx, fun hc => hxΩ (hM0 hc)⟩, hxΩ⟩

end Skein

/-
The two highest ends at a puncture as standard strands, by a motion away from a compact set.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Ends
import Canon.Lemmas.Skein.RogerYang.Quantum.EndMotion
import Canon.Lemmas.Skein.RogerYang.Quantum.Setup
import Canon.Lemmas.Skein.RogerYang.Span.Merge.JoinLink
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Pair

/-!
# A standard top pair avoiding a compact set

A motion supported next to the line over a puncture, away from a given compact set, makes the two
highest ends there straight in opposite directions, so that they are standard strands in a
puncture ball which avoids the set and has no end above it.

## Main statements

* `Skein.RogerYang.Quantum.IsMotion.trans`: motions compose.
* `Skein.RogerYang.Quantum.exists_isTopEnds`: the two highest ends.
* `Skein.RogerYang.Quantum.exists_topTriple`: the standard top pair and its resolutions.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {v : Sbar} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Two motions run at the same time give a motion. -/
theorem IsMotion.trans
    {Ξ Ξ' : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ)}
    (h : IsMotion V Ξ) (h' : IsMotion V Ξ') : IsMotion V fun u => (Ξ u).trans (Ξ' u) where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  apply_zero x := by simp [h.apply_zero, h'.apply_zero]
  fst_mem_iff u x := (h'.fst_mem_iff u _).trans (h.fst_mem_iff u x)
  fst_apply u x hx := (h'.fst_apply u _ ((h.fst_mem_iff u x).2 hx)).trans (h.fst_apply u x hx)
  strictMono u w hw := by
    intro y y' hy
    have e : ∀ z, (Ξ u (w, z)) = (w, (Ξ u (w, z)).2) := fun z =>
      Prod.ext (h.fst_apply u _ hw) rfl
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [e y, e y']
    exact h'.strictMono u w hw (h.strictMono u w hw hy)

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A motion moves the parameters of a link through a smooth family. -/
theorem IsMotion.deformation
    {Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ)}
    (hΞ : IsMotion V Ξ) (h : IsLinkParam V c a) :
    IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun u i => Ξ u ∘ c i) fun u j => Ξ u ∘ a j :=
  ⟨fun i => hΞ.contMDiff.comp
      (contDiff_fst.contMDiff.prodMk ((h.1.1 i).comp contDiff_snd.contMDiff)),
    fun j => hΞ.contMDiff.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2))⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Two different ends at a puncture give two highest ends there. -/
theorem exists_isTopEnds (hP : IsLinkParam V c a) {q q' : Fin m × Bool} (hne : q ≠ q')
    (hq : endPoint (a q.1) q.2 = v) (hq' : endPoint (a q'.1) q'.2 = v) :
    ∃ q₁ q₂ : Fin m × Bool, IsTopEnds v a q₁ q₂ := by
  classical
  set S : Finset (Fin m × Bool) := Finset.univ.filter fun r => endPoint (a r.1) r.2 = v
  have hS : ∀ r, r ∈ S ↔ endPoint (a r.1) r.2 = v := fun r => by simp [S]
  obtain ⟨q₁, hm₁, hmax₁⟩ := S.exists_max_image (fun r => endCentre (a r.1) r.2) ⟨q, (hS q).2 hq⟩
  have hS' : (S.erase q₁).Nonempty := by
    rcases eq_or_ne q q₁ with rfl | h
    · exact ⟨q', Finset.mem_erase.2 ⟨hne.symm, (hS q').2 hq'⟩⟩
    · exact ⟨q, Finset.mem_erase.2 ⟨h, (hS q).2 hq⟩⟩
  obtain ⟨q₂, hm₂, hmax₂⟩ :=
    (S.erase q₁).exists_max_image (fun r => endCentre (a r.1) r.2) hS'
  obtain ⟨hne₂, hm₂'⟩ := Finset.mem_erase.1 hm₂
  refine ⟨q₁, q₂, (hS _).1 hm₁, (hS _).1 hm₂', lt_of_le_of_ne (hmax₁ q₂ hm₂') fun e => hne₂
    (eq_of_endCentre_eq hP (((hS _).1 hm₂').trans ((hS _).1 hm₁).symm) e), fun r hr => ?_⟩
  by_cases h₁ : r = q₁
  · exact Or.inl h₁
  by_cases h₂ : r = q₂
  · exact Or.inr (Or.inl h₂)
  exact Or.inr (Or.inr (lt_of_le_of_ne
    (hmax₂ r (Finset.mem_erase.2 ⟨h₁, (hS r).2 hr⟩)) fun e => h₂
      (eq_of_endCentre_eq hP (hr.trans ((hS _).1 hm₂').symm) e)))

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The end segment of an arc is between its centre less and plus its half-width. -/
theorem height_mem_segment (hP : IsLinkParam V c a) (q : Fin m × Bool) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    (a q.1 (endFlip q.2 (0, s))).2 ∈ Icc (endCentre (a q.1) q.2 - endHalfWidth (a q.1) q.2)
      (endCentre (a q.1) q.2 + endHalfWidth (a q.1) q.2) := by
  obtain ⟨j, e⟩ := q
  have hmono := ((hP.isArcParam j).comp_endFlip e).strictMonoOn 0 (Or.inl rfl) |>.monotoneOn
  have h1 := hmono (left_mem_Icc.2 (by norm_num)) hs hs.1
  have h2 := hmono hs (right_mem_Icc.2 (by norm_num)) hs.2
  simp only [Function.comp_apply] at h1 h2
  simp only [endCentre, endHalfWidth]
  constructor <;> linarith

/-- **A standard top pair avoiding a compact set.**  If a link has two ends at `v` and the compact
set `K` does not meet the line over `v`, a motion fixing `K` carries the link to one whose two
highest ends at `v` are standard strands of a puncture ball disjoint from `K`, and the
resolutions are links with fewer arcs.  The strands are a pair in the moved parameters, up to the
directions of the arcs. -/
theorem exists_topTriple (o : Manifold.Orientation (𝓡 2) Sbar) (hV : V.Finite) (hv : v ∈ V)
    (hP : IsLinkParam V c a) {L : Link V} (hL : L.1 = bandSystemSet c a) {q q' : Fin m × Bool}
    (hne : q ≠ q') (hq : endPoint (a q.1) q.2 = v) (hq' : endPoint (a q'.1) q'.2 = v)
    {K : Set (Sbar × ℝ)} (hK : IsCompact K) (hKv : ∀ y, (v, y) ∉ K) :
    ∃ (Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ))
      (L' Ll Lr : Link V) (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ),
      IsMotion V Ξ ∧ (∀ u, ∀ x ∈ K, Ξ u x = x) ∧ L'.1 = Ξ 1 '' L.1 ∧
        IsPunctureBall o V v φ ∧ Disjoint (φ '' standardBall) K ∧ IsTop v φ L' ∧
        (L'.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall) ∧
          Ll.1 ∩ φ '' standardBall = φ '' (punctureResolution 1 ∩ standardBall) ∧
          Lr.1 ∩ φ '' standardBall = φ '' (punctureResolution (-1) ∩ standardBall) ∧
          L'.1 \ φ '' standardBall = Ll.1 \ φ '' standardBall ∧
          L'.1 \ φ '' standardBall = Lr.1 \ φ '' standardBall) ∧
        HasArcsBelow m Ll ∧ HasArcsBelow m Lr ∧
        ∃ (f : Fin m → Bool) (j₁ j₂ : Fin m) (c₁ c₂ : ℝ),
          IsStrandPair o V v φ (fun i => Ξ 1 ∘ c i) (fun k => Ξ 1 ∘ a k ∘ endFlip (f k))
            j₁ j₂ c₁ c₂ := by
  classical
  obtain ⟨q₁, q₂, htop⟩ := exists_isTopEnds hP hne hq hq'
  -- a chart that does not meet the projection of `K`
  have hN : IsOpen (Prod.fst '' K)ᶜ := (hK.image continuous_fst).isClosed.isOpen_compl
  have hvN : v ∈ (Prod.fst '' K)ᶜ := fun ⟨x, hx, e⟩ => hKv x.2 (e ▸ hx)
  obtain ⟨χ₀, hχ₀⟩ := exists_isEndChart v (hV.subset sdiff_subset).isClosed
  set χ := χ₀.restrOpen _ hN
  have hsrc : χ.source = χ₀.source ∩ (Prod.fst '' K)ᶜ := OpenPartialHomeomorph.restrOpen_source ..
  have hχ : IsEndChart V χ v :=
    ⟨hsrc ▸ ⟨hχ₀.mem_source, hvN⟩, hχ₀.map_self,
      hχ₀.contMDiffOn.mono fun x hx => (hsrc.subset hx).1,
      hχ₀.contMDiffOn_symm.mono fun y hy => hy.1,
      (inter_subset_inter_left V (hsrc.subset.trans inter_subset_left)).trans hχ₀.inter_subset⟩
  obtain ⟨σ, hσ, hpair⟩ := Merge.exists_isStrandPair o hχ hv
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  -- the height between the two ends
  have hgap : endCentre (a q₂.1) q₂.2 + endHalfWidth (a q₂.1) q₂.2 <
      endCentre (a q₁.1) q₁.2 - endHalfWidth (a q₁.1) q₁.2 := by
    have := height_lt_height hP (htop.endPoint_lower.trans htop.endPoint_upper.symm) htop.lt
      (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) (left_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    simp only [endCentre, endHalfWidth] at this ⊢
    linarith
  obtain ⟨mid, hmid₂, hmid₁⟩ := exists_between hgap
  have hK1 : ∀ x ∈ K, x.1 ∉ χ.source := fun x hx h =>
    (hsrc.subset h).2 (mem_image_of_mem _ hx)
  -- the upper end
  obtain ⟨Ξ₁, hΞ₁, hfix₁, δ₁, hst₁⟩ := exists_motion_straightEnd hP q₁.1 q₁.2
    (htop.endPoint_upper.symm ▸ hχ) (ζ := ((-(σ * 1) : ℝ) : ℂ)) (by simp [hσ0])
    (O := χ.source ×ˢ Ioi mid) (χ.open_source.prod isOpen_Ioi) fun s hs =>
      ⟨by rw [fst_apply_end hP q₁ hs, htop.endPoint_upper]; exact hχ.mem_source,
        hmid₁.trans_le (height_mem_segment hP q₁ hs).1⟩
  set c₁ : Fin n → ℝ × ℝ → Sbar × ℝ := fun i => Ξ₁ 1 ∘ c i
  set a₁ : Fin m → ℝ × ℝ → Sbar × ℝ := fun j => Ξ₁ 1 ∘ a j
  have hP₁ : IsLinkParam V c₁ a₁ := IsLinkParam.comp_motion hP hΞ₁ 1
  have hlow : ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ q₂.1 (endFlip q₂.2 (0, s)) = a q₂.1 (endFlip q₂.2 (0, s)) := fun s hs =>
    hfix₁ 1 _ fun h => lt_asymm hmid₂ (h.2.trans_le (height_mem_segment hP q₂ hs).2)
  have hq₂ : endPoint (a₁ q₂.1) q₂.2 = v := by
    rw [endPoint, hlow 0 (by norm_num)]
    exact htop.endPoint_lower
  have hdata₂ : endCentre (a₁ q₂.1) q₂.2 = endCentre (a q₂.1) q₂.2 ∧
      endHalfWidth (a₁ q₂.1) q₂.2 = endHalfWidth (a q₂.1) q₂.2 := by
    simp only [endCentre, endHalfWidth, hlow 1 (by norm_num), hlow (-1) (by norm_num), and_self]
  -- the lower end
  obtain ⟨Ξ₂, hΞ₂, hfix₂, δ₂, hst₂⟩ := exists_motion_straightEnd hP₁ q₂.1 q₂.2
    (hq₂.symm ▸ hχ) (ζ := ((σ * 1 : ℝ) : ℂ)) (by simp [hσ0])
    (O := χ.source ×ˢ Iio mid) (χ.open_source.prod isOpen_Iio) fun s hs =>
      ⟨by rw [fst_apply_end hP₁ q₂ hs, hq₂]; exact hχ.mem_source, by
        have := (height_mem_segment hP₁ q₂ hs).2
        rw [hdata₂.1, hdata₂.2] at this
        exact this.trans_lt hmid₂⟩
  set c₂ : Fin n → ℝ × ℝ → Sbar × ℝ := fun i => Ξ₂ 1 ∘ c₁ i
  set a₂ : Fin m → ℝ × ℝ → Sbar × ℝ := fun j => Ξ₂ 1 ∘ a₁ j
  have hP₂ : IsLinkParam V c₂ a₂ := IsLinkParam.comp_motion hP₁ hΞ₂ 1
  -- the upper end stays straight
  set μ₁ := endCentre (a q₁.1) q₁.2
  set w₁ := endHalfWidth (a q₁.1) q₁.2
  have hup : IsStraightEnd χ (a₂ q₁.1 ∘ endFlip q₁.2) δ₁ ((-(σ * 1) : ℝ) : ℂ) μ₁ w₁ := by
    obtain ⟨g1, g2, g3, g4⟩ := hst₁
    refine ⟨g1, g2, g3, fun p hp => ⟨(g4 p hp).1, ?_⟩⟩
    have e : a₁ q₁.1 (endFlip q₁.2 p) = _ := (g4 p hp).2
    change Ξ₂ 1 (a₁ q₁.1 (endFlip q₁.2 p)) = _
    rw [e]
    refine hfix₂ 1 _ fun h => lt_asymm hmid₁ (lt_of_le_of_lt ?_ h.2)
    simp only [straightSnd]
    nlinarith [hp.2.1, g3]
  set μ₂ := endCentre (a₁ q₂.1) q₂.2
  set w₂ := endHalfWidth (a₁ q₂.1) q₂.2
  -- the highest ends after the motion
  have hΞ := hΞ₁.trans hΞ₂
  have htop₂ : IsTopEnds v a₂ q₁ q₂ := by
    have h0 : (fun j => (Ξ₁ 0).trans (Ξ₂ 0) ∘ a j) = a :=
      funext fun j => funext fun p => by simp [hΞ₁.apply_zero, hΞ₂.apply_zero]
    exact IsTopEnds.of_family hV (IsMotion.deformation hΞ hP)
      (fun u _ => IsLinkParam.comp_motion hP hΞ u) (h0.symm ▸ htop) (right_mem_Icc.2 zero_le_one)
  have hmid' : μ₂ + w₂ < μ₁ - w₁ := by
    rw [hdata₂.1, hdata₂.2]
    exact hgap
  have hc₁ : endCentre (a₂ q₁.1) q₁.2 = μ₁ := hup.endCentre_eq
  have hc₂ : endCentre (a₂ q₂.1) q₂.2 = μ₂ := hst₂.endCentre_eq
  have hbelow : ∀ᶠ lo in 𝓝[<] (μ₂ - w₂), lo < μ₂ - w₂ ∧ ∀ r : Fin m × Bool,
      r ≠ q₁ → r ≠ q₂ → endPoint (a₂ r.1) r.2 = v → (a₂ r.1 (endFlip r.2 (0, 1))).2 < lo := by
    refine eventually_mem_nhdsWithin.and (eventually_all.2 fun r => ?_)
    by_cases hr : r ≠ q₁ ∧ r ≠ q₂ ∧ endPoint (a₂ r.1) r.2 = v
    · obtain ⟨hr₁, hr₂, hrv⟩ := hr
      have h := height_lt_height hP₂ (hrv.trans htop₂.endPoint_lower.symm)
        (((htop₂.below r hrv).resolve_left hr₁).resolve_left hr₂)
        (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) (left_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
      have e : (a₂ q₂.1 (endFlip q₂.2 (0, -1))).2 = μ₂ - w₂ := by
        rw [show a₂ q₂.1 (endFlip q₂.2 (0, -1)) = _ from (hst₂.2.2.2 (0, -1)
          ⟨⟨le_rfl, hst₂.1.1.le⟩, by norm_num⟩).2]
        simp [straightSnd, sub_eq_add_neg, μ₂, w₂]
      rw [e] at h
      filter_upwards [Ioo_mem_nhdsLT h] with x hx _ _ _
      exact hx.1
    · exact Eventually.of_forall fun x h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hr
  obtain ⟨lo, hlo, hothers⟩ := hbelow.exists
  have hne₁₂ : q₁ ≠ q₂ := fun h => htop₂.lt.ne (by rw [h])
  obtain ⟨φ, a', d₁, d₂, hball, hsp, hset, hφtop, hφsrc, f, rfl⟩ := hpair hP₂ (lo := lo)
    (hi := μ₁ + w₁ + 1)
    (by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hne₁₂ (Prod.ext h.1 h.2))
    one_pos one_pos hup hst₂ hlo hmid' (lt_add_one _) fun k p hp hpv hpy => by
      rcases htop₂.cases_of_fst_eq hP₂ hv hp hpv with h | h | ⟨r, h₁, h₂, hrv, hle⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hle.trans_lt (hothers r h₁ h₂ hrv)) (not_lt.2 hpy.1)
  have hLp : bandSystemSet c₂ (fun k => a₂ k ∘ endFlip (f k)) = (Ξ₁ 1).trans (Ξ₂ 1) '' L.1 := by
    rw [hset, hL]
    exact TangleStack.bandSystemSet_comp ((Ξ₁ 1).trans (Ξ₂ 1)) c a
  let L' : Link V := ⟨(Ξ₁ 1).trans (Ξ₂ 1) '' L.1, n, m, c₂, _, hsp.isLinkParam, hLp.symm⟩
  obtain ⟨n₁, m₁, c₁', a₁', hR₁, hm₁, hs₁⟩ := hsp.exists_isLinkParam_join (e := 1) abs_one
  obtain ⟨n₂, m₂, c₂', a₂', hR₂, hm₂, hs₂⟩ := hsp.exists_isLinkParam_join (e := -1) (by simp)
  have hin : ∀ {A B : Set (Sbar × ℝ)}, B ⊆ φ '' standardBall →
      ((A \ φ '' standardBall) ∪ B) ∩ φ '' standardBall = B ∧
      ((A \ φ '' standardBall) ∪ B) \ φ '' standardBall = A \ φ '' standardBall := fun {A B} hB =>
    ⟨by rw [union_inter_distrib_right, disjoint_sdiff_left.inter_eq, empty_union,
        inter_eq_left.2 hB],
      by rw [union_sdiff_distrib, sdiff_idem, sdiff_eq_empty.2 hB, union_empty]⟩
  refine ⟨fun u => (Ξ₁ u).trans (Ξ₂ u), L', linkOf hR₁, linkOf hR₂, φ, hΞ, fun u x hx => ?_,
    rfl, hball, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨n₁, m₁, c₁', a₁', hm₁, hR₁, rfl⟩,
    ⟨n₂, m₂, c₂', a₂', hm₂, hR₂, rfl⟩, f, _, _, d₁, d₂, hsp⟩
  · have h : ∀ (S : Set ℝ), x ∉ χ.source ×ˢ S := fun S h => hK1 x hx h.1
    simp [hfix₁ u x (h _), hfix₂ u x (h _)]
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpK
    exact hK1 _ hpK (hφsrc p hp)
  · intro y hy
    have htop' : y ≤ μ₁ + w₁ := by
      have hy' : (v, y) ∈ bandSystemSet c₂ a₂ := hset ▸ hLp.symm ▸ hy
      rcases hy' with hc | hc
      · exact absurd hv (hP₂.2.1 _ hc)
      obtain ⟨k, p, hp, e⟩ := mem_iUnion.1 hc
      obtain ⟨b, hpe, hpb⟩ := Merge.exists_end_of_mem hP₂ hp (by rw [e]; exact hv)
      have hr : endPoint (a₂ k) b = v := hpb.symm.trans (by rw [e])
      have hyk : y = (a₂ k (endFlip b (0, p.2))).2 := by rw [← hpe, e]
      have hle := (height_mem_segment hP₂ (k, b) hp.2).2
      rw [hyk]
      by_cases h₁ : (k, b) = q₁
      · subst h₁
        rw [hc₁] at hle
        refine hle.trans (le_of_eq ?_)
        congr 1
        have h1 := hup.height_zero (s := 1) (by norm_num)
        have h2 := hup.height_zero (s := -1) (by norm_num)
        simp only [endHalfWidth, Function.comp_apply] at h1 h2 ⊢
        rw [h1, h2]
        ring
      · have h := height_lt_height hP₂ (q := (k, b)) (q' := q₁)
          (hr.trans htop₂.endPoint_upper.symm) ?_ hp.2
          (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
        · have h1 : (a₂ q₁.1 (endFlip q₁.2 (0, 1))).2 = μ₁ + w₁ * 1 :=
            hup.height_zero (by norm_num)
          linarith
        · rcases htop₂.below (k, b) hr with e' | e' | e'
          · exact absurd e' h₁
          · exact e' ▸ htop₂.lt
          · exact e'.trans htop₂.lt
    obtain ⟨-, ψ, η, hη, -, hφe, -⟩ := hball
    have e1 := hφtop 1 (right_mem_Icc.2 (by norm_num))
    simp only [mul_one, hφe] at e1 ⊢
    simp only [Fin.isValue, Matrix.cons_val] at e1 ⊢
    refine (htop'.trans e1.ge).trans (hη.monotone ?_)
    norm_num
  · exact (congrArg (· ∩ _) hLp.symm).trans hsp.inter_ball
  · change bandSystemSet c₁' a₁' ∩ _ = _
    rw [hs₁]
    exact (hin (image_mono inter_subset_right)).1
  · change bandSystemSet c₂' a₂' ∩ _ = _
    rw [hs₂]
    exact (hin (image_mono inter_subset_right)).1
  · change _ = bandSystemSet c₁' a₁' \ _
    rw [hs₁, (hin (image_mono inter_subset_right)).2, hLp]
  · change _ = bandSystemSet c₂' a₂' \ _
    rw [hs₂, (hin (image_mono inter_subset_right)).2, hLp]

end Skein.RogerYang.Quantum

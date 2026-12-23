/-
The value of a list of regular levels is locally constant, for the locality of skein categories
in Cooke, Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.RegularValue

/-!
# Local constancy of the value

Along a family of maps that starts at the identity, a list of regular levels of a diagram stays a
list of regular levels for nearby times, with the same value. Between the straightened levels of
the starting diagram and levels just below them the family is cut off in the height.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsRoom.eventually_of_family`
* `RibbonGraphB.SkeinSystem.HasValue.eventually_of_family`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

variable {S : SurfaceDiagram U A B} {G : ℝ → M × ℝ → M × ℝ} {a : ℝ} {V : Set (M × ℝ)}
  {l : List (Opens M × ℝ)} {W : ℝ → Opens M} {ε : ℝ}

omit [T2Space M] in
/-- For nearby times a room stays one, of half the size. -/
theorem IsRoom.eventually_of_family (hV : IsOpen V) (hSV : S.support ⊆ V)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) (univ ×ˢ V))
    (hGa : ∀ x ∈ V, G a x = x) (hR : S.IsRoom P l W ε) :
    ∀ᶠ t in 𝓝 a, (∀ s ∈ slabs 0 l, ∀ x ∈ S.support,
        (G t x).2 ∈ Icc (s.1 - 2 * ε) (s.2.2 + 2 * ε) → (G t x).1 ∈ s.2.1) ∧
      (∀ p ∈ l, p.2 < 1 → ∀ x ∈ S.support, |(G t x).2 - p.2| ≤ 4 * ε → (G t x).1 ∈ W p.2) ∧
      ∀ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (G t) →
        D.IsRoom P l W (ε / 2) := by
  have hcont : ∀ b c : ℝ, Continuous fun t : ℝ => ((t, b, c) : ℝ × ℝ × ℝ) := fun b c =>
    continuous_id.prodMk continuous_const
  have h₁ : ∀ᶠ t in 𝓝 a, ∀ s ∈ slabs 0 l, ∀ x ∈ S.support,
      (G t x).2 ∈ Icc (s.1 - 2 * ε) (s.2.2 + 2 * ε) → (G t x).1 ∈ s.2.1 := by
    classical
    refine (slabs 0 l).toFinset.eventually_all.2 (fun s hs => ?_) |>.mono
      fun t h s hs => h s (List.mem_toFinset.2 hs)
    exact ((hcont _ _).tendsto a).eventually (S.eventually_band_mem hV hSV hG.continuousOn hGa
      fun x hx hI => hR.mem_slab (List.mem_toFinset.1 hs) hx hI)
  have h₂ : ∀ᶠ t in 𝓝 a, ∀ p ∈ l, p.2 < 1 → ∀ x ∈ S.support, |(G t x).2 - p.2| ≤ 4 * ε →
      (G t x).1 ∈ W p.2 := by
    classical
    refine (l.toFinset).eventually_all.2 (fun p hp => ?_) |>.mono
      fun t h p hp => h p (List.mem_toFinset.2 hp)
    by_cases hp1 : p.2 < 1
    swap
    · exact Eventually.of_forall fun t h => absurd h hp1
    refine (((hcont _ _).tendsto a).eventually (S.eventually_band_mem hV hSV hG.continuousOn hGa
      (p₀ := p.2 - 4 * ε) (q₀ := p.2 + 4 * ε) (W := W p.2) fun x hx hI =>
        hR.band p (List.mem_toFinset.1 hp) hp1 x hx
          (abs_le.2 ⟨by linarith [hI.1], by linarith [hI.2]⟩))).mono
      fun t h _ x hx hI => h x hx ⟨by linarith [(abs_le.1 hI).1], by linarith [(abs_le.1 hI).2]⟩
  have h₃ : ∀ᶠ t in 𝓝 a, ∀ p ∈ l, p.2 < 1 → ∀ h ∈ Icc (p.2 - 4 * ε) (p.2 + 4 * ε),
      ∀ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (G t) → D.IsRegularLevel h := by
    classical
    refine (l.toFinset).eventually_all.2 (fun p hp => ?_) |>.mono
      fun t h p hp => h p (List.mem_toFinset.2 hp)
    by_cases hp1 : p.2 < 1
    swap
    · exact Eventually.of_forall fun t h => absurd h hp1
    refine (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t h => ∀ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (G t) →
        D.IsRegularLevel h) fun h hh => IsRegularLevel.eventually_of_family (S := S) (hV := hV)
          (hSV := hSV) (hG := hG) (hGa := hGa)
          (hr := hR.regular p (List.mem_toFinset.1 hp) hp1 h
            (abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩))).mono fun t ht _ => ht
  filter_upwards [h₁, h₂, h₃] with t h₁ h₂ h₃
  refine ⟨h₁, h₂, fun D hD => ?_⟩
  have hsupp : ∀ y ∈ D.support, ∃ x ∈ S.support, G t x = y := fun y hy => by
    rwa [D.support_eq_figure, hD, SurfaceFigure.points_mapSpace, ← S.support_eq_figure] at hy
  have hpos := hR.pos
  have hQ : ∀ h, (h = 0 ∨ ∃ p ∈ l, p.2 = h) → h ≤ 1 → D.IsRegularLevel h := by
    rintro h (rfl | ⟨p, hp, rfl⟩) h1
    · exact (D.isStraightLevel_level false).toIsRegularLevel
    · rcases h1.eq_or_lt with e | e
      · rw [e]
        exact (D.isStraightLevel_level true).toIsRegularLevel
      · exact h₃ p hp e p.2 ⟨by linarith, by linarith⟩ D hD
  have hlist : D.IsSlabList P D.IsRegularLevel 0 l 1 := by
    have h := hR.isSlabList.map (S' := D) (Q' := D.IsRegularLevel) id fun s hs => ?_
    · simpa using h
    obtain ⟨-, -, g3, -, g4, g5, -⟩ := hR.isSlabList.of_mem_slabs hs
    refine ⟨g4, g3, g5, hQ _ (slabs_start_cases l s hs) (g3.le.trans g5),
      hQ _ (Or.inr ⟨s.2, mem_of_mem_slabs l 0 hs, rfl⟩) g5, fun y hy hyI => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hsupp y hy
    exact h₁ s hs x hx ⟨by linarith [show s.1 ≤ (G t x).2 from hyI.1],
      by linarith [show (G t x).2 ≤ s.2.2 from hyI.2]⟩
  refine ⟨hlist, half_pos hpos, fun s hs => le_trans (by linarith) (hR.gap s hs),
    fun p hp hp1 h hh => h₃ p hp hp1 h
      ⟨by linarith [(abs_le.1 hh).1], by linarith [(abs_le.1 hh).2]⟩ D hD,
    hR.member, hR.le, fun p hp hp1 y hy hh => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsupp y hy
  exact h₂ p hp hp1 x hx (hh.trans (by linarith))

/-- A family of embeddings that starts at the identity and fixes the faces moves a diagram to a
stage, when it keeps the inner points inside. -/
theorem exists_stage {K : ℝ → M × ℝ → M × ℝ} (hK : S.IsEmbeddingFamily K V)
    (hK0 : ∀ x ∈ V, K 0 x = x)
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ u, K u x = x)
    (hin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, x.1 ∈ U → x.2 ∈ Ioo (0 : ℝ) 1 →
      (K u x).1 ∈ U ∧ (K u x).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (K 1) := by
  obtain ⟨D, -, hD⟩ := S.exists_isomorphic_of_motion (F := K) hK.isOpen hK.support_subset
    hK.contMDiffOn hK0 (fun u hu => (hK.injOn u hu).mono hK.support_subset)
    (fun u hu x hx => hK.det3_pos u hu x (hK.support_subset hx)) hK.upward hin hface
  exact ⟨D, hD⟩

end SurfaceDiagram

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

namespace SkeinSystem

variable {Ψ : SkeinSystem k θ E P} {hP : IsFineBasisOn U P}

/-- **The value is locally constant.** -/
theorem HasValue.eventually_of_family {S : SurfaceDiagram U A B} {G : ℝ → M × ℝ → M × ℝ} {a : ℝ}
    {V : Set (M × ℝ)} (hV : IsOpen V) (hSV : S.support ⊆ V)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) (univ ×ˢ V))
    (hGa : ∀ x ∈ V, G a x = x)
    (hface : ∀ top, ∀ c ∈ (if top then B else A).pts,
      ∀ᶠ x in 𝓝 ((c.1.proj, level top) : M × ℝ), ∀ t, G t x = x)
    {l : List (Opens M × ℝ)} {v : Ψ.base hP A ⟶ Ψ.base hP B} (hv : Ψ.HasValue hP S l v) :
    ∀ᶠ t in 𝓝 a, ∀ D : SurfaceDiagram U A B, D.figure = S.figure.mapSpace (G t) →
      Ψ.HasValue hP D l v := by
  classical
  obtain ⟨W, ε, hR, hw⟩ := hv
  have hpos := hR.pos
  set δ := ε / 4 with hδ
  have hδI : δ ∈ Ioc (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  obtain ⟨S', h'⟩ := hR.exists_isStraightened hδI.1 hδI.2
  obtain ⟨F₁, K₁, hF₁, hK₁U, e₁, hK₁⟩ := h'.motion
  -- the cut-off in the height
  let inner := (l.filter fun p => decide (p.2 < 1)).toFinset
  have hinner : ∀ p, p ∈ inner ↔ p ∈ l ∧ p.2 < 1 := fun p => by
    simp only [inner, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  let bump : ∀ c : ℝ, ContDiffBump (c + δ) := fun c =>
    ⟨δ / 8, δ / 4, by linarith [hδI.1], by linarith [hδI.1]⟩
  set χ : ℝ → ℝ := fun h => ∏ p ∈ inner, (1 - bump p.2 h) with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_prod fun p _ => contDiff_const.sub (bump p.2).contDiff
  have hχI : ∀ h, χ h ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨Finset.prod_nonneg fun p _ => sub_nonneg.2 (bump p.2).le_one,
      Finset.prod_le_one (fun p _ => sub_nonneg.2 (bump p.2).le_one)
        fun p _ => sub_le_self _ (bump p.2).nonneg⟩
  have hχ0 : ∀ p ∈ l, p.2 < 1 → ∀ h, |h - (p.2 + δ)| < δ / 8 → χ h = 0 := fun p hp hp1 h hh =>
    Finset.prod_eq_zero ((hinner p).2 ⟨hp, hp1⟩)
      (sub_eq_zero.2 ((bump p.2).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq]; exact hh.le)).symm)
  have hχ1 : ∀ h, (∀ p ∈ l, p.2 < 1 → δ / 4 ≤ |h - (p.2 + δ)|) → χ h = 1 := fun h hh =>
    Finset.prod_eq_one fun p hp => by
      rw [(bump p.2).zero_of_le_dist (by
        rw [Real.dist_eq]
        exact hh p ((hinner p).1 hp).1 ((hinner p).1 hp).2), sub_zero]
  have hχband : ∀ h, χ h ≠ 1 → ∃ p ∈ l, p.2 < 1 ∧ |h - (p.2 + δ)| < δ / 4 := fun h hh => by
    by_contra hn
    push Not at hn
    exact hh (hχ1 h hn)
  have hη : 0 < δ / 32 := by linarith [hδI.1]
  have hr := SurfaceDiagram.IsRoom.eventually_of_family hV hSV hG hGa hR
  have hev₁ := SurfaceDiagram.eventually_isEmbeddingFamily_cutOff hV hSV hG hGa
    (f := fun u h => u * χ h) (contDiff_fst.mul (hχs.comp contDiff_snd)) hη
  have hev₂ := SurfaceDiagram.eventually_isEmbeddingFamily_cutOff hV hSV hG hGa
    (f := fun u h => (1 - u) + u * χ h)
    ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (hχs.comp contDiff_snd))) hη
  -- inner points stay inside
  have hins : ∀ᶠ t in 𝓝 a, ∀ x ∈ S.support, x.2 ∈ Ioo (0 : ℝ) 1 →
      (G t x).1 ∈ U ∧ (G t x).2 ∈ Ioo (0 : ℝ) 1 := by
    set N : Set (M × ℝ) := interior {x | ∀ t, G t x = x}
    have hk : IsCompact (S.support \ N) := S.isCompact_support.diff isOpen_interior
    have hsub : ∀ x ∈ S.support \ N, (G a x).1 ∈ U ∧ (G a x).2 ∈ Ioo (0 : ℝ) 1 := by
      rintro x ⟨hx, hxN⟩
      rw [hGa x (hSV hx)]
      refine (S.mem_inside_or_mem_face hx).elim id ?_
      rintro ⟨top, c, hc, rfl⟩
      exact absurd (mem_interior_iff_mem_nhds.2 (hface top c hc)) hxN
    have htube := hk.eventually_forall_of_forall_eventually
      (P := fun t x => (G t x).1 ∈ U ∧ (G t x).2 ∈ Ioo (0 : ℝ) 1) (x₀ := a) fun x hx =>
        (hG.continuousOn.continuousAt ((isOpen_univ.prod hV).mem_nhds
          (show (a, x) ∈ (univ : Set ℝ) ×ˢ V from ⟨mem_univ _, hSV hx.1⟩))).eventually
          ((U.isOpen.prod isOpen_Ioo).mem_nhds (hsub x hx))
    filter_upwards [htube] with t ht x hx hx2
    by_cases hN : x ∈ N
    · rw [interior_subset (s := {x | ∀ t, G t x = x}) hN t]
      exact ⟨S.fst_mem_of_mem_support hx, hx2⟩
    · exact ht x ⟨hx, hN⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.eventually_nhds_iff.1
    ((hr.and hins).and (hev₁.and hev₂))
  filter_upwards [Metric.ball_mem_nhds a hrpos] with t ht D hD
  obtain ⟨⟨⟨-, -, hroom⟩, -⟩, ⟨V₁, hfam₁, hmv₁⟩, V₂, hfam₂, hmv₂⟩ := hball ht
  -- at the times between `a` and `t` the slabs and bands stay
  have hτ : ∀ f ∈ Icc (0 : ℝ) 1, dist (a + (t - a) * f) a < r := fun f hf => by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hf.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hf.2)
      (by rwa [Metric.mem_ball, Real.dist_eq] at ht)
  have hf₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ h, u * χ h ∈ Icc (0 : ℝ) 1 := fun u hu h =>
    ⟨mul_nonneg hu.1 (hχI h).1, mul_le_one₀ hu.2 (hχI h).1 (hχI h).2⟩
  have hf₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ h, (1 - u) + u * χ h ∈ Icc (0 : ℝ) 1 := fun u hu h =>
    ⟨by nlinarith [hu.1, hu.2, (hχI h).1], by nlinarith [hu.1, hu.2, (hχI h).2]⟩
  -- the straightening of the stage, lower down
  have hRD := hroom D hD
  set δ' := ε / 16 with hδ'
  have hδ'I : δ' ∈ Ioc (0 : ℝ) (ε / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨D₂, h₂⟩ := hRD.exists_isStraightened hδ'I.1 hδ'I.2
  obtain ⟨F₂, K₂, hF₂, hK₂U, e₂, hK₂⟩ := h₂.motion
  suffices hval : Ψ.diagramValue hP h₂.isCutList = v from
    ⟨W, ε / 2, hRD, fun d hd D' h => (Ψ.diagramValue_eq_of_isRoom hP hRD hd hδ'I h h₂).trans hval⟩
  -- motions of the room keep the slightly larger slabs over their members
  have hmove : ∀ {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)} {d : ℝ}, IsHorizontalMotion F K →
      0 ≤ d → d ≤ ε → (∀ x ∈ K, ∃ p ∈ l, p.2 < 1 ∧ x.1 ∈ W p.2 ∧ |x.2 - (p.2 + d)| < d / 4) →
      ∀ s ∈ slabs 0 l, ∀ y : M × ℝ, y.2 ∈ Icc (s.1 - 2 * ε) (s.2.2 + 2 * ε) → y.1 ∈ s.2.1 →
        (F 1 y).1 ∈ s.2.1 := by
    intro F K d hF hd0 hd hK s hs y hy hyW
    by_cases hyK : y ∈ K
    · obtain ⟨p, hp, hp1, hpV, hpy⟩ := hK _ ((hF.apply_mem_iff 1).2 hyK)
      rw [hF.snd_eq] at hpy
      exact hR.le p hp hp1 s hs (hR.adjacent hp hs (h := y.2) (abs_le.2
        ⟨by linarith [(abs_lt.1 hpy).1], by linarith [(abs_lt.1 hpy).2]⟩) hy) hpV
    · rwa [hF.eq_self 1 y hyK]
  -- moved points near an inner level lie over its member
  have hmoveV : ∀ {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)} {d : ℝ}, IsHorizontalMotion F K →
      0 ≤ d → d ≤ ε → (∀ x ∈ K, ∃ p ∈ l, p.2 < 1 ∧ x.1 ∈ W p.2 ∧ |x.2 - (p.2 + d)| < d / 4) →
      ∀ p ∈ l, p.2 < 1 → ∀ y : M × ℝ, |y.2 - p.2| ≤ 4 * ε → y.1 ∈ W p.2 →
        (F 1 y).1 ∈ W p.2 := by
    intro F K d hF hd0 hd hK p hp hp1 y hy hyW
    by_cases hyK : y ∈ K
    · obtain ⟨q, hq, -, hqV, hqy⟩ := hK _ ((hF.apply_mem_iff 1).2 hyK)
      rw [hF.snd_eq] at hqy
      obtain ⟨s, hs, hsq⟩ := exists_mem_slabs l 0 hq
      have e : s.2.2 = q.2 := congrArg Prod.snd hsq
      obtain ⟨b1, b2⟩ := abs_lt.1 hqy
      obtain ⟨c1, c2⟩ := abs_le.1 hy
      have hgap := hR.gap s hs
      rcases hR.isSlabList.height_cases hR.gap s hs p hp with h | h | h | h
      · linarith
      · linarith
      · rwa [h, e]
      · linarith
    · rwa [hF.eq_self 1 y hyK]
  have hd : Disjoint K₁ K₂ := Set.disjoint_left.2 fun x hx₁ hx₂ => by
    obtain ⟨p, hp, hp1, -, hpx⟩ := hK₁ x hx₁
    obtain ⟨q, hq, hq1, -, hqx⟩ := hK₂ x hx₂
    obtain ⟨s, hs, hsp⟩ := exists_mem_slabs l 0 hp
    have e : s.2.2 = p.2 := congrArg Prod.snd hsp
    have hgap := hR.gap s hs
    obtain ⟨a1, a2⟩ := abs_lt.1 hpx
    obtain ⟨b1, b2⟩ := abs_lt.1 hqx
    rcases hR.isSlabList.height_cases hR.gap s hs q hq with h | h | h | h <;> linarith
  have hcomm : ∀ x, F₁ 1 (F₂ 1 x) = F₂ 1 (F₁ 1 x) := fun x => by
    by_cases hx₁ : x ∈ K₁
    · rw [hF₂.eq_self 1 x fun h => Set.disjoint_left.1 hd hx₁ h,
        hF₂.eq_self 1 _ fun h => Set.disjoint_left.1 hd ((hF₁.apply_mem_iff 1).2 hx₁) h]
    · rw [hF₁.eq_self 1 x hx₁, hF₁.eq_self 1]
      intro h
      by_cases hx₂ : x ∈ K₂
      · exact Set.disjoint_left.1 hd h ((hF₂.apply_mem_iff 1).2 hx₂)
      · rw [hF₂.eq_self 1 x hx₂] at h
        exact hx₁ h
  -- the two families
  set c₁ : ℝ → M × ℝ → M × ℝ := fun u x => G (a + (t - a) * (u * χ x.2)) x with hc₁
  set c₂ : ℝ → M × ℝ → M × ℝ :=
    fun u x => G (a + (t - a) * ((1 - u) + u * χ x.2)) x with hc₂
  have hc₂0 : ∀ x, c₂ 0 x = G t x := fun x => by simp [hc₂]
  have hc₂1 : c₂ 1 = c₁ 1 := funext fun x => by simp [hc₁, hc₂]
  have hc₁0 : ∀ x ∈ V, c₁ 0 x = x := fun x hx => by simp [hc₁, hGa x hx]
  have hin₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, x.1 ∈ U → x.2 ∈ Ioo (0 : ℝ) 1 →
      (c₁ u x).1 ∈ U ∧ (c₁ u x).2 ∈ Ioo (0 : ℝ) 1 := fun u hu x hx _ h2 =>
    (hball (hτ _ (hf₁ u hu x.2))).1.2 x hx h2
  have hstand : ∀ x ∈ S.support, (c₁ 0 x) = x := fun x hx => hc₁0 x (hSV hx)
  replace hmv₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, |(c₁ u x).2 - x.2| < δ / 32 := hmv₁
  replace hmv₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ S.support, |(c₂ u x).2 - x.2| < δ / 32 := hmv₂
  have hfam₁' : S.IsEmbeddingFamily c₁ (V₁ ∩ V) :=
    ⟨hfam₁.isOpen.inter hV, subset_inter hfam₁.support_subset hSV,
      hfam₁.contMDiffOn.mono (prod_mono subset_rfl inter_subset_left),
      fun u hu => (hfam₁.injOn u hu).mono inter_subset_left,
      fun u hu x hx => hfam₁.det3_pos u hu x hx.1, hfam₁.upward⟩
  obtain ⟨M₀, hM₀⟩ := SurfaceDiagram.exists_stage hfam₁' (fun x hx => hc₁0 x hx.2)
    (fun top c hc => (hface top c hc).mono fun x hx u => hx _) hin₁
  obtain ⟨M₁, -, hM₁⟩ := M₀.exists_isomorphic_of_horizontalMotion hF₁ hK₁U
  obtain ⟨M₂, -, hM₂⟩ := M₁.exists_isomorphic_of_horizontalMotion hF₂ hK₂U
  obtain ⟨D₁, -, hD₁⟩ := D.exists_isomorphic_of_horizontalMotion hF₁ hK₁U
  obtain ⟨Z, -, hZ⟩ := D₁.exists_isomorphic_of_horizontalMotion hF₂ hK₂U
  have hmd : ∀ {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)}, IsHorizontalMotion F K → ∀ x,
      MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F 1) x :=
    fun hF x => (hF.contMDiff_apply 1).mdifferentiableAt (by simp)
  have hGd : ∀ z ∈ S.figure.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (G t) z.1 := fun z hz =>
    (contMDiffAt_family (isOpen_univ.prod hV) hG (p := t)
      (show (t, z.1) ∈ (univ : Set ℝ) ×ˢ V from
        ⟨mem_univ _, hSV (S.fst_mem_support_of_mem_figure hz)⟩)).self_of_nhds.mdifferentiableAt
      (by simp)
  have hcd : ∀ z ∈ S.figure.1, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (c₁ 1) z.1 := fun z hz =>
    hfam₁.mdifferentiableAt 1 (hfam₁.support_subset (S.fst_mem_support_of_mem_figure hz))
  have hM₁' : M₁.figure = S.figure.mapSpace fun x => F₁ 1 (c₁ 1 x) := by
    rw [hM₁, hM₀, SurfaceFigure.mapSpace_comp _ (fun z _ => hmd hF₁ _) hcd]
  have hM₂' : M₂.figure = S.figure.mapSpace fun x => F₂ 1 (F₁ 1 (c₁ 1 x)) := by
    rw [hM₂, hM₁', SurfaceFigure.mapSpace_comp (Θ := fun x => F₁ 1 (c₁ 1 x)) _ (fun z _ => hmd hF₂ _)
      fun z hz => (hmd hF₁ _).comp _ (hcd z hz)]
  have hD₂' : D₂.figure = S.figure.mapSpace fun x => F₂ 1 (G t x) := by
    rw [e₂, hD, SurfaceFigure.mapSpace_comp _ (fun z _ => hmd hF₂ _) hGd]
  have hZ' : Z.figure = S.figure.mapSpace fun x => F₂ 1 (F₁ 1 (G t x)) := by
    rw [hZ, hD₁, hD, SurfaceFigure.mapSpace_comp _ (fun z _ => hmd hF₁ _) hGd,
      SurfaceFigure.mapSpace_comp (Θ := fun x => F₁ 1 (G t x)) _ (fun z _ => hmd hF₂ _)
        fun z hz => (hmd hF₁ _).comp _ (hGd z hz)]
  have hfamA := hfam₁.comp_horizontal hF₁ (r := fun u => u) (s := fun _ => 1) contDiff_id
    contDiff_const fun u hu => hu
  have hfam₂t := hfam₂.comp_horizontal hF₂ (r := fun _ => 0) (s := fun _ => 1) contDiff_const
    contDiff_const fun _ _ => ⟨le_rfl, zero_le_one⟩
  have hfamZ := (hfam₂.comp_horizontal hF₁ (r := fun u => u) (s := fun _ => 1) contDiff_id
    contDiff_const fun u hu => hu).comp_horizontal hF₂ (r := fun u => u) (s := fun _ => 1)
    contDiff_id contDiff_const fun u hu => hu
  have hS'fig : S'.figure = S.figure.mapSpace fun x => F₁ 1 (c₁ 0 x) := by
    rw [e₁]
    exact S.mapSpace_figure_congr fun x hx => (hV.eventually_mem (hSV hx)).mono
      fun y hy => congrArg (F₁ 1) (hc₁0 y hy).symm
  -- the straightened levels of the start
  have hA : ∃ g : M₁.IsCutList P 0 (shiftList δ l) 1,
      Ψ.diagramValue hP h'.isCutList = Ψ.diagramValue hP g := by
    refine Ψ.cutValue_eq_of_family hP hfamA hS'fig hM₁' (S'.isSection_level true)
      (M₁.isSection_level true) (S'.isSection_level false) (M₁.isSection_level false)
      h'.isCutList fun s₀ hs₀ => ?_
    replace hs₀ : s₀ ∈ slabs 0 (shiftList δ l) := hs₀
    rw [shiftList, ← shiftLevel_zero δ, slabs_map] at hs₀
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs₀
    have hends : ∀ h, h = shiftLevel δ s.1 ∨ h = shiftLevel δ s.2.2 →
        h = 0 ∨ h = 1 ∨ ∃ p ∈ l, p.2 < 1 ∧ h = p.2 + δ := by
      obtain ⟨-, -, g3, -, g4, g5, -⟩ := hR.isSlabList.of_mem_slabs hs
      have key : ∀ h, (h = 0 ∨ ∃ p ∈ l, p.2 = h) → h ≤ 1 → shiftLevel δ h = 0 ∨
          shiftLevel δ h = 1 ∨ ∃ p ∈ l, p.2 < 1 ∧ shiftLevel δ h = p.2 + δ := by
        rintro h (rfl | ⟨p, hp, rfl⟩) h1
        · exact Or.inl (shiftLevel_zero δ)
        · rcases h1.eq_or_lt with e | e
          · exact Or.inr (Or.inl (by rw [e, shiftLevel_one]))
          · exact Or.inr (Or.inr ⟨p, hp, e,
              if_pos ⟨by linarith [(hR.inner_mem hp e).1], e⟩⟩)
      rintro h (rfl | rfl)
      · exact key _ (slabs_start_cases l s hs) (g3.le.trans g5)
      · exact key _ (Or.inr ⟨s.2, mem_of_mem_slabs l 0 hs, rfl⟩) g5
    refine ⟨fun x hx hxt => ?_, fun u hu x hx h hh => ?_, fun u hu x hx hxI => ?_⟩
    · simp only [hF₁.snd_eq, hstand x hx] at hxt
      rcases hends x.2 hxt with e | e | ⟨p, hp, hp1, e⟩
      iterate 2
        rcases S.mem_inside_or_mem_face hx with h | ⟨top, c, hc, rfl⟩
        · linarith [h.2.1, h.2.2]
        · filter_upwards [hface top c hc] with y hy u
          simp only [hc₁, hy]
      filter_upwards [(continuous_snd.tendsto x).eventually (Metric.ball_mem_nhds x.2
        (show (0 : ℝ) < δ / 8 by linarith [hδI.1]))] with y hy u
      have e0 : χ y.2 = 0 := hχ0 p hp hp1 _ (by
        rw [← e, ← Real.dist_eq]
        exact hy)
      simp only [hc₁, e0, mul_zero]
    · simp only [hF₁.snd_eq, hstand x hx]
      rcases hends h hh with e | e | ⟨p, hp, hp1, e⟩
      iterate 2
        rcases S.mem_inside_or_mem_face hx with hi | ⟨top, c, hc, rfl⟩
        · obtain ⟨-, g1, g2⟩ := hin₁ u hu x hx hi.1 hi.2
          subst e
          constructor <;> constructor <;> intro <;> linarith [hi.2.1, hi.2.2]
        · have := (hface top c hc).self_of_nhds (a + (t - a) * (u * χ (level top)))
          simp only [hc₁, this, and_self]
      by_cases hnear : |x.2 - h| < δ / 8
      · have e0 : χ x.2 = 0 := hχ0 p hp hp1 _ (by rwa [← e])
        simp only [hc₁, e0, mul_zero, add_zero, hGa x (hSV hx), and_self]
      · obtain ⟨b1, b2⟩ := abs_lt.1 (hmv₁ u hu x hx)
        rcases le_abs.1 (not_lt.1 hnear) with h8 | h8 <;>
          constructor <;> constructor <;> intro <;> linarith [hδI.1]
    · simp only [hF₁.snd_eq, hstand x hx] at hxI
      obtain ⟨b1, b2⟩ := abs_lt.1 (hmv₁ u hu x hx)
      obtain ⟨e1, -⟩ := SurfaceDiagram.shiftLevel_mem_Icc hδI.1.le s.1
      obtain ⟨-, e2⟩ := SurfaceDiagram.shiftLevel_mem_Icc hδI.1.le s.2.2
      have hI : (c₁ u x).2 ∈ Icc (s.1 - 2 * ε) (s.2.2 + 2 * ε) := by
        constructor <;> linarith [hxI.1, hxI.2]
      exact hmove hF₁ hδI.1.le hδI.2 hK₁ s hs _ hI
        ((hball (hτ _ (hf₁ u hu x.2))).1.1.1 s hs x hx hI)
  obtain ⟨gA, hgA⟩ := hA
  -- moving down there does not touch these levels
  obtain ⟨gM, hgM⟩ := Ψ.exists_diagramValue_horizontal hP hfamA (r := 1) ⟨zero_le_one, le_rfl⟩
    hM₁' hF₂ hM₂' (fun x hx => by
      obtain ⟨p, hp, hp1, hpV, hpx⟩ := hK₂ x hx
      exact hR.stays hδI.1.le hδI.2 hδ'I.1 (by linarith)
        (le_abs.2 (Or.inl (by linarith))) hp hp1 hpV hpx) gA
  obtain ⟨gZ, hgZ⟩ := Ψ.exists_diagramValue_horizontal hP hfam₂t (r := 1) ⟨zero_le_one, le_rfl⟩
    (show D₂.figure = S.figure.mapSpace fun x => F₂ 1 (c₂ 0 x) by simp only [hc₂0]; exact hD₂')
    hF₁ (show Z.figure = S.figure.mapSpace fun x => F₁ 1 (F₂ 1 (c₂ 0 x)) by
      simp only [hc₂0, hcomm]; exact hZ')
    (fun x hx => by
      obtain ⟨p, hp, hp1, hpV, hpx⟩ := hK₁ x hx
      exact hR.stays hδ'I.1.le (by linarith) hδI.1 hδI.2
        (le_abs.2 (Or.inr (by linarith))) hp hp1 hpV hpx) h₂.isCutList
  -- the cut-off is not seen at the lower levels
  have hB : ∃ g : M₂.IsCutList P 0 (shiftList δ' l) 1,
      Ψ.diagramValue hP gZ = Ψ.diagramValue hP g := by
    refine Ψ.cutValue_eq_of_family hP hfamZ
      (show Z.figure = S.figure.mapSpace fun x => F₂ 1 (F₁ 1 (c₂ 0 x)) by
        simp only [hc₂0]; exact hZ')
      (show M₂.figure = S.figure.mapSpace fun x => F₂ 1 (F₁ 1 (c₂ 1 x)) by
        simp only [hc₂1]; exact hM₂') (Z.isSection_level true)
      (M₂.isSection_level true) (Z.isSection_level false) (M₂.isSection_level false)
      gZ fun s₀ hs₀ => ?_
    replace hs₀ : s₀ ∈ slabs 0 (shiftList δ' l) := hs₀
    rw [shiftList, ← shiftLevel_zero δ', slabs_map] at hs₀
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs₀
    have hfar : ∀ h, h = shiftLevel δ' s.1 ∨ h = shiftLevel δ' s.2.2 →
        ∀ p ∈ l, p.2 < 1 → 5 * δ / 8 ≤ |h - (p.2 + δ)| := by
      obtain ⟨-, -, g3, -, g4, g5, -⟩ := hR.isSlabList.of_mem_slabs hs
      have key : ∀ h, (h = 0 ∨ ∃ p ∈ l, p.2 = h) → h ≤ 1 → ∀ p ∈ l, p.2 < 1 →
          5 * δ / 8 ≤ |shiftLevel δ' h - (p.2 + δ)| := by
        intro h hh h1 p hp hp1
        obtain ⟨c1, c2⟩ := hR.inner_mem hp hp1
        rcases hh with rfl | ⟨q, hq, rfl⟩
        · rw [shiftLevel_zero]
          exact le_abs.2 (Or.inr (by linarith))
        · rcases h1.eq_or_lt with e | e
          · rw [e, shiftLevel_one]
            exact le_abs.2 (Or.inl (by linarith))
          · rw [shiftLevel, if_pos ⟨by linarith [(hR.inner_mem hq e).1], e⟩]
            obtain ⟨w, hw', hwp⟩ := exists_mem_slabs l 0 hp
            have e' : w.2.2 = p.2 := congrArg Prod.snd hwp
            have hgap := hR.gap w hw'
            rcases hR.isSlabList.height_cases hR.gap w hw' q hq with h | h | h | h
            · exact le_abs.2 (Or.inr (by linarith))
            · exact le_abs.2 (Or.inr (by linarith))
            · exact le_abs.2 (Or.inr (by linarith))
            · exact le_abs.2 (Or.inl (by linarith))
      rintro h (rfl | rfl)
      · exact key _ (slabs_start_cases l s hs) (g3.le.trans g5)
      · exact key _ (Or.inr ⟨s.2, mem_of_mem_slabs l 0 hs, rfl⟩) g5
    refine ⟨fun x hx hxt => ?_, fun u hu x hx h hh => ?_, fun u hu x hx hxI => ?_⟩
    · simp only [hF₁.snd_eq, hF₂.snd_eq] at hxt
      obtain ⟨b1, b2⟩ := abs_lt.1 (hmv₂ 0 ⟨le_rfl, zero_le_one⟩ x hx)
      have hev : ∀ᶠ y in 𝓝 x, |y.2 - x.2| < δ / 32 :=
        ((continuous_snd.tendsto x).eventually (Metric.ball_mem_nhds x.2 hη)).mono
          fun y hy => by rwa [← Real.dist_eq]
      filter_upwards [hev] with y hy u
      have e1 : χ y.2 = 1 := hχ1 _ fun p hp hp1 => by
        obtain ⟨d1, d2⟩ := abs_lt.1 hy
        rcases le_abs.1 (hfar _ hxt p hp hp1) with h | h
        · exact le_abs.2 (Or.inl (by linarith))
        · exact le_abs.2 (Or.inr (by linarith))
      simp only [hc₂, e1, mul_one, sub_add_cancel]
    · simp only [hF₁.snd_eq, hF₂.snd_eq]
      by_cases e1 : χ x.2 = 1
      · simp only [hc₂, e1, mul_one, sub_add_cancel, and_self]
      · obtain ⟨p, hp, hp1, hpx⟩ := hχband _ e1
        obtain ⟨d1, d2⟩ := abs_lt.1 hpx
        obtain ⟨b1, b2⟩ := abs_lt.1 (hmv₂ u hu x hx)
        obtain ⟨b3, b4⟩ := abs_lt.1 (hmv₂ 0 ⟨le_rfl, zero_le_one⟩ x hx)
        rcases le_abs.1 (hfar h hh p hp hp1) with h5 | h5 <;>
          constructor <;> constructor <;> intro <;> linarith
    · simp only [hF₁.snd_eq, hF₂.snd_eq] at hxI
      obtain ⟨b1, b2⟩ := abs_lt.1 (hmv₂ u hu x hx)
      obtain ⟨b3, b4⟩ := abs_lt.1 (hmv₂ 0 ⟨le_rfl, zero_le_one⟩ x hx)
      obtain ⟨e1, -⟩ := SurfaceDiagram.shiftLevel_mem_Icc hδ'I.1.le s.1
      obtain ⟨-, e2⟩ := SurfaceDiagram.shiftLevel_mem_Icc hδ'I.1.le s.2.2
      have hI : (c₂ u x).2 ∈ Icc (s.1 - 2 * ε) (s.2.2 + 2 * ε) := by
        constructor <;> linarith [hxI.1, hxI.2]
      exact hmove hF₂ hδ'I.1.le (by linarith) hK₂ s hs _ (by rw [hF₁.snd_eq]; exact hI)
        (hmove hF₁ hδI.1.le hδI.2 hK₁ s hs _ hI
          ((hball (hτ _ (hf₂ u hu x.2))).1.1.1 s hs x hx hI))
  obtain ⟨gB, hgB⟩ := hB
  have hshift : Ψ.diagramValue hP gM = Ψ.diagramValue hP gB := by
    refine Ψ.diagramValue_shift hP hR (by linarith) gM gB fun p hp hp1 y hy hyI => ?_
    rw [M₂.support_eq_figure, hM₂', SurfaceFigure.points_mapSpace, ← S.support_eq_figure] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [hF₁.snd_eq, hF₂.snd_eq] at hyI
    have hb : |(c₁ 1 x).2 - p.2| ≤ 4 * ε :=
      abs_le.2 ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
    exact hmoveV hF₂ hδ'I.1.le (by linarith) hK₂ p hp hp1 _ (by rwa [hF₁.snd_eq])
      (hmoveV hF₁ hδI.1.le hδI.2 hK₁ p hp hp1 _ hb
        ((hball (hτ _ (hf₁ 1 ⟨zero_le_one, le_rfl⟩ x.2))).1.1.2.1 p hp hp1 x hx hb))
  rw [hgZ, hgB, ← hshift, ← hgM, ← hgA]
  exact hw δ hδI S' h'

end SkeinSystem

end RibbonGraphB

end

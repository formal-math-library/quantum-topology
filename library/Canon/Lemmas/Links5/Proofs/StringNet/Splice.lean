/-
Passing from one piecewise-linear arc of a surface to another one.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths

/-!
# Piecewise-linear arcs of a surface

From the first point where one arc meets another one goes on along the other.  So being joined by a
piecewise-linear arc in a set is transitive, any two points of a connected open set are joined in
it, and one can pass inside such a set from one arc to another.

## Main definitions

* `Links5.StringNet.ArcJoined X x y`: the points are equal or the ends of an arc in `X`.

## Main results

* `Links5.StringNet.exists_splice`: passing from one arc to another in a connected open set.
-/

namespace Links5.StringNet

open Set Filter Topology
open BordismPresentation.StringNet (SurfaceOrientation IsPLPath unitSquare openUnitSquare)
open BordismPresentation.StringNets (isPLMap_union isPLMap_comp_affine isPLMap_congr)
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- Two arcs that meet only where one ends and the other begins are one arc. -/
theorem exists_concat {α β : ℝ → S} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hα : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a c).domRestrict α)) (hαi : InjOn α (Icc a c))
    (hβ : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc c b).domRestrict β)) (hβi : InjOn β (Icc c b))
    (hc : α c = β c) (h : ∀ t ∈ Icc a c, ∀ u ∈ Icc c b, α t = β u → t = c) :
    ∃ γ : ℝ → S, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a b).domRestrict γ) ∧ InjOn γ (Icc a b) ∧
      EqOn γ α (Icc a c) ∧ EqOn γ β (Icc c b) := by
  classical
  let γ : ℝ → S := fun t => if t ≤ c then α t else β t
  have h₁ : EqOn γ α (Icc a c) := fun t ht => if_pos ht.2
  have h₂ : EqOn γ β (Icc c b) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact (if_pos le_rfl).trans hc
    · exact if_neg hlt.not_ge
  have hcross : ∀ t ∈ Icc a c, ∀ u ∈ Icc c b, γ t = γ u → t = u := fun t ht u hu e => by
    have e' : α t = β u := (h₁ ht).symm.trans (e.trans (h₂ hu))
    obtain rfl := h t ht u hu e'
    exact hβi ⟨le_rfl, hcb⟩ hu (hc.symm.trans e')
  refine ⟨γ, ?_, fun t ht u hu e => ?_, h₁, h₂⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact isPLMap_union isClosed_Icc isClosed_Icc (isPLMap_congr hα h₁) (isPLMap_congr hβ h₂)
  · rcases le_total t c with htc | htc <;> rcases le_total u c with huc | huc
    · exact hαi ⟨ht.1, htc⟩ ⟨hu.1, huc⟩
        ((h₁ ⟨ht.1, htc⟩).symm.trans (e.trans (h₁ ⟨hu.1, huc⟩)))
    · exact hcross t ⟨ht.1, htc⟩ u ⟨huc, hu.2⟩ e
    · exact (hcross u ⟨hu.1, huc⟩ t ⟨htc, ht.2⟩ e.symm).symm
    · exact hβi ⟨htc, ht.2⟩ ⟨huc, hu.2⟩
        ((h₂ ⟨htc, ht.2⟩).symm.trans (e.trans (h₂ ⟨huc, hu.2⟩)))

/-- A piecewise-linear path is so on a part of its interval. -/
theorem isPLMap_mono {γ : ℝ → S} {P Q : Set ℝ} (h : PL.IsPLMap 𝓘(ℝ, ℂ) (Q.domRestrict γ))
    (hPQ : P ⊆ Q) : PL.IsPLMap 𝓘(ℝ, ℂ) (P.domRestrict γ) :=
  isPLMap_comp_affine h (AffineMap.id ℝ ℝ) hPQ

/-- A translation of the parameter. -/
theorem isPLMap_shift {γ : ℝ → S} {a b : ℝ} (h : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a b).domRestrict γ))
    (d : ℝ) : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc (a - d) (b - d)).domRestrict fun t => γ (t + d)) :=
  isPLMap_comp_affine h (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ d) fun t ht =>
    ⟨by simpa using sub_le_iff_le_add.1 ht.1, by simpa using le_sub_iff_add_le.1 ht.2⟩

/-- The points `x` and `y` are equal or joined by a piecewise-linear arc in `X`. -/
def ArcJoined (X : Set S) (x y : S) : Prop :=
  x = y ∨ ∃ γ : ℝ → S, IsPLPath γ ∧ InjOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) X ∧ γ 0 = x ∧ γ 1 = y

namespace ArcJoined

variable {X Y : Set S} {x y z : S}

/-- The ends of an arc are joined. -/
theorem of_arc {γ : ℝ → S} {a b : ℝ} (hab : a ≤ b)
    (h : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a b).domRestrict γ)) (hi : InjOn γ (Icc a b))
    (hX : MapsTo γ (Icc a b) X) : ArcJoined X (γ a) (γ b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact Or.inl rfl
  have hm : MapsTo (AffineMap.lineMap a b : ℝ → ℝ) (Icc 0 1) (Icc a b) := fun t ht => by
    rw [← segment_eq_Icc hab, segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  exact Or.inr ⟨γ ∘ AffineMap.lineMap a b, isPLMap_comp_affine h _ hm,
    hi.comp (AffineMap.lineMap_injective ℝ hlt.ne).injOn hm, hX.comp hm, by simp, by simp⟩

/-- Different points that are joined are the ends of an arc over any interval. -/
theorem exists_arc (h : ArcJoined X x y) (hxy : x ≠ y) {a b : ℝ} (hab : a < b) :
    ∃ γ : ℝ → S, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a b).domRestrict γ) ∧ InjOn γ (Icc a b) ∧
      MapsTo γ (Icc a b) X ∧ γ a = x ∧ γ b = y := by
  obtain ⟨γ, h₁, h₂, h₃, h₄, h₅⟩ := h.resolve_left hxy
  have hb : b - a ≠ 0 := (sub_pos.2 hab).ne'
  let A : ℝ →ᵃ[ℝ] ℝ := (b - a)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ a)
  have hA : ∀ t, A t = (t - a) / (b - a) := fun t => by simp [A, div_eq_inv_mul]
  have hm : MapsTo A (Icc a b) (Icc 0 1) := fun t ht => by
    rw [hA]
    exact ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_pos.2 hab).le,
      (div_le_one (sub_pos.2 hab)).2 (sub_le_sub_right ht.2 a)⟩
  refine ⟨γ ∘ A, isPLMap_comp_affine h₁ A hm, h₂.comp (fun t _ u _ e => ?_) hm, h₃.comp hm,
    by simp [hA, h₄], by simp [hA, hb, h₅]⟩
  rwa [hA, hA, div_left_inj' hb, sub_left_inj] at e

theorem mono (h : ArcJoined X x y) (hXY : X ⊆ Y) : ArcJoined Y x y :=
  h.imp_right fun ⟨γ, h₁, h₂, h₃, h₄⟩ => ⟨γ, h₁, h₂, h₃.mono_right hXY, h₄⟩

theorem symm (h : ArcJoined X x y) : ArcJoined X y x := by
  obtain rfl | ⟨γ, h₁, h₂, h₃, rfl, rfl⟩ := h
  · exact Or.inl rfl
  have hm : MapsTo (AffineMap.lineMap 1 0 : ℝ → ℝ) (Icc 0 1) (Icc 0 1) := fun t ht => by
    simpa [AffineMap.lineMap_apply] using ⟨ht.2, ht.1⟩
  exact Or.inr ⟨γ ∘ AffineMap.lineMap 1 0, isPLMap_comp_affine h₁ _ hm,
    h₂.comp (AffineMap.lineMap_injective ℝ one_ne_zero).injOn hm, h₃.comp hm, by simp, by simp⟩

/-- From the first point where the first arc meets the second one goes on along the second. -/
theorem trans [T2Space S] (h : ArcJoined X x y) (h' : ArcJoined X y z) : ArcJoined X x z := by
  obtain rfl | ⟨α, hα, hαi, hαX, rfl, hy⟩ := h
  · exact h'
  obtain rfl | ⟨β, hβ, hβi, hβX, rfl, rfl⟩ := h'
  · exact Or.inr ⟨α, hα, hαi, hαX, rfl, hy⟩
  have hαc : ContinuousOn α (Icc 0 1) := continuousOn_iff_continuous_domRestrict.2 hα.1
  have hβc : ContinuousOn β (Icc 0 1) := continuousOn_iff_continuous_domRestrict.2 hβ.1
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ α ⁻¹' (β '' Icc 0 1)) :=
    isCompact_Icc.of_isClosed_subset (hαc.preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn hβc).isClosed) inter_subset_left
  obtain ⟨t₀, ⟨ht₀, s₀, hs₀, he⟩, hmin⟩ := hK.exists_isLeast
    ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, hy.symm⟩
  -- the rest of the second arc, from the time `t₀` on
  have hs : ∀ {t : ℝ}, t ∈ Icc t₀ (1 - (s₀ - t₀)) → t + (s₀ - t₀) ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.1, hs₀.1], by linarith [ht.2]⟩
  obtain ⟨γ, h₁, h₂, h₃, h₄⟩ := exists_concat (a := 0) (c := t₀) (b := 1 - (s₀ - t₀))
    (β := fun t => β (t + (s₀ - t₀))) ht₀.1 (by linarith [hs₀.2])
    (isPLMap_mono hα (Icc_subset_Icc le_rfl ht₀.2))
    (hαi.mono (Icc_subset_Icc le_rfl ht₀.2))
    (isPLMap_mono (isPLMap_shift hβ (s₀ - t₀)) (Icc_subset_Icc (by linarith [hs₀.1]) le_rfl))
    (fun t ht u hu e => by simpa using hβi (hs ht) (hs hu) e) (by simp [he])
    fun t ht u hu e => le_antisymm ht.2
      (hmin ⟨⟨ht.1, ht.2.trans ht₀.2⟩, _, hs hu, e.symm⟩)
  have h := ArcJoined.of_arc (X := X) (by linarith [ht₀.1, hs₀.2]) h₁ h₂ fun t ht => by
    rcases le_total t t₀ with h | h
    · rw [h₃ ⟨ht.1, h⟩]
      exact hαX ⟨ht.1, h.trans ht₀.2⟩
    · rw [h₄ ⟨h, ht.2⟩]
      exact hβX (hs ⟨h, ht.2⟩)
  rw [h₃ ⟨le_rfl, ht₀.1⟩, h₄ ⟨by linarith [hs₀.2], le_rfl⟩] at h
  simpa using h

/-- Two points of a connected open set are joined in it. -/
theorem of_isPreconnected (σ : SurfaceOrientation S) (hX : IsOpen X) (hXc : IsPreconnected X)
    (hx : x ∈ X) (hy : y ∈ X) : ArcJoined X x y := by
  have := σ.t2Space
  refine hXc.induction₂ (ArcJoined X) (fun x hx => ?_) (fun x y z _ _ _ => trans)
    (fun x y _ _ => symm) hx hy
  -- straight segments in a chart
  obtain ⟨e, he, hxe⟩ := σ.exists_chart x
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds
    (e.map_source hxe)) ((e.continuousAt_symm (e.map_source hxe))
      (by rw [e.left_inv hxe]; exact hX.mem_nhds hx)))
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [e.open_source.mem_nhds hxe,
    e.continuousAt hxe (Metric.ball_mem_nhds (e x) hδ)] with y hy hyb
  by_cases hxy : e x = e y
  · exact Or.inl (e.injOn hxe hy hxy)
  let a : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (e x) (e y)
  have ha : MapsTo a (Icc 0 1) (e.target ∩ e.symm ⁻¹' X) := fun t ht => hball <|
    (convex_ball _ _).segment_subset (Metric.mem_ball_self hδ) hyb <| by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ht
  refine Or.inr ⟨e.symm ∘ a, ⟨continuousOn_iff_continuous_domRestrict.1 <|
    e.continuousOn_symm.comp a.continuous_of_finiteDimensional.continuousOn fun t ht => (ha ht).1,
    fun e' he' t ht => ?_⟩, e.symm.injOn.comp (AffineMap.lineMap_injective ℝ hxy).injOn
      fun t ht => (ha ht).1, fun t ht => (ha ht).2, by simp [a, hxe], by simp [a, hy]⟩
  obtain ⟨hm, -⟩ := PL.mem_plGroupoid.1
    ((PL.plGroupoid 𝓘(ℝ, ℂ)).compatible_of_mem_maximalAtlas (σ.subset_maximalAtlas he) he')
  exact (hm (a t) ⟨(ha t.2).1, ht⟩).comp (f' := fun q : Icc (0 : ℝ) 1 => a q)
    (PL.isAffineSelectionAt_of_eventually_eq_affine a (Eventually.of_forall fun _ => rfl))
    (a.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt

end ArcJoined

/-- **Passing from one piecewise-linear arc to another one** inside a connected open set. -/
theorem exists_splice (σ : SurfaceOrientation S) {α β : ℝ → S} {a p q r b : ℝ} (hap : a ≤ p)
    (hpq : p ≤ q) (hqr : q ≤ r) (hrb : r ≤ b)
    (hα : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a q).domRestrict α)) (hαi : InjOn α (Icc a q))
    (hβ : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc q b).domRestrict β)) (hβi : InjOn β (Icc q b)) {M : Set S}
    (hM : IsOpen M) (hMc : IsPreconnected M) (hαM : α q ∈ M) (hβM : β q ∈ M)
    (hp : Disjoint (α '' Icc a p) (M ∪ β '' Icc q b))
    (hr : Disjoint (β '' Icc r b) (M ∪ α '' Icc a q)) :
    ∃ γ : ℝ → S, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a b).domRestrict γ) ∧ InjOn γ (Icc a b) ∧
      EqOn γ α (Icc a p) ∧ EqOn γ β (Icc r b) ∧
      γ '' Icc p r ⊆ α '' Icc p q ∪ M ∪ β '' Icc q r := by
  have := σ.t2Space
  set X := α '' Icc p q ∪ M ∪ β '' Icc q r with hX
  have h : ArcJoined X (α p) (β r) :=
    ((ArcJoined.of_arc hpq (isPLMap_mono hα (Icc_subset_Icc hap le_rfl))
      (hαi.mono (Icc_subset_Icc hap le_rfl)) fun t ht => Or.inl (Or.inl ⟨t, ht, rfl⟩)).trans
      ((ArcJoined.of_isPreconnected σ hM hMc hαM hβM).mono fun _ h => Or.inl (Or.inr h))).trans
      (ArcJoined.of_arc hqr (isPLMap_mono hβ (Icc_subset_Icc le_rfl hrb))
        (hβi.mono (Icc_subset_Icc le_rfl hrb)) fun t ht => Or.inr ⟨t, ht, rfl⟩)
  -- where the arcs meet the set
  have hαX : ∀ t ∈ Icc a p, α t ∈ X → t = p := by
    rintro t ht ((⟨u, hu, e⟩ | h) | ⟨u, hu, e⟩)
    · obtain rfl := hαi ⟨hap.trans hu.1, hu.2⟩ ⟨ht.1, ht.2.trans hpq⟩ e
      exact le_antisymm ht.2 hu.1
    · exact absurd (Or.inl h) (disjoint_left.1 hp ⟨t, ht, rfl⟩)
    · exact absurd (Or.inr ⟨u, ⟨hu.1, hu.2.trans hrb⟩, e⟩) (disjoint_left.1 hp ⟨t, ht, rfl⟩)
  have hβX : ∀ t ∈ Icc r b, β t ∈ X → t = r := by
    rintro t ht ((⟨u, hu, e⟩ | h) | ⟨u, hu, e⟩)
    · exact absurd (Or.inr ⟨u, ⟨hap.trans hu.1, hu.2⟩, e⟩) (disjoint_left.1 hr ⟨t, ht, rfl⟩)
    · exact absurd (Or.inl h) (disjoint_left.1 hr ⟨t, ht, rfl⟩)
    · obtain rfl := hβi ⟨hu.1, hu.2.trans hrb⟩ ⟨hqr.trans ht.1, ht.2⟩ e
      exact le_antisymm hu.2 ht.1
  have hpM : α p ∉ M := fun h => disjoint_left.1 hp ⟨p, ⟨hap, le_rfl⟩, rfl⟩ (Or.inl h)
  have hlt : p < r := (hpq.trans hqr).lt_of_ne fun e => hpM <| by
    rwa [show p = q from le_antisymm hpq (e ▸ hqr)]
  obtain ⟨δ, hδ, hδi, hδX, h₀, h₁⟩ := h.exists_arc (fun e => disjoint_left.1 hp
    ⟨p, ⟨hap, le_rfl⟩, rfl⟩ (Or.inr ⟨r, ⟨hqr, hrb⟩, e.symm⟩)) hlt
  obtain ⟨γ₁, h₁₁, h₁₂, h₁₃, h₁₄⟩ := exists_concat hap hlt.le
    (isPLMap_mono hα (Icc_subset_Icc le_rfl hpq)) (hαi.mono (Icc_subset_Icc le_rfl hpq)) hδ hδi
    h₀.symm fun t ht u hu e => hαX t ht (e ▸ hδX hu)
  obtain ⟨γ, h₂₁, h₂₂, h₂₃, h₂₄⟩ := exists_concat (hap.trans hlt.le) hrb h₁₁ h₁₂
    (isPLMap_mono hβ (Icc_subset_Icc hqr le_rfl)) (hβi.mono (Icc_subset_Icc hqr le_rfl))
    ((h₁₄ ⟨hlt.le, le_rfl⟩).trans h₁) fun t ht u hu e => by
      rcases le_total t p with htp | hpt
      · rw [h₁₃ ⟨ht.1, htp⟩] at e
        exact absurd (Or.inr ⟨t, ⟨ht.1, htp.trans hpq⟩, e⟩) (disjoint_left.1 hr ⟨u, hu, rfl⟩)
      · rw [h₁₄ ⟨hpt, ht.2⟩] at e
        obtain rfl := hβX u hu (e ▸ hδX ⟨hpt, ht.2⟩)
        exact hδi ⟨hpt, ht.2⟩ ⟨hlt.le, le_rfl⟩ (e.trans h₁.symm)
  refine ⟨γ, h₂₁, h₂₂, fun t ht => ?_, h₂₄, ?_⟩
  · exact (h₂₃ ⟨ht.1, ht.2.trans hlt.le⟩).trans (h₁₃ ht)
  · rintro _ ⟨t, ht, rfl⟩
    rw [h₂₃ ⟨hap.trans ht.1, ht.2⟩, h₁₄ ht]
    exact hδX ht

end Links5.StringNet

import Canon.Lemmas.MicrolocalSheaf.Bootstrap
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UnitInterval

/-!
# Germs along a segment in a fibre

If a comparison along `g : X' → X` is bijective on germs at each point of a segment that `g` sends
to the point `x`, then it is bijective from the germs at `x` to the germs at the segment: the
comparison is homotopy invariance for a segment.

## Main results

* `TopCat.CohomologicalSystem.Comparison.germBijective_segment`.
* `TopCat.CohomologicalSystem.Comparison.germBijective_of_segment_fibres`.
-/

universe v w u u'

open TopologicalSpace Set

noncomputable section

namespace TopCat.CohomologicalSystem.Comparison

variable {X : Type u} {X' : Type u'} [TopologicalSpace X] [TopologicalSpace X']
variable {A : CohomologicalSystem.{w} X} {B : CohomologicalSystem.{v} X'} {g : C(X', X)}
variable (φ : Comparison A B g)

/-- A class on `W` vanishes on some neighbourhood of `L` inside `W`. -/
private def NullNear {k : ℤ} {W : Opens X'} (b : B.H k W) (L : Set X') : Prop :=
  ∃ (W' : Opens X') (h : W' ≤ W), L ⊆ W' ∧ B.res k h b = 0

variable {φ} {x : X} {γ : C(ℝ, X')}

/-- Null near two arcs with one common point, hence null near their union. -/
private theorem nullNear_union (hγ : ∀ t, g (γ t) = x) [T2Space X'] {i : ℤ} {W : Opens X'}
    {b : B.H (i + 1) W} {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r)
    (hq : φ.GermSurjective {γ q} i {x})
    (hinter : γ '' Icc p q ∩ γ '' Icc q r ⊆ {γ q})
    (h₁ : NullNear b (γ '' Icc p q)) (h₂ : NullNear b (γ '' Icc q r)) :
    NullNear b (γ '' Icc p r) := by
  obtain ⟨W₁, hW₁, hL₁, hb₁⟩ := h₁
  obtain ⟨W₂, hW₂, hL₂, hb₂⟩ := h₂
  obtain ⟨e, he⟩ := B.exists_δ_eq i W₁ W₂ (B.res _ (sup_le hW₁ hW₂) b)
    (by rw [B.res_res]; exact hb₁) (by rw [B.res_res]; exact hb₂)
  have hqW : γ q ∈ W₁ ⊓ W₂ :=
    ⟨hL₁ ⟨q, ⟨hpq, le_rfl⟩, rfl⟩, hL₂ ⟨q, ⟨le_rfl, hqr⟩, rfl⟩⟩
  obtain ⟨V, hxV, a, Y, hYW, hYV, hqY, haY⟩ :=
    hq (W₁ ⊓ W₂) (fun y hy ↦ by rw [mem_singleton_iff.1 hy.1]; exact hqW) e
  have hqY' : γ q ∈ Y := hqY ⟨rfl, hγ q⟩
  have hc₁ : IsCompact (γ '' Icc p q \ Y) := (isCompact_Icc.image γ.continuous).diff Y.isOpen
  have hc₂ : IsCompact (γ '' Icc q r \ Y) := (isCompact_Icc.image γ.continuous).diff Y.isOpen
  obtain ⟨S₁, S₂, hS₁, hS₂, h₁S, h₂S, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact hc₁ hc₂
    (Set.disjoint_left.2 fun y hy hy' ↦
      hy.2 ((mem_singleton_iff.1 (hinter ⟨hy.1, hy'.1⟩)).symm ▸ hqY'))
  let Z₁ : Opens X' := W₁ ⊓ Opens.comap g V ⊓ (Y ⊔ ⟨S₁, hS₁⟩)
  let Z₂ : Opens X' := W₂ ⊓ Opens.comap g V ⊓ (Y ⊔ ⟨S₂, hS₂⟩)
  have hV : ∀ t, γ t ∈ Opens.comap g V := fun t ↦ by
    change g (γ t) ∈ V
    rw [hγ]
    exact hxV rfl
  have hZY : Z₁ ⊓ Z₂ ≤ Y := fun y ⟨⟨_, h⟩, _, h'⟩ ↦ h.elim id fun h₁ ↦ h'.elim id fun h₂ ↦
    absurd h₂ (hdisj.notMem_of_mem_left h₁)
  refine ⟨Z₁ ⊔ Z₂, sup_le ((inf_le_left.trans inf_le_left).trans hW₁)
    ((inf_le_left.trans inf_le_left).trans hW₂), ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases le_total t q with htq | hqt
    · refine Or.inl ⟨⟨hL₁ ⟨t, ⟨ht.1, htq⟩, rfl⟩, hV t⟩, ?_⟩
      by_cases hY : γ t ∈ Y
      · exact Or.inl hY
      · exact Or.inr (h₁S ⟨⟨t, ⟨ht.1, htq⟩, rfl⟩, hY⟩)
    · refine Or.inr ⟨⟨hL₂ ⟨t, ⟨hqt, ht.2⟩, rfl⟩, hV t⟩, ?_⟩
      by_cases hY : γ t ∈ Y
      · exact Or.inl hY
      · exact Or.inr (h₂S ⟨⟨t, ⟨hqt, ht.2⟩, rfl⟩, hY⟩)
  · have h := congrArg (B.res (i + 1) (sup_le_sup (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_left) : Z₁ ⊔ Z₂ ≤ W₁ ⊔ W₂)) he
    rw [B.res_res, B.δ_res i (inf_le_left.trans inf_le_left : Z₁ ≤ W₁)
      (inf_le_left.trans inf_le_left : Z₂ ≤ W₂)] at h
    rw [← h, (B.δ_eq_zero_iff i Z₁ Z₂ _).2]
    refine ⟨B.res i (inf_le_left.trans inf_le_right) (φ.app i V a), 0, ?_⟩
    have h' := congrArg (B.res i hZY) haY
    simp only [B.res_res] at h'
    rw [map_zero, sub_zero, B.res_res, h']

/-- **Homotopy invariance for a segment.** A comparison bijective on germs at each point of an arc
lying over `x` is bijective from the germs at `x` to the germs at the arc. -/
theorem germBijective_segment [T2Space X'] (hγ : ∀ t, g (γ t) = x) {p r : ℝ} (hpr : p ≤ r)
    (hinj : Set.InjOn γ (Icc p r))
    (hpt : ∀ j, ∀ t ∈ Icc p r,
      φ.GermInjective {γ t} j {x} ∧ φ.GermSurjective {γ t} j {x}) (k : ℤ) :
    φ.GermInjective (γ '' Icc p r) k {x} ∧ φ.GermSurjective (γ '' Icc p r) k {x} := by
  have hp : γ p ∈ γ '' Icc p r := ⟨p, ⟨le_rfl, hpr⟩, rfl⟩
  refine ⟨fun V hV a W hW hLW ha ↦ (hpt k p ⟨le_rfl, hpr⟩).1 V hV a W hW
    (fun y hy ↦ hLW ⟨by rw [mem_singleton_iff.1 hy.1]; exact hp, hy.2⟩) ha, ?_⟩
  intro W hLW b
  have hmem : ∀ t ∈ Icc p r, γ t ∈ W := fun t ht ↦ hLW ⟨⟨t, ht, rfl⟩, hγ t⟩
  obtain ⟨V, hxV, a, Y, hYW, hYV, hpY, haY⟩ := (hpt k p ⟨le_rfl, hpr⟩).2 W
    (fun y hy ↦ by rw [mem_singleton_iff.1 hy.1]; exact hmem p ⟨le_rfl, hpr⟩) b
  let W₀ : Opens X' := W ⊓ Opens.comap g V
  let d : B.H k W₀ := B.res k inf_le_right (φ.app k V a) - B.res k inf_le_left b
  have hγV : ∀ t, γ t ∈ Opens.comap g V := fun t ↦ by
    change g (γ t) ∈ V
    rw [hγ]
    exact hxV rfl
  -- the times near which the difference vanishes form a clopen set
  have hloc : ∀ t ∈ Icc p r, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ((∀ s ∈ U ∩ Icc p r, NullNear d {γ s}) ∨ (∀ s ∈ U ∩ Icc p r, ¬ NullNear d {γ s})) := by
    intro t ht
    obtain ⟨V', hxV', a', Y', hY'W, hY'V, htY, haY'⟩ := (hpt k t ht).2 W₀
      (fun y hy ↦ by rw [mem_singleton_iff.1 hy.1]; exact ⟨hmem t ht, hγV t⟩) d
    by_cases hd : NullNear d {γ t}
    · obtain ⟨W', hW', htW', hW'0⟩ := hd
      exact ⟨γ ⁻¹' W', W'.isOpen.preimage γ.continuous, htW' rfl,
        Or.inl fun s hs ↦ ⟨W', hW', singleton_subset_iff.2 hs.1, hW'0⟩⟩
    · refine ⟨γ ⁻¹' Y', Y'.isOpen.preimage γ.continuous, htY ⟨rfl, hγ t⟩, Or.inr fun s hs hds ↦ ?_⟩
      obtain ⟨W', hW', hsW', hW'0⟩ := hds
      obtain ⟨V'', hV'', hxV'', ha''⟩ := (hpt k s hs.2).1 V' hxV' a' (W' ⊓ Y')
        (inf_le_right.trans hY'V)
        (fun y hy ↦ by rw [mem_singleton_iff.1 hy.1]; exact ⟨hsW' rfl, hs.1⟩) (by
          have h := congrArg (B.res k (inf_le_right : W' ⊓ Y' ≤ Y')) haY'
          simp only [B.res_res] at h
          have h₀ := congrArg (B.res k (inf_le_left : W' ⊓ Y' ≤ W')) hW'0
          rw [B.res_res, map_zero] at h₀
          rw [h, h₀])
      refine hd ⟨Y' ⊓ Opens.comap g V'', inf_le_left.trans hY'W,
        singleton_subset_iff.2 ⟨htY ⟨rfl, hγ t⟩, ?_⟩, ?_⟩
      · change g (γ t) ∈ V''
        rw [hγ]
        exact hxV'' rfl
      · have h := congrArg (B.res k (inf_le_left : Y' ⊓ Opens.comap g V'' ≤ Y')) haY'
        simp only [B.res_res] at h
        rw [← h, show B.res k (inf_le_left.trans hY'V) (φ.app k V' a') =
            B.res k (inf_le_right : Y' ⊓ Opens.comap g V'' ≤ _)
              (φ.app k V'' (A.res k hV'' a')) by rw [φ.app_res, B.res_res],
          ha'', map_zero, map_zero]
  have hnull : ∀ t ∈ Icc p r, NullNear d {γ t} := by
    choose! U hUo htU hU using hloc
    by_contra hne
    push Not at hne
    obtain ⟨t₁, ht₁, hne⟩ := hne
    let S : Set ℝ := ⋃ t ∈ {t | t ∈ Icc p r ∧ NullNear d {γ t}}, U t
    let T : Set ℝ := ⋃ t ∈ {t | t ∈ Icc p r ∧ ¬ NullNear d {γ t}}, U t
    obtain ⟨s, hs, hsS, hsT⟩ := isPreconnected_Icc (a := p) (b := r) S T
      (isOpen_biUnion fun t ht ↦ hUo t ht.1) (isOpen_biUnion fun t ht ↦ hUo t ht.1)
      (fun t ht ↦ (em (NullNear d {γ t})).elim (fun h ↦ Or.inl (mem_biUnion ⟨ht, h⟩ (htU t ht)))
        fun h ↦ Or.inr (mem_biUnion ⟨ht, h⟩ (htU t ht)))
      ⟨p, ⟨le_rfl, hpr⟩, mem_biUnion (x := p) ⟨⟨le_rfl, hpr⟩, Y ⊓ W₀, inf_le_right,
        singleton_subset_iff.2 ⟨hpY ⟨rfl, hγ p⟩, hmem p ⟨le_rfl, hpr⟩, hγV p⟩, by
          simp only [d, map_sub, B.res_res, sub_eq_zero]
          have h := congrArg (B.res k (inf_le_left : Y ⊓ W₀ ≤ Y)) haY
          simpa only [B.res_res] using h⟩ (htU p ⟨le_rfl, hpr⟩)⟩
      ⟨t₁, ht₁, mem_biUnion ⟨ht₁, hne⟩ (htU t₁ ht₁)⟩
    obtain ⟨t, ⟨ht, htn⟩, hst⟩ := mem_iUnion₂.1 hsS
    obtain ⟨t', ⟨ht', ht'n⟩, hst'⟩ := mem_iUnion₂.1 hsT
    have h₁ : NullNear d {γ s} := (hU t ht).elim (fun h ↦ h s ⟨hst, hs⟩)
      (fun h ↦ absurd htn (h t ⟨htU t ht, ht⟩))
    exact (hU t' ht').elim (fun h ↦ ht'n (h t' ⟨htU t' ht', ht'⟩)) fun h ↦ h s ⟨hst', hs⟩ h₁
  choose! N hN hNt hN0 using hnull
  obtain ⟨c, hc₀, hcm, ⟨M, hcM⟩, hcN⟩ := exists_monotone_Icc_subset_open_cover_Icc hpr
    (c := fun t : Icc p r ↦ (Subtype.val ⁻¹' (γ ⁻¹' (N t : Set X'))))
    (fun t ↦ ((N t).isOpen.preimage γ.continuous).preimage continuous_subtype_val)
    (fun t _ ↦ mem_iUnion.2 ⟨t, hNt t t.2 rfl⟩)
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hfin : ∀ m, NullNear d (γ '' Icc p (c m : ℝ)) := by
    intro m
    induction m with
    | zero =>
      rw [hc₀, Icc_self, image_singleton]
      exact ⟨N p, hN p ⟨le_rfl, hpr⟩, hNt p ⟨le_rfl, hpr⟩, hN0 p ⟨le_rfl, hpr⟩⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := hcN m
      refine nullNear_union hγ (c m).2.1 (hcm m.le_succ) ((hpt i _ (c m).2).2) ?_ ih
        ⟨N t, hN t t.2, ?_, hN0 t t.2⟩
      · rintro _ ⟨⟨s, hs, rfl⟩, ⟨s', hs', e⟩⟩
        have hs'' : s' = s := hinj ⟨(c m).2.1.trans hs'.1, hs'.2.trans (c (m + 1)).2.2⟩
          ⟨hs.1, hs.2.trans (c m).2.2⟩ e
        rw [le_antisymm hs.2 (hs'' ▸ hs'.1)]
        rfl
      · rintro _ ⟨s, hs, rfl⟩
        exact ht (a := ⟨s, (c m).2.1.trans hs.1, hs.2.trans (c (m + 1)).2.2⟩) hs
  obtain ⟨W', hW', hLW', hW'0⟩ := hfin M
  rw [hcM M le_rfl] at hLW'
  refine ⟨V, hxV, a, W', hW'.trans inf_le_left, hW'.trans inf_le_right,
    fun y hy ↦ hLW' hy.1, ?_⟩
  simpa [d, map_sub, B.res_res, sub_eq_zero] using hW'0

/-- If over each point of `g '' K'` the part of the compact `K'` is an arc at whose points the
germs correspond, the germs at `g '' K'` correspond to those at `K'`. -/
theorem germBijective_of_segment_fibres [T2Space X] [T2Space X'] {K' : Set X'} (hK' : IsCompact K')
    (hfib : ∀ x ∈ g '' K', ∃ (γ : C(ℝ, X')) (p r : ℝ), p ≤ r ∧ (∀ t, g (γ t) = x) ∧
      Set.InjOn γ (Icc p r) ∧ K' ∩ g ⁻¹' {x} = γ '' Icc p r)
    (hpt : ∀ j, ∀ y ∈ K', φ.GermInjective {y} j {g y} ∧ φ.GermSurjective {y} j {g y}) (k : ℤ) :
    φ.GermInjective K' k (g '' K') ∧ φ.GermSurjective K' k (g '' K') := by
  refine germBijective_image hK' (fun j x hx ↦ ?_) k
  obtain ⟨γ, p, r, hpr, hγ, hinj, e⟩ := hfib x hx
  have h := germBijective_segment (φ := φ) hγ hpr hinj (fun j t ht ↦ by
    have hy : γ t ∈ K' := (e.symm.subset ⟨t, ht, rfl⟩).1
    simpa only [hγ t] using hpt j (γ t) hy) j
  have e' : ∀ {W : Set X'}, γ '' Icc p r ∩ g ⁻¹' {x} ⊆ W ↔ K' ∩ g ⁻¹' {x} ⊆ W := by
    intro W
    rw [← e, inter_assoc, inter_self]
  refine ⟨fun V hV a W hW hLW ha ↦ h.1 V hV a W hW (e'.2 hLW) ha, fun W hW b ↦ ?_⟩
  obtain ⟨V, hV, a, W', h₁, h₂, h₃, h₄⟩ := h.2 W (e'.2 hW) b
  exact ⟨V, hV, a, W', h₁, h₂, e'.1 h₃, h₄⟩

end TopCat.CohomologicalSystem.Comparison

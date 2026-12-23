import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FaceIndex
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Passage
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Exit points cost in the index

At a level without a bigon against the sutures an exit point lies on an essential curve and brings,
with itself, crossings with three circles on its passage, and no two exit points share one. So the
index is at least twice the number of exit points as soon as a curve alone in its face crosses
twice.

## Main results

* `Canon.Sutured.Piece.minCrossing_eq_ncard_inter`
* `Canon.Sutured.Piece.IsConcentric.four_mul_ncard_le`
* `Canon.Sutured.Piece.IsConcentric.two_mul_ncard_exitPoints_le_levelIndex`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {P : Piece N} {z : N → ℝ} {r : ℝ} {c : Set N} {g : ℝ → N}

omit [T2Space N] in
/-- A curve of a transversal level crosses the sutures finitely often. -/
theorem IsLevelLoop.finite_inter_sutures (hg : P.IsLevelLoop z r c g)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    (c ∩ P.sutures).Finite := by
  refine ((finite_zeros hz hs hg.continuous hg.mem hg.injOn 0 1).image g).subset fun y hy => ?_
  obtain ⟨t, rfl⟩ := hg.range_eq.superset hy.1
  have e : g (Int.fract t) = g t := by
    rw [show Int.fract t = t - (⌊t⌋ : ℝ) * 1 by rw [mul_one, Int.self_sub_floor]]
    exact hg.periodic.sub_int_mul_eq ⌊t⌋
  exact ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, e.symm ▸ hy.2.2⟩, e⟩

/-- Without bigons a curve of the level crosses least. -/
theorem minCrossing_eq_ncard_inter [SigmaCompactSpace N] (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}))
    (hc : c ∈ P.levelCurves z r) : P.minCrossing c = (c ∩ P.sutures).ncard := by
  obtain ⟨g, hg⟩ := hl.exists_isLevelLoop hz hc
  obtain ⟨γ, hγ, hγc⟩ := hl.exists_circle hz hc
  have hce := Pattern.subset_of_mem_curves _ hc
  have hfin := hg.finite_inter_sutures hz hs
  have hf : (γ ⁻¹' P.sutures).Finite := by
    refine Finite.of_finite_image ?_ hγ.injOn
    refine hfin.subset ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨hγc ▸ mem_range_self θ, hθ⟩
  refine le_antisymm (Pattern.minCrossing_le_ncard_inter (γ := γ) hγ hγc
    (fun y hy => (hce hy).1) hfin) ?_
  obtain ⟨δ, hδ, hδf, hδn⟩ := Pattern.exists_isMoved_minCrossing (p := P.pattern)
    (Pattern.isMoved_self (γ := γ) hγ hγc fun y hy => (hce hy).1) hf
  exact (ncard_le_of_isMovedCurve hz hs
    (fun f hd hU hu hlo => hno ⟨f, ⟨hd, hu, hlo⟩, hU⟩) hce hδ hδf).trans hδn.le

variable {j : ℕ} {band : Circle × ℝ → N} {inner outer : Set N}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A passage meets three of the circles. -/
theorem IsPassage.exists_three {a b t₁ t₂ : ℝ} (h : P.IsConcentric j band inner outer) (hj : 3 ≤ j)
    (hg : Continuous g) (p : P.IsPassage j band inner g a b t₁ t₂) :
    ∃ y : Fin 3 → N, Injective y ∧ ∀ k, y k ∈ g '' Icc t₁ t₂ ∩ (P.sutures \ P.filled) := by
  have hrange : ∀ t : Icc t₁ t₂, ∃ v, band v = g t := by
    rintro ⟨t, ht⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · exact ⟨_, p.mem_first.choose_spec.2⟩
    rcases ht.2.eq_or_lt with rfl | h2
    · exact ⟨_, p.mem_last.choose_spec.2⟩
    exact ⟨_, (p.mem_between t ⟨h1, h2⟩).choose_spec.2⟩
  choose G hG using hrange
  have hGc : Continuous G := h.isEmbedding.isInducing.continuous_iff.2 <| by
    rw [show band ∘ G = fun t : Icc t₁ t₂ => g t from funext hG]
    exact hg.comp continuous_subtype_val
  have : PreconnectedSpace (Icc t₁ t₂) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨v₁, ⟨-, hv₁ : v₁.2 = 1⟩, e₁⟩ := p.mem_first
  obtain ⟨v₂, ⟨-, hv₂ : v₂.2 = j⟩, e₂⟩ := p.mem_last
  have g₁ : G ⟨t₁, le_rfl, p.lt₂.le⟩ = v₁ := h.isEmbedding.injective ((hG _).trans e₁.symm)
  have g₂ : G ⟨t₂, p.lt₂.le, le_rfl⟩ = v₂ := h.isEmbedding.injective ((hG _).trans e₂.symm)
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨t, ht⟩ := intermediate_value_univ (⟨t₁, le_rfl, p.lt₂.le⟩ : Icc t₁ t₂)
    ⟨t₂, p.lt₂.le, le_rfl⟩ (continuous_snd.comp hGc) (show (2 : ℝ) ∈ Icc _ _ by
      simp only [comp_apply, g₁, g₂, hv₁, hv₂, mem_Icc]
      constructor <;> linarith)
  have key : ∀ v : Circle × ℝ, ∀ i : ℕ, 1 ≤ i → i ≤ j → v.2 = i →
      band v ∈ P.sutures \ P.filled := fun v i h1 h2 hv =>
    h.sutures_eq.superset (mem_image_of_mem _ ⟨mem_univ _, i, h1, h2, hv⟩)
  refine ⟨![g t₁, g t, g t₂], ?_, fun k => ?_⟩
  · have ht' : (G t).2 = 2 := ht
    have hne : ∀ {u u' : Icc t₁ t₂}, (G u).2 ≠ (G u').2 → g u ≠ g u' := fun hne e =>
      hne (by rw [h.isEmbedding.injective ((hG _).trans (e.trans (hG _).symm))])
    have n01 : g t₁ ≠ g t := hne (u := ⟨t₁, le_rfl, p.lt₂.le⟩) (by rw [g₁, hv₁, ht']; norm_num)
    have n02 : g t₁ ≠ g t₂ := hne (u := ⟨t₁, le_rfl, p.lt₂.le⟩) (u' := ⟨t₂, p.lt₂.le, le_rfl⟩)
      (by rw [g₁, g₂, hv₁, hv₂]; linarith)
    have n12 : g t ≠ g t₂ := hne (u' := ⟨t₂, p.lt₂.le, le_rfl⟩)
      (by rw [g₂, hv₂, ht']; linarith)
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all
  · fin_cases k
    · exact ⟨mem_image_of_mem g ⟨le_rfl, p.lt₂.le⟩,
        e₁ ▸ key v₁ 1 le_rfl (by omega) (by simpa using hv₁)⟩
    · exact ⟨mem_image_of_mem g t.2, hG t ▸ key (G t) 2 (by omega) (by omega) (by simpa using ht)⟩
    · exact ⟨mem_image_of_mem g ⟨p.lt₂.le, le_rfl⟩, e₂ ▸ key v₂ j (by omega) le_rfl hv₂⟩

namespace IsConcentric

variable (h : P.IsConcentric j band inner outer)
include h

omit [T2Space N] in
/-- At a filled point that the inner cap reaches along the level, one of the two ways round the
curve starts in the inner cap. -/
theorem exists_inner_germ (hg : P.IsLevelLoop z r c g) (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {a : ℝ} (hf : g a ∈ P.filled) (hside : g a ∈ closure (inner ∩ z ⁻¹' {r})) :
    ∃ (g' : ℝ → N) (a' ε : ℝ), (g' = g ∨ g' = fun t => g (-t)) ∧ g' a' = g a ∧ 0 < ε ∧
      ∀ t ∈ Ioo a' (a' + ε), g' t ∈ inner := by
  obtain ⟨ε, hε, hgerm⟩ := hg.exists_germs hz hs (P.filled_subset hf).2
  set w := min ε (1 / 2) with hw_def
  have hw : 0 < w := lt_min hε (by norm_num)
  have hwε : w ≤ ε := min_le_left _ _
  have hw2 : w ≤ 1 / 2 := min_le_right _ _
  obtain ⟨U, hU, hUeq⟩ := hg.exists_isOpen_image_Ioo hl hz
    (a := a - w) (b := a + w) (by linarith)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hside U hU
    (hUeq.subset (mem_image_of_mem g ⟨by linarith, by linarith⟩)).2
  obtain ⟨t, ht, rfl⟩ := hUeq.superset ⟨⟨(h.inner_subset hy.1).1, hy.2⟩, hyU⟩
  have hr : ∀ u ∈ Ioo a (a + w), g u ∈ P.edge \ P.sutures := fun u hu =>
    ⟨(hg.mem u).1, fun h0 => by
      simpa [h0.2] using hgerm u ⟨hu.1, by linarith [hu.2]⟩ (a - w / 2) ⟨by linarith, by linarith⟩⟩
  have hl' : ∀ u ∈ Ioo (a - w) a, g u ∈ P.edge \ P.sutures := fun u hu =>
    ⟨(hg.mem u).1, fun h0 => by
      simpa [h0.2] using hgerm (a + w / 2) ⟨by linarith, by linarith⟩ u ⟨by linarith [hu.1], hu.2⟩⟩
  rcases lt_trichotomy t a with hta | rfl | hta
  · refine ⟨fun u => g (-u), -a, w, .inr rfl, by simp, hw, fun u hu => ?_⟩
    exact h.subset_inner (isPreconnected_Ioo.image _ hg.continuous.continuousOn)
      (image_subset_iff.2 hl') ⟨g t, mem_image_of_mem g ⟨ht.1, hta⟩, hy.1⟩
      (mem_image_of_mem g ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  · exact absurd hf (h.inner_subset hy.1).2
  · exact ⟨g, a, w, .inl rfl, rfl, hw, fun u hu => h.subset_inner
      (isPreconnected_Ioo.image _ hg.continuous.continuousOn) (image_subset_iff.2 hr)
      ⟨g t, mem_image_of_mem g ⟨hta, ht.2⟩, hy.1⟩ (mem_image_of_mem g hu)⟩

/-- A curve crosses four times for each exit point on it. -/
theorem four_mul_ncard_le (hj : 3 ≤ j) (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}))
    (hside : ∀ x ∈ P.filled, z x = r → x ∈ closure (inner ∩ z ⁻¹' {r}))
    (hc : c ∈ P.levelCurves z r) :
    4 * (c ∩ P.exitPoints z r inner).ncard ≤ (c ∩ P.sutures).ncard := by
  obtain ⟨g, hg⟩ := hl.exists_isLevelLoop hz hc
  have hfin := hg.finite_inter_sutures hz hs
  set E := c ∩ P.exitPoints z r inner
  have hEsub : E ⊆ c ∩ P.sutures := fun x hx => ⟨hx.1, P.filled_subset hx.2.1⟩
  have : Finite E := (hfin.subset hEsub).to_subtype
  have hex : ∀ x : E, ∃ (g' : ℝ → N) (a b t₁ t₂ : ℝ), (g' = g ∨ g' = fun t => g (-t)) ∧
      g' a = (x : N) ∧ P.IsPassage j band inner g' a b t₁ t₂ := by
    rintro ⟨x, hxc, hx⟩
    obtain ⟨a, rfl⟩ := hg.range_eq.superset hxc
    obtain ⟨g', a', ε, hg', ha', hε, hin⟩ :=
      h.exists_inner_germ hg hl hz hs hx.1 (hside _ hx.1 hx.2.1)
    have hloop : P.IsLevelLoop z r c g' := by
      rcases hg' with rfl | rfl
      exacts [hg, hg.neg]
    obtain ⟨b, t₁, t₂, hp⟩ :=
      h.exists_isPassage (by omega) hloop hl hz hs hno (ha' ▸ hx) hε hin
    exact ⟨g', a', b, t₁, t₂, hg', ha', hp⟩
  choose g' a b t₁ t₂ hg' ha hp using hex
  have hloop : ∀ x, P.IsLevelLoop z r c (g' x) := fun x => by
    rcases hg' x with e | e <;> rw [e]
    exacts [hg, hg.neg]
  choose y hyi hy using fun x => (hp x).exists_three h hj (hloop x).continuous
  have hmem : ∀ x k, y x k ∈ c ∩ P.sutures := fun x k => by
    obtain ⟨⟨t, -, e⟩, hS⟩ := hy x k
    exact ⟨e ▸ (hloop x).range_eq.subset (mem_range_self t), hS.1⟩
  let f : E ⊕ E × Fin 3 → ↥(c ∩ P.sutures) :=
    Sum.elim (fun x => ⟨x, hEsub x.2⟩) fun p => ⟨y p.1 p.2, hmem p.1 p.2⟩
  have hf : Injective f := by
    refine Injective.sumElim (fun x x' e => Subtype.ext (congrArg (fun y => y.1) e))
      (fun ⟨x, k⟩ ⟨x', k'⟩ e => ?_) fun x p e => ?_
    · have e : y x k = y x' k' := congrArg Subtype.val e
      obtain rfl : x = x' := by
        by_contra hne
        have hne' : g' x (a x) ≠ g' x' (a x') := by
          rw [ha, ha]
          exact fun h' => hne (Subtype.ext h')
        have hdisj : Disjoint (g' x '' Icc (t₁ x) (t₂ x)) (g' x' '' Icc (t₁ x') (t₂ x')) := by
          refine (hp x).disjoint_of_ne (hloop x) h (by omega) (hp x') ?_ hne'
          rcases hg' x with e₁ | e₁ <;> rcases hg' x' with e₂ | e₂ <;> rw [e₁, e₂]
          · exact .inl rfl
          · exact .inr rfl
          · exact .inr (by simp)
          · exact .inl rfl
        exact disjoint_left.1 hdisj (hy x k).1 (e ▸ (hy x' k').1)
      exact Prod.ext rfl (hyi x e)
    · have e : (x : N) = y p.1 p.2 := congrArg Subtype.val e
      exact (hy p.1 p.2).2.2 (e ▸ x.2.2.1)
  have := hfin.to_subtype
  have hcard := Nat.card_le_card_of_injective f hf
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_coe_set_eq] at hcard
  omega

/-- The index is twice the exit points at least, if a curve alone in its face crosses twice. -/
theorem two_mul_ncard_exitPoints_le_levelIndex [SigmaCompactSpace N] (hj : 3 ≤ j)
    (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}))
    (hside : ∀ x ∈ P.filled, z x = r → x ∈ closure (inner ∩ z ⁻¹' {r}))
    (halone : ∀ F ∈ P.pattern.kept (z ⁻¹' {r}), ∀ c ∈ P.essentialCurves z r, c ⊆ F →
      (∀ c' ∈ P.essentialCurves z r, c' ⊆ F → c' = c) → 2 ≤ P.minCrossing c) :
    2 * ((P.exitPoints z r inner).ncard : ℤ) ≤ P.levelIndex z r := by
  have hE := hl.finite_essentialCurves hz
  have hw : ∀ c ∈ P.essentialCurves z r,
      4 * (c ∩ P.exitPoints z r inner).ncard ≤ P.minCrossing c := fun c hc =>
    (h.four_mul_ncard_le hj hl hz hs hno hside hc.1).trans
      (minCrossing_eq_ncard_inter hl hz hs hno hc.1).ge
  refine le_trans (le_of_eq ?_) (two_mul_finsum_le_levelIndex hl hz
    (fun c => (c ∩ P.exitPoints z r inner).ncard)
    (fun c hc => by have := hw c hc; omega) fun F hF c hc hcF hu => ?_)
  · congr 1
    have hcover : P.exitPoints z r inner =
        ⋃ c ∈ P.essentialCurves z r, c ∩ P.exitPoints z r inner := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun _ _ => inter_subset_right)
      have hxe : x ∈ P.edge ∩ z ⁻¹' {r} := ⟨(P.filled_subset hx.1).1, hx.2.1⟩
      have hxc := mem_connectedComponentIn hxe
      refine mem_iUnion₂.2 ⟨_, ⟨mem_image_of_mem _ hxe, fun ⟨f, hf, hfE, hfc⟩ => ?_⟩, hxc, hx⟩
      obtain ⟨w, hw', e⟩ := hfc.superset hxc
      exact (hfE (Metric.sphere_subset_closedBall hw')).2 (e ▸ hx.1)
    have hdisj : (P.essentialCurves z r).PairwiseDisjoint
        fun c => c ∩ P.exitPoints z r inner := by
      rintro _ ⟨⟨u, -, rfl⟩, -⟩ _ ⟨⟨v, -, rfl⟩, -⟩ hne
      exact disjoint_left.2 fun x hx hx' => hne
        ((connectedComponentIn_eq hx.1).trans (connectedComponentIn_eq hx'.1).symm)
    conv_lhs => rw [hcover]
    rw [hE.ncard_biUnion (fun c hc => ?_) hdisj, Nat.cast_finsum_mem hE]
    obtain ⟨g, hg⟩ := hl.exists_isLevelLoop hz hc.1
    exact (hg.finite_inter_sutures hz hs).subset
      fun x hx => ⟨hx.1, P.filled_subset hx.2.1⟩
  · have := hw c hc
    have := halone F hF c hc hcF hu
    omega

end IsConcentric

end Canon.Sutured.Piece

end

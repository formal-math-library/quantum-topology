import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DisjointPair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.TriangleArcs

/-!
# Three curves which cross each other once

In an open set with two jointly non-separating curves every triple of curves crossing each other
once is coned down to triples with two disjoint curves: a curve `d` missing two of them is used
to cut arcs from the third, each step lowering the crossings with `d` or finishing.

## Main results

* `Canon.rel_of_meetsOnce_of_disjoint`: from a curve missing two of the three;
* `Canon.rel_of_pairwise_meetsOnce`: from two jointly non-separating curves.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {U : Set F} {a b c d : SimpleClosedCurve (𝓡 2) F}
  {G : SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → Prop}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Parameters less than a period apart give distinct points. -/
private lemma apply_ne_of_lt (γ : SimpleClosedCurve (𝓡 2) F) {x y : ℝ} (h : y < x)
    (h' : x < y + 1) : γ x ≠ γ y := fun e => by
  obtain ⟨n, hn⟩ := γ.injective_mod y x e.symm
  rw [int_eq_zero_of_abs_lt (m := n) (abs_lt.2 ⟨by linarith, by linarith⟩)] at hn
  simp at hn
  linarith

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The single crossing of a curve is at one parameter modulo periods. -/
private lemma exists_int_of_ncard_eq_one (γ k : SimpleClosedCurve (𝓡 2) F)
    (h1 : (k.range ∩ γ.range).ncard = 1) {t u : ℝ} (ht : γ t ∈ k.range) (hu : γ u ∈ k.range) :
    ∃ n : ℤ, u = t + n := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  have e₁ : γ t = p := mem_singleton_iff.1 (hp.subset ⟨ht, t, rfl⟩)
  have e₂ : γ u = p := mem_singleton_iff.1 (hp.subset ⟨hu, u, rfl⟩)
  exact γ.injective_mod t u (e₁.trans e₂.symm)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The single crossing has no second parameter less than a period away. -/
private lemma notMem_of_ncard_eq_one (γ k : SimpleClosedCurve (𝓡 2) F)
    (h1 : (k.range ∩ γ.range).ncard = 1) {t u : ℝ} (ht : γ t ∈ k.range) (hne : u ≠ t)
    (h : |u - t| < 1) : γ u ∉ k.range := fun hu => by
  obtain ⟨n, hn⟩ := exists_int_of_ncard_eq_one γ k h1 ht hu
  rw [int_eq_zero_of_abs_lt (m := n) (by rwa [hn, add_sub_cancel_left] at h)] at hn
  exact hne (by simpa using hn)

/-- Three crossings of `d` with `c` in a row, of one sense, which separate the crossings with `a`
and `b`: the triple is coned off. -/
private lemma rel_of_adjacent (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hG : IsConingClosed U G) (hT : IsCrossingTriple U a b c)
    {e f : ℝ × ℝ → F} {w w₁ : ℝ} {τa τb τ σd : ℝ → ℝ} (ha : IsStraightIn e w c a τa)
    (hb : IsStraightIn e w c b τb) (heU : e '' strip w ⊆ U) (hd : IsStraightIn e w c d σd)
    (hf : IsStraightIn f w₁ d c τ) (hdU : d.range ⊆ U) (hda : Disjoint d.range a.range)
    (hdb : Disjoint d.range b.range) (hdc : d.IsTransverse c) {ε m m₂ : ℝ} (hε : 0 < ε)
    (hεw : ε < w₁) (hεm : 2 * ε < m₂)
    (hD : ∀ η, |η| = ε → ∃ (D : SimpleClosedCurve (𝓡 2) F) (σD : ℝ → ℝ),
      (D.toFun = fun t => f (t, η)) ∧ IsStraightIn e w c D σD ∧ D.range ⊆ U ∧
      Disjoint D.range a.range ∧ Disjoint D.range b.range ∧ Disjoint d.range D.range)
    (hm0 : 0 < m)
    (hm : ∀ φ φ' : ℝ, d φ ∈ c.range → d φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    (hm₂ : ∀ x y : ℝ, c x ∈ a.range ∪ b.range ∪ d.range → c y ∈ a.range ∪ b.range ∪ d.range →
      x ≠ y → m₂ ≤ |x - y|)
    {φ₀ φ₁ φ₂ : ℝ} (h01 : φ₀ < φ₁) (h01' : φ₁ < φ₀ + 1)
    (hfree₀ : ∀ u ∈ Ioo φ₀ φ₁, d u ∉ c.range) (h12 : φ₁ < φ₂) (h12' : φ₂ < φ₁ + 1)
    (hfree₁ : ∀ u ∈ Ioo φ₁ φ₂, d u ∉ c.range) (hσ₁ : σd φ₁ = σd φ₀) (hσ₂ : σd φ₂ = σd φ₁)
    {x u₀ u₂ α β : ℝ} (hx : d φ₁ = c x) (hu₀ : d φ₀ = c u₀) (hu₂ : d φ₂ = c u₂)
    (hu₀I : u₀ ∈ Ioo x (x + 1)) (hu₂I : u₂ ∈ Ioo x (x + 1)) (hαI : α ∈ Ioo x (x + 1))
    (hβI : β ∈ Ioo x (x + 1)) (hα : c α ∈ a.range) (hβ : c β ∈ b.range) (hαu₀ : α < u₀)
    (hu₀β : u₀ < β) (hαu₂ : α < u₂) (hu₂β : u₂ < β) : G a b c := by
  set S := a.range ∪ b.range ∪ d.range
  have hxS : c x ∈ S := .inr ⟨φ₁, hx⟩
  have hx1S : c (x + 1) ∈ S := (c.periodic x).symm ▸ hxS
  have hu₀S : c u₀ ∈ S := .inr ⟨φ₀, hu₀⟩
  have hu₂S : c u₂ ∈ S := .inr ⟨φ₂, hu₂⟩
  have hαS : c α ∈ S := .inl (.inl hα)
  have hβS : c β ∈ S := .inl (.inr hβ)
  have gap : ∀ {y y' : ℝ}, c y ∈ S → c y' ∈ S → y < y' → y + m₂ ≤ y' := fun hy hy' hlt => by
    have := hm₂ _ _ hy' hy hlt.ne'
    rw [abs_of_pos (sub_pos.2 hlt)] at this
    linarith
  have g₁ := gap hxS hαS hαI.1
  have g₂ := gap hβS hx1S hβI.2
  have g₃ := gap hαS hu₀S hαu₀
  have g₄ := gap hu₀S hβS hu₀β
  have g₅ := gap hαS hu₂S hαu₂
  have g₆ := gap hu₂S hβS hu₂β
  set s := σd φ₀
  have hs : s = 1 ∨ s = -1 := hd.sign φ₀ u₀ hu₀
  set ρ := min (w / 4) (m / 8)
  have hρ : 0 < ρ := lt_min (by linarith [hd.band.pos]) (by positivity)
  have hρw : 2 * ρ < w := by linarith [min_le_left (w / 4) (m / 8), hd.band.pos]
  have hρm : 4 * ρ < m := by linarith [min_le_right (w / 4) (m / 8)]
  -- the positions and senses of a parallel
  have hpar : ∀ {η : ℝ}, |η| = ε → ∀ {D : SimpleClosedCurve (𝓡 2) F} {σD : ℝ → ℝ},
      (D.toFun = fun t => f (t, η)) → IsStraightIn e w c D σD →
      D.IsTransverse c ∧ (∀ φ, D φ ∈ c.range ↔ d φ ∈ c.range) ∧
        ∀ {φ y : ℝ}, d φ = c y → σD φ = σd φ ∧ D φ = c (y + τ y * η) := by
    intro η hη D σD hDf hDs
    have hηw : |η| < w₁ := hη.symm ▸ hεw
    refine ⟨hf.isTransverse hηw hDf, fun φ => hDf.symm ▸ hf.mem_iff φ η hηw, fun {φ y} h =>
      ⟨hd.sign_eq hf hηw hDf hDs h, ?_⟩⟩
    rw [hDf]
    exact (hf.fibre y φ η h.symm hηw).symm
  have hmv : ∀ {η y : ℝ}, |η| = ε → c y ∈ d.range → |τ y * η| = ε := fun {η y} hη ⟨φ, hφ⟩ => by
    rcases hf.sign y φ hφ.symm with e | e <;> simp [e, hη]
  have hA : ∀ {y}, y ≤ β → ∀ t ∈ Ioo x y, c t ∉ b.range := fun hy t ht =>
    notMem_of_ncard_eq_one c b hT.ncard₂₃ hβ (ne_of_lt (ht.2.trans_le hy))
      (abs_lt.2 ⟨by linarith [ht.1, hβI.2], by linarith [ht.2, hβI.1]⟩)
  rcases le_or_gt u₀ u₂ with hle | hlt
  · have hτ : τ u₂ * τ u₂ = 1 := by
      rcases hf.sign u₂ φ₂ hu₂.symm with e | e <;> rw [e] <;> norm_num
    set η := τ u₂ * ε with hηdef
    have hη : |η| = ε := by
      rcases hf.sign u₂ φ₂ hu₂.symm with e | e <;> simp [hηdef, e, abs_of_pos hε]
    obtain ⟨D, σD, hDf, hDs, hDU, hDa, hDb, hdD⟩ := hD η hη
    obtain ⟨hDc, hDZ, hDpos⟩ := hpar hη hDf hDs
    have hz₀ : D φ₂ = c (u₂ + ε) := by
      rw [(hDpos hu₂).2, hηdef, ← mul_assoc, hτ, one_mul]
    have hz₁ : D φ₁ = c (x + τ x * η + 1) := by
      rw [(hDpos hx).2]; exact (c.periodic _).symm
    obtain ⟨k₁, k₂⟩ := abs_le.1 (hmv hη ⟨φ₁, hx⟩).le
    refine rel_of_two_arcs o hU hUc hG hT ha hb heU hd hDs hdU hDU hda hdb hDa hDb hdD hdc hDc hρ
      hρw hρm hs hm (fun φ φ' h h' => hm φ φ' ((hDZ φ).1 h) ((hDZ φ').1 h')) h01 h01' hfree₀ h12
      h12' (fun u hu h => hfree₁ u hu ((hDZ u).1 h)) rfl hσ₁ ((hDpos hx).1.trans hσ₁)
      ((hDpos hu₂).1.trans (hσ₂.trans hσ₁)) hu₀I.1 hu₀I.2 (.inr ⟨hu₀, hx⟩)
      (z₀ := u₂ + ε) (z₁ := x + τ x * η + 1) (by linarith) (by linarith) (.inr ⟨hz₁, hz₀⟩)
      ⟨α, ⟨hαI.1, hαu₀⟩, hα⟩ (hA hu₀β.le) ⟨β, ⟨by linarith, by linarith⟩, hβ⟩
      (fun t ht => notMem_of_ncard_eq_one c a hT.ncard₁₃ hα (by linarith [ht.1])
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (fun t ht => ?_) fun t ht => ?_
    · rw [hu₀]
      exact apply_ne_of_lt c (by linarith [ht.1]) (by linarith [ht.2])
    · rw [hz₀]
      exact (apply_ne_of_lt c (by linarith [ht.2]) (by linarith [ht.1])).symm
  · have hτ : τ x * τ x = 1 := by
      rcases hf.sign x φ₁ hx.symm with e | e <;> rw [e] <;> norm_num
    set η := -(τ x * ε) with hηdef
    have hη : |η| = ε := by
      rcases hf.sign x φ₁ hx.symm with e | e <;> simp [hηdef, e, abs_of_pos hε]
    obtain ⟨D, σD, hDf, hDs, hDU, hDa, hDb, hdD⟩ := hD η hη
    obtain ⟨hDc, hDZ, hDpos⟩ := hpar hη hDf hDs
    have hz₁ : D φ₁ = c (x - ε + 1) := by
      rw [(hDpos hx).2, hηdef, mul_neg, ← mul_assoc, hτ, one_mul, ← sub_eq_add_neg]
      exact (c.periodic _).symm
    obtain ⟨k₁, k₂⟩ := abs_le.1 (hmv hη ⟨φ₀, hu₀⟩).le
    refine rel_of_two_arcs o hU hUc hG hT ha hb heU hd hDs hdU hDU hda hdb hDa hDb hdD hdc hDc hρ
      hρw hρm hs hm (fun φ φ' h h' => hm φ φ' ((hDZ φ).1 h) ((hDZ φ').1 h')) h12 h12' hfree₁ h01
      h01' (fun u hu h => hfree₀ u hu ((hDZ u).1 h)) hσ₁ (hσ₂.trans hσ₁) (hDpos hu₀).1
      ((hDpos hx).1.trans hσ₁) hu₂I.1 hu₂I.2 (.inl ⟨hx, hu₂⟩)
      (z₀ := u₀ + τ u₀ * η) (z₁ := x - ε + 1) (by linarith) (by linarith)
      (.inl ⟨(hDpos hu₀).2, hz₁⟩)
      ⟨α, ⟨hαI.1, hαu₂⟩, hα⟩ (hA hu₂β.le) ⟨β, ⟨by linarith, by linarith⟩, hβ⟩
      (fun t ht => notMem_of_ncard_eq_one c a hT.ncard₁₃ hα (by linarith [ht.1])
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) (fun t ht => ?_) fun t ht => ?_
    · rw [hx]
      exact apply_ne_of_lt c (by linarith [ht.1, hu₀I.1]) (by linarith [ht.2])
    · rw [hz₁]
      exact (apply_ne_of_lt c (by linarith [ht.2, hu₂I.2]) (by linarith [ht.1])).symm

/-- An arc which holds the crossings with `a` and with `b`, closed along an arc of `d` whose ends
have opposite senses, gives a curve which replaces `c` and crosses a parallel of `d` less. -/
private lemma exists_smaller (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hT : IsCrossingTriple U a b c) {e : ℝ × ℝ → F} {w : ℝ}
    {τa τb σd : ℝ → ℝ} (ha : IsStraightIn e w c a τa) (hb : IsStraightIn e w c b τb)
    (heU : e '' strip w ⊆ U) (hd : IsStraightIn e w c d σd) (hdU : d.range ⊆ U)
    (hdn : IsPreconnected (U \ d.range)) (hda : Disjoint d.range a.range)
    (hdb : Disjoint d.range b.range) (hdc : d.IsTransverse c) {m r : ℝ} (hr0 : r ≠ 0)
    (hr : |r| < w) (hrm : 2 * |r| < m)
    (hm : ∀ φ φ' : ℝ, d φ ∈ c.range → d φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    {φ₀ φ₁ y₀ y₁ : ℝ} (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1)
    (hfree : ∀ u ∈ Ioo φ₀ φ₁, d u ∉ c.range) (hpos : 0 < σd φ₀ * r) (hne : σd φ₁ ≠ σd φ₀)
    (hy : y₀ < y₁) (hy' : y₁ < y₀ + 1)
    (hends : d φ₀ = c y₀ ∧ d φ₁ = c y₁ ∨ d φ₀ = c y₁ ∧ d φ₁ = c y₀)
    (hya : ∃ t ∈ Ioo y₀ y₁, c t ∈ a.range) (hyb : ∃ t ∈ Ioo y₀ y₁, c t ∈ b.range) :
    ∃ p d' : SimpleClosedCurve (𝓡 2) F, IsCrossingTriple U a b p ∧ Disjoint p.range c.range ∧
      d'.range ⊆ U ∧ IsPreconnected (U \ d'.range) ∧ Disjoint d'.range a.range ∧
      Disjoint d'.range b.range ∧ d'.IsTransverse p ∧
      (d'.range ∩ p.range).ncard < (d.range ∩ c.range).ncard := by
  obtain ⟨C, hC⟩ := hd.band.exists_parallel hr
  obtain ⟨f, hf, hfd, hfV⟩ := exists_annularBand_subset o
    (hU.sdiff (a.isCompact_range.isClosed.union b.isCompact_range.isClosed))
    (γ := d) (subset_sdiff.2 ⟨hdU, hda.union_right hdb⟩)
  have hcd : c y₀ ∈ d.range ∧ c y₁ ∈ d.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    exacts [⟨⟨_, e₀⟩, ⟨_, e₁⟩⟩, ⟨⟨_, e₁⟩, ⟨_, e₀⟩⟩]
  have hdC : d.IsTransverse C := (hd.isTransverse hr hC).symm
  have hy₀C : C y₀ ∈ (hf.parallel 0).range := by
    rw [hfd, hC]; exact (hd.mem_iff y₀ r hr).2 hcd.1
  obtain ⟨s, hs0, -, hst, hscard⟩ := hf.exists_parallel_arc o (g := C) (hfd.symm ▸ hdC) hy hy'
    hy₀C one_pos
  set d' := hf.parallel s
  have hdd' : Disjoint d.range d'.range := hfd ▸ hf.disjoint_parallel (Ne.symm hs0)
  have hd'V : d'.range ⊆ U \ (a.range ∪ b.range) :=
    (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : d'.range ⊆ range f).trans hfV
  have hcorner : ∀ y, c y ∈ d.range → e (y, r) ∉ d'.range := fun y hy h =>
    disjoint_left.1 hdd' ((hd.mem_iff y r hr).2 hy) h
  obtain ⟨p, hpU, hpL, hpt, hpa', hpb', -, hpa, -, hpb, -, -, hpc, hP⟩ := exists_arcCurve o hU hT ha
    hb hd heU hdU hda hdb hdc hr0 hr hrm hm hC hφ hφ' hfree hpos hy hy' hends
    d'.isCompact_range.isClosed (hcorner _ hcd.1) (hcorner _ hcd.2)
  refine ⟨p, d', ⟨hT.subset₁, hT.subset₂, hpU, hT.transverse₁₂, hpb'.symm, hpa'.symm, hT.ncard₁₂,
    inter_comm b.range p.range ▸ hpb hyb, inter_comm a.range p.range ▸ hpa hya, hP⟩, hpc hne,
    hd'V.trans sdiff_subset, ?_, (subset_sdiff.1 hd'V).2.mono_right subset_union_left,
    (subset_sdiff.1 hd'V).2.mono_right subset_union_right,
    (hpt d' subset_rfl hst.symm (SimpleClosedCurve.isTransverse_of_disjoint hdd')).symm, ?_⟩
  · have hch := IsCrossingChainIn.parallel o hU hf (hfV.trans sdiff_subset) 0 s
    rw [hfd] at hch
    exact hch.isPreconnected_diff o hU hdn
  rw [inter_comm d'.range, hpL, union_inter_distrib_right,
    (hdd'.mono_left (image_subset_range _ _)).inter_eq, union_empty, inter_comm]
  refine hscard.trans_lt ?_
  rw [hfd]
  have hcount : (d.range ∩ C.range).ncard = (d.range ∩ c.range).ncard := by
    rw [C.ncard_inter_range d.range 0, c.ncard_inter_range d.range 0]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_preimage, and_congr_right_iff]
    exact fun _ => by rw [hC]; exact hd.mem_iff t r hr
  rw [← hcount]
  refine ncard_lt_ncard ⟨inter_subset_inter_right _ (image_subset_range _ _), fun h => ?_⟩
    (finite_inter_range o hdC)
  obtain ⟨t, ht, hte⟩ := (h ⟨hfd ▸ hy₀C, y₀, rfl⟩).2
  exact apply_ne_of_lt C ht.1 (by linarith [ht.2]) hte

/-- An interval of `d` between consecutive crossings either reduces the triple or has one sense at
both ends and separates on `c` the crossings with `a` and with `b`. -/
private lemma rel_or_split (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hG : IsConingClosed U G) (hT : IsCrossingTriple U a b c)
    {e : ℝ × ℝ → F} {w : ℝ} {τa τb σd : ℝ → ℝ} (ha : IsStraightIn e w c a τa)
    (hb : IsStraightIn e w c b τb) (heU : e '' strip w ⊆ U) (hd : IsStraightIn e w c d σd)
    (hdU : d.range ⊆ U) (hdn : IsPreconnected (U \ d.range)) (hda : Disjoint d.range a.range)
    (hdb : Disjoint d.range b.range) (hdc : d.IsTransverse c) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ φ φ' : ℝ, d φ ∈ c.range → d φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    (ih : ∀ p d' : SimpleClosedCurve (𝓡 2) F, IsCrossingTriple U a b p → d'.range ⊆ U →
      IsPreconnected (U \ d'.range) → Disjoint d'.range a.range → Disjoint d'.range b.range →
      d'.IsTransverse p → (d'.range ∩ p.range).ncard < (d.range ∩ c.range).ncard → G a b p)
    {φ₀ φ₁ : ℝ} (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1) (h₀ : d φ₀ ∈ c.range) (h₁ : d φ₁ ∈ c.range)
    (hfree : ∀ u ∈ Ioo φ₀ φ₁, d u ∉ c.range) :
    G a b c ∨ σd φ₁ = σd φ₀ ∧ ∀ y₀ y₁, y₀ < y₁ → y₁ < y₀ + 1 →
      (d φ₀ = c y₀ ∧ d φ₁ = c y₁ ∨ d φ₀ = c y₁ ∧ d φ₁ = c y₀) →
      ∀ α ∈ Ioo y₀ y₁, ∀ β ∈ Ioo y₀ y₁, c α ∈ a.range → c β ∈ b.range → False := by
  obtain ⟨hab, hbc, hac⟩ := hT.shortPairs o hU hUc
  obtain ⟨x₀, hx₀⟩ := h₀
  set s := σd φ₀
  have hs : s = 1 ∨ s = -1 := hd.sign φ₀ x₀ hx₀.symm
  set ρ := min (w / 2) (m / 4)
  have hρ : 0 < ρ := lt_min (by linarith [hd.band.pos]) (by positivity)
  set r := s * ρ
  have hr : |r| = ρ := by rcases hs with e | e <;> simp [r, e, abs_of_pos hρ]
  have hrw : |r| < w := by linarith [min_le_left (w / 2) (m / 4), hd.band.pos]
  have hrm : 2 * |r| < m := by linarith [min_le_right (w / 2) (m / 4)]
  have hpos : 0 < s * r := by rcases hs with e | e <;> simp [r, e, hρ]
  have hr0 : r ≠ 0 := fun h => by simp [h] at hpos
  obtain ⟨C, hC⟩ := hd.band.exists_parallel hrw
  have hcurve := fun (y₀ y₁ : ℝ) (hy : y₀ < y₁) (hy' : y₁ < y₀ + 1)
      (hends : d φ₀ = c y₀ ∧ d φ₁ = c y₁ ∨ d φ₀ = c y₁ ∧ d φ₁ = c y₀) =>
    exists_arcCurve o hU hT ha hb hd heU hdU hda hdb hdc hr0 hrw hrm hm hC hφ hφ' hfree hpos hy
      hy' hends (L := ∅) isClosed_empty (notMem_empty _) (notMem_empty _)
  by_cases hσ : σd φ₁ = s
  · refine or_iff_not_imp_left.2 fun hnG => ⟨hσ, fun y₀ y₁ hy hy' hends α hαI β hβI hα hβ =>
      hnG ?_⟩
    -- the other arc misses both
    obtain ⟨q, hqU, -, -, hqa', hqb', hqc', -, hqa, -, hqb, hqc, -, -⟩ := hcurve y₁ (y₀ + 1) hy'
      (by linarith) (by
        rw [show c.toFun (y₀ + 1) = c y₀ from c.periodic y₀]
        rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
        exacts [.inr ⟨e₀, e₁⟩, .inl ⟨e₀, e₁⟩])
    have k₁ := hqa fun t ht => notMem_of_ncard_eq_one c a hT.ncard₁₃ hα
      (by linarith [ht.1, hαI.2]) (abs_lt.2 ⟨by linarith [ht.1, hαI.2], by linarith [ht.2, hαI.1]⟩)
    have k₂ := hqb fun t ht => notMem_of_ncard_eq_one c b hT.ncard₂₃ hβ
      (by linarith [ht.1, hβI.2]) (abs_lt.2 ⟨by linarith [ht.1, hβI.2], by linarith [ht.2, hβI.1]⟩)
    have k₃ := hqc hσ
    have hnq := isPreconnected_diff_of_odd o hU hUc hqU hT.subset₃ hqc' (by simp [k₃])
    exact hG.rotate (hG.of_witness hac.symm hab hbc.symm
      ⟨hT.subset₃, hqU, hbc.nonsep_right, hnq, hqc'.symm, by rw [inter_comm, k₃]⟩
      ⟨hT.subset₁, hqU, hab.nonsep_left, hnq, hqa'.symm, by simp [k₁.symm.inter_eq]⟩
      ⟨hT.subset₂, hqU, hab.nonsep_right, hnq, hqb'.symm, by simp [k₂.symm.inter_eq]⟩
      k₁.symm k₂.symm)
  · left
    obtain ⟨x₁, hx₁I, hx₁⟩ : ∃ x₁ ∈ Ioo x₀ (x₀ + 1), c x₁ = d φ₁ := by
      obtain ⟨y, hy⟩ := h₁
      obtain ⟨x₁, hI, he⟩ := c.periodic.exists_mem_Ico one_pos y x₀
      refine ⟨x₁, ⟨hI.1.lt_of_ne fun e => ?_, hI.2⟩, he.symm.trans hy⟩
      subst e
      exact apply_ne_of_lt d hφ hφ' (hy.symm.trans (he.trans hx₀))
    have hends : ∀ y₀ y₁, (y₀ = x₀ ∧ y₁ = x₁ ∨ y₀ = x₁ ∧ y₁ = x₀ + 1) →
        d φ₀ = c y₀ ∧ d φ₁ = c y₁ ∨ d φ₀ = c y₁ ∧ d φ₁ = c y₀ := by
      rintro y₀ y₁ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨hx₀.symm, hx₁.symm⟩
      · exact .inr ⟨hx₀.symm.trans (c.periodic x₀).symm, hx₁.symm⟩
    obtain ⟨y₀, y₁, hy, hy', he, α, hαI, hα⟩ : ∃ y₀ y₁, y₀ < y₁ ∧ y₁ < y₀ + 1 ∧
        (y₀ = x₀ ∧ y₁ = x₁ ∨ y₀ = x₁ ∧ y₁ = x₀ + 1) ∧ ∃ α ∈ Ioo y₀ y₁, c α ∈ a.range := by
      obtain ⟨p, hp⟩ := ncard_eq_one.1 hT.ncard₁₃
      obtain ⟨hpa, t, ht⟩ : p ∈ a.range ∩ c.range := hp.symm.subset rfl
      obtain ⟨α, hI, he⟩ := c.periodic.exists_mem_Ico one_pos t x₀
      have hα : c α ∈ a.range := by rw [← he, ht]; exact hpa
      have hd' : ∀ y φ, c y = d φ → α ≠ y := fun y φ h e =>
        disjoint_left.1 hda ⟨φ, h.symm⟩ (e ▸ hα)
      have h0 : x₀ < α := hI.1.lt_of_ne (hd' _ _ hx₀).symm
      rcases (hd' _ _ hx₁).lt_or_gt with h | h
      · exact ⟨x₀, x₁, hx₁I.1, hx₁I.2, .inl ⟨rfl, rfl⟩, α, ⟨h0, h⟩, hα⟩
      · exact ⟨x₁, x₀ + 1, hx₁I.2, by linarith [hx₁I.1], .inr ⟨rfl, rfl⟩, α, ⟨h, hI.2⟩, hα⟩
    by_cases hyb : ∃ t ∈ Ioo y₀ y₁, c t ∈ b.range
    · obtain ⟨p, d', hTp, hpc, hd'U, hd'n, hd'a, hd'b, hd'p, hlt⟩ := exists_smaller o hU hT ha
        hb heU hd hdU hdn hda hdb hdc hr0 hrw hrm hm hφ hφ' hfree hpos hσ hy hy' (hends _ _ he)
        ⟨α, hαI, hα⟩ hyb
      obtain ⟨-, hbp, hap⟩ := hTp.shortPairs o hU hUc
      have hcp : IsShortPairIn U c p := ⟨hT.subset₃, hTp.subset₃, hbc.nonsep_right,
        hbp.nonsep_right, SimpleClosedCurve.isTransverse_of_disjoint hpc.symm,
        by simp [hpc.symm.inter_eq]⟩
      exact hG.cone hab hbc hac hap hbp hcp (ih p d' hTp hd'U hd'n hd'a hd'b hd'p hlt)
        (hG.rotate (hG.rotate (hG.of_disjoint hcp hbp.symm hbc.symm hpc.symm)))
        (hG.rotate (hG.rotate (hG.of_disjoint hcp.symm hac.symm hap.symm hpc)))
    · push Not at hyb
      obtain ⟨p, hpU, -, -, hpa', hpb', hpc', hpa, -, -, hpb, -, hpc, -⟩ :=
        hcurve y₀ y₁ hy hy' (hends _ _ he)
      have k₁ := hpa ⟨α, hαI, hα⟩
      have k₂ := hpb hyb
      have k₃ := hpc hσ
      have hnp := isPreconnected_diff_of_odd o hU hUc hpU hT.subset₁ hpa' (by simp [k₁])
      exact hG.of_witness hab hbc hac
        ⟨hT.subset₁, hpU, hab.nonsep_left, hnp, hpa'.symm, by rw [inter_comm, k₁]⟩
        ⟨hT.subset₂, hpU, hab.nonsep_right, hnp, hpb'.symm, by simp [k₂.symm.inter_eq]⟩
        ⟨hT.subset₃, hpU, hbc.nonsep_right, hnp, hpc'.symm, by simp [k₃.symm.inter_eq]⟩
        k₂.symm k₃.symm

/-- The induction on the crossings of `d` with `c`. -/
private lemma rel_of_transverse (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hG : IsConingClosed U G) : ∀ (k : ℕ)
      (a b c d : SimpleClosedCurve (𝓡 2) F), IsCrossingTriple U a b c → d.range ⊆ U →
      IsPreconnected (U \ d.range) → Disjoint d.range a.range → Disjoint d.range b.range →
      d.IsTransverse c → (d.range ∩ c.range).ncard = k → G a b c := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b c d hT hdU hdn hda hdb hdc hk
    obtain ⟨hab, hbc, hac⟩ := hT.shortPairs o hU hUc
    rcases le_or_gt k 1 with hk1 | hk2
    · exact hG.rotate (hG.of_witness hac.symm hab hbc.symm
        ⟨hT.subset₃, hdU, hbc.nonsep_right, hdn, hdc.symm, by rw [inter_comm, hk]; exact hk1⟩
        ⟨hT.subset₁, hdU, hab.nonsep_left, hdn,
          SimpleClosedCurve.isTransverse_of_disjoint hda.symm, by simp [hda.symm.inter_eq]⟩
        ⟨hT.subset₂, hdU, hab.nonsep_right, hdn,
          SimpleClosedCurve.isTransverse_of_disjoint hdb.symm, by simp [hdb.symm.inter_eq]⟩
        hda.symm hdb.symm)
    have hV := hU.sdiff (a.isCompact_range.isClosed.union b.isCompact_range.isClosed)
    -- the band about `d`
    obtain ⟨f, w₁, hf, hfd, hfV, hfc, hfσ⟩ := exists_straightBand o (fun _ : Unit => c) hV
      (α := d) (subset_sdiff.2 ⟨hdU, hda.union_right hdb⟩) (fun _ => hdc)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    obtain ⟨τ, hfs⟩ := exists_isStraightIn hf hfd (hfc ()) (hfσ ())
    -- crossings on `c` stay apart
    obtain ⟨m₂, hm₂0, -, hm₂⟩ := exists_periodic_gap
      (S := c.toFun ⁻¹' (a.range ∪ b.range ∪ d.range))
      (fun x hx n => by
        have e : c (x + n) = c x := by simpa using c.periodic.int_mul n x
        rw [mem_preimage, e]
        exact hx)
      ((((finite_crossings o hT.transverse₁₃ 0 2).union
        (finite_crossings o hT.transverse₂₃ 0 2)).union (finite_crossings o hdc 0 2)).subset
        fun x ⟨hx, h⟩ => by
          rcases h with (h | h) | h
          exacts [.inl (.inl ⟨hx, h⟩), .inl (.inr ⟨hx, h⟩), .inr ⟨hx, h⟩])
    set ε := min (w₁ / 2) (m₂ / 4)
    have hε : 0 < ε := lt_min (by linarith [hf.pos]) (by positivity)
    have hεw : ε < w₁ := by linarith [min_le_left (w₁ / 2) (m₂ / 4), hf.pos]
    have hεm : 2 * ε < m₂ := by linarith [min_le_right (w₁ / 2) (m₂ / 4)]
    have hεw' : ∀ η, |η| = ε → |η| < w₁ := fun η h => h.symm ▸ hεw
    obtain ⟨Dp, hDp⟩ := hf.exists_parallel (hεw' ε (abs_of_pos hε))
    obtain ⟨Dm, hDm⟩ := hf.exists_parallel (hεw' (-ε) (by rw [abs_neg, abs_of_pos hε]))
    have hDfacts : ∀ {η : ℝ}, |η| = ε → ∀ {D : SimpleClosedCurve (𝓡 2) F},
        (D.toFun = fun t => f (t, η)) → D.range ⊆ U ∧ Disjoint D.range a.range ∧
          Disjoint D.range b.range ∧ Disjoint d.range D.range ∧ c.IsTransverse D := by
      intro η hη D hD
      have hsub : D.range ⊆ U \ (a.range ∪ b.range) := by
        rw [SimpleClosedCurve.range, hD]
        exact range_subset_iff.2 fun t => hfV ⟨(t, η), hεw' η hη, rfl⟩
      refine ⟨hsub.trans sdiff_subset, (subset_sdiff.1 hsub).2.mono_right subset_union_left,
        (subset_sdiff.1 hsub).2.mono_right subset_union_right, disjoint_left.2 ?_,
        (hfs.isTransverse (hεw' η hη) hD).symm⟩
      rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
      rw [hD] at hu
      have h0 : η = 0 := (hf.injective_mod (u, η) (hεw' η hη) (t, 0) (mk_zero_mem_strip hf.pos t)
        (hu.trans (hfd t).symm)).1
      rw [h0, abs_zero] at hη
      linarith
    obtain ⟨hpU, hpa, hpb, hdp, hpc⟩ := hDfacts (abs_of_pos hε) hDp
    obtain ⟨hmU, hma, hmb, hdm, hmc⟩ := hDfacts (by rw [abs_neg, abs_of_pos hε]) hDm
    have hpm : Disjoint Dp.range Dm.range := disjoint_left.2 fun x ⟨t, ht⟩ ⟨u, hu⟩ => by
      rw [hDp] at ht
      rw [hDm] at hu
      have : ε = -ε := (hf.injective_mod (t, ε) (hεw' ε (abs_of_pos hε)) (u, -ε)
        (hεw' (-ε) (by rw [abs_neg, abs_of_pos hε])) (ht.trans hu.symm)).1
      linarith
    -- the band about `c`
    have hsep : ∀ i j : Fin 5, i ≠ j →
        Disjoint ((![a, b, d, Dp, Dm] i).range ∩ (![a, b, d, Dp, Dm] j).range) c.range := by
      have hd₀ : ∀ {g k : SimpleClosedCurve (𝓡 2) F}, Disjoint g.range k.range →
          Disjoint (g.range ∩ k.range) c.range ∧ Disjoint (k.range ∩ g.range) c.range := fun h => by
        simp [h.inter_eq, h.symm.inter_eq]
      have hP : Disjoint (a.range ∩ b.range) c.range :=
        disjoint_left.2 fun z hz => hT.notMem z hz.1 hz.2
      have hP' : Disjoint (b.range ∩ a.range) c.range := inter_comm a.range b.range ▸ hP
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact hP
          | exact hP'
          | exact (hd₀ hda).1
          | exact (hd₀ hda).2
          | exact (hd₀ hdb).1
          | exact (hd₀ hdb).2
          | exact (hd₀ hpa).1
          | exact (hd₀ hpa).2
          | exact (hd₀ hpb).1
          | exact (hd₀ hpb).2
          | exact (hd₀ hma).1
          | exact (hd₀ hma).2
          | exact (hd₀ hmb).1
          | exact (hd₀ hmb).2
          | exact (hd₀ hdp).1
          | exact (hd₀ hdp).2
          | exact (hd₀ hdm).1
          | exact (hd₀ hdm).2
          | exact (hd₀ hpm).1
          | exact (hd₀ hpm).2
    obtain ⟨e, w, he, hec, heU, hei, heσ⟩ := exists_straightBand o ![a, b, d, Dp, Dm] hU
      (α := c) hT.subset₃ (fun i => by
        fin_cases i
        exacts [hT.transverse₁₃.symm, hT.transverse₂₃.symm, hdc.symm, hpc, hmc]) hsep
    obtain ⟨τa, ha⟩ := exists_isStraightIn he hec (hei 0) (heσ 0)
    obtain ⟨τb, hb⟩ := exists_isStraightIn he hec (hei 1) (heσ 1)
    obtain ⟨σd, hd⟩ := exists_isStraightIn he hec (hei 2) (heσ 2)
    obtain ⟨σp, hp⟩ := exists_isStraightIn he hec (hei 3) (heσ 3)
    obtain ⟨σm, hmn⟩ := exists_isStraightIn he hec (hei 4) (heσ 4)
    have hD : ∀ η, |η| = ε → ∃ (D : SimpleClosedCurve (𝓡 2) F) (σD : ℝ → ℝ),
        (D.toFun = fun t => f (t, η)) ∧ IsStraightIn e w c D σD ∧ D.range ⊆ U ∧
        Disjoint D.range a.range ∧ Disjoint D.range b.range ∧ Disjoint d.range D.range := by
      intro η hη
      rcases (abs_eq hε.le).1 hη with rfl | rfl
      exacts [⟨Dp, σp, hDp, hp, hpU, hpa, hpb, hdp⟩, ⟨Dm, σm, hDm, hmn, hmU, hma, hmb, hdm⟩]
    obtain ⟨m, hm0, hm⟩ := exists_forall_crossing_gap o hdc.symm
    have hstep := fun {φ₀ φ₁ : ℝ} (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1) (h₀ : d φ₀ ∈ c.range)
        (h₁ : d φ₁ ∈ c.range) (hfree : ∀ u ∈ Ioo φ₀ φ₁, d u ∉ c.range) =>
      rel_or_split o hU hUc hG hT ha hb heU hd hdU hdn hda hdb hdc hm0 hm
        (fun p d' hTp h₁ h₂ h₃ h₄ h₅ hlt => ih _ (hk ▸ hlt) a b p d' hTp h₁ h₂ h₃ h₄ h₅ rfl)
        hφ hφ' h₀ h₁ hfree
    obtain ⟨φ, hφI, hφ⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
      (finite_crossings o hdc.symm 0 1)
    have h2 : 2 ≤ (c.range ∩ d.range).ncard := by rw [inter_comm, hk]; omega
    obtain ⟨φ₀, φ₁, h₀, h₁, h01', hc₀, hc₁, hfree₀⟩ := exists_consecutive o hdc.symm h2
      (φ := φ) fun h => hφ ⟨Ioo_subset_Icc_self hφI, h⟩
    have h01 := h₀.trans h₁
    rcases hstep h01 h01' hc₀ hc₁ hfree₀ with h | ⟨hσ₁, hsplit₀⟩
    · exact h
    have hmid : d (φ₁ + m / 2) ∉ c.range := fun h => by
      have := hm _ _ h hc₁ (by linarith)
      rw [add_sub_cancel_left, abs_of_pos (by positivity)] at this
      linarith
    obtain ⟨ψ, φ₂, hψ, hψ₂, hψ', hcψ, hc₂, hfree₁⟩ := exists_consecutive o hdc.symm h2 hmid
    obtain rfl : ψ = φ₁ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hfree₁ φ₁ ⟨h, by linarith⟩ hc₁
      · have := hm ψ φ₁ hcψ hc₁ hne
        rw [abs_of_pos (by linarith)] at this
        linarith
    have h12 : ψ < φ₂ := hψ.trans hψ₂
    rcases hstep h12 hψ' hcψ hc₂ hfree₁ with h | ⟨hσ₂, hsplit₁⟩
    · exact h
    obtain ⟨x, hx⟩ := hc₁
    have hlift : ∀ (y : ℝ), c y ≠ c x → ∃ u ∈ Ioo x (x + 1), c u = c y := fun y hne => by
      obtain ⟨u, hI, he⟩ := c.periodic.exists_mem_Ico one_pos y x
      exact ⟨u, ⟨hI.1.lt_of_ne fun e => hne (by rw [e]; exact he), hI.2⟩, he.symm⟩
    obtain ⟨y₀, hy₀⟩ := hc₀
    obtain ⟨y₂, hy₂⟩ := hc₂
    obtain ⟨u₀, hu₀I, hu₀⟩ := hlift y₀ (by
      rw [hy₀, hx]; exact (apply_ne_of_lt d h01 h01').symm)
    obtain ⟨u₂, hu₂I, hu₂⟩ := hlift y₂ (by rw [hy₂, hx]; exact apply_ne_of_lt d h12 hψ')
    rw [hy₀] at hu₀
    rw [hy₂] at hu₂
    have hpick : ∀ g : SimpleClosedCurve (𝓡 2) F, (g.range ∩ c.range).ncard = 1 →
        Disjoint d.range g.range → ∃ α ∈ Ioo x (x + 1), c α ∈ g.range := fun g h1 hdg => by
      obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
      obtain ⟨hpg, t, ht⟩ : p ∈ g.range ∩ c.range := hp.symm.subset rfl
      obtain ⟨α, hI, he⟩ := hlift t fun e => disjoint_left.1 hdg ⟨ψ, e ▸ hx.symm⟩ (ht ▸ hpg)
      exact ⟨α, hI, by rw [he, ht]; exact hpg⟩
    obtain ⟨α, hαI, hα⟩ := hpick a hT.ncard₁₃ hda
    obtain ⟨β, hβI, hβ⟩ := hpick b hT.ncard₂₃ hdb
    have hne : ∀ u φ, c u = d φ → α ≠ u ∧ β ≠ u := fun u φ h =>
      ⟨fun e => disjoint_left.1 hda ⟨φ, h.symm⟩ (e ▸ hα),
        fun e => disjoint_left.1 hdb ⟨φ, h.symm⟩ (e ▸ hβ)⟩
    have hbetween : ∀ {u φ}, c u = d φ → u ∈ Ioo x (x + 1) →
        (∀ y₀ y₁, y₀ < y₁ → y₁ < y₀ + 1 → (y₀ = x ∧ y₁ = u ∨ y₀ = u ∧ y₁ = x + 1) →
          ∀ α' ∈ Ioo y₀ y₁, ∀ β' ∈ Ioo y₀ y₁, c α' ∈ a.range → c β' ∈ b.range → False) →
        α < u ∧ u < β ∨ β < u ∧ u < α := by
      intro u φ hu hI hsp
      obtain ⟨n₁, n₂⟩ := hne u φ hu
      rcases n₁.lt_or_gt with h | h <;> rcases n₂.lt_or_gt with h' | h'
      · exact (hsp x u hI.1 hI.2 (.inl ⟨rfl, rfl⟩) α ⟨hαI.1, h⟩ β ⟨hβI.1, h'⟩ hα hβ).elim
      · exact .inl ⟨h, h'⟩
      · exact .inr ⟨h', h⟩
      · exact (hsp u (x + 1) hI.2 (by linarith [hI.1]) (.inr ⟨rfl, rfl⟩) α ⟨h, hαI.2⟩ β
          ⟨h', hβI.2⟩ hα hβ).elim
    have hx1 : c (x + 1) = d ψ := (c.periodic x).trans hx
    have b₀ := hbetween hu₀ hu₀I fun y₀ y₁ hy hy' he => hsplit₀ y₀ y₁ hy hy' (by
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr ⟨hu₀.symm, hx.symm⟩, .inl ⟨hu₀.symm, hx1.symm⟩])
    have b₂ := hbetween hu₂ hu₂I fun y₀ y₁ hy hy' he => hsplit₁ y₀ y₁ hy hy' (by
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨hx.symm, hu₂.symm⟩, .inr ⟨hx1.symm, hu₂.symm⟩])
    rcases b₀ with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩ <;> rcases b₂ with ⟨k₃, k₄⟩ | ⟨k₃, k₄⟩
    · exact rel_of_adjacent o hU hUc hG hT ha hb heU hd hfs hdU hda hdb hdc hε hεw hεm hD hm0 hm
        hm₂ h01 h01' hfree₀ h12 hψ' hfree₁ hσ₁ hσ₂ hx.symm hu₀.symm hu₂.symm hu₀I hu₂I hαI hβI hα
        hβ k₁ k₂ k₃ k₄
    · linarith
    · linarith
    · refine hG.swap (rel_of_adjacent o hU hUc hG hT.swap hb ha heU hd hfs hdU hdb hda hdc hε hεw
        hεm (fun η hη => ?_) hm0 hm (fun x y hx hy => hm₂ x y (by rwa [union_comm b.range] at hx)
          (by rwa [union_comm b.range] at hy)) h01 h01' hfree₀ h12 hψ' hfree₁ hσ₁ hσ₂ hx.symm
        hu₀.symm hu₂.symm hu₀I hu₂I hβI hαI hβ hα k₁ k₂ k₃ k₄)
      obtain ⟨D, σD, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hD η hη
      exact ⟨D, σD, h₁, h₂, h₃, h₅, h₄, h₆⟩

/-- Three curves crossing each other once are coned down when a non-separating curve misses two of
them. -/
theorem rel_of_meetsOnce_of_disjoint (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hG : IsConingClosed U G) (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (hc : c.range ⊆ U) (hab : a.IsTransverse b) (hbc : b.IsTransverse c) (hac : a.IsTransverse c)
    (hab1 : (a.range ∩ b.range).ncard = 1) (hbc1 : (b.range ∩ c.range).ncard = 1)
    (hac1 : (a.range ∩ c.range).ncard = 1) (hd : d.range ⊆ U)
    (hdn : IsPreconnected (U \ d.range)) (hda : Disjoint d.range a.range)
    (hdb : Disjoint d.range b.range) : G a b c := by
  have hgeneric : ∀ c' : SimpleClosedCurve (𝓡 2) F, IsCrossingTriple U a b c' → G a b c' := by
    intro c' hT
    obtain ⟨f, hf, hfd, hfV⟩ := exists_annularBand_subset o
      (hU.sdiff (a.isCompact_range.isClosed.union b.isCompact_range.isClosed))
      (γ := d) (subset_sdiff.2 ⟨hd, hda.union_right hdb⟩)
    obtain ⟨s, -, -, hs⟩ := hf.exists_isTransverse_parallel
      (fun _ : Unit => c') one_pos finite_empty
    have hsub : (hf.parallel s).range ⊆ U \ (a.range ∪ b.range) :=
      (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ : (hf.parallel s).range ⊆ range f).trans hfV
    have hch := IsCrossingChainIn.parallel o hU hf (hfV.trans sdiff_subset) 0 s
    rw [hfd] at hch
    exact rel_of_transverse o hU hUc hG _ a b c' (hf.parallel s) hT (hsub.trans sdiff_subset)
      (hch.isPreconnected_diff o hU hdn) ((subset_sdiff.1 hsub).2.mono_right subset_union_left)
      ((subset_sdiff.1 hsub).2.mono_right subset_union_right) (hs ()) rfl
  -- a parallel of `c` off the common point of `a` and `b`
  obtain ⟨e, he, hec, heU⟩ := exists_annularBand_subset o hU hc
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    ((he.eventually_ncard_eq o (g := a) (hec.symm ▸ hac.symm)).and
      (he.eventually_ncard_eq o (g := b) (hec.symm ▸ hbc.symm)))
  obtain ⟨r, hrI, hr⟩ := (Ioo_infinite hδ).exists_notMem_finite
    ((finite_inter_range o hab).image (bandHeight e))
  obtain ⟨⟨hra, hra1⟩, hrb, hrb1⟩ := hev (show dist r 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrI.1]; exact hrI.2)
  set c' := he.parallel r
  rw [hec, inter_comm c.range, inter_comm c'.range, hac1] at hra1
  rw [hec, inter_comm c.range, inter_comm c'.range, hbc1] at hrb1
  have hcc' : Disjoint c.range c'.range := hec ▸ he.disjoint_parallel hrI.1.ne
  have hc'U : c'.range ⊆ U :=
    (range_subset_iff.2 fun t => ⟨(t, r), rfl⟩ : c'.range ⊆ range e).trans heU
  have hT : IsCrossingTriple U a b c' := ⟨ha, hb, hc'U, hab, hrb.symm, hra.symm, hab1, hrb1, hra1,
    fun z hza hzb hzc => hr ⟨z, ⟨hza, hzb⟩, (he.mem_range_parallel_iff.1 hzc).2⟩⟩
  obtain ⟨sab, sbc', sac'⟩ := hT.shortPairs o hU hUc
  have hnc := isPreconnected_diff_of_odd o hU hUc hc ha hac.symm
    (by simp [inter_comm c.range, hac1])
  have sbc : IsShortPairIn U b c := ⟨hb, hc, sab.nonsep_right, hnc, hbc, hbc1.le⟩
  have sac : IsShortPairIn U a c := ⟨ha, hc, sab.nonsep_left, hnc, hac, hac1.le⟩
  have scc : IsShortPairIn U c c' := ⟨hc, hc'U, hnc, sac'.nonsep_right,
    SimpleClosedCurve.isTransverse_of_disjoint hcc', by simp [hcc'.inter_eq]⟩
  exact hG.cone sab sbc sac sac' sbc' scc (hgeneric c' hT)
    (hG.rotate (hG.rotate (hG.of_disjoint scc sbc'.symm sbc.symm hcc')))
    (hG.rotate (hG.rotate (hG.of_disjoint scc.symm sac.symm sac'.symm hcc'.symm)))

/-- Where two disjoint curves do not separate together, three curves crossing each other once are
coned down to triples with two disjoint curves. -/
theorem rel_of_pairwise_meetsOnce (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hG : IsConingClosed U G) (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (hc : c.range ⊆ U) (hab : a.IsTransverse b) (hbc : b.IsTransverse c) (hac : a.IsTransverse c)
    (hab1 : (a.range ∩ b.range).ncard = 1) (hbc1 : (b.range ∩ c.range).ncard = 1)
    (hac1 : (a.range ∩ c.range).ncard = 1) {u v : SimpleClosedCurve (𝓡 2) F} (hu : u.range ⊆ U)
    (hv : v.range ⊆ U) (huv : Disjoint u.range v.range) (hnu : IsPreconnected (U \ u.range))
    (huv' : IsPreconnected ((U \ u.range) \ v.range)) : G a b c := by
  have hna := isPreconnected_diff_of_odd o hU hUc ha hb hab (by simp [hab1])
  obtain ⟨T, hT, hTU, hTu⟩ := isTwistEquivalentIn_of_isPreconnected_diff o hU hUc hu ha hnu hna
  obtain ⟨x, hx, -⟩ := v.exists_map hT
  have hxr : x.range = T '' v.range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hx, range_comp]
  have hxU : x.range ⊆ U := by
    rw [hxr, ← image_eq_of_eqOn_compl hT.bijective hTU]
    exact image_mono hv
  have hax : Disjoint a.range x.range := by
    rw [hxr, ← hTu, disjoint_image_iff hT.bijective.1]
    exact huv
  have hnx : IsPreconnected ((U \ a.range) \ x.range) := by
    rw [hxr, ← hTu, ← image_eq_of_eqOn_compl hT.bijective hTU, ← image_sdiff hT.bijective.1,
      ← image_sdiff hT.bijective.1]
    exact huv'.image T hT.contMDiff.continuous.continuousOn
  obtain ⟨d, hdU, had, hbd, hdn⟩ := exists_disjoint_of_meetsOnce o hU ha hb hxU hab hab1 hax hna
    hnx
  refine rel_of_meetsOnce_of_disjoint o hU hUc hG ha hb hc hab hbc hac hab1 hbc1 hac1 hdU ?_
    had.symm hbd.symm
  have := isPreconnected_diff_of_subset_curves hU ![a, d] (T := d.range) (by
    rw [show (⋃ i, (![a, d] i).range) = a.range ∪ d.range by
      ext z; simp [Fin.exists_fin_two], ← sdiff_sdiff]
    exact hdn) (fun z hz => mem_iUnion.2 ⟨1, hz⟩)
  exact this

end Canon

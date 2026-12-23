/-
A collar of the first of two crossing sets along whose lines the second runs.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingMove
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Pinched
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.Compact

/-!
# A vertical collar

When two compact sets cross in an open set that contains them, a thin enough collar of the first,
taken along its band, meets the second in the lines over the common points.  The band of the
second then keeps on either side of the thin band of the first what starts there.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_verticalCollar`.
-/

noncomputable section

open Set Filter Topology

namespace NormalSurfaces.TorusUniqueness

/-- A thin band of the first set meets the second over the common points only. -/
private theorem eventually_mem_of_left_mem {M : Type*} [TopologicalSpace M] [T2Space M]
    {S B O : Set M} (X : Canon.Crossing S B O) [CompactSpace (S ∩ O : Set M)] (hB : IsCompact B) :
    ∀ᶠ a : Ioo (-1 : ℝ) 1 in 𝓝 ⟨0, by simp⟩, ∀ x : (S ∩ O : Set M),
      X.left (x, a) ∈ B → (x : M) ∈ B := by
  set o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun a x => X.left (x, a) ∈ B → (x : M) ∈ B) fun x _ => ?_).mono
    fun a ha x => ha x trivial
  by_cases hx : x ∈ range X.crossLeft
  · filter_upwards [prod_mem_nhds univ_mem
      (X.isOpenEmbedding_crossLeft.isOpen_range.mem_nhds hx)] with z hz hzB
    obtain ⟨-, ⟨p, b⟩, hpb⟩ := hz
    rw [← hpb, X.left_crossLeft, X.tube_mem_right] at hzB
    rw [← hpb, show b = o from Subtype.ext hzB, X.crossLeft_zero]
    exact p.2.1.2
  · have hxB : (x : M) ∉ B := fun h =>
      hx ⟨(⟨x, ⟨x.2.1, h⟩, x.2.2⟩, o), Subtype.ext (X.crossLeft_zero _)⟩
    have hc : Tendsto (fun z : Ioo (-1 : ℝ) 1 × (S ∩ O : Set M) => X.left (z.2, z.1))
        (𝓝 (o, x)) (𝓝 (x : M)) :=
      Continuous.tendsto' (X.isOpenEmbedding_left.continuous.comp (by fun_prop)) _ _
        (X.left_zero x)
    filter_upwards [hc.eventually (hB.isClosed.isOpen_compl.mem_nhds hxB)] with z hz hzB
    exact absurd hzB hz

/-- The line squashed into the interval of a given radius. -/
private theorem exists_squash {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ σ : ℝ → Ioo (-1 : ℝ) 1, IsOpenEmbedding σ ∧ (∀ t, (σ t : ℝ) = η * (t / (1 + |t|))) ∧
      (∀ t, |(σ t : ℝ)| ≤ η) ∧ (∀ a : Ioo (-1 : ℝ) 1, |(a : ℝ)| < η → ∃ t, σ t = a) ∧
      ∀ t : ℝ, (|(σ t : ℝ)| < η / 2 ↔ |t| < 1) ∧ (|(σ t : ℝ)| ≤ η / 2 ↔ |t| ≤ 1) := by
  let sq : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  have hsq : ∀ t : ℝ, (sq t : ℝ) = t / (1 + |t|) := fun t => by
    show (orderIsoIooNegOneOne ℝ t : ℝ) = _
    unfold orderIsoIooNegOneOne
    rfl
  let σ : ℝ → Ioo (-1 : ℝ) 1 := fun t => Canon.shrinkIoo hη hη1 (sq t)
  have hσ : ∀ t, (σ t : ℝ) = η * (t / (1 + |t|)) := fun t => by
    rw [Canon.coe_shrinkIoo, hsq]
  have hσo : IsOpenEmbedding σ :=
    (Canon.isOpenEmbedding_shrinkIoo hη hη1).comp sq.toHomeomorph.isOpenEmbedding
  have hση : ∀ t, |(σ t : ℝ)| ≤ η := fun t => by
    rw [hσ, abs_mul, abs_of_pos hη]
    refine mul_le_of_le_one_right hη.le (le_of_lt ?_)
    rw [← hsq]
    exact abs_lt.2 (sq t).2
  have hinv : ∀ a : Ioo (-1 : ℝ) 1, |(a : ℝ)| < η → ∃ t, σ t = a := fun a ha => by
    obtain ⟨t, ht⟩ := sq.surjective ⟨(a : ℝ) / η, abs_lt.1 (by
      rwa [abs_div, abs_of_pos hη, div_lt_one hη])⟩
    exact ⟨t, Subtype.ext (by rw [Canon.coe_shrinkIoo, ht]; exact mul_div_cancel₀ _ hη.ne')⟩
  have habs : ∀ t : ℝ, (|(σ t : ℝ)| < η / 2 ↔ |t| < 1) ∧ (|(σ t : ℝ)| ≤ η / 2 ↔ |t| ≤ 1) :=
    fun t => by
      have h0 : 0 < 1 + |t| := by positivity
      rw [hσ, abs_mul, abs_of_pos hη, abs_div, abs_of_pos h0, ← mul_div_assoc,
        div_lt_iff₀ h0, div_le_iff₀ h0]
      constructor <;> constructor <;> intro h <;> nlinarith [abs_nonneg t]
  exact ⟨σ, hσo, hσ, hση, hinv, habs⟩

/-- Membership in the bands of a collar squashed along a band is read in the coordinate. -/
private theorem left_mem_band_iff {M : Type*} [TopologicalSpace M] {S B O : Set M}
    (X : Canon.Crossing S B O) (hSO : S ⊆ O) {η : ℝ} (hη : 0 < η) {σ : ℝ → Ioo (-1 : ℝ) 1}
    (hinv : ∀ a : Ioo (-1 : ℝ) 1, |(a : ℝ)| < η → ∃ t, σ t = a)
    (habs : ∀ t : ℝ, (|(σ t : ℝ)| < η / 2 ↔ |t| < 1) ∧ (|(σ t : ℝ)| ≤ η / 2 ↔ |t| ≤ 1))
    {c : S × ℝ → M} (hc : ∀ q, c q = X.left (⟨q.1, q.1.2, hSO q.1.2⟩, σ q.2))
    (x : (S ∩ O : Set M)) (a : Ioo (-1 : ℝ) 1) :
    (X.left (x, a) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ↔ |(a : ℝ)| < η / 2) ∧
      (X.left (x, a) ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ↔ |(a : ℝ)| ≤ η / 2) := by
  constructor <;> constructor
  · rintro ⟨⟨s, t⟩, ht, e⟩
    rw [hc] at e
    rw [← (show σ t = a from congrArg Prod.snd (X.isOpenEmbedding_left.injective e))]
    exact (habs t).1.2 (abs_lt.2 ht)
  · intro ha
    obtain ⟨t, rfl⟩ := hinv a (by linarith)
    exact ⟨(⟨x, x.2.1⟩, t), abs_lt.1 ((habs t).1.1 ha), hc _⟩
  · rintro ⟨⟨s, t⟩, ht, e⟩
    rw [hc] at e
    rw [← (show σ t = a from congrArg Prod.snd (X.isOpenEmbedding_left.injective e))]
    exact (habs t).2.2 (abs_le.2 ht)
  · intro ha
    obtain ⟨t, rfl⟩ := hinv a (by linarith)
    exact ⟨(⟨x, x.2.1⟩, t), abs_le.1 ((habs t).2.1 ha), hc _⟩

/-- **A vertical collar**: a thin collar of the first set along its band meets the second in lines,
and the band of the second keeps, near its middle, on either side of the thin band of the first. -/
theorem exists_verticalCollar {M : Type*} [TopologicalSpace M] [T2Space M] {S B O : Set M}
    (X : Canon.Crossing S B O) (hS : IsCompact S) (hB : IsCompact B) (hSO : S ⊆ O)
    (hBO : B ⊆ O) :
    ∃ (c : S × ℝ → M) (η : ℝ), 0 < η ∧ η ≤ 1 ∧ IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      range c ⊆ O ∧ IsVertical c B ∧
      (∀ (x : S) (t : ℝ) (a : Ioo (-1 : ℝ) 1), (a : ℝ) = η * (t / (1 + |t|)) →
        c (x, t) = X.left (⟨x, x.2, hSO x.2⟩, a)) ∧
      ∃ ε > 0, ∀ (y : (B ∩ O : Set M)) (b : Ioo (-1 : ℝ) 1), |(b : ℝ)| < ε →
        (X.right (y, b) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ↔
          (y : M) ∈ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ∧
        (X.right (y, b) ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ↔
          (y : M) ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
  classical
  have hSc : CompactSpace (S ∩ O : Set M) :=
    isCompact_iff_compactSpace.1 (by rwa [inter_eq_left.2 hSO])
  have hBc : CompactSpace (B ∩ O : Set M) :=
    isCompact_iff_compactSpace.1 (by rwa [inter_eq_left.2 hBO])
  set o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  -- near the middle the band of the first set meets the second over the common points
  have hmeet : ∀ (p : (S ∩ B ∩ O : Set M)) (a : Ioo (-1 : ℝ) 1),
      X.left (X.crossLeft (p, o), a) ∈ B := fun p a => by
    rw [X.left_crossLeft]
    exact (X.tube_mem_right p a o).2 rfl
  have hev := eventually_mem_of_left_mem X hB
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hη : 0 < min (r / 2) 1 := lt_min (half_pos hr) one_pos
  set η := min (r / 2) 1
  have hη1 : η ≤ 1 := min_le_right _ _
  have hthin : ∀ (x : (S ∩ O : Set M)) (a : Ioo (-1 : ℝ) 1), |(a : ℝ)| ≤ η →
      (X.left (x, a) ∈ B ↔ (x : M) ∈ B) := fun x a ha => by
    refine ⟨fun h => hball ?_ x h, fun h => ?_⟩
    · rw [Subtype.dist_eq, Real.dist_eq, sub_zero]
      linarith [min_le_left (r / 2) 1]
    · have hx : X.crossLeft (⟨x, ⟨x.2.1, h⟩, x.2.2⟩, o) = x := Subtype.ext (X.crossLeft_zero _)
      rw [← hx]
      exact hmeet _ a
  -- the collar
  obtain ⟨σ, hσo, hσ, hση, hinv, habs⟩ := exists_squash hη hη1
  let ι : S → (S ∩ O : Set M) := fun x => ⟨x, x.2, hSO x.2⟩
  have hι : IsOpenEmbedding ι :=
    (Homeomorph.setCongr (inter_eq_left.2 hSO).symm).isOpenEmbedding
  let c : S × ℝ → M := fun q => X.left (ι q.1, σ q.2)
  have hc : IsOpenEmbedding c := X.isOpenEmbedding_left.comp (hι.prodMap hσo)
  have hσ0 : σ 0 = o := Subtype.ext (by rw [hσ]; simp [o])
  have hleft : ∀ (x : S) (t : ℝ) (a : Ioo (-1 : ℝ) 1), (a : ℝ) = η * (t / (1 + |t|)) →
      c (x, t) = X.left (⟨x, x.2, hSO x.2⟩, a) := fun x t a ha =>
    congrArg (fun a => X.left (ι x, a)) (Subtype.ext ((hσ t).trans ha.symm))
  have hband := left_mem_band_iff X hSO hη hinv habs (c := c) fun _ => rfl
  -- the band of the second set
  have hSS : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hBand : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    rw [show {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 from
      Set.ext fun p => (and_iff_right trivial).symm]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  have hR : IsOpenEmbedding X.crossRight :=
    X.swap.isOpenEmbedding_crossLeft.comp ((Homeomorph.setCongr
      (by rw [inter_comm S B] : S ∩ B ∩ O = B ∩ S ∩ O)).prodCongr
        (Homeomorph.refl _)).isOpenEmbedding
  set N : Set (B ∩ O : Set M) :=
    X.crossRight '' (univ ×ˢ {a : Ioo (-1 : ℝ) 1 | |(a : ℝ)| < η})
  have hNo : IsOpen N :=
    hR.isOpenMap _ (isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const))
  have hev' : ∀ᶠ b : Ioo (-1 : ℝ) 1 in 𝓝 o, ∀ y ∈ Nᶜ,
      X.right (y, b) ∉ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    refine hNo.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    have hyb : (y : M) ∉ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
      rintro ⟨⟨s, t⟩, ht, e⟩
      have hsB : (s : M) ∈ B := (hthin (ι s) (σ t) (hση t)).1
        (show X.left (ι s, σ t) ∈ B from (show X.left (ι s, σ t) = (y : M) from e).symm ▸ y.2.1)
      refine hy ⟨(⟨s, ⟨s.2, hsB⟩, hSO s.2⟩, σ t), ⟨trivial, ?_⟩, Subtype.ext ?_⟩
      · exact lt_of_le_of_lt ((habs t).2.2 (abs_le.2 ht)) (half_lt_self hη)
      · rw [← e]
        show X.tube (_, σ t, o) = X.left (ι s, σ t)
        rw [show ι s = X.crossLeft (⟨(s : M), ⟨s.2, hsB⟩, hSO s.2⟩, o) from
          Subtype.ext (X.crossLeft_zero ⟨(s : M), ⟨s.2, hsB⟩, hSO s.2⟩).symm, X.left_crossLeft]
    exact (Continuous.tendsto' (f := fun z : Ioo (-1 : ℝ) 1 × (B ∩ O : Set M) =>
      X.right (z.2, z.1)) (X.isOpenEmbedding_right.continuous.comp (by fun_prop)) (o, y) _
      (X.right_zero y)).eventually (hBand.isOpen_compl.mem_nhds hyb)
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.1 hev'
  refine ⟨c, η, hη, hη1, hc, fun x => ?_, (range_comp_subset_range _ _).trans X.range_left,
    fun x t => hthin (ι x) (σ t) (hση t), hleft, ε, hε, fun y b hb => ?_⟩
  · show X.left (ι x, σ 0) = x
    rw [hσ0]
    exact X.left_zero (ι x)
  by_cases hy : y ∈ N
  · obtain ⟨⟨p, a⟩, -, rfl⟩ := hy
    have e1 : X.right (X.crossRight (p, a), b) = X.left (X.crossLeft (p, b), a) := by
      rw [X.right_crossRight, X.left_crossLeft]
    have e2 : (X.crossRight (p, a) : M) = X.left (X.crossLeft (p, o), a) := by
      rw [X.left_crossLeft]
      rfl
    rw [e1, e2, (hband _ a).1, (hband _ a).1, (hband _ a).2, (hband _ a).2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h1 := hεball (y := b) (by rwa [Subtype.dist_eq, Real.dist_eq, sub_zero]) y hy
    have h0 : (y : M) ∉ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
      have h := hεball (y := o) (by rwa [dist_self]) y hy
      rwa [X.right_zero] at h
    have hsub : c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ⊆ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
      image_mono fun p hp => Ioo_subset_Icc_self hp
    exact ⟨iff_of_false (fun h => h1 (hsub h)) (fun h => h0 (hsub h)), iff_of_false h1 h0⟩

end NormalSurfaces.TorusUniqueness

end

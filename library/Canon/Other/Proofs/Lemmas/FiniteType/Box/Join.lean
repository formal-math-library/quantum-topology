import Canon.Other.Proofs.Lemmas.Analysis.SegmentSqueeze
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Separation
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.SideBySide
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.Link.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Link.DiscTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Joining two boxes into one

In a connected manifold two disjoint boxes that meet a link in straight strands are joined, along
a path that avoids the link, into one box: putting strands into either half of it gives, up to
isotopy, the same as putting them into the old box.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {c b m₁ m₂ : ℕ} {d₁ d₂ : V → M} {L : ProperLink J M c b} {o : ManifoldOrientation J M}

omit [T2Space M] in
/-- A translated positive embedding is positive. -/
lemma isPositiveEmbedding_comp_add {φ : V → M} (hφ : Skein.IsPositiveEmbedding o φ) (u : V) :
    Skein.IsPositiveEmbedding o fun v => φ (v + u) := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (hφ.2.1.comp (contDiff_id.add contDiff_const).contMDiff)
    (hφ.1.injective.comp (add_left_injective u))
    (hφ.isOrientationPreserving.comp (g := φ) (f := fun v => v + u) (fun x => ?_)
      (hφ.2.1.mdifferentiable (by simp))
      ((contDiff_id.add contDiff_const).contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv,
    fderiv_add_const, fderiv_fun_id]
  simp

/-- The points of the middle line at the given first coordinate. -/
private def mid (x : ℝ) : V := !₂[x, 0, 1 / 2]

private lemma contDiff_mid : ContDiff ℝ ∞ mid := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [mid] <;> fun_prop

omit [IsManifold J ∞ M] [T2Space M] in
/-- A curve along the middle line of a box with a closed interval as range. -/
private lemma exists_segmentCurve {d : V → M} (hd : ContMDiff (𝓡 3) J ∞ d) {l u : ℝ} (hlu : l ≤ u) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) J ∞ γ ∧ range γ = (d ∘ mid) '' Icc l u := by
  refine ⟨fun t => d (mid (l + (u - l) * ((Real.sin t + 1) / 2))),
    hd.comp (contDiff_mid.comp (contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_sin.add contDiff_const).div_const 2)))).contMDiff, ?_⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨by nlinarith [Real.neg_one_le_sin t], by nlinarith [Real.sin_le_one t]⟩, rfl⟩
    · rintro ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
      obtain ⟨t, ht⟩ : 2 * ((s - l) / (u - l)) - 1 ∈ range Real.sin := by
        rcases hlu.eq_or_lt with rfl | h
        · simp [Real.range_sin]
        · rw [Real.range_sin, mem_Icc]
          constructor
          · have : 0 ≤ (s - l) / (u - l) := div_nonneg (by linarith) (by linarith)
            linarith
          · have : (s - l) / (u - l) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
            linarith
      refine ⟨t, congrArg d (congrArg mid ?_)⟩
      rw [ht]
      rcases hlu.eq_or_lt with rfl | h
      · simp; linarith
      · field_simp
        ring

/-- Straight strands sit at the integers: a point of the middle line of the box elsewhere is off
the link. -/
private lemma notMem_image_of_gap {m : ℕ} {d : V → M} (k : SeesBraidIn d ([] : BraidWord m) L)
    {v : V} (hv : v ∈ box m) (hgap : ∀ p : Fin m, v 0 ≠ (p : ℝ) + 1) : d v ∉ L.image := by
  intro hL
  obtain ⟨y, hy, hye⟩ := k.inter_box.subset ⟨hL, mem_image_of_mem d hv⟩
  obtain ⟨p, z, -, rfl⟩ := mem_iUnion.1 hy
  refine hgap p ?_
  rw [← k.isOpenEmbedding.injective hye]
  simp [strand_nil]

/-- In a connected manifold a motion that keeps the link and the two middle segments carries the
germ of one box beside its strands onto that of the other. -/
private lemma exists_junction [ConnectedSpace M] (he₁ : Skein.IsPositiveEmbedding o d₁)
    (he₂ : Skein.IsPositiveEmbedding o d₂) (k₁ : SeesBraidIn d₁ ([] : BraidWord m₁) L)
    (k₂ : SeesBraidIn d₂ ([] : BraidWord m₂) L) (hdis : Disjoint (d₁ '' box m₁) (d₂ '' box m₂)) :
    ∃ (T : LinkMotion J M) (r : ℝ) (K : Set M), r ∈ Ioo (0 : ℝ) (1 / 4) ∧ IsCompact K ∧
      (∀ x, x ∉ K → T.toFun 1 x = x) ∧ (∀ x ∈ L.image, x ∉ K) ∧
      (∀ x ∈ Icc (0 : ℝ) ((m₂ : ℝ) + 1 / 4), d₂ (mid x) ∉ K) ∧
      (∀ x ∈ Icc (3 / 4 : ℝ) ((m₁ : ℝ) + 1), d₁ (mid x) ∉ K) ∧
      ∀ u ∈ Metric.ball (0 : V) r,
        T.toFun 1 (d₂ (u + mid (m₂ + 1 / 2))) = d₁ (u + mid (1 / 2)) := by
  obtain ⟨γ₂, hγ₂, hr₂⟩ := exists_segmentCurve (J := J) he₂.2.1
    (show (0 : ℝ) ≤ (m₂ : ℝ) + 1 / 4 by positivity)
  obtain ⟨γ₁, hγ₁, hr₁⟩ := exists_segmentCurve (J := J) he₁.2.1
    (show (3 / 4 : ℝ) ≤ (m₁ : ℝ) + 1 by linarith [(Nat.cast_nonneg m₁ : (0 : ℝ) ≤ m₁)])
  set γ : Bool → ℝ → M := fun i => bif i then γ₂ else γ₁
  have hrange : (⋃ i, range (γ i)) = (d₂ ∘ mid) '' Icc 0 ((m₂ : ℝ) + 1 / 4) ∪
      (d₁ ∘ mid) '' Icc (3 / 4) ((m₁ : ℝ) + 1) := by
    rw [union_eq_iUnion]
    exact iUnion_congr fun i => by cases i <;> simp [γ, hr₁, hr₂]
  set S : Set M := L.image ∪ ⋃ i, range (γ i)
  have hSc : IsClosed S := by
    have hL : IsClosed L.image := by
      obtain ⟨hcs, hcp, -, -, has, -⟩ := L.isProperLinkFamily.toIsProperImmersionFamily
      exact (isClosed_iUnion_of_finite fun i => (Periodic.compact_of_continuous (hcp i) one_ne_zero
        (hcs i).continuous).isClosed).union (isClosed_iUnion_of_finite fun i =>
          (isCompact_Icc.image_of_continuousOn (has i).continuousOn).isClosed)
    rw [show S = L.image ∪ _ from congrArg (L.image ∪ ·) hrange]
    exact hL.union (((isCompact_Icc.image
      (he₂.2.1.continuous.comp contDiff_mid.continuous)).union (isCompact_Icc.image
      (he₁.2.1.continuous.comp contDiff_mid.continuous))).isClosed)
  set Ω := J.interior M \ S
  have hΩ : IsOpen Ω := (J.isOpen_interior (n := ∞) (by simp)).inter hSc.isOpen_compl
  have hm₁ : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
  have hm₂ : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
  have hbox : ∀ {m : ℕ} {x : ℝ}, x ∈ Icc (0 : ℝ) ((m : ℝ) + 1) → mid x ∈ box m := fun hx =>
    ⟨by simpa [mid] using hx, by simp [mid], by simp [mid]; norm_num⟩
  have hsep : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) ((m₁ : ℝ) + 1) → y ∈ Icc (0 : ℝ) ((m₂ : ℝ) + 1) →
      d₁ (mid x) ≠ d₂ (mid y) := fun hx hy h =>
    hdis.le_bot ⟨mem_image_of_mem d₁ (hbox hx), h ▸ mem_image_of_mem d₂ (hbox hy)⟩
  have hφ : d₂ (0 + mid (m₂ + 1 / 2)) ∈ Ω := by
    rw [zero_add]
    refine ⟨k₂.isInteriorPoint _, ?_⟩
    rintro (h | h)
    · refine notMem_image_of_gap k₂ (hbox ⟨by positivity, by linarith⟩) (fun p hp => ?_) h
      simp [mid] at hp
      have : ((p : ℕ) : ℝ) + 1 ≤ m₂ := by exact_mod_cast p.isLt
      linarith
    · rw [hrange] at h
      rcases h with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
      · have := congrArg (fun v : V => v 0) (k₂.isOpenEmbedding.injective he)
        simp [mid] at this
        linarith [hx.2]
      · exact hsep ⟨by linarith [hx.1], hx.2⟩ ⟨by positivity, by linarith⟩ he
  have hψ : d₁ (0 + mid (1 / 2)) ∈ Ω := by
    rw [zero_add]
    refine ⟨k₁.isInteriorPoint _, ?_⟩
    rintro (h | h)
    · refine notMem_image_of_gap k₁ (hbox ⟨by norm_num, by linarith⟩) (fun p hp => ?_) h
      simp [mid] at hp
      linarith [(Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ ((p : ℕ) : ℝ))]
    · rw [hrange] at h
      rcases h with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
      · exact hsep ⟨by norm_num, by linarith⟩ ⟨hx.1, by linarith [hx.2]⟩ he.symm
      · have := congrArg (fun v : V => v 0) (k₁.isOpenEmbedding.injective he)
        simp [mid] at this
        linarith [hx.1]
  obtain ⟨T, r, hr, ⟨K, hKΩ, hKc, hK⟩, hT⟩ := exists_motion_germ
    (isPositiveEmbedding_comp_add he₂ (mid (m₂ + 1 / 2)))
    (isPositiveEmbedding_comp_add he₁ (mid (1 / 2))) hΩ
    (L.isPreconnected_interior_diff finrank_euclideanSpace_fin (γ := γ)
      (fun i => by cases i <;> assumption) fun i => by
      have hc : ∀ {d : V → M} {l u : ℝ}, ContMDiff (𝓡 3) J ∞ d →
          IsClosed ((d ∘ mid) '' Icc l u) := fun hd =>
        (isCompact_Icc.image (hd.continuous.comp contDiff_mid.continuous)).isClosed
      cases i <;> simp only [γ, cond_true, cond_false, hr₁, hr₂]
      exacts [hc he₁.2.1, hc he₂.2.1])
    (fun x hx => hx.1) hφ hψ
  refine ⟨T, min r (1 / 8), K, ⟨lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    hKc, hK 1, fun x hx hxK => (hKΩ hxK).2 (Or.inl hx), fun x hx hxK => (hKΩ hxK).2 (Or.inr ?_),
    fun x hx hxK => (hKΩ hxK).2 (Or.inr ?_),
    fun u hu => hT u (Metric.ball_subset_ball (min_le_left _ _) hu)⟩
  all_goals rw [hrange]
  exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩]

/-- A bent middle line of the first box avoids the moved middle line of the second. -/
private lemma exists_bend_avoiding (k₁ : SeesBraidIn d₁ ([] : BraidWord m₁) L) {Lm : V → M}
    (hLm : ContMDiff (𝓡 3) J ∞ Lm) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ∃ q₁ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ∃ q₂ ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      ∀ s x, β x ≠ 0 → Lm (mid s) ≠ d₁ (thinMap (fun t => q₁ * β t) (fun t => q₂ * β t) 1 (mid x))
          :=
  by
  set ι : M → V := invFun d₁
  set S : Set ℝ := {s | Lm (mid s) ∈ range d₁ ∧ β (ι (Lm (mid s)) 0) ≠ 0}
  set g : ℝ → ℝ × ℝ := fun s => (ι (Lm (mid s)) 1 / β (ι (Lm (mid s)) 0),
    (ι (Lm (mid s)) 2 - 1 / 2) / β (ι (Lm (mid s)) 0))
  have hg : ∀ s ∈ S, ContDiffAt ℝ 1 g s := fun s hs => by
    obtain ⟨v, hv⟩ := hs.1
    have hi : ContMDiffAt J (𝓡 3) ∞ ι (Lm (mid s)) := hv ▸ k₁.contMDiffAt_invFun v
    have hιs : ContDiffAt ℝ ∞ (fun s => ι (Lm (mid s))) s :=
      contMDiffAt_iff_contDiffAt.1 (hi.comp s ((hLm.comp contDiff_mid.contMDiff) s))
    have hk : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun s => ι (Lm (mid s)) j) s := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp s hιs
    have hb := hβ.contDiffAt.comp s (hk 0)
    exact (((hk 1).div hb hs.2).prodMk (((hk 2).sub contDiffAt_const).div hb hs.2)).of_le (by simp)
  have hd : Dense (g '' S)ᶜ := dense_compl_of_dimH_lt_finrank
    ((dimH_image_le_of_contDiffAt hg).trans_lt (by simp))
  obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hnot⟩ := hd.inter_open_nonempty
    (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) (isOpen_Ioo.prod isOpen_Ioo)
    ⟨(0, 0), by norm_num⟩
  refine ⟨q₁, hq₁, q₂, hq₂, fun s x hx he => hnot ?_⟩
  have hι : ι (Lm (mid s)) = thinMap (fun t => q₁ * β t) (fun t => q₂ * β t) 1 (mid x) := by
    rw [he]
    exact leftInverse_invFun k₁.isOpenEmbedding.injective _
  refine ⟨s, ⟨⟨_, he.symm⟩, ?_⟩, ?_⟩
  · rw [hι]; simpa [thinMap, mid] using hx
  · simp only [g, hι]
    simp [thinMap, mid, hx]

/-- The squeeze of space onto a thin tube around a segment of the middle line. -/
private lemma exists_tubeMap {T μ : ℝ} (hT : 0 < T) (hμ : 0 < μ) :
    ∃ S : V → V, Skein.IsPositiveEmbedding (standardOrientation 3) S ∧
      (∀ v, S v 0 ∈ Ioo (-μ) (T + μ) ∧ |S v 1| < 3 ∧ |S v 2| < 3) ∧
      ∀ v, v 0 ∈ Icc 0 T → |v 1| ≤ 1 → |v 2| ≤ 1 → S v = v := by
  obtain ⟨h, hh, hh', hid, hrange⟩ := exists_segment_squeeze hT hμ
  set A : ℝ → ℝ := fun t => T / 2 + T / 2 * t
  set A' : ℝ → ℝ := fun t => 2 / T * t - 1
  have hA : ContDiff ℝ ∞ A := by fun_prop
  have hA' : ContDiff ℝ ∞ A' := by fun_prop
  have hAd : ∀ t, deriv A t = T / 2 := fun t =>
    ((((hasDerivAt_id t).const_mul (T / 2)).const_add (T / 2)).deriv).trans (mul_one _)
  have hA'd : ∀ t, deriv A' t = 2 / T := fun t =>
    ((((hasDerivAt_id t).const_mul (2 / T)).sub_const 1).deriv).trans (mul_one _)
  have hpos : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ t, 0 < deriv f t) →
      ∀ {φ : V → V}, Skein.IsPositiveEmbedding (standardOrientation 3) φ →
      Skein.IsPositiveEmbedding (standardOrientation 3) (coordMap f id ∘ φ) := by
    intro f hf hf' φ hφ
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving
      ((contDiff_coordMap hf contDiff_id).contMDiff.comp hφ.2.1)
      ((coordMap_injective (strictMono_of_deriv_pos hf').injective injective_id).comp
          hφ.1.injective)
      ((isOrientationPreserving_coordMap hf contDiff_id fun x => ?_).comp hφ.isOrientationPreserving
        ((contDiff_coordMap hf contDiff_id).contMDiff.mdifferentiable (by simp))
        (hφ.2.1.mdifferentiable (by simp)))
    simpa using hf' (x 0)
  have hbox : Skein.IsPositiveEmbedding (standardOrientation 3) (Skein.boxMap 1 1) := by
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving
      (Skein.contDiff_boxMap 1 1).contMDiff
      (Skein.injective_boxMap one_ne_zero one_ne_zero) fun p => ?_
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((Skein.contDiff_boxMap 1 1).contMDiff y).of_le (by simp))
      (fun y _ => ?_) (mem_univ 0) (Skein.preservesOrientationAt_boxMap one_ne_zero one_pos)
      (mem_univ p)
    rw [Skein.Closure.differential_eq_fderiv]
    exact Skein.bijective_fderiv_boxMap one_ne_zero one_ne_zero y
  refine ⟨coordMap h id ∘ coordMap A id ∘ Skein.boxMap 1 1 ∘ coordMap A' id, ?_, fun v => ?_,
    fun v h₀ h₁ h₂ => ?_⟩
  · refine hpos hh hh' (hpos hA (fun t => by rw [hAd]; positivity) ?_)
    exact Skein.isPositiveEmbedding_of_isOrientationPreserving
      ((Skein.contDiff_boxMap 1 1).contMDiff.comp (contDiff_coordMap hA' contDiff_id).contMDiff)
      (hbox.1.injective.comp (coordMap_injective
        (strictMono_of_deriv_pos fun t => by rw [hA'd]; positivity).injective injective_id))
      (hbox.isOrientationPreserving.comp (isOrientationPreserving_coordMap hA' contDiff_id
          fun x => by simp [hA'd]; positivity)
        ((Skein.contDiff_boxMap 1 1).contMDiff.mdifferentiable (by simp))
        ((contDiff_coordMap hA' contDiff_id).contMDiff.mdifferentiable (by simp)))
  · obtain ⟨b₀, b₁, b₂⟩ := Skein.abs_boxMap_lt one_ne_zero one_ne_zero (coordMap A' id v)
    simp only [abs_one, mul_one] at b₀ b₁ b₂
    rw [abs_lt] at b₀
    refine ⟨?_, by simpa [coordMap] using b₁, by simpa [coordMap] using b₂⟩
    have := hrange (A (Skein.boxMap 1 1 (coordMap A' id v) 0))
      (by simp only [A]; constructor <;> nlinarith)
    simpa [coordMap] using this
  · have hA'v : |A' (v 0)| ≤ 1 := by
      have h1 : 0 ≤ 2 / T * v 0 := mul_nonneg (by positivity) h₀.1
      have h2 : 2 / T * v 0 ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hT]; linarith [h₀.2]
      rw [abs_le]
      simp only [A']
      constructor <;> linarith
    have hAA : A (A' (v 0)) = v 0 := by simp only [A, A']; field_simp; ring
    ext j
    fin_cases j <;> simp [coordMap, Skein.boxMap, Skein.Torus.squash_eq_self, hA'v, h₁, h₂, hAA, hid
        _ h₀]

/-- The chart of the joined box: on its two halves it is the two old charts, made thin, and
between them it misses the link. -/
private lemma exists_joined_chart [ConnectedSpace M] (he₁ : Skein.IsPositiveEmbedding o d₁)
    (he₂ : Skein.IsPositiveEmbedding o d₂) (k₁ : SeesBraidIn d₁ ([] : BraidWord m₁) L)
    (k₂ : SeesBraidIn d₂ ([] : BraidWord m₂) L) (hdis : Disjoint (d₁ '' box m₁) (d₂ '' box m₂)) :
    ∃ (E : V → M) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 2) ∧ Skein.IsPositiveEmbedding o E ∧
      (∀ v ∈ box (m₂ + m₁), v 0 ≤ (m₂ : ℝ) + 1 / 4 →
        E v = d₂ (thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε v)) ∧
      (∀ v ∈ box (m₂ + m₁), (m₂ : ℝ) + 3 / 4 ≤ v 0 →
        E v = d₁ (thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε (v + !₂[-(m₂ : ℝ), 0, 0]))) ∧
      ∀ v ∈ box (m₂ + m₁), (m₂ : ℝ) + 1 / 4 ≤ v 0 → v 0 ≤ (m₂ : ℝ) + 3 / 4 →
        E v ∉ L.image := by
  classical
  obtain ⟨T, r, K, hr, hKc, hfix, hKL, hK₂, hK₁, hgerm⟩ := exists_junction he₁ he₂ k₁ k₂ hdis
  have hm₁ : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
  have hm₂ : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
  have hTinj : Injective (T.toFun 1) := LeftInverse.injective (T.left_inv 1)
  -- the bend
  set β : ℝ → ℝ := fun t => expNegInvGlue (t - (1 / 2 + r / 2)) * expNegInvGlue (3 / 4 - t)
  have hβs : ContDiff ℝ ∞ β := (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hβ0 : ∀ t, t ≤ 1 / 2 + r / 2 ∨ 3 / 4 ≤ t → β t = 0 := fun t ht => by
    simp only [β]
    rcases ht with ht | ht
    · rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]
    · rw [expNegInvGlue.zero_of_nonpos (show 3 / 4 - t ≤ 0 by linarith), mul_zero]
  have hβpos : ∀ t, 1 / 2 + r / 2 < t → t < 3 / 4 → β t ≠ 0 := fun t h h' =>
    mul_ne_zero (expNegInvGlue.pos_of_pos (by linarith)).ne'
      (expNegInvGlue.pos_of_pos (by linarith)).ne'
  have hβI : ∀ t, |β t| ≤ 1 := fun t => by
    have h1 : ∀ u, expNegInvGlue u ≤ 1 := fun u => by
      unfold expNegInvGlue
      split
      · exact zero_le_one
      · exact Real.exp_le_one_iff.2 (by have := not_le.1 ‹_›; simp; positivity)
    rw [abs_of_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))]
    exact mul_le_one₀ (h1 _) (expNegInvGlue.nonneg _) (h1 _)
  set Lm : V → M := T.toFun 1 ∘ d₂
  have hLm : Skein.IsPositiveEmbedding o Lm := he₂.comp_motion T 1
  obtain ⟨q₁, hq₁, q₂, hq₂, havoid⟩ := exists_bend_avoiding k₁ hLm.2.1 hβs
  have hf₁ : ContDiff ℝ ∞ fun t => q₁ * β t := contDiff_const.mul hβs
  have hf₂ : ContDiff ℝ ∞ fun t => q₂ * β t := contDiff_const.mul hβs
  set Sh : V → V := thinMap (fun t => q₁ * β t) (fun t => q₂ * β t) 1
  have hSh : ∀ v : V, β (v 0) = 0 → Sh v = v := fun v hv => by
    ext j
    fin_cases j <;> simp [Sh, thinMap, hv]
  set back : V := !₂[-(m₂ : ℝ), 0, 0]
  set Rm : V → M := fun v => d₁ (Sh (v + back))
  have hRm : Skein.IsPositiveEmbedding o Rm :=
    isPositiveEmbedding_comp_add (isPositiveEmbedding_comp_thinMap he₁ hf₁ hf₂ one_ne_zero) back
  set w : ℝ := (m₂ : ℝ) + 1 / 2 with hw
  set F : V → M := fun v => if v 0 ≤ w then Lm v else Rm v with hF
  -- the two maps agree near the junction
  have hagree : ∀ v ∈ Metric.ball (mid w) (r / 2), Rm v = Lm v := fun v hv => by
    have hu : v - mid w ∈ Metric.ball (0 : V) r := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact lt_of_lt_of_le (Metric.mem_ball.1 hv) (by linarith [hr.1])
    have h := hgerm _ hu
    rw [sub_add_cancel] at h
    have hb : v + back = v - mid w + mid (1 / 2) := by
      ext j
      fin_cases j <;> simp [back, mid, hw]
      ring
    have hx : v 0 + -(m₂ : ℝ) ≤ 1 / 2 + r / 2 := by
      have := (abs_le.1 ((PiLp.norm_apply_le (v - mid w) (0 : Fin 3)).trans
        (mem_ball_zero_iff.1 hu).le)).2
      have h2 := (abs_lt.1 ((PiLp.norm_apply_le (v - mid w) (0 : Fin 3)).trans_lt
        (dist_eq_norm v (mid w) ▸ Metric.mem_ball.1 hv))).2
      simp [mid, hw] at h2
      linarith
    show d₁ (Sh (v + back)) = T.toFun 1 (d₂ v)
    rw [hSh _ (hβ0 _ (Or.inl (by simpa [back] using hx))), hb, h]
  set O : Set V := {v | v 0 ≠ w} ∪ Metric.ball (mid w) (r / 2)
  have hO : IsOpen O :=
    (isOpen_ne_fun (f := fun v : V => v 0) (by fun_prop) continuous_const).union Metric.isOpen_ball
  have hloc : ∀ v ∈ O, ∃ G : V → M, Skein.IsPositiveEmbedding o G ∧ F =ᶠ[𝓝 v] G := by
    rintro v (hv | hv)
    · rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact ⟨Lm, hLm, ((isOpen_lt (f := fun v : V => v 0) (g := fun _ => w) (by fun_prop)
          continuous_const).eventually_mem hlt).mono fun u hu => if_pos (le_of_lt hu)⟩
      · exact ⟨Rm, hRm, ((isOpen_lt (f := fun _ => w) (g := fun v : V => v 0) continuous_const
          (by fun_prop)).eventually_mem hgt).mono fun u hu => if_neg (not_le.2 hu)⟩
    · refine ⟨Lm, hLm, (Metric.isOpen_ball.eventually_mem hv).mono fun u hu => ?_⟩
      simp only [hF]
      split_ifs
      · rfl
      · exact hagree u hu
  have hFs : ContMDiffOn (𝓡 3) J ∞ F O := fun v hv => by
    obtain ⟨G, hG, he⟩ := hloc v hv
    exact ((hG.2.1 v).congr_of_eventuallyEq he).contMDiffWithinAt
  -- the segment
  set Tl : ℝ := (m₂ : ℝ) + m₁ + 1 with hTl
  have hbox : ∀ {m : ℕ} {x : ℝ}, x ∈ Icc (0 : ℝ) ((m : ℝ) + 1) → mid x ∈ box m := fun hx =>
    ⟨by simpa [mid] using hx, by simp [mid], by simp [mid]; norm_num⟩
  have hmidO : ∀ x, mid x ∈ O := fun x => by
    by_cases hx : x = w
    · exact Or.inr (by rw [hx]; exact Metric.mem_ball_self (by linarith [hr.1]))
    · exact Or.inl (by simpa [mid] using hx)
  have hShbox : ∀ x ∈ Icc (0 : ℝ) ((m₁ : ℝ) + 1), Sh (mid x) ∈ box m₁ := fun x hx => by
    have hb := abs_le.1 (hβI x)
    refine ⟨by simpa [Sh, thinMap, mid] using hx, ?_, ?_⟩ <;> simp [Sh, thinMap, mid] <;>
      constructor <;> nlinarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2]
  have hback : ∀ x, mid x + back = mid (x - m₂) := fun x => by
    ext j
    fin_cases j <;> simp [back, mid]
    ring
  have hcross : ∀ x ∈ Icc (0 : ℝ) w, ∀ y ∈ Ioc w Tl, Lm (mid x) ≠ Rm (mid y) := by
    intro x hx y hy he
    simp only [Rm, hback] at he
    set y' := y - m₂ with hy'
    have hy'I : y' ∈ Ioc (1 / 2 : ℝ) ((m₁ : ℝ) + 1) := by
      constructor <;> simp only [hy', hTl, hw] at * <;> linarith [hy.1, hy.2]
    rcases le_or_gt y' (1 / 2 + r / 2) with hle | hgt
    · rw [hSh _ (by simpa [mid] using hβ0 y' (Or.inl hle))] at he
      have hu : mid y' - mid (1 / 2) ∈ Metric.ball (0 : V) r := by
        have heq : mid y' - mid (1 / 2) = (y' - 1 / 2) • (EuclideanSpace.single 0 1 : V) := by
          ext j
          fin_cases j <;> simp [mid]
        rw [mem_ball_zero_iff, heq, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one,
          mul_one, abs_of_pos (by linarith [hy'I.1])]
        linarith [hr.1]
      have h := hgerm _ hu
      rw [sub_add_cancel, ← he] at h
      have := congrArg (fun v : V => v 0) (k₂.isOpenEmbedding.injective (hTinj h))
      simp [mid] at this
      linarith [hx.2, hy'I.1]
    rcases lt_or_ge y' (3 / 4) with hlt | hge
    · exact havoid x y' (hβpos y' hgt hlt) he
    · rw [hSh _ (by simpa [mid] using hβ0 y' (Or.inr hge))] at he
      refine hdis.le_bot ⟨mem_image_of_mem d₁ (hbox ⟨by linarith, hy'I.2⟩), ?_⟩
      have h := hfix _ (hK₁ y' ⟨hge, hy'I.2⟩)
      rw [← he] at h
      exact ⟨mid x, hbox ⟨hx.1, by linarith [hx.2]⟩, (hTinj h).symm.trans he⟩
  have hinj : InjOn F (mid '' Icc 0 Tl) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have hFm : ∀ x, F (mid x) = if x ≤ w then Lm (mid x) else Rm (mid x) := fun x => by
      have h0 : mid x 0 = x := by simp [mid]
      simp only [hF, h0]
    rw [hFm, hFm] at he
    rcases le_or_gt x w with hxw | hxw <;> rcases le_or_gt y w with hyw | hyw
    · rw [if_pos hxw, if_pos hyw] at he
      exact hLm.1.injective he
    · rw [if_pos hxw, if_neg (not_le.2 hyw)] at he
      exact absurd he (hcross x ⟨hx.1, hxw⟩ y ⟨hyw, hy.2⟩)
    · rw [if_neg (not_le.2 hxw), if_pos hyw] at he
      exact absurd he.symm (hcross y ⟨hy.1, hyw⟩ x ⟨hxw, hx.2⟩)
    · rw [if_neg (not_le.2 hxw), if_neg (not_le.2 hyw)] at he
      exact hRm.1.injective he
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨W, hWo, hW₀, hWO, hWinj, hWor⟩ :=
    exists_isOpen_injOn_preservesOrientationAt (o := standardOrientation 3) (o' := o)
      (isCompact_Icc.image contDiff_mid.continuous) hO (fun v ⟨x, _, hx⟩ => hx ▸ hmidO x)
      (hFs.of_le (by simp)) hinj fun v ⟨x, _, hx⟩ => by
        obtain ⟨G, hG, he⟩ := hloc v (hx ▸ hmidO x)
        exact PreservesOrientationAt.congr (hG.isOrientationPreserving v) he
  obtain ⟨δ, hδ, hδW⟩ :=
    (isCompact_Icc.image contDiff_mid.continuous).exists_cthickening_subset_open hWo hW₀
  -- small thickness
  set Q : ℝ → V → V := fun ε v => thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε v with hQ
  have hQc : Continuous (uncurry Q) := by
    simp only [hQ, thinMap]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  have hQ0 : ∀ v, Q 0 v = mid (v 0) := fun v => by
    ext j
    fin_cases j <;> simp [hQ, thinMap, mid]
  set N := m₂ + m₁
  have hN : (N : ℝ) + 1 = Tl := by simp [N, hTl]
  set B₂ : Set V := box N ∩ {v | v 0 ≤ (m₂ : ℝ) + 1 / 4}
  set B₀ : Set V := box N ∩ {v | (m₂ : ℝ) + 1 / 4 ≤ v 0 ∧ v 0 ≤ (m₂ : ℝ) + 3 / 4}
  have hcp : ∀ {s : Set V}, IsClosed s → IsCompact (box N ∩ s) := fun hs =>
    (isCompact_box N).inter_right hs
  have ev₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ B₂, d₂ (Q ε v) ∉ K := by
    refine (hcp (isClosed_le (by fun_prop) continuous_const)).eventually_forall_of_forall_eventually
      (P := fun ε v => d₂ (Q ε v) ∉ K) fun v hv => ?_
    refine ((he₂.1.continuous.comp hQc).continuousAt).eventually_mem
      (hKc.isClosed.isOpen_compl.mem_nhds ?_)
    show d₂ (Q 0 v) ∉ K
    rw [hQ0]
    exact hK₂ _ ⟨hv.1.1.1, hv.2⟩
  have ev₀ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ B₀, F (Q ε v) ∉ L.image := by
    refine (hcp ((isClosed_le (f := fun _ : V => (m₂ : ℝ) + 1 / 4) (g := fun v : V => v 0)
      continuous_const (by fun_prop)).inter (isClosed_le (f := fun v : V => v 0)
      (g := fun _ : V => (m₂ : ℝ) + 3 / 4) (by fun_prop)
        continuous_const))).eventually_forall_of_forall_eventually
      (P := fun ε v => F (Q ε v) ∉ L.image) fun v hv => ?_
    have hcF : ContinuousAt (fun q : ℝ × V => F (Q q.1 q.2)) (0, v) :=
      ContinuousAt.comp (f := uncurry Q) (g := F)
        ((hFs.continuousOn).continuousAt (hO.mem_nhds (show Q 0 v ∈ O from hQ0 v ▸ hmidO _)))
        hQc.continuousAt
    have hLc : IsClosed L.image := by
      obtain ⟨hcs, hcper, -, -, has, -⟩ := L.isProperLinkFamily.toIsProperImmersionFamily
      exact (isClosed_iUnion_of_finite fun i => (Periodic.compact_of_continuous (hcper i)
        one_ne_zero (hcs i).continuous).isClosed).union (isClosed_iUnion_of_finite fun i =>
          (isCompact_Icc.image_of_continuousOn (has i).continuousOn).isClosed)
    refine hcF.eventually_mem (hLc.isOpen_compl.mem_nhds ?_)
    show F (Q 0 v) ∉ L.image
    rw [hQ0]
    set x := v 0
    obtain ⟨h₁, h₂⟩ : (m₂ : ℝ) + 1 / 4 ≤ x ∧ x ≤ (m₂ : ℝ) + 3 / 4 := hv.2
    by_cases hxw : x ≤ w
    · rw [show F (mid x) = Lm (mid x) from if_pos (by simpa [mid] using hxw)]
      intro hL
      have : T.toFun 1 (d₂ (mid x)) = T.toFun 1 (Lm (mid x)) := (hfix _ (hKL _ hL)).symm
      rw [← hTinj this] at hL
      refine notMem_image_of_gap k₂ (hbox ⟨by linarith, by linarith⟩) (fun p hp => ?_) hL
      simp [mid] at hp
      have : ((p : ℕ) : ℝ) + 1 ≤ m₂ := by exact_mod_cast p.isLt
      linarith
    · rw [show F (mid x) = Rm (mid x) from if_neg (by simpa [mid] using hxw)]
      have hxI : x - m₂ ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
        constructor <;> simp only [hw] at * <;> linarith
      refine notMem_image_of_gap k₁ (v := Sh (mid x + back)) ?_ (fun p hp => ?_)
      · rw [hback]; exact hShbox _ ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      · simp [Sh, thinMap, mid, back] at hp
        linarith [(Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ ((p : ℕ) : ℝ)), hxI.2]
  obtain ⟨ε, ⟨⟨hε₂, hε₀⟩, hεδ⟩, hε⟩ := ((((ev₂.and ev₀).and (eventually_le_nhds
    (show (0 : ℝ) < min (1 / 2) (δ / 20) by positivity))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε1 : ε ≤ 1 / 2 := hεδ.trans (min_le_left _ _)
  -- the box
  obtain ⟨S, hS, hSr, hSid⟩ := exists_tubeMap (T := Tl) (μ := δ / 2) (by positivity) (by positivity)
  set Λ : V → V := thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε ∘ S
  have hΛW : ∀ v, Λ v ∈ W := fun v => hδW (by
    obtain ⟨h₀, h₁, h₂⟩ := hSr v
    rw [abs_lt] at h₁ h₂
    set x := max 0 (min Tl (S v 0))
    refine Metric.mem_cthickening_of_dist_le _ (mid x) δ _
      (mem_image_of_mem _ ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩) ?_
    have e0 : |S v 0 - x| ≤ δ / 2 := by
      rw [abs_le]
      simp only [x]
      rcases max_cases 0 (min Tl (S v 0)) with ⟨e, _⟩ | ⟨e, _⟩ <;>
        rcases min_cases Tl (S v 0) with ⟨e', _⟩ | ⟨e', _⟩ <;> constructor <;>
        linarith [h₀.1, h₀.2]
    have hεd : ε ≤ δ / 20 := hεδ.trans (min_le_right _ _)
    have e1 : |ε * S v 1| ≤ δ / 6 := by
      rw [abs_le]; constructor <;> nlinarith [hε]
    have e2 : |(1 - ε) / 2 + ε * S v 2 - 1 / 2| ≤ δ / 4 := by
      rw [abs_le]; constructor <;> nlinarith [hε]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_left hδ.le, Fin.sum_univ_three]
    simp [Λ, thinMap, mid]
    simp only [one_div] at e2
    have f1 : (|ε| * |S v 1|) ^ 2 ≤ (δ / 6) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rwa [← abs_mul]) 2
    have f0 := sq_le_sq' (abs_le.1 e0).1 (abs_le.1 e0).2
    have f2 := sq_le_sq' (abs_le.1 e2).1 (abs_le.1 e2).2
    nlinarith)
  have hΛs : ContDiff ℝ ∞ Λ :=
    (contDiff_thinMap contDiff_const contDiff_const).comp (contMDiff_iff_contDiff.1 hS.2.1)
  set E : V → M := F ∘ Λ with hE
  have hEpos : Skein.IsPositiveEmbedding o E := by
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving
      (hFs.comp_contMDiff hΛs.contMDiff fun v => hWO (hΛW v))
      (fun u v h => hS.1.injective (thinMap_injective hε.ne' (hWinj (hΛW u) (hΛW v) h)))
      fun v => ?_
    exact PreservesOrientationAt.comp (hWor _ (hΛW v))
      (((isOrientationPreserving_thinMap contDiff_const contDiff_const hε.ne').comp
        hS.isOrientationPreserving ((contDiff_thinMap contDiff_const
          contDiff_const).contMDiff.mdifferentiable (by simp))
        (hS.2.1.mdifferentiable (by simp))) v)
      ((hFs.contMDiffAt (hO.mem_nhds (hWO (hΛW v)))).mdifferentiableAt (by simp))
      (hΛs.contMDiff.mdifferentiableAt (by simp))
  have hΛbox : ∀ v ∈ box N, Λ v = Q ε v := fun v hv => by
    show thinMap _ _ ε (S v) = _
    rw [hSid v (hN ▸ hv.1) (abs_le.2 hv.2.1) (abs_le.2 ⟨by linarith [hv.2.2.1], hv.2.2.2⟩)]
  -- its halves
  have hEl : ∀ v ∈ box N, v 0 ≤ (m₂ : ℝ) + 1 / 4 → E v = d₂ (Q ε v) := fun v hv hx => by
    show F (Λ v) = _
    rw [hΛbox v hv, show F (Q ε v) = Lm (Q ε v) from if_pos (by
      simp [hQ, thinMap, hw]; linarith)]
    exact hfix _ (hε₂ v ⟨hv, hx⟩)
  have hEr : ∀ v ∈ box N, (m₂ : ℝ) + 3 / 4 ≤ v 0 → E v = d₁ (Q ε (v + back)) := fun v hv hx => by
    show F (Λ v) = _
    rw [hΛbox v hv, show F (Q ε v) = Rm (Q ε v) from if_neg (by
      simp [hQ, thinMap, hw]; linarith)]
    show d₁ (Sh (Q ε v + back)) = _
    rw [hSh _ (hβ0 _ (Or.inr (by simp [hQ, thinMap, back]; linarith)))]
    congr 1
    ext j
    fin_cases j <;> simp [hQ, thinMap, back]
  refine ⟨E, ε, ⟨hε, hε1⟩, hEpos, hEl, hEr, fun v hv hx hx' => ?_⟩
  show F (Λ v) ∉ L.image
  rw [hΛbox v hv]
  exact hε₀ v ⟨hv, hx, hx'⟩

/-- In a connected manifold two disjoint boxes on a link are joined into one box. -/
theorem exists_joined_box [ConnectedSpace M] (he₁ : Skein.IsPositiveEmbedding o d₁)
    (he₂ : Skein.IsPositiveEmbedding o d₂) (k₁ : SeesBraidIn d₁ ([] : BraidWord m₁) L)
    (k₂ : SeesBraidIn d₂ ([] : BraidWord m₂) L) (hdis : Disjoint (d₁ '' box m₁) (d₂ '' box m₂)) :
    ∃ e : V → M, Skein.IsPositiveEmbedding o e ∧
      ∃ h : SeesBraidIn e ([] : BraidWord (m₂ + m₁)) L,
        (∀ {P : Fin m₂ → ℝ → V} (hP : IsStrands P), IsNarrow P →
          ∀ hS : IsStrands (sideBySide P (strand ([] : BraidWord m₁))),
            (h.relinkLink hS).IsIsotopic (k₂.relinkLink hP)) ∧
        ∀ {P : Fin m₁ → ℝ → V} (hP : IsStrands P), IsNarrow P →
          ∀ hS : IsStrands (sideBySide (strand ([] : BraidWord m₂)) P),
            (h.relinkLink hS).IsIsotopic (k₁.relinkLink hP) := by
  obtain ⟨E, ε, ⟨hε, hε1⟩, hEpos, hEl, hEr, hmiddle⟩ := exists_joined_chart he₁ he₂ k₁ k₂ hdis
  have hm₁ : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
  have hm₂ : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
  set N := m₂ + m₁
  set Tl : ℝ := (m₂ : ℝ) + m₁ + 1 with hTl
  have hN : (N : ℝ) + 1 = Tl := by simp [N, hTl]
  set Q : ℝ → V → V := fun ε v => thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε v with hQ
  set back : V := !₂[-(m₂ : ℝ), 0, 0]
  obtain ⟨j₂, hj₂⟩ := k₂.exists_thin he₂ (f := fun _ => 0) (z₀ := (1 - ε) / 2) contDiff_const
    (fun _ => rfl) hε (fun _ _ => by simp; linarith [hε]) (by linarith)
    (by linarith [hε])
  obtain ⟨j₁, hj₁⟩ := k₁.exists_thin he₁ (f := fun _ => 0) (z₀ := (1 - ε) / 2) contDiff_const
    (fun _ => rfl) hε (fun _ _ => by simp; linarith [hε]) (by linarith)
    (by linarith [hε])
  have hin₂ : ∀ v : V, v 0 ∈ Icc (0 : ℝ) ((m₂ : ℝ) + 1) → v ∈ box N → v ∈ box m₂ :=
    fun v h hv => ⟨h, hv.2⟩
  have hin₁ : ∀ v : V, v 0 - m₂ ∈ Icc (0 : ℝ) ((m₁ : ℝ) + 1) → v ∈ box N → v + back ∈ box m₁ :=
    fun v h hv => ⟨by simpa [back, sub_eq_add_neg] using h, by simpa [back] using hv.2.1,
      by simpa [back] using hv.2.2⟩
  have hleft : ∀ (v : V) (p : Fin m₂) (z : ℝ), z ∈ Icc (0 : ℝ) 1 → v 0 ∈ Icc 1 (m₂ : ℝ) →
      v ∈ box m₂ → v ∈ box N ∧ E v = d₂ (Q ε v) := fun v p z _ hx hv => by
    have hvN : v ∈ box N := ⟨⟨hv.1.1, by rw [hN, hTl]; linarith [hx.2]⟩, hv.2⟩
    exact ⟨hvN, hEl v hvN (by linarith [hx.2])⟩
  have hright : ∀ (u : V), u 0 ∈ Icc 1 (m₁ : ℝ) → u ∈ box m₁ →
      u + !₂[(m₂ : ℝ), 0, 0] ∈ box N ∧ E (u + !₂[(m₂ : ℝ), 0, 0]) = d₁ (Q ε u) := fun u hx hu => by
    have hvN : u + !₂[(m₂ : ℝ), 0, 0] ∈ box N := by
      refine ⟨?_, by simpa using hu.2.1, by simpa using hu.2.2⟩
      rw [hN, hTl]
      simp
      constructor <;> linarith [hx.1, hx.2]
    refine ⟨hvN, (hEr _ hvN (by simp; linarith [hx.1])).trans ?_⟩
    congr 2
    ext j
    fin_cases j <;> simp [back]
  have hnil₂ := isNarrow_strand ([] : BraidWord m₂)
  have hnil₁ := isNarrow_strand ([] : BraidWord m₁)
  have hinter : L.image ∩ E '' box N = E '' geometricBraid ([] : BraidWord N) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hL, v, hv, rfl⟩
      refine ⟨v, ?_, rfl⟩
      rcases le_or_gt (v 0) ((m₂ : ℝ) + 1 / 4) with hx | hx
      · rw [hEl v hv hx] at hL
        obtain ⟨y, hy, hye⟩ := j₂.inter_box.subset
          ⟨hL, mem_image_of_mem _ (hin₂ v ⟨hv.1.1, by linarith⟩ hv)⟩
        obtain rfl := j₂.isOpenEmbedding.injective hye
        obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
        refine mem_iUnion.2 ⟨p.castAdd m₁, z, hz, ?_⟩
        rw [← sideBySide_nil]
        simp [sideBySide]
      rcases lt_or_ge (v 0) ((m₂ : ℝ) + 3 / 4) with hx' | hx'
      · exact absurd hL (hmiddle v hv hx.le hx'.le)
      · rw [hEr v hv hx'] at hL
        have hvT := hv.1.2
        rw [hN, hTl] at hvT
        obtain ⟨y, hy, hye⟩ := j₁.inter_box.subset
          ⟨hL, mem_image_of_mem _ (hin₁ v ⟨by linarith, by linarith⟩ hv)⟩
        have hyv := j₁.isOpenEmbedding.injective hye
        obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hy
        refine mem_iUnion.2 ⟨p.natAdd m₂, z, hz, ?_⟩
        rw [← sideBySide_nil]
        simp only [sideBySide, Fin.append_right, hyv]
        ext j
        fin_cases j <;> simp [back]
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, mem_image_of_mem _ (geometricBraid_subset_box _ hv)⟩
      obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hv
      rw [← sideBySide_nil]
      refine p.addCases (fun p => ?_) (fun p => ?_)
      · simp only [sideBySide, Fin.append_left]
        rw [(hleft _ p z hz (hnil₂ p z hz) (strand_mem [] p hz)).2]
        exact (j₂.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩).1
      · simp only [sideBySide, Fin.append_right]
        rw [(hright _ (hnil₁ p z hz) (strand_mem [] p hz)).2]
        exact (j₁.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩).1
  have h : SeesBraidIn E ([] : BraidWord N) L :=
    ⟨hEpos.1, hEpos.2.1, hEpos.bijective_mfderiv, by simp [BraidGroup.ofWord], hinter⟩
  have htl : ∀ {m : ℕ} {d : V → M} {v : V}, v ∈ box m →
      (d ∘ thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε) v ∈ d '' box m := fun hv =>
    mem_image_of_mem _ (thinMap_mem_box hε.le (fun _ _ => by simp; linarith [hε])
      (by linarith) (by linarith [hε]) hv)
  refine ⟨E, hEpos, h, fun {P} hP hPn hS => .trans _ _ _ ?_ (hj₂ hP),
    fun {P} hP hPn hS => .trans _ _ _ ?_ (hj₁ hP)⟩
  · have key : ∀ x ∈ L.image, relink E (strand ([] : BraidWord N))
        (sideBySide P (strand ([] : BraidWord m₁))) x =
        relink (d₂ ∘ thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε) (strand ([] : BraidWord m₂))
          P x := by
      intro x hx
      rcases h.inside_or_outside hx with ⟨q, z, hz, rfl⟩ | hx'
      · rw [h.relink_strand _ q hz, ← sideBySide_nil]
        refine q.addCases (fun p => ?_) (fun p => ?_)
        · simp only [sideBySide, Fin.append_left]
          rw [(hleft _ p z hz (hnil₂ p z hz) (strand_mem [] p hz)).2,
            (hleft _ p z hz (hPn p z hz) (hP.mem p z hz)).2]
          exact (j₂.relink_strand P p hz).symm
        · simp only [sideBySide, Fin.append_right]
          rw [(hright _ (hnil₁ p z hz) (strand_mem [] p hz)).2, SeesBraidIn.relink_of_notMem]
          rintro ⟨v, hv, he⟩
          exact hdis.le_bot ⟨htl (d := d₁) (strand_mem [] p hz),
            (congrArg (· ∈ d₂ '' box m₂) he).mp (htl (d := d₂) hv)⟩
      · rw [SeesBraidIn.relink_of_notMem _ hx']
        rcases j₂.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx''
        · refine absurd ⟨_, (hleft _ p z hz (hnil₂ p z hz) (strand_mem [] p hz)).1, ?_⟩ hx'
          exact (hleft _ p z hz (hnil₂ p z hz) (strand_mem [] p hz)).2
        · rw [SeesBraidIn.relink_of_notMem _ hx'']
    exact ProperLink.isIsotopic_of_eqOn (fun i t => key _ (circle_mem_image L i t))
      fun i t ht => key _ (arc_mem_image L i ht)
  · have key : ∀ x ∈ L.image, relink E (strand ([] : BraidWord N))
        (sideBySide (strand ([] : BraidWord m₂)) P) x =
        relink (d₁ ∘ thinMap (fun _ => 0) (fun _ => (1 - ε) / 2) ε) (strand ([] : BraidWord m₁))
          P x := by
      intro x hx
      rcases h.inside_or_outside hx with ⟨q, z, hz, rfl⟩ | hx'
      · rw [h.relink_strand _ q hz, ← sideBySide_nil]
        refine q.addCases (fun p => ?_) (fun p => ?_)
        · simp only [sideBySide, Fin.append_left]
          rw [(hleft _ p z hz (hnil₂ p z hz) (strand_mem [] p hz)).2, SeesBraidIn.relink_of_notMem]
          rintro ⟨v, hv, he⟩
          exact hdis.le_bot ⟨(congrArg (· ∈ d₁ '' box m₁) he).mp (htl (d := d₁) hv),
            htl (d := d₂) (strand_mem [] p hz)⟩
        · simp only [sideBySide, Fin.append_right]
          rw [(hright _ (hnil₁ p z hz) (strand_mem [] p hz)).2,
            (hright _ (hPn p z hz) (hP.mem p z hz)).2]
          exact (j₁.relink_strand P p hz).symm
      · rw [SeesBraidIn.relink_of_notMem _ hx']
        rcases j₁.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx''
        · refine absurd ⟨_, (hright _ (hnil₁ p z hz) (strand_mem [] p hz)).1, ?_⟩ hx'
          exact (hright _ (hnil₁ p z hz) (strand_mem [] p hz)).2
        · rw [SeesBraidIn.relink_of_notMem _ hx'']
    exact ProperLink.isIsotopic_of_eqOn (fun i t => key _ (circle_mem_image L i t))
      fun i t ht => key _ (arc_mem_image L i ht)

end Canon.BraidWord

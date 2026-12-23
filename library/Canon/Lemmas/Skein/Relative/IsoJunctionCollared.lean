/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.IsoJunction
import Canon.Lemmas.Skein.Relative.IsoJunctionCollar

/-!
# Two parametrisations of a relative framed link which agree near the ends

Let `(b, a)` and `(b', a')` parametrise the bands of one relative framed link, and let every
rectangle of `a'` agree with a rectangle of `a` on the two collars `s ≤ δ` and `1 - δ ≤ s`.  Then
the second parametrisation is joined to the first, up to the order of the bands and the
direction and the side of the closed bands, by a smooth family of parametrised relative framed
links whose rectangles do not move on the collars `s ≤ δ / 3` and `1 - δ / 3 ≤ s`
(`Skein.IsRelLinkParam.exists_family_of_collar`).  No narrowing is left at the end: the family
ends at the first parametrisation itself.

The closed bands are moved by the family of annuli of
`Skein.IsBandFamily.exists_annulus_junction`.  For a rectangle the change of parameters is the
identity on the collars, so it extends to a collared strip immersion
(`Skein.IsRectPair.exists_isCollaredStrip`), and the rectangle is moved in three stages
(`Skein.KRel.collarJunction`): lifted off its collars to a level near the upper edge in the
second parametrisation, straightened vertically in the first, and slid along the levels.

## Main definitions

* `Skein.KRel.collarJunction f g ψ δ η`: the family of rectangles from `f` to `g`.

## Main results

* `Skein.IsRelLinkParam.exists_family_of_collar`: the family.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

namespace KRel

/-- The family of rectangles from `f` to `g`, two parametrisations of one rectangle with
`g ∘ ψ = f`: up to the time `1 / 5` the rectangle `f` is lifted off its collars, between the
times `2 / 5` and `3 / 5` it is straightened in the parameters of `g`, and from the time `4 / 5`
on it is slid along the levels. -/
def collarJunction (f g : ℝ × ℝ → W) (ψ : ℝ × ℝ → ℝ × ℝ) (δ η u : ℝ) (p : ℝ × ℝ) : W :=
  if u < 3 / 10 then f (collarLift δ η (Real.smoothTransition (5 * u)) p)
  else if u < 7 / 10 then g (collarStraighten ψ δ η (Real.smoothTransition (5 * u - 2)) p)
  else g (levelSlide ψ η 1 (Real.smoothTransition (5 * u - 4)) p)

variable {f g : ℝ × ℝ → W} {ψ : ℝ × ℝ → ℝ × ℝ} {δ η : ℝ}

omit [TopologicalSpace W] in
/-- The family of rectangles starts at `f`. -/
theorem collarJunction_zero (f g : ℝ × ℝ → W) (ψ : ℝ × ℝ → ℝ × ℝ) (δ η : ℝ) :
    collarJunction f g ψ δ η 0 = f := by
  funext p
  rw [collarJunction, if_pos (by norm_num), mul_zero, Real.smoothTransition.zero, collarLift_zero]

omit [TopologicalSpace W] in
/-- The family of rectangles ends at `g`. -/
theorem collarJunction_one (f g : ℝ × ℝ → W) (ψ : ℝ × ℝ → ℝ × ℝ) (δ η : ℝ) (p : ℝ × ℝ) :
    collarJunction f g ψ δ η 1 p = g p := by
  rw [collarJunction, if_neg (by norm_num), if_neg (by norm_num),
    show (5 : ℝ) * 1 - 4 = 1 by norm_num, Real.smoothTransition.one, levelSlide_one, one_mul]

omit [TopologicalSpace W] in
/-- The third stage, from the time `3 / 5` on. -/
theorem collarJunction_of_gt {u : ℝ} (hu : 3 / 5 < u) (p : ℝ × ℝ) :
    collarJunction f g ψ δ η u p =
      g (levelSlide ψ η 1 (Real.smoothTransition (5 * u - 4)) p) := by
  rw [collarJunction, if_neg (by linarith)]
  split_ifs with h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), collarStraighten_one]
  · rfl

omit [TopologicalSpace W] in
/-- The second stage, between the times `1 / 5` and `4 / 5`. -/
theorem collarJunction_of_mem (hψ : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η)
    (hη1 : η < 1) (hg : ∀ p ∈ bandRect, ψ p ∈ bandRect ∧ g (ψ p) = f p) {u : ℝ} (hu : 1 / 5 < u)
    (hu' : u < 4 / 5) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    collarJunction f g ψ δ η u p =
      g (collarStraighten ψ δ η (Real.smoothTransition (5 * u - 2)) p) := by
  rw [collarJunction]
  split_ifs with h1 h2
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), ← hψ.apply_collarLift_one hδ hη hη1 hp]
    exact ((hg _ (collarLift_mem hη hη1 ⟨zero_le_one, le_rfl⟩ hp)).2).symm
  · rfl
  · rw [show Real.smoothTransition (5 * u - 2) = 1 from
        Real.smoothTransition.one_of_one_le (by linarith),
      show Real.smoothTransition (5 * u - 4) = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith), collarStraighten_one]

omit [TopologicalSpace W] in
/-- The first stage, up to the time `2 / 5`. -/
theorem collarJunction_of_lt (hψ : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η)
    (hη1 : η < 1) (hg : ∀ p ∈ bandRect, ψ p ∈ bandRect ∧ g (ψ p) = f p) {u : ℝ} (hu : u < 2 / 5)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    collarJunction f g ψ δ η u p = f (collarLift δ η (Real.smoothTransition (5 * u)) p) := by
  rw [collarJunction]
  split_ifs with h1 h2
  · rfl
  · rw [show Real.smoothTransition (5 * u) = 1 from
        Real.smoothTransition.one_of_one_le (by linarith),
      show Real.smoothTransition (5 * u - 2) = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith),
      ← hψ.apply_collarLift_one hδ hη hη1 hp]
    exact (hg _ (collarLift_mem hη hη1 ⟨zero_le_one, le_rfl⟩ hp)).2
  · exact absurd (by linarith : u < 7 / 10) h2

/-- The family of rectangles is smooth on the rectangle, jointly in the time and the point. -/
theorem contMDiffOn_collarJunction (hψ : IsCollaredStrip δ ψ) (hδ : 0 < δ) (hη : 0 < η)
    (hη1 : η < 1) (hg : ∀ p ∈ bandRect, ψ p ∈ bandRect ∧ g (ψ p) = f p)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect)
    (hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g bandRect) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => collarJunction f g ψ δ η q.1 q.2) (univ ×ˢ bandRect) := by
  have hφ : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hφsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hS₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => f (collarLift δ η (Real.smoothTransition (5 * q.1)) q.2))
      (univ ×ˢ bandRect) :=
    hf.comp ((contDiff_collarLift δ η).comp
      ((hφsm.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).contMDiff.contMDiffOn
      fun q hq => collarLift_mem hη hη1 (hφ _) hq.2
  have hS₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => g (collarStraighten ψ δ η (Real.smoothTransition (5 * q.1 - 2)) q.2))
      (univ ×ˢ bandRect) :=
    hgs.comp ((contDiff_collarStraighten hψ.isStripImmersion hη hη1 δ).comp
      ((hφsm.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
        contDiff_snd)).contMDiff.contMDiffOn
      fun q hq => hψ.collarStraighten_mem hδ hη hη1 (hφ _) hq.2
  have hS₃ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => g (levelSlide ψ η 1 (Real.smoothTransition (5 * q.1 - 4)) q.2))
      (univ ×ˢ bandRect) :=
    hgs.comp ((contDiff_levelSlide hψ.isStripImmersion hη hη1 1).comp
      ((hφsm.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
        contDiff_snd)).contMDiff.contMDiffOn
      fun q hq => hψ.levelSlide_mem hδ hη hη1 (hφ _) hq.2
  intro q hq
  rcases lt_or_ge q.1 (2 / 5) with h1 | h1
  · refine (hS₁ q hq).congr_of_eventuallyEq ?_ (collarJunction_of_lt hψ hδ hη hη1 hg h1 hq.2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds h1),
      self_mem_nhdsWithin] with q₁ hq₁ hq₂
    exact collarJunction_of_lt hψ hδ hη hη1 hg hq₁ hq₂.2
  · rcases lt_or_ge q.1 (4 / 5) with h2 | h2
    · have h3 : (1 / 5 : ℝ) < q.1 := by linarith
      refine (hS₂ q hq).congr_of_eventuallyEq ?_
        (collarJunction_of_mem hψ hδ hη hη1 hg h3 h2 hq.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_Ioi.preimage continuous_fst).mem_nhds h3),
        mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds h2),
        self_mem_nhdsWithin] with q₁ hq₁ hq₂ hq₃
      exact collarJunction_of_mem hψ hδ hη hη1 hg hq₁ hq₂ hq₃.2
    · have h3 : (3 / 5 : ℝ) < q.1 := by linarith
      refine (hS₃ q hq).congr_of_eventuallyEq ?_ (collarJunction_of_gt h3 q.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioi.preimage continuous_fst).mem_nhds h3)] with q₁ hq₁
      exact collarJunction_of_gt hq₁ q₁.2

end KRel

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

/-- **The family between two parametrisations which agree near the ends.**  Let `(b, a)` and
`(b', a')` parametrise the same relative framed link, and let every rectangle of `a'` agree with
a rectangle of `a` on the collars `s ≤ δ` and `1 - δ ≤ s`.  There is a smooth family of
parametrised relative framed links `(B u, A u)`, `0 ≤ u ≤ 1`, whose rectangles do not move on
the collars `s ≤ δ / 3` and `1 - δ / 3 ≤ s`, from `(b', a')` to `(b, a)` with its bands in
another order and each closed band run through in one of the two directions and with one of its
two sides up. -/
theorem IsRelLinkParam.exists_family_of_collar (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a')
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hcol : ∀ j, ∃ j₀, ∀ p ∈ bandRect, p.1 ≤ δ ∨ 1 - δ ≤ p.1 → a' j p = a j₀ p) :
    ∃ (σ : Fin n' ≃ Fin n) (τ : Fin m' ≃ Fin m) (κ e : Fin n' → ℝ)
      (B : ℝ → Fin n' → ℝ × ℝ → W) (A : ℝ → Fin m' → ℝ × ℝ → W),
      (∀ i, (κ i = 1 ∨ κ i = -1) ∧ (e i = 1 ∨ e i = -1)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => B q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
        (univ ×ˢ bandRect)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (B u) (A u)) ∧
      (∀ u j, ∀ p ∈ bandRect, p.1 ≤ δ / 3 ∨ 1 - δ / 3 ≤ p.1 → A u j p = a' j p) ∧
      B 0 = b' ∧ A 0 = a' ∧ (∀ i p, B 1 i p = b (σ i) (κ i * p.1, e i * p.2)) ∧
      ∀ j, ∀ p ∈ bandRect, A 1 j p = a (τ j) p := by
  obtain ⟨σ, τ, hσ, hτ⟩ := h.exists_equiv_of_set_eq h' hL
  have hσ' : ∀ i, band b' i = band b (σ i) := hσ
  have hτ' : ∀ j, a' j '' bandRect = a (τ j) '' bandRect := hτ
  have hP : ∀ j, IsRectPair I (regionBoundary I N) (a' j) (a (τ j)) := fun j =>
    h.isRectPair h' (hτ' j)
  have hφ : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  -- the rectangles which agree on the collars are those which are the same set
  have hcol' : ∀ j, ∀ p ∈ bandRect, p.1 ≤ δ ∨ 1 - δ ≤ p.1 → a' j p = a (τ j) p := by
    intro j
    obtain ⟨j₀, hj₀⟩ := hcol j
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    have h1 : a' j (0, 0) = a j₀ (0, 0) := hj₀ _ h0 (Or.inl hδ.le)
    obtain ⟨q, hq, hq'⟩ : a' j (0, 0) ∈ a (τ j) '' bandRect := hτ' j ▸ mem_image_of_mem _ h0
    have h2 : j₀ = τ j := (h.2.2.2.2.1 j₀ (τ j) _ h0 q hq (h1.symm.trans hq'.symm)).1
    rw [← h2]
    exact hj₀
  have hcollar : ∀ {p : ℝ × ℝ}, p ∈ bandRect → p.1 ≤ δ / 3 ∨ 1 - δ / 3 ≤ p.1 →
      |p.1| ≤ δ ∨ |p.1 - 1| ≤ δ := fun hp hc =>
    abs_le_of_mem_bandRect hp (hc.imp (fun h => by linarith) fun h => by linarith)
  -- the collared strip immersions of the rectangles and their collars of graphs
  choose ψ hψ hψg using fun j => (hP j).exists_isCollaredStrip hδ hδ1 (hcol' j)
  choose η hη hη1 hgc using fun j =>
    (hψ j).isStripImmersion.exists_graph_collar one_pos (hψ j).apply_add_one
  have hA : ∀ j, ∀ u ∈ Icc (1 - η j) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ (ψ j) (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 := fun j u hu s =>
    (hgc j u hu s).1
  -- the annuli
  choose κ e β hκ he hβsm hβann hβ0 hβ1 using fun i =>
    h.1.exists_annulus_junction h'.1 (hσ' i) one_pos le_rfl one_pos le_rfl
  have hβu : ∀ (u : ℝ) (i : Fin n'), ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (β i u) := fun u i =>
    (hβsm i).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p)).contMDiff
  have hfix : ∀ {v : ℝ}, ContDiff ℝ ∞ fun p : ℝ × ℝ => (v, p) := fun {v} =>
    contDiff_const.prodMk contDiff_id
  refine ⟨σ, τ, κ, e, fun u i => β i u,
    fun u j => collarJunction (a' j) (a (τ j)) (ψ j) δ (η j) u, fun i => ⟨hκ i, he i⟩, hβsm,
    fun j => contMDiffOn_collarJunction (hψ j) hδ (hη j) (hη1 j) (hψg j) (hP j).contMDiffOn_left
      (hP j).contMDiffOn_right, fun u hu => ?_, fun u j p hp hc => ?_, ?_, ?_, fun i p => ?_,
    fun j p _ => collarJunction_one _ _ _ _ _ p⟩
  · -- the links of the family
    rcases lt_or_ge u (2 / 5) with hu1 | hu1
    · refine h'.of_rectMaps (Equiv.refl (Fin m')) (σ := id) injective_id (hβu u)
        (fun i => by have := hβann i u hu; rwa [← hσ' i] at this)
        (ρ := fun j => collarLift δ (η j) (Real.smoothTransition (5 * u)))
        (fun j => (contDiff_collarLift δ (η j)).comp hfix)
        (fun j p hp => collarLift_mem (hη j) (hη1 j) (hφ _) hp)
        (fun j => injOn_collarLift (hη j) (hη1 j) (hφ _))
        (fun j p hp => injective_fderiv_collarLift (hη j) (hη1 j) (hφ _) (abs_le.2 hp.2))
        (fun j p hp hend => collarLift_of_collarCut_eq_zero _ _ (collarCut_eq_zero hδ
          (hend.imp (fun h => by rw [h]; linarith) fun h => by rw [h]; linarith)))
        (fun j p hp => collarJunction_of_lt (hψ j) hδ (hη j) (hη1 j) (hψg j) hu1 hp)
    · rcases lt_or_ge u (4 / 5) with hu2 | hu2
      · refine h.of_rectMaps τ σ.injective (hβu u) (fun i => hβann i u hu)
          (ρ := fun j => collarStraighten (ψ j) δ (η j) (Real.smoothTransition (5 * u - 2)))
          (fun j => (contDiff_collarStraighten (hψ j).isStripImmersion (hη j) (hη1 j) δ).comp
            hfix)
          (fun j p hp => (hψ j).collarStraighten_mem hδ (hη j) (hη1 j) (hφ _) hp)
          (fun j => (hψ j).injOn_collarStraighten hδ (hη j) (hη1 j) (hA j) (hφ _))
          (fun j p hp => (hψ j).injective_fderiv_collarStraighten hδ (hη j) (hη1 j) (hgc j)
            (hφ _) hp)
          (fun j p hp hend => ?_)
          (fun j p hp => collarJunction_of_mem (hψ j) hδ (hη j) (hη1 j) (hψg j) (by linarith) hu2
            hp)
        have hc : p.1 ≤ δ / 3 ∨ 1 - δ / 3 ≤ p.1 :=
          hend.imp (fun h => by rw [h]; linarith) fun h => by rw [h]; linarith
        rw [(hψ j).collarStraighten_of_collar (hη j) (hη1 j) _ (hcollar hp hc)]
        exact collarLift_of_collarCut_eq_zero _ _ (collarCut_eq_zero hδ hc)
      · refine h.of_rectMaps τ σ.injective (hβu u) (fun i => hβann i u hu)
          (ρ := fun j => levelSlide (ψ j) (η j) 1 (Real.smoothTransition (5 * u - 4)))
          (fun j => (contDiff_levelSlide (hψ j).isStripImmersion (hη j) (hη1 j) 1).comp hfix)
          (fun j p hp => (hψ j).levelSlide_mem hδ (hη j) (hη1 j) (hφ _) hp)
          (fun j p _ p' _ heq => levelSlide_injective (hψ j).isStripImmersion (hη j) (hη1 j)
            (hA j) one_ne_zero (hφ _) heq)
          (fun j p hp => injective_fderiv_levelSlide (hψ j).isStripImmersion (hη j) (hη1 j)
            (hA j) one_ne_zero (hφ _) (abs_le.2 hp.2))
          (fun j p hp hend => (hψ j).levelSlide_of_collar (hη j) (hη1 j) _
            (hcollar hp (hend.imp (fun h => by rw [h]; linarith) fun h => by rw [h]; linarith)))
          (fun j p _ => collarJunction_of_gt (by linarith) p)
  · -- the collars do not move
    change collarJunction (a' j) (a (τ j)) (ψ j) δ (η j) u p = a' j p
    rcases lt_or_ge u (2 / 5) with hu1 | hu1
    · rw [collarJunction_of_lt (hψ j) hδ (hη j) (hη1 j) (hψg j) hu1 hp,
        collarLift_of_collarCut_eq_zero _ _ (collarCut_eq_zero hδ hc)]
    · have hc' : p.1 ≤ δ ∨ 1 - δ ≤ p.1 := hc.imp (fun h => by linarith) fun h => by linarith
      rcases lt_or_ge u (4 / 5) with hu2 | hu2
      · rw [collarJunction_of_mem (hψ j) hδ (hη j) (hη1 j) (hψg j) (by linarith) hu2 hp,
          (hψ j).collarStraighten_of_collar (hη j) (hη1 j) _ (hcollar hp hc),
          collarLift_of_collarCut_eq_zero _ _ (collarCut_eq_zero hδ hc), hcol' j p hp hc']
      · rw [collarJunction_of_gt (by linarith) p,
          (hψ j).levelSlide_of_collar (hη j) (hη1 j) _ (hcollar hp hc), hcol' j p hp hc']
  · -- the start
    funext i p
    change β i 0 p = b' i p
    rw [hβ0 i, thinBand_apply, one_mul]
  · funext j
    exact collarJunction_zero _ _ _ _ _
  · -- the end
    change β i 1 p = b (σ i) (κ i * p.1, e i * p.2)
    rw [hβ1 i p, one_mul]

end Skein

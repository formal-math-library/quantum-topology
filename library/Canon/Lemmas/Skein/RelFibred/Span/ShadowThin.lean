/-
Thin bands of a relative framed link over a surface: the closed bands off the shadow of the
rectangles.
-/
import Canon.Lemmas.Skein.RelFibred.Span.ThinBand

/-!
# Thin closed bands off the shadow of the rectangles

Let `p : W → F` be a continuous map to a Hausdorff space, in the applications the projection of
a three-manifold onto a surface, and let `(b, a)` parametrise a relative framed link of `W`.
Suppose that the shadows of the centre lines of the closed bands miss the shadows of the centre
lines of the rectangles and the shadows of the two end pieces of the rectangles.  Then the bands
can be narrowed, the end pieces of half the depth keeping their full width, so that the shadows
of the closed bands miss the shadows of the rectangles altogether; the narrowed link has
the class of the given one.

## Main result

* `Skein.RelFibred.exists_isTaper_shadow_disjoint`: the narrowing.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Thin closed bands off the shadow of the rectangles.**  Let `(b, a)` parametrise a relative
framed link and let `p` be a continuous map to a Hausdorff space.  Suppose that no point of a
centre line of a closed band has the shadow of a point of a centre line of a rectangle, or of a
point of an end piece of depth `δ` of a rectangle.  Then there is a taper, of full width on the
end pieces of depth `δ / 2`, such that after narrowing no point of a closed band has the shadow
of a point of a rectangle; the narrowed link has the same class in the relative skein module. -/
theorem exists_isTaper_shadow_disjoint {o : Manifold.Orientation I W} {R : Type*} [CommRing R]
    {A : Rˣ} {p : W → F} (h : IsRelLinkParam I univ ξ b a) (hpc : Continuous p) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hcore : ∀ i σ j, ∀ τ ∈ Icc (0 : ℝ) 1, p (b i (σ, 0)) ≠ p (a j (τ, 0)))
    (hzone : ∀ i σ j, ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ ∨ 1 - δ ≤ τ → ∀ t ∈ Icc (-1 : ℝ) 1,
      p (b i (σ, 0)) ≠ p (a j (τ, t))) :
    ∃ (c : ℝ) (w : ℝ → ℝ), IsTaper c w ∧ (∀ τ, τ ≤ δ / 2 ∨ 1 - δ / 2 ≤ τ → w τ = 1) ∧
      (∀ i σ t, |t| ≤ 1 →
        p (thinBand c b i (σ, t)) ∉ p '' arcSet (narrowArc (fun _ => w) a)) ∧
      Directed.RelSkeinModule.mk o univ ξ R A
        (bandSet (thinBand c b) ∪ arcSet (narrowArc (fun _ => w) a)) =
        Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) := by
  set rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hrect
  have hrc : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hac : ∀ j, ContinuousOn (fun q => p (a j q)) rect := fun j =>
    hpc.comp_continuousOn (h.2.2.1 j).continuousOn
  have hbc : ∀ i, Continuous fun q => p (b i q) := fun i => hpc.comp (h.1.1 i).continuous
  -- the shadows of the closed centre lines
  set Kb : Set F := ⋃ i, (fun σ : ℝ => p (b i (σ, 0))) '' Icc (0 : ℝ) 1 with hKb
  have hKbc : IsCompact Kb := isCompact_iUnion fun i =>
    isCompact_Icc.image ((hbc i).comp (Continuous.prodMk_left 0))
  -- the shadows of the centre lines and of the end pieces of the rectangles
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ∪
    (Icc (0 : ℝ) δ ∪ Icc (1 - δ) 1) ×ˢ Icc (-1 : ℝ) 1 with hD
  have hDc : IsCompact D := (isCompact_Icc.prod isCompact_singleton).union
    ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc)
  have hDr : D ⊆ rect := by
    rintro ⟨τ, t⟩ (⟨hτ, ht⟩ | ⟨hτ, ht⟩)
    · have ht0 : t = 0 := ht
      subst ht0
      exact ⟨hτ, by norm_num, zero_le_one⟩
    · refine ⟨?_, ht⟩
      rcases hτ with hτ | hτ
      · exact ⟨hτ.1, hτ.2.trans (by linarith)⟩
      · exact ⟨by linarith [hτ.1], hτ.2⟩
  set Ka : Set F := ⋃ j, (fun q => p (a j q)) '' D with hKa
  have hKac : IsCompact Ka := isCompact_iUnion fun j =>
    hDc.image_of_continuousOn ((hac j).mono hDr)
  have hdisj : Disjoint Kb Ka := by
    refine disjoint_left.2 fun y hyb hya => ?_
    obtain ⟨i, σ, -, rfl⟩ := mem_iUnion.1 hyb
    obtain ⟨j, ⟨τ, t⟩, hq, hqy⟩ := mem_iUnion.1 hya
    rcases hq with ⟨hτ, ht⟩ | ⟨hτ, ht⟩
    · have ht0 : t = 0 := ht
      subst ht0
      exact hcore i σ j τ hτ hqy.symm
    · rcases hτ with hτ | hτ
      · exact hzone i σ j τ ⟨hτ.1, hτ.2.trans (by linarith)⟩ (Or.inl hτ.2) t ht hqy.symm
      · exact hzone i σ j τ ⟨by linarith [hτ.1], hτ.2⟩ (Or.inr hτ.1) t ht hqy.symm
  obtain ⟨Ub, Ua, hUb, hUa, hKbU, hKaU, hUU⟩ :=
    SeparatedNhds.of_isCompact_isCompact hKbc hKac hdisj
  -- thin closed bands have their shadows in `Ub`
  have hCb : IsClosed (⋃ i, (fun q => p (b i q)) ⁻¹' Ubᶜ) :=
    isClosed_iUnion_of_finite fun i => hUb.isClosed_compl.preimage (hbc i)
  obtain ⟨wb, hwb, hwbU⟩ := exists_pos_forall_notMem_of_isCompact isCompact_Icc hCb
    fun σ hσ hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact hi (hKbU (mem_iUnion.2 ⟨i, σ, hσ, rfl⟩))
  have hbU : ∀ i σ r, |r| ≤ wb → p (b i (σ, r)) ∈ Ub := by
    intro i σ r hr
    have h1 := hwbU (Int.fract σ) ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩ r hr
    have h2 := h.1.apply_add_int i (Int.fract σ) r ⌊σ⌋
    rw [Int.fract_add_floor] at h2
    rw [h2]
    by_contra hn
    exact h1 (mem_iUnion.2 ⟨i, hn⟩)
  -- thin rectangles have their shadows in `Ua`
  have hCa : IsClosed (⋃ j, rect ∩ (fun q => p (a j q)) ⁻¹' Uaᶜ) :=
    isClosed_iUnion_of_finite fun j =>
      (hac j).preimage_isClosed_of_isClosed hrc.isClosed hUa.isClosed_compl
  obtain ⟨wa, hwa, hwaU⟩ := exists_pos_forall_notMem_of_isCompact isCompact_Icc hCa
    fun τ hτ hq => by
      obtain ⟨j, -, hj⟩ := mem_iUnion.1 hq
      exact hj (hKaU (mem_iUnion.2 ⟨j, (τ, 0), Or.inl ⟨hτ, rfl⟩, rfl⟩))
  have haU : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ wa → |r| ≤ 1 → p (a j (τ, r)) ∈ Ua := by
    intro j τ hτ r hr hr1
    by_contra hn
    exact hwaU τ hτ r hr (mem_iUnion.2 ⟨j, ⟨hτ, abs_le.1 hr1⟩, hn⟩)
  -- the taper
  set ε : ℝ := min (min wb wa) 1 with hε
  have hε0 : 0 < ε := lt_min (lt_min hwb hwa) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεb : ε ≤ wb := (min_le_left _ _).trans (min_le_left _ _)
  have hεa : ε ≤ wa := (min_le_left _ _).trans (min_le_right _ _)
  have hT : IsTaper ε (collarTaper δ ε) := isTaper_collarTaper hδ hε0 hε1
  refine ⟨ε, collarTaper δ ε, hT, fun τ hτ => collarTaper_eq_one hδ hτ, fun i σ t ht hmem => ?_,
    ?_⟩
  · -- a point of a thin closed band and a point of a narrowed rectangle with one shadow
    obtain ⟨_, ⟨j, τ, r, hτ0, hτ1, hr, rfl⟩, hy⟩ := hmem
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ0, hτ1⟩
    have h1 : p (thinBand ε b i (σ, t)) ∈ Ub := by
      rw [thinBand_apply]
      refine hbU i σ _ ?_
      rw [abs_mul, abs_of_pos hε0]
      exact (mul_le_of_le_one_right hε0.le ht).trans hεb
    have hw0 : 0 < collarTaper δ ε τ := hT.width_pos τ hτ
    have hw1 : collarTaper δ ε τ ≤ 1 := hT.width_le_one τ hτ
    have hwr : |collarTaper δ ε τ * r| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw0]
      exact mul_le_one₀ hw1 (abs_nonneg r) hr
    have h2 : p (narrowArc (fun _ => collarTaper δ ε) a j (τ, r)) ∈ Ua := by
      rw [narrowArc_apply]
      by_cases hend : τ ≤ δ ∨ 1 - δ ≤ τ
      · refine hKaU (mem_iUnion.2 ⟨j, (τ, collarTaper δ ε τ * r), Or.inr ⟨?_, abs_le.1 hwr⟩, rfl⟩)
        rcases hend with hend | hend
        · exact Or.inl ⟨hτ0, hend⟩
        · exact Or.inr ⟨hend, hτ1⟩
      · rw [not_or, not_le, not_le] at hend
        rw [collarTaper_eq hδ hend.1.le hend.2.le]
        refine haU j τ hτ _ ?_ ?_
        · rw [abs_mul, abs_of_pos hε0]
          exact (mul_le_of_le_one_right hε0.le hr).trans hεa
        · rw [abs_mul, abs_of_pos hε0]
          exact mul_le_one₀ hε1 (abs_nonneg r) hr
    rw [← hy] at h1
    exact disjoint_left.1 hUU h1 h2
  · have hiso := h.relBandIsotopic_narrowSet isTaper_one hT isClosed_empty (disjoint_empty _)
      (disjoint_empty _)
    rw [sdiff_empty, narrowSet_one] at hiso
    exact (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hiso).symm

end Skein.RelFibred

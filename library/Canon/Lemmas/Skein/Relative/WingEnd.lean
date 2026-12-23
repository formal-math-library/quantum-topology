/-
The end of a rectangle of a relative framed link continued by a collar of its framed point.
-/
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.EndExtension
import Canon.Lemmas.Skein.Relative.SubBand

/-!
# The wing end of a rectangle

Let a rectangle of a relative framed link end on the sub-arc `t ↦ ξ i (edgeMap t₃ t)` of a
framed point `ξ i`, and let the end be, to some depth, a piece of a collar `κ` of `ξ i` which
continues beyond the sub-arc.  The *wing end* `Skein.wingEnd` is the end of the rectangle,
written in the parameter of `ξ i`, continued by the collar beyond its edge `t₃`.  This file
shows that, to a small depth, the wing end is an extension of the end of the rectangle in the
sense of `Skein.IsEndExtension`, with the constant edge `t₃`, uniformly in smooth families of
links.

The wing end is glued from two maps which agree where both are used, the end of the rectangle
up to a parameter `c' < t₃` and the collar from there on; so it is smooth and immersed.  The
part of the collar beyond the edge misses the link to a small depth by compactness: a point of
the link on the far part of the framed point can only be the corner of the end
(`Skein.IsRelLinkParam.eq_corner_of_apply_eq`), and near the corner the link is the collar up to
the edge.

## Main results

* `Skein.exists_pos_forall_ne_of_isCompact`: a compact family of points off one side of a
  rectangle stays off the rectangle to a small depth.
* `Skein.exists_pos_forall_collar_notMem`: the collar beyond the edge misses the links of a
  family to a small depth.
* `Skein.contMDiffOn_wingEnd`, `Skein.injective_mfderivWithin_wingEnd`: the wing ends of a
  smooth family are a smooth family, and each of them is immersed.
* `Skein.exists_isEndExtension_wingEnd`: to a small depth the wing ends of a family are
  extensions of the ends, with the edge `t₃`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

/-- The edge map followed by its inverse. -/
theorem div_edgeMap {h : ℝ} (hh : -1 < h) (t : ℝ) :
    (2 * edgeMap h t - (h - 1)) / (h + 1) = t := by
  have h0 : h + 1 ≠ 0 := by linarith
  rw [edgeMap]
  field_simp
  ring

/-- The inverse of the edge map followed by the edge map. -/
theorem edgeMap_div {h : ℝ} (hh : -1 < h) (τ : ℝ) :
    edgeMap h ((2 * τ - (h - 1)) / (h + 1)) = τ := by
  have h0 : h + 1 ≠ 0 := by linarith
  rw [edgeMap]
  field_simp
  ring

/-- The inverse of the edge map sends `[-1, h]` into `[-1, 1]`. -/
theorem div_mem_Icc_of_mem_Icc {h τ : ℝ} (hh : -1 < h) (hτ : τ ∈ Icc (-1 : ℝ) h) :
    (2 * τ - (h - 1)) / (h + 1) ∈ Icc (-1 : ℝ) 1 := by
  have h0 : 0 < h + 1 := by linarith
  constructor
  · rw [le_div_iff₀ h0]
    linarith [hτ.1]
  · rw [div_le_iff₀ h0]
    linarith [hτ.2]

/-- The edge map sends `[-1, 1]` into `[-1, h]`. -/
theorem edgeMap_mem_Icc {h t : ℝ} (hh : -1 < h) (ht : t ∈ Icc (-1 : ℝ) 1) :
    edgeMap h t ∈ Icc (-1 : ℝ) h := by
  have h0 : 0 < h + 1 := by linarith
  rw [edgeMap]
  constructor
  · nlinarith [ht.1]
  · nlinarith [ht.2]

/-- On `[-1, 1]` the edge map takes the value of the edge only at `1`. -/
theorem eq_one_of_edgeMap_eq {h t : ℝ} (hh : -1 < h) (ht : edgeMap h t = h) : t = 1 := by
  have h0 : 0 < h + 1 := by linarith
  rw [edgeMap] at ht
  nlinarith

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

variable {W : Type*} [TopologicalSpace W] [T2Space W]

/-- **Separation at small depth.**  Let `κ` be continuous on the rectangle `[0, 1] × [c, 1]` and
let `F` be continuous on a compact set `C` of parameters.  If no point `F x`, `x ∈ C`, lies on
the side `κ (0, ·)` of the rectangle, then no such point lies on the part of the rectangle of
depth at most `ε`, for some `ε > 0`. -/
theorem exists_pos_forall_ne_of_isCompact {P : Type*} [TopologicalSpace P] [T2Space P]
    {C : Set P}
    (hC : IsCompact C) {F : P → W} (hF : ContinuousOn F C) {c : ℝ} {κ : ℝ × ℝ → W}
    (hκ : ContinuousOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1))
    (h0 : ∀ x ∈ C, ∀ τ ∈ Icc c 1, F x ≠ κ (0, τ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ x ∈ C, ∀ s ∈ Icc (0 : ℝ) ε, ∀ τ ∈ Icc c 1, F x ≠ κ (s, τ) := by
  have hbox : IsCompact (C ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc c 1)) :=
    hC.prod (isCompact_Icc.prod isCompact_Icc)
  have hcl : IsClosed {z : P × ℝ × ℝ | z ∈ C ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc c 1) ∧
      F z.1 = κ z.2} :=
    hbox.isClosed.isClosed_eq (hF.comp continuousOn_fst fun z hz => hz.1)
      (hκ.comp continuousOn_snd fun z hz => hz.2)
  have hZ : IsCompact {z : P × ℝ × ℝ | z ∈ C ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc c 1) ∧
      F z.1 = κ z.2} := hbox.of_isClosed_subset hcl fun z hz => hz.1
  obtain ⟨ε, hε, hle⟩ := hZ.exists_forall_le' (f := fun z : P × ℝ × ℝ => z.2.1)
    (continuous_fst.comp continuous_snd).continuousOn (a := 0) (by
      rintro ⟨x, s, τ⟩ ⟨⟨hx, hs, hτ⟩, he⟩
      rcases hs.1.eq_or_lt with h | h
      · exact absurd (h ▸ he) (h0 x hx τ hτ)
      · exact h)
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _,
    fun x hx s hs τ hτ he => ?_⟩
  have h1 := hle (x, s, τ) ⟨⟨hx, ⟨hs.1, hs.2.trans (min_le_right _ _)⟩, hτ⟩, he⟩
  have h2 : s ≤ ε / 2 := hs.2.trans (min_le_left _ _)
  change ε ≤ s at h1
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I ∞ W] {k n m : ℕ}

/-- The corner of the end `e` of the rectangle, the point of depth `0` and parameter `1`, is a
point of the rectangle. -/
theorem endFlip_zero_one_mem (e : Bool) :
    endFlip e (0, 1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, by norm_num, le_rfl⟩

/-- **A point of a link on the far part of a framed point is the corner of the end.**  Let the
rectangle `a j` of a relative framed link end, with its end `e`, on the sub-arc
`t ↦ ξ i (edgeMap t₃ t)` of the framed point `ξ i`, the other framed points being those of `ξ`.
If a point of a rectangle of the link is the point `ξ i τ` with `t₃ ≤ τ ≤ 1`, then the rectangle
is `a j` and the point is the corner of its end `e`. -/
theorem IsRelLinkParam.eq_corner_of_apply_eq {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) {i : Fin k} {t₃ : ℝ} (ht₃ : -1 < t₃) (ht₃' : t₃ < 1)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hp : IsRelLinkParam I univ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) b a)
    {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i (edgeMap t₃ t))
    {j' : Fin m} {p : ℝ × ℝ} (hpm : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ Icc t₃ 1) (hb : ξ i τ ∈ I.boundary W) (he : a j' p = ξ i τ) :
    j' = j ∧ p = endFlip e (0, 1) := by
  classical
  obtain ⟨-, -, -, -, h5, -, h7, h8, -⟩ := hp
  have hτ1 : τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
  -- a point of the trimmed framed points which is `ξ i τ` is the end of the sub-arc
  have key : ∀ (i₀ : Fin k) (t' : ℝ), t' ∈ Icc (-1 : ℝ) 1 →
      Function.update ξ i (fun t => ξ i (edgeMap t₃ t)) i₀ t' = ξ i τ → t' = 1 ∧ τ = t₃ := by
    intro i₀ t' ht' h
    by_cases hi : i₀ = i
    · subst hi
      rw [Function.update_self] at h
      have hm := edgeMap_mem_Icc ht₃ ht'
      have h1 := (hξ.2.2.1 i₀ i₀ _ ⟨hm.1, hm.2.trans ht₃'.le⟩ τ hτ1 h).2
      have h2 : edgeMap t₃ t' = t₃ := le_antisymm hm.2 (h1 ▸ hτ.1)
      exact ⟨eq_one_of_edgeMap_eq ht₃ h2, by rw [← h1, h2]⟩
    · rw [Function.update_of_ne hi] at h
      exact absurd (hξ.2.2.1 i₀ i _ ht' τ hτ1 h).1 hi
  have hbd : a j' p ∈ regionBoundary I (univ : Set W) := by
    rw [regionBoundary_univ_eq_boundary, he]
    exact hb
  obtain ⟨i₁, i₂, hends⟩ := h8 j'
  have hcorner : ξ i τ = a j (endFlip e (0, 1)) := by
    have h1 : endGerm (a j) e (0, 1) = ξ i (edgeMap t₃ 1) := hje 1 ⟨by norm_num, le_rfl⟩
    rw [endGerm_eq_comp_endFlip, Function.comp_apply, edgeMap_apply_one] at h1
    rw [h1]
    rcases ((h7 j' p hpm).2.1 hbd) with h0 | h0
    · have h2 := (hends p.2 hpm.2).1
      have h3 : a j' p = a j' (0, p.2) := by rw [← h0]
      rw [h3, h2] at he
      rw [(key i₁ (-p.2) ⟨by linarith [hpm.2.2], by linarith [hpm.2.1]⟩ he).2]
    · have h2 := (hends p.2 hpm.2).2
      have h3 : a j' p = a j' (1, p.2) := by rw [← h0]
      rw [h3, h2] at he
      rw [(key i₂ p.2 hpm.2 he).2]
  exact h5 j' j p hpm _ (endFlip_zero_one_mem e) (he.trans hcorner)

/-- **The wing misses the link to a small depth.**  Let `κ` be a collar of the framed point
`ξ i` over `[c, 1]`, and let `b u`, `a u` be a family of relative framed links whose framed
points are those of `ξ` with `ξ i` replaced by its sub-arc `t ↦ ξ i (edgeMap t₃ t)`.  Let the
end `e` of the rectangle `a u j` lie on this sub-arc and be the collar, to the depth `ε₁`,
where the parameter of `ξ i` is at least `c₁ < t₃`.  Then for some `ε > 0` the part of the
collar of depth at most `ε` beyond the parameter `t₃` misses all the links of the family. -/
theorem exists_pos_forall_collar_notMem {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    {i : Fin k} {c : ℝ} (hc : -1 ≤ c) {κ : ℝ × ℝ → W}
    (hκc : ContinuousOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1))
    (hκinj : InjOn κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t)
    {t₃ c₁ : ℝ} (hcc : c < c₁) (hct : c₁ < t₃) (ht₃ : t₃ < 1)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) b a)
    {j : Fin m} {e : Bool}
    (hje : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a u j) e (0, t) = ξ i (edgeMap t₃ t))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε₁, ∀ t ∈ Icc (-1 : ℝ) 1,
      c₁ ≤ edgeMap t₃ t → endGerm (a u j) e (s, t) = κ (s, edgeMap t₃ t)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε, ∀ τ ∈ Ioc t₃ 1,
      κ (s, τ) ∉ bandSet (b u) ∪ arcSet (a u) := by
  classical
  have ht₃' : -1 < t₃ := by linarith
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc t₃ 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc c 1 :=
    prod_mono_right (Icc_subset_Icc_left (by linarith))
  have hbdy : ∀ τ ∈ Icc c 1, κ (0, τ) ∈ I.boundary W := fun τ hτ =>
    (hκb (0, τ) ⟨⟨le_rfl, zero_le_one⟩, hτ⟩).2 rfl
  have hbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hacont : ∀ j', ContinuousOn (fun z : ℝ × ℝ × ℝ => a z.1 j' z.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := fun j' =>
    (hba.2.1 j').continuousOn.mono fun z hz => ⟨mem_univ _, hz.2⟩
  -- a rectangle which meets the far part of the framed point does so in the corner of `a u j`
  have hcorner : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j' : Fin m, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ τ ∈ Icc t₃ 1, a u j' p = κ (0, τ) → j' = j ∧ p = endFlip e (0, 1) := by
    intro u hu j' p hp τ hτ he
    have hτc : τ ∈ Icc c 1 := ⟨by linarith [hτ.1], hτ.2⟩
    rw [hκ0 τ hτc] at he
    exact (hba.2.2 u hu).eq_corner_of_apply_eq hξ ht₃' ht₃ (hje u hu) hp hτ
      (hκ0 τ hτc ▸ hbdy τ hτc) he
  -- the closed bands
  have hband : ∀ i' : Fin n, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), ∀ s ∈ Icc (0 : ℝ) ε,
        ∀ τ ∈ Icc c 1, b z.1 i' z.2 ≠ κ (s, τ) := fun i' =>
    exists_pos_forall_ne_of_isCompact hbox (hba.1 i').continuous.continuousOn hκc
      fun z hz τ hτ he => by
        have h1 := (hba.2.2 z.1 hz.1).1.2.2.2.2 i' z.2.1 z.2.2 (abs_le.2 hz.2.2)
        rw [show ((z.2.1, z.2.2) : ℝ × ℝ) = z.2 from rfl, he] at h1
        exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 h1 (hbdy τ hτ)
  -- the other rectangles
  have harc : ∀ j' : Fin m, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (j' ≠ j →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), ∀ s ∈ Icc (0 : ℝ) ε,
        ∀ τ ∈ Icc t₃ 1, a z.1 j' z.2 ≠ κ (s, τ)) := by
    intro j'
    by_cases hj : j' = j
    · exact ⟨1, one_pos, le_rfl, fun h => absurd hj h⟩
    · obtain ⟨ε, hε, hε1, h⟩ := exists_pos_forall_ne_of_isCompact hbox (hacont j')
        (hκc.mono hsub) fun z hz τ hτ he => hj (hcorner z.1 hz.1 j' z.2 hz.2 τ hτ he).1
      exact ⟨ε, hε, hε1, fun _ => h⟩
  -- the rectangle `a u j` off a neighbourhood of the corner
  have hUo : IsOpen {p : ℝ × ℝ | (endFlip e p).1 < ε₁ ∧ c₁ < edgeMap t₃ (endFlip e p).2} := by
    have h1 : Continuous fun p : ℝ × ℝ => (endFlip e p).1 :=
      continuous_fst.comp (contDiff_endFlip e).continuous
    have h2 : Continuous fun p : ℝ × ℝ => edgeMap t₃ (endFlip e p).2 := by
      unfold edgeMap
      exact ((continuous_const.mul (continuous_snd.comp (contDiff_endFlip e).continuous)).add
        continuous_const).div_const _
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_const h2)
  have hCj : IsCompact (Icc (0 : ℝ) 1 ×ˢ ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) \
      {p : ℝ × ℝ | (endFlip e p).1 < ε₁ ∧ c₁ < edgeMap t₃ (endFlip e p).2})) :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).diff hUo)
  obtain ⟨εj, hεj, hεj1, hj⟩ := exists_pos_forall_ne_of_isCompact hCj
    ((hacont j).mono (prod_mono_right sdiff_subset)) (hκc.mono hsub)
    fun z hz τ hτ he => hz.2.2 (by
      rw [(hcorner z.1 hz.1 j z.2 hz.2.1 τ hτ he).2]
      change (endFlip e (endFlip e (0, 1))).1 < ε₁ ∧
        c₁ < edgeMap t₃ (endFlip e (endFlip e (0, 1))).2
      rw [endFlip_endFlip, edgeMap_apply_one]
      exact ⟨hε₁, hct⟩)
  choose εb hεb0 hεb1 hεb using hband
  choose εa hεa0 hεa1 hεa using harc
  obtain ⟨ε₂, hε₂, hle₂⟩ := exists_pos_forall_le_of_finite εb hεb0
  obtain ⟨ε₃, hε₃, hle₃⟩ := exists_pos_forall_le_of_finite εa hεa0
  refine ⟨min εj (min ε₂ ε₃), lt_min hεj (lt_min hε₂ hε₃), (min_le_left _ _).trans hεj1,
    fun u hu s hs τ hτ hmem => ?_⟩
  have hτc : τ ∈ Icc c 1 := ⟨by linarith [hτ.1], hτ.2⟩
  have hτt : τ ∈ Icc t₃ 1 := ⟨hτ.1.le, hτ.2⟩
  have hs1 : s ≤ 1 := hs.2.trans ((min_le_left _ _).trans hεj1)
  rcases hmem with ⟨i', x, y, hy, he⟩ | ⟨j', p₁, p₂, hp0, hp1, hp2, he⟩
  · -- a closed band: reduce the first variable modulo `1`
    have hper := apply_add_int_of_periodic (f := b u i') ((hba.2.2 u hu).1.2.1 i') (-⌊x⌋) x y
    have hfr : b u i' (Int.fract x, y) = b u i' (x, y) := by
      rw [← hper, Int.fract]
      congr 2
      push_cast
      ring
    exact hεb i' (u, Int.fract x, y)
      ⟨hu, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, abs_le.1 hy⟩ s
      ⟨hs.1, hs.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hle₂ i')))⟩ τ hτc
      (hfr.trans he)
  · have hpm : (p₁, p₂) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hp0, hp1⟩, abs_le.1 hp2⟩
    by_cases hjj : j' = j
    · subst hjj
      by_cases hU : (endFlip e (p₁, p₂)).1 < ε₁ ∧ c₁ < edgeMap t₃ (endFlip e (p₁, p₂)).2
      · -- near the corner the rectangle is the collar
        have hfm := endFlip_mem (e := e) hpm
        have h1 := hcol u hu (endFlip e (p₁, p₂)).1 ⟨hfm.1.1, hU.1.le⟩
          (endFlip e (p₁, p₂)).2 hfm.2 hU.2.le
        rw [endGerm_eq_comp_endFlip, Function.comp_apply, endFlip_endFlip, he] at h1
        have hm := edgeMap_mem_Icc ht₃' hfm.2
        have hmem : ((endFlip e (p₁, p₂)).1, edgeMap t₃ (endFlip e (p₁, p₂)).2) ∈
            Icc (0 : ℝ) 1 ×ˢ Icc c 1 :=
          ⟨hfm.1, ⟨by linarith [hU.2], hm.2.trans ht₃.le⟩⟩
        have h2 := hκinj ⟨⟨hs.1, hs1⟩, hτc⟩ hmem h1
        have h3 : τ = edgeMap t₃ (endFlip e (p₁, p₂)).2 := congrArg Prod.snd h2
        linarith [hτ.1, hm.2]
      · exact hj (u, p₁, p₂) ⟨hu, hpm, hU⟩ s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ τ hτt he
    · exact hεa j' hjj (u, p₁, p₂) ⟨hu, hpm⟩ s
        ⟨hs.1, hs.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (hle₃ j')))⟩
        τ hτt he

omit [T2Space W] [TopologicalSpace W] in
/-- Up to the edge `t₃` the wing end is the end of the rectangle, in the parameter of the
framed point. -/
theorem wingEnd_eq_endGerm {a : ℝ × ℝ → W} {e : Bool} {κ : ℝ × ℝ → W} {t₃ c₁ c' ε₁ : ℝ}
    (ht₃ : -1 < t₃) (hc₁ : c₁ ≤ c')
    (hcol : ∀ s ∈ Icc (0 : ℝ) ε₁, ∀ t ∈ Icc (-1 : ℝ) 1, c₁ ≤ edgeMap t₃ t →
      endGerm a e (s, t) = κ (s, edgeMap t₃ t))
    {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) ε₁) (hτ : τ ∈ Icc (-1 : ℝ) t₃) :
    wingEnd a e κ t₃ c' (s, τ) = endGerm a e (s, (2 * τ - (t₃ - 1)) / (t₃ + 1)) := by
  unfold wingEnd
  split_ifs with h
  · rfl
  · have h1 := hcol s hs _ (div_mem_Icc_of_mem_Icc ht₃ hτ) (by
      rw [edgeMap_div ht₃]
      exact hc₁.trans (not_lt.1 h))
    rw [h1, edgeMap_div ht₃]

omit [T2Space W] [TopologicalSpace W] in
/-- From the parameter `c₁` on the wing end is the collar. -/
theorem wingEnd_eq_collar {a : ℝ × ℝ → W} {e : Bool} {κ : ℝ × ℝ → W} {t₃ c₁ c' ε₁ : ℝ}
    (hc₁ : -1 ≤ c₁) (hct : c' ≤ t₃)
    (hcol : ∀ s ∈ Icc (0 : ℝ) ε₁, ∀ t ∈ Icc (-1 : ℝ) 1, c₁ ≤ edgeMap t₃ t →
      endGerm a e (s, t) = κ (s, edgeMap t₃ t))
    {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) ε₁) (hτ : c₁ ≤ τ) :
    wingEnd a e κ t₃ c' (s, τ) = κ (s, τ) := by
  unfold wingEnd
  split_ifs with h
  · have ht₃ : -1 < t₃ := by
      have h' : τ < c' := h
      linarith
    have h1 := hcol s hs _ (div_mem_Icc_of_mem_Icc ht₃ ⟨hc₁.trans hτ, (le_of_lt h).trans hct⟩) (by
      rw [edgeMap_div ht₃]
      exact hτ)
    rw [h1, edgeMap_div ht₃]
  · rfl

/-- The change of coordinates from the parameter of the framed point at an end to the
rectangle is smooth. -/
theorem contDiff_endFlip_div (e : Bool) (t₃ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => endFlip e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1)) :=
  (contDiff_endFlip e).comp (contDiff_fst.prodMk
    (((contDiff_const.mul contDiff_snd).sub contDiff_const).div_const _))

/-- The change of coordinates from the parameter of the framed point at an end to the
rectangle sends `[0, 1] × [-1, t₃]` into the rectangle. -/
theorem endFlip_div_mem (e : Bool) {t₃ : ℝ} (ht₃ : -1 < t₃) {q : ℝ × ℝ}
    (hq1 : q.1 ∈ Icc (0 : ℝ) 1) (hq2 : q.2 ∈ Icc (-1 : ℝ) t₃) :
    endFlip e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  endFlip_mem ⟨hq1, div_mem_Icc_of_mem_Icc ht₃ hq2⟩

omit [T2Space W] [IsManifold I ∞ W] in
/-- **The wing end is smooth in families.**  Let the ends `e` of the rectangles `a u j` of a
smooth family be, to the depth `ε₁`, the smooth collar `κ` where the parameter of the framed
point is at least `c₁`.  Then the wing ends of the rectangles, glued from the ends up to the
parameter `c' > c₁` and the collar from there on, form a smooth family on
`[0, ε] × [-1, 1]`, for `ε ≤ ε₁`. -/
theorem contMDiffOn_wingEnd {c : ℝ} {κ : ℝ × ℝ → W}
    (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1))
    {t₃ c₁ c' : ℝ} (hc : -1 ≤ c) (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃)
    {a : ℝ → Fin m → ℝ × ℝ → W} {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    {e : Bool} {ε₁ : ℝ}
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε₁, ∀ t ∈ Icc (-1 : ℝ) 1,
      c₁ ≤ edgeMap t₃ t → endGerm (a u j) e (s, t) = κ (s, edgeMap t₃ t))
    {ε : ℝ} (hε : ε ≤ ε₁) (hε1 : ε ≤ 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => wingEnd (a q.1 j) e κ t₃ c' q.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1)) := by
  have ht₃ : -1 < t₃ := by linarith
  have hU₁ : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 < t₃} :=
    isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  have hU₂ : IsOpen {q : ℝ × ℝ × ℝ | c₁ < q.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  -- the part up to the edge
  have h₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => wingEnd (a q.1 j) e κ t₃ c' q.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) ∩ {q : ℝ × ℝ × ℝ | q.2.2 < t₃}) := by
    have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((q.1, endFlip e (q.2.1, (2 * q.2.2 - (t₃ - 1)) / (t₃ + 1))) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk ((contDiff_endFlip_div e t₃).comp contDiff_snd)
    refine (ha.comp hΦ.contMDiff.contMDiffOn fun q hq => ?_).congr fun q hq => ?_
    · exact ⟨mem_univ _, endFlip_div_mem e ht₃ ⟨hq.1.2.1.1, hq.1.2.1.2.trans hε1⟩
        ⟨hq.1.2.2.1, le_of_lt hq.2⟩⟩
    · have h := wingEnd_eq_endGerm (c' := c') ht₃ hc₁.le (hcol q.1 hq.1.1)
        (s := q.2.1) (τ := q.2.2) ⟨hq.1.2.1.1, hq.1.2.1.2.trans hε⟩ ⟨hq.1.2.2.1, le_of_lt hq.2⟩
      rw [endGerm_eq_comp_endFlip] at h
      exact h
  -- the part beyond the parameter `c₁`
  have h₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => wingEnd (a q.1 j) e κ t₃ c' q.2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) ∩ {q : ℝ × ℝ × ℝ | c₁ < q.2.2}) := by
    refine (hκs.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => ?_).congr fun q hq => ?_
    · exact ⟨⟨hq.1.2.1.1, hq.1.2.1.2.trans hε1⟩, ⟨by linarith [show c₁ < q.2.2 from hq.2],
        hq.1.2.2.2⟩⟩
    · exact wingEnd_eq_collar (by linarith) hct.le (hcol q.1 hq.1.1)
        (s := q.2.1) (τ := q.2.2) ⟨hq.1.2.1.1, hq.1.2.1.2.trans hε⟩ (le_of_lt hq.2)
  refine contMDiffOn_of_locally_contMDiffOn fun q _ => ?_
  rcases lt_or_ge q.2.2 t₃ with h | h
  · exact ⟨_, hU₁, h, h₁⟩
  · exact ⟨_, hU₂, show c₁ < q.2.2 by linarith, h₂⟩

/-- The derivative of the change of coordinates from the parameter of the framed point at an
end to the rectangle is injective: the change of coordinates has a smooth left inverse. -/
theorem injective_fderiv_endFlip_div (e : Bool) {t₃ : ℝ} (ht₃ : -1 < t₃) (q : ℝ × ℝ) :
    Function.Injective
      (fderiv ℝ (fun q : ℝ × ℝ => endFlip e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1))) q) := by
  set ρ : ℝ × ℝ → ℝ × ℝ := fun q => endFlip e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1)) with hρ
  set σ : ℝ × ℝ → ℝ × ℝ := fun p => ((endFlip e p).1, edgeMap t₃ (endFlip e p).2) with hσ
  have hρd : DifferentiableAt ℝ ρ q := (contDiff_endFlip_div e t₃).differentiable (by simp) q
  have hσd : DifferentiableAt ℝ σ (ρ q) := by
    have h1 : ContDiff ℝ ∞ σ := by
      unfold edgeMap at hσ
      rw [hσ]
      exact (contDiff_fst.comp (contDiff_endFlip e)).prodMk
        (((contDiff_const.mul (contDiff_snd.comp (contDiff_endFlip e))).add
          contDiff_const).div_const _)
    exact h1.differentiable (by simp) _
  have hid : σ ∘ ρ = id := by
    funext p
    simp only [hσ, hρ, Function.comp_apply, endFlip_endFlip, edgeMap_div ht₃, id_eq]
  have hcomp : fderiv ℝ (σ ∘ ρ) q = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [hid]
    exact fderiv_id
  rw [fderiv_comp q hσd hρd] at hcomp
  intro v w hvw
  have h1 := congrArg (fderiv ℝ σ (ρ q)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp] at h1
  exact h1

omit [T2Space W] [IsManifold I ∞ W] in
/-- **The wing end is immersed.**  Let the rectangle `a` be smooth and immersed, let `κ` be a
smooth immersed collar, and let the end `e` of `a` be the collar, to the depth `ε₁`, where the
parameter of the framed point is at least `c₁`.  Then the wing end of `a` is immersed on
`[0, ε] × [-1, 1]`, for `0 < ε ≤ ε₁`. -/
theorem injective_mfderivWithin_wingEnd {c : ℝ} {κ : ℝ × ℝ → W}
    (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc (0 : ℝ) 1 ×ˢ Icc c 1) q))
    {t₃ c₁ c' : ℝ} (hc : -1 ≤ c) (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃)
    {a : ℝ × ℝ → W}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hai : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
    {e : Bool} {ε₁ : ℝ}
    (hcol : ∀ s ∈ Icc (0 : ℝ) ε₁, ∀ t ∈ Icc (-1 : ℝ) 1, c₁ ≤ edgeMap t₃ t →
      endGerm a e (s, t) = κ (s, edgeMap t₃ t))
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ ε₁) (hε1 : ε ≤ 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (wingEnd a e κ t₃ c')
      (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) q) := by
  have ht₃ : -1 < t₃ := by linarith
  have hR : UniqueDiffOn ℝ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc hε0).prod (uniqueDiffOn_Icc (by norm_num))
  rcases lt_or_ge q.2 t₃ with h | h
  · -- the end of the rectangle
    have hU : IsOpen {q : ℝ × ℝ | q.2 < t₃} := isOpen_lt continuous_snd continuous_const
    have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∩ {q : ℝ × ℝ | q.2 < t₃}) :=
      hR.inter hU
    have hmaps : MapsTo (fun q : ℝ × ℝ => endFlip e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1)))
        (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∩ {q : ℝ × ℝ | q.2 < t₃})
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun p hp =>
      endFlip_div_mem e ht₃ ⟨hp.1.1.1, hp.1.1.2.trans hε1⟩ ⟨hp.1.2.1, le_of_lt hp.2⟩
    have hqD : q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∩ {q : ℝ × ℝ | q.2 < t₃} := ⟨hq, h⟩
    have h1 := KRel.injective_mfderivWithin_comp ha hD hmaps hqD
      ((contDiff_endFlip_div e t₃).differentiable (by simp) q)
      (injective_fderiv_endFlip_div e ht₃ q) (hai _ (hmaps hqD))
    rw [← mfderivWithin_inter (hU.mem_nhds h), mfderivWithin_congr_of_mem (fun p hp => ?_) hqD]
    · exact h1
    · have h2 := wingEnd_eq_endGerm (c' := c') ht₃ hc₁.le hcol (s := p.1) (τ := p.2)
        ⟨hp.1.1.1, hp.1.1.2.trans hε⟩ ⟨hp.1.2.1, le_of_lt hp.2⟩
      rw [endGerm_eq_comp_endFlip] at h2
      exact h2
  · -- the collar
    have hc₁q : c₁ < q.2 := by linarith
    have hU : IsOpen {q : ℝ × ℝ | c₁ < q.2} := isOpen_lt continuous_const continuous_snd
    have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∩ {q : ℝ × ℝ | c₁ < q.2}) :=
      hR.inter hU
    have hsub : Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∩ {q : ℝ × ℝ | c₁ < q.2} ⊆
        Icc (0 : ℝ) 1 ×ˢ Icc c 1 := fun p hp =>
      ⟨⟨hp.1.1.1, hp.1.1.2.trans hε1⟩, ⟨by linarith [show c₁ < p.2 from hp.2], hp.1.2.2⟩⟩
    have hqD : q ∈ Icc (0 : ℝ) ε ×ˢ Icc (-1 : ℝ) 1 ∩ {q : ℝ × ℝ | c₁ < q.2} := ⟨hq, hc₁q⟩
    rw [← mfderivWithin_inter (hU.mem_nhds hc₁q),
      mfderivWithin_congr_of_mem (f := κ) (fun p hp => ?_) hqD,
      mfderivWithin_subset hsub (hD q hqD).uniqueMDiffWithinAt
        ((hκs q (hsub hqD)).mdifferentiableWithinAt (by simp))]
    · exact hκi q (hsub hqD)
    · exact wingEnd_eq_collar (by linarith) hct.le hcol (s := p.1) (τ := p.2)
        ⟨hp.1.1.1, hp.1.1.2.trans hε⟩ (le_of_lt hp.2)

/-- **The wing end is an extension of the end.**  Let `κ` be a collar of the framed point
`ξ i` over `[c, 1]`: a smooth injective immersion of `[0, 1] × [c, 1]` which meets the boundary
exactly in its side of depth `0`, where it is `ξ i`.  Let `b u`, `a u` be a smooth family of
relative framed links whose framed points are those of `ξ` with `ξ i` replaced by its sub-arc
`t ↦ ξ i (edgeMap t₃ t)`, and let the end `e` of the rectangle `a u j` lie on this sub-arc and
be the collar, to the depth `ε₁`, where the parameter of `ξ i` is at least `c₁`.  Then, for
`c₁ < c' < t₃` and some depth `ε ≤ ε₁`, the wing ends of the rectangles `a u j`, which continue
their ends by the collar beyond the edge `t₃`, form a smooth family on `[0, ε] × [-1, 1]`, and
each of them is an extension of the end `e` of `a u j` with the constant edge `t₃`. -/
theorem exists_isEndExtension_wingEnd {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ)
    {i : Fin k} {c : ℝ} (hc : -1 ≤ c) {κ : ℝ × ℝ → W}
    (hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ κ (Icc 0 1 ×ˢ Icc c 1))
    (hκi : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I κ (Icc 0 1 ×ˢ Icc c 1) q))
    (hκinj : InjOn κ (Icc 0 1 ×ˢ Icc c 1))
    (hκb : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, κ q ∈ I.boundary W ↔ q.1 = 0)
    (hκ0 : ∀ t ∈ Icc c 1, κ (0, t) = ξ i t)
    {t₃ c₁ c' : ℝ} (hcc : c < c₁) (hc₁ : c₁ < c') (hct : c' < t₃) (ht₃ : t₃ < 1)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) b a)
    {j : Fin m} {e : Bool}
    (hje : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a u j) e (0, t) = ξ i (edgeMap t₃ t))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε₁, ∀ t ∈ Icc (-1 : ℝ) 1,
      c₁ ≤ edgeMap t₃ t → endGerm (a u j) e (s, t) = κ (s, edgeMap t₃ t)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => wingEnd (a q.1 j) e κ t₃ c' q.2)
        (Icc (0 : ℝ) 1 ×ˢ (Icc 0 ε ×ˢ Icc (-1) 1)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        IsEndExtension I (b u) (a u) j e ε (wingEnd (a u j) e κ t₃ c') fun _ => t₃ := by
  have ht₃' : -1 < t₃ := by linarith
  obtain ⟨ε₀, hε₀, -, hfree⟩ := exists_pos_forall_collar_notMem hξ hc hκs.continuousOn hκinj
    hκb hκ0 hcc (hc₁.trans hct) ht₃ hba hje hε₁ hcol
  have hε : 0 < min (min ε₀ ε₁) (1 / 2) := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hεε₀ : min (min ε₀ ε₁) (1 / 2) ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₁ : min (min ε₀ ε₁) (1 / 2) ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεh : min (min ε₀ ε₁) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hε1 : min (min ε₀ ε₁) (1 / 2) ≤ 1 := hεh.trans (by norm_num)
  have hjoint := contMDiffOn_wingEnd (c' := c') hκs hc hcc hc₁ hct (hba.2.1 j) hcol hεε₁ hε1
  refine ⟨_, hε, hεε₁, hjoint, fun u hu => ?_⟩
  obtain ⟨-, -, h3, h4, h5, -, h7, -, -⟩ := hba.2.2 u hu
  -- the two descriptions of the wing end
  have hE : ∀ q ∈ Icc (0 : ℝ) (min (min ε₀ ε₁) (1 / 2)) ×ˢ Icc (-1 : ℝ) 1, q.2 ≤ t₃ →
      wingEnd (a u j) e κ t₃ c' q =
        a u j (endFlip e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1))) := by
    intro q hq hqt
    have h := wingEnd_eq_endGerm (c' := c') ht₃' hc₁.le (hcol u hu) (s := q.1) (τ := q.2)
      ⟨hq.1.1, hq.1.2.trans hεε₁⟩ ⟨hq.2.1, hqt⟩
    rw [endGerm_eq_comp_endFlip] at h
    exact h
  have hK : ∀ q ∈ Icc (0 : ℝ) (min (min ε₀ ε₁) (1 / 2)) ×ˢ Icc (-1 : ℝ) 1, c₁ ≤ q.2 →
      wingEnd (a u j) e κ t₃ c' q = κ q := fun q hq hqc =>
    wingEnd_eq_collar (by linarith) hct.le (hcol u hu) (s := q.1) (τ := q.2)
      ⟨hq.1.1, hq.1.2.trans hεε₁⟩ hqc
  have hmemE : ∀ q ∈ Icc (0 : ℝ) (min (min ε₀ ε₁) (1 / 2)) ×ˢ Icc (-1 : ℝ) 1, q.2 ≤ t₃ →
      endFlip e (q.1, (2 * q.2 - (t₃ - 1)) / (t₃ + 1)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun q hq hqt => endFlip_div_mem e ht₃' ⟨hq.1.1, hq.1.2.trans hε1⟩ ⟨hq.2.1, hqt⟩
  have hmemK : ∀ q ∈ Icc (0 : ℝ) (min (min ε₀ ε₁) (1 / 2)) ×ˢ Icc (-1 : ℝ) 1, c₁ ≤ q.2 →
      q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1 := fun q hq hqc =>
    ⟨⟨hq.1.1, hq.1.2.trans hε1⟩, ⟨by linarith, hq.2.2⟩⟩
  -- injectivity, for two points in the order of their parameters
  have hinj : ∀ q₁ ∈ Icc (0 : ℝ) (min (min ε₀ ε₁) (1 / 2)) ×ˢ Icc (-1 : ℝ) 1,
      ∀ q₂ ∈ Icc (0 : ℝ) (min (min ε₀ ε₁) (1 / 2)) ×ˢ Icc (-1 : ℝ) 1, q₁.2 ≤ q₂.2 →
      wingEnd (a u j) e κ t₃ c' q₁ = wingEnd (a u j) e κ t₃ c' q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ hle heq
    rcases le_or_gt q₂.2 t₃ with h | h
    · rw [hE q₁ hq₁ (hle.trans h), hE q₂ hq₂ h] at heq
      have h1 := congrArg (endFlip e)
        (h5 j j _ (hmemE q₁ hq₁ (hle.trans h)) _ (hmemE q₂ hq₂ h) heq).2
      rw [endFlip_endFlip, endFlip_endFlip] at h1
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj h1
      have h2 := congrArg (edgeMap t₃) hsnd
      rw [edgeMap_div ht₃', edgeMap_div ht₃'] at h2
      exact Prod.ext hfst h2
    · have hc₂ : c₁ ≤ q₂.2 := by linarith
      rcases le_or_gt c₁ q₁.2 with h' | h'
      · rw [hK q₁ hq₁ h', hK q₂ hq₂ hc₂] at heq
        exact hκinj (hmemK q₁ hq₁ h') (hmemK q₂ hq₂ hc₂) heq
      · have hq₁t : q₁.2 ≤ t₃ := by linarith
        rw [hE q₁ hq₁ hq₁t, hK q₂ hq₂ hc₂] at heq
        have hm := hmemE q₁ hq₁ hq₁t
        exact absurd (Or.inr ⟨j, _, _, hm.1.1, hm.1.2, abs_le.2 hm.2, heq⟩)
          (hfree u hu q₂.1 ⟨hq₂.1.1, hq₂.1.2.trans hεε₀⟩ q₂.2 ⟨h, hq₂.2.2⟩)
  refine
    { pos := hε
      lt_one := by linarith
      contMDiffOn := hjoint.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun q hq => ⟨hu, hq⟩
      immersion := fun q hq => injective_mfderivWithin_wingEnd hκs hκi hc hcc hc₁ hct (h3 j)
        (h4 j) (hcol u hu) hε hεε₁ hε1 hq
      injOn := fun q₁ hq₁ q₂ hq₂ heq => ?_
      boundary := fun q hq => ?_
      edge_contDiff := contDiff_const
      edge_mem := fun _ _ => ⟨ht₃', ht₃.le⟩
      germ := fun s hs t ht => ?_
      free := fun s hs τ hτ => ?_ }
  · rcases le_total q₁.2 q₂.2 with h | h
    · exact hinj q₁ hq₁ q₂ hq₂ h heq
    · exact (hinj q₂ hq₂ q₁ hq₁ h heq.symm).symm
  · rcases le_or_gt c₁ q.2 with h | h
    · rw [hK q hq h]
      exact hκb q (hmemK q hq h)
    · have hqt : q.2 ≤ t₃ := by linarith
      rw [hE q hq hqt, ← regionBoundary_univ_eq_boundary, (h7 j _ (hmemE q hq hqt)).2,
        endFlip_fst_eq_iff]
      constructor
      · rintro (h0 | h0)
        · exact h0
        · have := hq.1.2
          change q.1 = 1 at h0
          linarith
      · exact fun h0 => Or.inl h0
  · have hm := edgeMap_mem_Icc ht₃' ht
    have h := wingEnd_eq_endGerm (c' := c') ht₃' hc₁.le (hcol u hu) (s := s)
      (τ := edgeMap t₃ t) ⟨hs.1, hs.2.trans hεε₁⟩ hm
    rw [div_edgeMap ht₃'] at h
    exact h
  · have hq : (s, τ) ∈ Icc (0 : ℝ) (min (min ε₀ ε₁) (1 / 2)) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hs, ⟨by linarith [hτ.1], hτ.2⟩⟩
    rw [hK (s, τ) hq (by linarith [hτ.1])]
    exact hfree u hu s ⟨hs.1, hs.2.trans hεε₀⟩ τ hτ

end Skein

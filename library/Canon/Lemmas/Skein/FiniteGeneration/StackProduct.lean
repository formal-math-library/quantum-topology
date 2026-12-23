/-
Stacks of core systems of a thickened surface and products in the skein algebra.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.Fibred.Cores
import Canon.Lemmas.Skein.Fibred.Reparam

/-!
# Stacks of core systems and products in the skein algebra

Let `F` be an oriented surface.  In the skein algebra of `F` the product of two classes is given
by stacking framed links of the thickened surface `F × ℝ`.  This file reads the product on core
systems (`Skein.Fibred.IsCoreSystem`): if a core system of `F × ℝ` splits into two subsystems,
the first above the second wherever a point of the first lies over the same point of the surface
as a point of the second, then the span of the classes of the framed links with these cores lies
in the product of the spans for the two subsystems.  No framing has to be followed: the span of
the framed links with given cores is cyclic (`Skein.Fibred.coreSpan_eq_span_singleton`), so one
framed link with thin bands suffices.

## Main results

* `Skein.Fibred.exists_pos_forall_band_mem`: thin bands lie in prescribed neighbourhoods of their
  cores.
* `Skein.Fibred.coreSpan_le_mul_of_above`: the span of a stack of two subsystems lies in the
  product of their spans.
* `Skein.Fibred.coreSpan_append_le_mul_of_above`: the same for a system given as two families
  written one after the other.
* `Skein.Fibred.coreSpan_le_mul_of_iUnion_range_eq`: the same for any core system whose points
  are the points of two given core systems.
* `Skein.Fibred.coreSpan_le_toSubmodule_of_forall_single`: if no point of a curve of a core system
  lies over the same point of the surface as a point of another curve, and the span of every
  single curve lies in a subalgebra, then so does the span of the system.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

section Thin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Finitely many positive numbers have a positive lower bound which is at most `1`. -/
theorem exists_pos_le_one_forall_le {n : ℕ} {δ : Fin n → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ i, w ≤ δ i := by
  induction n with
  | zero => exact ⟨1, one_pos, le_rfl, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨w, hw0, hw1, hw⟩ := ih (δ := fun i => δ i.succ) fun i => hδ i.succ
    refine ⟨min w (δ 0), lt_min hw0 (hδ 0), (min_le_left _ _).trans hw1, fun i => ?_⟩
    refine Fin.cases (min_le_right _ _) (fun j => ?_) i
    exact (min_le_left _ _).trans (hw j)

/-- **Thin bands stay near their cores.**  Let `b` be a family of bands and let `U i` be an open
set containing the core of the `i`-th band.  Then, for some width `w` with `0 < w ≤ 1`, the part
`|t| ≤ w` of the `i`-th band lies in `U i`, for every `i`. -/
theorem exists_pos_forall_band_mem {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {U : Fin n → Set M} (hU : ∀ i, IsOpen (U i)) (hcore : ∀ i s, b i (s, 0) ∈ U i) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ i s t, |t| ≤ w → b i (s, t) ∈ U i := by
  have hone : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ s t, |t| < δ → b i (s, t) ∈ U i := by
    intro i
    have hV : IsOpen (b i ⁻¹' U i) := (hU i).preimage (hb.1 i).continuous
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
    have hKV : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ b i ⁻¹' U i := by
      rintro ⟨s, t⟩ ⟨-, ht⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact hcore i s
    obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV hKV
    refine ⟨δ, hδ, fun s t ht => ?_⟩
    have hmem : (Int.fract s, t) ∈ Metric.thickening δ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(Int.fract s, 0), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      exact max_lt hδ ht
    have h1 : b i (Int.fract s, t) ∈ U i := hδV hmem
    have h2 := hb.apply_add_int i (Int.fract s) t ⌊s⌋
    rw [Int.fract_add_floor] at h2
    rw [h2]
    exact h1
  choose δ hδ hδU using hone
  obtain ⟨w, hw0, hw1, hw⟩ := exists_pos_le_one_forall_le (δ := fun i => δ i / 2)
    fun i => half_pos (hδ i)
  exact ⟨w, hw0, hw1, fun i s t ht => hδU i s t (by linarith [hw i, hδ i])⟩

end Thin

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- **A stack of two subsystems of cores.**  Let `c` be a core system of the thickened surface
`F × ℝ` whose curves are listed, without repetition, by the two maps `e₁` and `e₂` of indices,
every curve by one of them.  Suppose that whenever a point of a curve listed by `e₁` and a point
of a curve listed by `e₂` lie over the same point of `F`, the first one is the higher.  Then, in
the skein algebra of `F`, the span of the classes of the framed links with cores `c` lies in the
product of the span for the curves listed by `e₁` and the span for the curves listed by `e₂`. -/
theorem coreSpan_le_mul_of_above [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {n n₁ n₂ : ℕ}
    {c : Fin n → ℝ → F × ℝ} (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) {e₁ : Fin n₁ → Fin n}
    {e₂ : Fin n₂ → Fin n} (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hcover : ∀ i, i ∈ range e₁ ∨ i ∈ range e₂)
    (habove : ∀ i s j s', (c (e₁ i) s).1 = (c (e₂ j) s').1 → (c (e₂ j) s').2 < (c (e₁ i) s).2) :
    coreSpan (thickenedOrientation o) R A c ≤
      coreSpan (thickenedOrientation o) R A (fun i => c (e₁ i)) *
        coreSpan (thickenedOrientation o) R A (fun j => c (e₂ j)) := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨b, hb, hbc⟩ := hc.exists_isBandFamily hE3
  -- the two groups of cores are compact
  have hcomp : ∀ i, IsCompact (range (c i)) := fun i =>
    Function.Periodic.compact_of_continuous (hc.2.1 i) one_ne_zero (hc.1 i).continuous
  set K₁ : Set (F × ℝ) := ⋃ i, range (c (e₁ i)) with hK₁
  set K₂ : Set (F × ℝ) := ⋃ j, range (c (e₂ j)) with hK₂
  have hK₁c : IsCompact K₁ := isCompact_iUnion fun i => hcomp (e₁ i)
  have hK₂c : IsCompact K₂ := isCompact_iUnion fun j => hcomp (e₂ j)
  -- the pairs of points of which the first is the higher if they lie over the same point
  set W : Set ((F × ℝ) × (F × ℝ)) := {x | x.1.1 ≠ x.2.1} ∪ {x | x.2.2 < x.1.2} with hW
  have hWo : IsOpen W := by
    refine IsOpen.union ?_ ?_
    · exact isOpen_ne_fun (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    · exact isOpen_lt (continuous_snd.comp continuous_snd) (continuous_snd.comp continuous_fst)
  have hKW : K₁ ×ˢ K₂ ⊆ W := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, s', rfl⟩ := mem_iUnion.1 hy
    by_cases h : (c (e₁ i) s).1 = (c (e₂ j) s').1
    · exact Or.inr (habove i s j s' h)
    · exact Or.inl h
  obtain ⟨N₁, N₂, hN₁, hN₂, hKN₁, hKN₂, hNW⟩ := generalized_tube_lemma hK₁c hK₂c hWo hKW
  -- thin bands near the cores
  have hU : ∀ i, ∃ U : Set (F × ℝ), IsOpen U ∧ range (c i) ⊆ U ∧
      ((i ∈ range e₁ ∧ U = N₁) ∨ (i ∈ range e₂ ∧ U = N₂)) := by
    intro i
    rcases hcover i with h | h
    · obtain ⟨k, rfl⟩ := h
      exact ⟨N₁, hN₁, (subset_iUnion (fun i => range (c (e₁ i))) k).trans hKN₁,
        Or.inl ⟨⟨k, rfl⟩, rfl⟩⟩
    · obtain ⟨k, rfl⟩ := h
      exact ⟨N₂, hN₂, (subset_iUnion (fun j => range (c (e₂ j))) k).trans hKN₂,
        Or.inr ⟨⟨k, rfl⟩, rfl⟩⟩
  choose U hUo hUc hUN using hU
  obtain ⟨w, hw0, hw1, hw⟩ := exists_pos_forall_band_mem hb hUo
    fun i s => hUc i ⟨s, (hbc i s).symm⟩
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (thinBand w b) := hb.thinBand hw0 hw1
  have hb'c : ∀ i s, thinBand w b i (s, 0) = c i s := fun i s => by
    rw [thinBand_apply, mul_zero, hbc]
  have hmem : ∀ i s t, |t| ≤ 1 → thinBand w b i (s, t) ∈ U i := by
    intro i s t ht
    rw [thinBand_apply]
    refine hw i s _ ?_
    rw [abs_mul, abs_of_pos hw0]
    exact mul_le_of_le_one_right hw0.le ht
  -- the three framed links
  have hb₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => thinBand w b (e₁ i) := hb'.reindex he₁
  have hb₂ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun j => thinBand w b (e₂ j) := hb'.reindex he₂
  set L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨bandSet (thinBand w b), n, _, hb', rfl⟩ with hL
  set L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨bandSet fun i => thinBand w b (e₁ i), n₁, _, hb₁, rfl⟩ with hL₁
  set L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨bandSet fun j => thinBand w b (e₂ j), n₂, _, hb₂, rfl⟩ with hL₂
  have hunion : (L : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ)) := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      rcases hcover i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inl ⟨k, s, t, ht, rfl⟩
      · exact Or.inr ⟨k, s, t, ht, rfl⟩
    · rintro (⟨k, s, t, ht, rfl⟩ | ⟨k, s, t, ht, rfl⟩)
      · exact ⟨e₁ k, s, t, ht, rfl⟩
      · exact ⟨e₂ k, s, t, ht, rfl⟩
  -- no curve is listed by both maps
  have hdisj : ∀ i j, e₁ i ≠ e₂ j := by
    intro i j h
    have h1 := habove i 0 j 0 (by rw [h])
    rw [h] at h1
    exact lt_irrefl _ h1
  have hUe₁ : ∀ i, U (e₁ i) = N₁ := by
    intro i
    rcases hUN (e₁ i) with ⟨-, h⟩ | ⟨⟨j, hj⟩, -⟩
    · exact h
    · exact absurd hj.symm (hdisj i j)
  have hUe₂ : ∀ j, U (e₂ j) = N₂ := by
    intro j
    rcases hUN (e₂ j) with ⟨⟨i, hi⟩, -⟩ | ⟨-, h⟩
    · exact absurd hi (hdisj i j)
    · exact h
  have hd : ∀ x ∈ (L₁ : Set (F × ℝ)), ∀ y ∈ (L₂ : Set (F × ℝ)), x.1 = y.1 → y.2 < x.2 := by
    rintro x ⟨i, s, t, ht, rfl⟩ y ⟨j, s', t', ht', rfl⟩ hxy
    have hx : thinBand w b (e₁ i) (s, t) ∈ N₁ := hUe₁ i ▸ hmem (e₁ i) s t ht
    have hy : thinBand w b (e₂ j) (s', t') ∈ N₂ := hUe₂ j ▸ hmem (e₂ j) s' t' ht'
    rcases hNW (mk_mem_prod hx hy) with h | h
    · exact absurd hxy h
    · exact h
  have hprod := SkeinAlgebra.mk_mul_mk_of_above o R A hd hunion
  rw [coreSpan_eq_span_singleton (thickenedOrientation o) hE3 R A hb' hb'c (L := L) rfl,
    Submodule.span_singleton_le_iff_mem, ← hprod]
  refine Submodule.mul_mem_mul ?_ ?_
  · have h := mk_mem_coreSpan (thickenedOrientation o) R A hb₁ (L := L₁) rfl
    have hfun : (fun i s => thinBand w b (e₁ i) (s, 0)) = fun i => c (e₁ i) :=
      funext fun i => funext fun s => hb'c (e₁ i) s
    rwa [hfun] at h
  · have h := mk_mem_coreSpan (thickenedOrientation o) R A hb₂ (L := L₂) rfl
    have hfun : (fun j s => thinBand w b (e₂ j) (s, 0)) = fun j => c (e₂ j) :=
      funext fun j => funext fun s => hb'c (e₂ j) s
    rwa [hfun] at h

/-- **A stack of two families of cores.**  Let the families `c₁` and `c₂` of curves of the
thickened surface `F × ℝ`, written one after the other, form a core system, and suppose that
whenever a point of `c₁` and a point of `c₂` lie over the same point of `F`, the point of `c₁` is
the higher.  Then, in the skein algebra of `F`, the span of the classes of the framed links with
all these cores lies in the product of the span for `c₁` and the span for `c₂`. -/
theorem coreSpan_append_le_mul_of_above [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {n₁ n₂ : ℕ}
    {c₁ : Fin n₁ → ℝ → F × ℝ} {c₂ : Fin n₂ → ℝ → F × ℝ}
    (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (Fin.append c₁ c₂))
    (habove : ∀ i s j s', (c₁ i s).1 = (c₂ j s').1 → (c₂ j s').2 < (c₁ i s).2) :
    coreSpan (thickenedOrientation o) R A (Fin.append c₁ c₂) ≤
      coreSpan (thickenedOrientation o) R A c₁ * coreSpan (thickenedOrientation o) R A c₂ := by
  have h := coreSpan_le_mul_of_above hE o R A hc (e₁ := Fin.castAdd n₂) (e₂ := Fin.natAdd n₁)
    (Fin.castAdd_injective n₁ n₂) (Fin.natAdd_injective n₂ n₁)
    (fun i => Fin.addCases (fun k => Or.inl ⟨k, rfl⟩) (fun k => Or.inr ⟨k, rfl⟩) i)
    (fun i s j s' => by
      rw [Fin.append_left, Fin.append_right]
      exact habove i s j s')
  have h₁ : (fun i => Fin.append c₁ c₂ (Fin.castAdd n₂ i)) = c₁ :=
    funext fun i => Fin.append_left c₁ c₂ i
  have h₂ : (fun j => Fin.append c₁ c₂ (Fin.natAdd n₁ j)) = c₂ :=
    funext fun j => Fin.append_right c₁ c₂ j
  rwa [h₁, h₂] at h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Two core systems without common points, written one after the other, form a core system. -/
theorem IsCoreSystem.append {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n₁ n₂ : ℕ}
    {c₁ : Fin n₁ → ℝ → M} {c₂ : Fin n₂ → ℝ → M} (hc₁ : IsCoreSystem I c₁)
    (hc₂ : IsCoreSystem I c₂) (hd : ∀ i s j s', c₁ i s ≠ c₂ j s') :
    IsCoreSystem I (Fin.append c₁ c₂) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j s s' h => ?_, fun i => ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      exact hc₁.1 k
    · rw [Fin.append_right]
      exact hc₂.1 k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      exact hc₁.2.1 k
    · rw [Fin.append_right]
      exact hc₂.2.1 k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      exact hc₁.2.2.1 k
    · rw [Fin.append_right]
      exact hc₂.2.2.1 k
  · induction i using Fin.addCases with
    | left k =>
      induction j using Fin.addCases with
      | left l =>
        rw [Fin.append_left, Fin.append_left] at h
        obtain ⟨hkl, hs⟩ := hc₁.2.2.2.1 k l s s' h
        exact ⟨by rw [hkl], hs⟩
      | right l =>
        rw [Fin.append_left, Fin.append_right] at h
        exact absurd h (hd k s l s')
    | right k =>
      induction j using Fin.addCases with
      | left l =>
        rw [Fin.append_right, Fin.append_left] at h
        exact absurd h.symm (hd l s' k s)
      | right l =>
        rw [Fin.append_right, Fin.append_right] at h
        obtain ⟨hkl, hs⟩ := hc₂.2.2.2.1 k l s s' h
        exact ⟨by rw [hkl], hs⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      exact hc₁.2.2.2.2 k
    · rw [Fin.append_right]
      exact hc₂.2.2.2.2 k

/-- **A stack of two core systems, by its points.**  Let `c`, `c₁` and `c₂` be core systems of
the thickened surface `F × ℝ` such that the points of `c` are the points of `c₁` together with
the points of `c₂`, and suppose that whenever a point of `c₁` and a point of `c₂` lie over the
same point of `F`, the point of `c₁` is the higher.  Then, in the skein algebra of `F`, the span
of the classes of the framed links with cores `c` lies in the product of the span for `c₁` and
the span for `c₂`. -/
theorem coreSpan_le_mul_of_iUnion_range_eq [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) {n n₁ n₂ : ℕ}
    {c : Fin n → ℝ → F × ℝ} {c₁ : Fin n₁ → ℝ → F × ℝ} {c₂ : Fin n₂ → ℝ → F × ℝ}
    (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) (hc₁ : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c₁)
    (hc₂ : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c₂)
    (hrange : (⋃ i, range (c i)) = (⋃ i, range (c₁ i)) ∪ ⋃ j, range (c₂ j))
    (habove : ∀ i s j s', (c₁ i s).1 = (c₂ j s').1 → (c₂ j s').2 < (c₁ i s).2) :
    coreSpan (thickenedOrientation o) R A c ≤
      coreSpan (thickenedOrientation o) R A c₁ * coreSpan (thickenedOrientation o) R A c₂ := by
  have hd : ∀ i s j s', c₁ i s ≠ c₂ j s' := by
    intro i s j s' h
    have h1 := habove i s j s' (by rw [h])
    rw [h] at h1
    exact lt_irrefl _ h1
  have happ : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (Fin.append c₁ c₂) := hc₁.append hc₂ hd
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  have hrange' : (⋃ i, range (c i)) = ⋃ k, range (Fin.append c₁ c₂ k) := by
    rw [hrange]
    ext x
    simp only [mem_union, mem_iUnion, mem_range]
    constructor
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, rfl⟩)
      · exact ⟨Fin.castAdd n₂ i, s, by rw [Fin.append_left]⟩
      · exact ⟨Fin.natAdd n₁ j, s, by rw [Fin.append_right]⟩
    · rintro ⟨k, s, rfl⟩
      induction k using Fin.addCases with
      | left i => exact Or.inl ⟨i, s, by rw [Fin.append_left]⟩
      | right j => exact Or.inr ⟨j, s, by rw [Fin.append_right]⟩
  rw [coreSpan_eq_of_iUnion_range_eq (thickenedOrientation o) R A hc happ hrange']
  exact coreSpan_append_le_mul_of_above hE o R A happ habove

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A subsystem of a core system, listed without repetition in any order, is a core system. -/
theorem IsCoreSystem.reindex {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {σ : Fin n' → Fin n}
    (hσ : Function.Injective σ) : IsCoreSystem I fun j => c (σ j) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  refine ⟨fun j => h1 (σ j), fun j => h2 (σ j), fun j => h3 (σ j), fun j j' s s' h => ?_,
    fun j => h5 (σ j)⟩
  obtain ⟨hj, hk⟩ := h4 (σ j) (σ j') s s' h
  exact ⟨hσ hj, hk⟩

/-- The framed links without cores span the line of the unit of the skein algebra: the span for
the empty core system lies in every subalgebra. -/
theorem coreSpan_zero_le_toSubmodule [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R]
    (A : Rˣ) (S : Subalgebra R (SkeinModule (thickenedOrientation o) R A))
    (c : Fin 0 → ℝ → F × ℝ) :
    coreSpan (thickenedOrientation o) R A c ≤ Subalgebra.toSubmodule S := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨b, L, -, hL, -, rfl⟩
  have hempty : L = ∅ := FramedLink.ext (by
    rw [hL]
    ext y
    simp only [bandSet, mem_ofPred_eq, FramedLink.coe_empty, mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0)
  rw [hempty, ← SkeinAlgebra.one_def]
  exact S.one_mem

/-- **Systems of curves over disjoint parts of the surface.**  Let `c` be a core system of the
thickened surface `F × ℝ` such that no point of one curve lies over the same point of `F` as a
point of another curve, and let `S` be a subalgebra of the skein algebra of `F` which contains,
for every curve of the system, the classes of the framed links whose only core is this curve.
Then `S` contains the classes of the framed links with cores `c`: the curves are stacked one at
a time. -/
theorem coreSpan_le_toSubmodule_of_forall_single [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (S : Subalgebra R (SkeinModule (thickenedOrientation o) R A)) {n : ℕ}
    {c : Fin n → ℝ → F × ℝ} (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c)
    (hdisj : ∀ i j s s', i ≠ j → (c i s).1 ≠ (c j s').1)
    (hS : ∀ i, coreSpan (thickenedOrientation o) R A (fun _ : Fin 1 => c i) ≤
      Subalgebra.toSubmodule S) :
    coreSpan (thickenedOrientation o) R A c ≤ Subalgebra.toSubmodule S := by
  induction n with
  | zero => exact coreSpan_zero_le_toSubmodule o R A S c
  | succ n ih =>
    have hsucc : Function.Injective (Fin.succ : Fin n → Fin (n + 1)) := Fin.succ_injective n
    have hzero : Function.Injective (fun _ : Fin 1 => (0 : Fin (n + 1))) :=
      fun i j _ => Subsingleton.elim i j
    have h := coreSpan_le_mul_of_above hE o R A hc (e₁ := fun _ : Fin 1 => (0 : Fin (n + 1)))
      (e₂ := Fin.succ) hzero hsucc
      (fun i => Fin.cases (Or.inl ⟨0, rfl⟩) (fun k => Or.inr ⟨k, rfl⟩) i)
      (fun i s j s' hij => absurd hij (hdisj 0 j.succ s s' (Fin.succ_ne_zero j).symm))
    have htail := ih (c := fun j => c j.succ) (hc.reindex hsucc)
      (fun i j s s' hij => hdisj i.succ j.succ s s' fun h => hij (hsucc h)) fun i => hS i.succ
    refine h.trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    exact S.mul_mem (hS 0 hx) (htail hy)

end Stack

end Skein.Fibred

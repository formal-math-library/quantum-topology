/-
Ends of the thin bands of a family of germs of tangles: upward ends, distinct heights, thin bands
on the rectangle.
-/
import Canon.Lemmas.Skein.Wall.Basic

/-!
# The ends of thin bands

Let `(C u, A u)`, `0 ≤ u ≤ 1`, be a smooth family of germs of tangles with ends
(`Skein.KRel.IsTangleGermFamily`).  The thin bands `Skein.thinBand w` of a germ are the parts
`|s| ≤ w` of its transversals.  This file treats what the ends of the arcs ask of the width `w`,
uniformly in the time `u`, and reduces the statement that the thin bands parametrise a boundary
tangle (`Skein.IsTangleParam`) to conditions on the germ up to a given width.

## Main results

* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_strictMonoOn_height`: the height is strictly
  increasing on the parts `|s| ≤ ε` of the ends, for one `ε > 0` and all times.
* `Skein.KRel.IsTangleGermFamily.connectedComponentIn_end`: the end points of an arc stay over
  one connected component of the end locus.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_le_abs_height_sub`: the heights of two
  different ends over one component differ by at least a positive constant, at all times.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_end_height`: the parts `|s| ≤ ε` of two
  different ends over one component have disjoint ranges of heights.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_closed_ne_arc`: the thin closed bands do not
  meet the thin bands of the arcs.
* `Skein.KRel.contMDiffOn_thinBand_bandRect`,
  `Skein.KRel.injective_mfderivWithin_thinBand_bandRect`: a thin band of a map of the strip over
  `[0, 1]` is smooth on the rectangle `[0, 1] × [-1, 1]`, with injective differential along the
  rectangle where the map has injective differential along the strip.
* `Skein.KRel.IsTangleGerm.isTangleParam_thinBand`: the thin bands of width `w` of a germ of a
  tangle parametrise a boundary tangle as soon as the conditions along the cores hold up to a
  width `ε ≥ w`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-! ### Uniform widths along the ends -/

/-- An open set of the plane which contains the segment `[0, 1] × {0}` contains a strip
`[0, 1] × [-ε, ε]`. -/
private theorem exists_pos_forall_mem_of_isOpen {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ((u, 0) : ℝ × ℝ) ∈ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| ≤ ε → ((u, s) : ℝ × ℝ) ∈ P := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ P := by
    rintro ⟨u, s⟩ ⟨hu, hs⟩
    have hs0 : s = 0 := hs
    subst hs0
    exact h0 u hu
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_thickening_subset_open hP hsub
  refine ⟨δ / 2, by positivity, fun u hu s hs => hδsub ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(u, 0), ⟨hu, rfl⟩, ?_⟩
  have hd : dist ((u, s) : ℝ × ℝ) (u, 0) = |s| := by simp [Prod.dist_eq]
  rw [hd]
  linarith

/-- The transversal of an arc at a fixed parameter `t ∈ [0, 1]` of its core is smooth in the
time and the transversal variable. -/
theorem IsTangleGermFamily.contMDiff_transversal {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ => A q.1 j (t, q.2) := by
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, (t, q.2)) :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contMDiff
  exact (h.2.1 j).comp_contMDiff hι fun q => ⟨mem_univ _, ht, mem_univ _⟩

/-- The height along the transversal of an arc at a fixed parameter of its core is a smooth
function of the time and the transversal variable. -/
theorem IsTangleGermFamily.contDiff_height {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ fun q : ℝ × ℝ => (A q.1 j (t, q.2)).2 :=
  (contMDiff_snd.comp (h.contMDiff_transversal j ht)).contDiff

/-- The point of the surface under a point of the core of an arc depends continuously on the
time. -/
theorem IsTangleGermFamily.continuous_shadow {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Continuous fun u : ℝ => (A u j (t, 0)).1 :=
  continuous_fst.comp ((h.contMDiff_transversal j ht).continuous.comp
    (continuous_id.prodMk continuous_const))

/-- The two end parameters `0` and `1` lie in `[0, 1]`. -/
private theorem pair_subset_Icc : ({0, 1} : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
  rintro t (rfl | rfl)
  · exact left_mem_Icc.2 zero_le_one
  · exact right_mem_Icc.2 zero_le_one

/-- **Upward ends, with a uniform width.**  Along a family of germs of tangles the height is
strictly increasing on the part `|s| ≤ ε` of the transversals at the ends of the arcs, for one
`ε > 0` and all times. -/
theorem IsTangleGermFamily.exists_pos_forall_strictMonoOn_height
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      StrictMonoOn (fun s => (A u j (t, s)).2) (Icc (-ε) ε) := by
  have key : ∀ (j : Fin m) (t : ℝ), t ∈ ({0, 1} : Set ℝ) → ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun s => (A u j (t, s)).2) (Icc (-ε) ε) := by
    intro j t ht
    set g : ℝ × ℝ → ℝ := fun q => (A q.1 j (t, q.2)).2 with hg
    have hgs : ContDiff ℝ ∞ g := h.contDiff_height j (pair_subset_Icc ht)
    have hD : Continuous fun q : ℝ × ℝ => fderiv ℝ g q ((0 : ℝ), (1 : ℝ)) :=
      (hgs.continuous_fderiv (by simp)).clm_apply continuous_const
    have hderiv : ∀ u s : ℝ,
        deriv (fun s => g (u, s)) s = fderiv ℝ g (u, s) ((0 : ℝ), (1 : ℝ)) := by
      intro u s
      have h1 : HasFDerivAt g (fderiv ℝ g (u, s)) (u, s) :=
        ((hgs.differentiable (by simp)) (u, s)).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
      exact (h1.comp_hasDerivAt s h2).deriv
    have hP : IsOpen {q : ℝ × ℝ | 0 < fderiv ℝ g q ((0 : ℝ), (1 : ℝ))} :=
      isOpen_lt continuous_const hD
    obtain ⟨ε, hε, hεP⟩ := exists_pos_forall_mem_of_isOpen hP (fun u hu => by
      show 0 < fderiv ℝ g (u, 0) ((0 : ℝ), (1 : ℝ))
      rw [← hderiv]
      exact (h.2.2 u hu).end_upward j t ht)
    refine ⟨ε, hε, fun u hu => ?_⟩
    have hc : Continuous fun s : ℝ => g (u, s) :=
      hgs.continuous.comp (continuous_const.prodMk continuous_id)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [hderiv]
    exact hεP u hu x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  choose ε0 hε0 hmono0 using fun j => key j 0 (by simp)
  choose ε1 hε1 hmono1 using fun j => key j 1 (by simp)
  obtain ⟨δ0, hδ0, hδ0i⟩ := NormalBand.exists_pos_forall_le ε0 hε0
  obtain ⟨δ1, hδ1, hδ1i⟩ := NormalBand.exists_pos_forall_le ε1 hε1
  refine ⟨min δ0 δ1, lt_min hδ0 hδ1, fun u hu j t ht => ?_⟩
  rcases ht with rfl | rfl
  · exact (hmono0 j u hu).mono (Icc_subset_Icc
      (neg_le_neg ((min_le_left _ _).trans (hδ0i j))) ((min_le_left _ _).trans (hδ0i j)))
  · exact (hmono1 j u hu).mono (Icc_subset_Icc
      (neg_le_neg ((min_le_right _ _).trans (hδ1i j))) ((min_le_right _ _).trans (hδ1i j)))

/-- **The component of an end is constant in time.**  Along a family of germs of tangles the
end points of the arcs stay over one connected component of the end locus. -/
theorem IsTangleGermFamily.connectedComponentIn_end {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (j : Fin m) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    connectedComponentIn X (A u j (t, 0)).1 = connectedComponentIn X (A 0 j (t, 0)).1 := by
  set γ : ℝ → S := fun u => (A u j (t, 0)).1 with hγ
  have hγc : Continuous γ := h.continuous_shadow j (pair_subset_Icc ht)
  have hpre : IsPreconnected (γ '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image γ hγc.continuousOn
  have hsub : γ '' Icc (0 : ℝ) 1 ⊆ X := by
    rintro _ ⟨v, hv, rfl⟩
    exact ((h.2.2 v hv).end_vertical j t ht 0).2
  have h0 : γ 0 ∈ γ '' Icc (0 : ℝ) 1 := mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)
  have hmem : γ u ∈ connectedComponentIn X (γ 0) :=
    hpre.subset_connectedComponentIn h0 hsub (mem_image_of_mem γ hu)
  exact (connectedComponentIn_eq hmem).symm


/-- **Ends over one component stay apart.**  Along a family of germs of tangles, the heights of
two different ends over one connected component of the end locus differ by at least a positive
constant, at all times. -/
theorem IsTangleGermFamily.exists_pos_forall_le_abs_height_sub
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    ∃ g : ℝ, 0 < g ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ),
      ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (A u j (t, 0)).1 = connectedComponentIn X (A u j' (t', 0)).1 →
      ¬(j = j' ∧ t = t') → g ≤ |(A u j (t, 0)).2 - (A u j' (t', 0)).2| := by
  have key : ∀ (j j' : Fin m) (t t' : ℝ), t ∈ ({0, 1} : Set ℝ) → t' ∈ ({0, 1} : Set ℝ) →
      ∃ g : ℝ, 0 < g ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        connectedComponentIn X (A u j (t, 0)).1 = connectedComponentIn X (A u j' (t', 0)).1 →
        ¬(j = j' ∧ t = t') → g ≤ |(A u j (t, 0)).2 - (A u j' (t', 0)).2| := by
    intro j j' t t' ht ht'
    by_cases hne : j = j' ∧ t = t'
    · exact ⟨1, one_pos, fun u _ _ hn => absurd hne hn⟩
    by_cases h0 : connectedComponentIn X (A 0 j (t, 0)).1 =
        connectedComponentIn X (A 0 j' (t', 0)).1
    · set d : ℝ → ℝ := fun u => |(A u j (t, 0)).2 - (A u j' (t', 0)).2| with hd
      have hc : ∀ (k : Fin m) (τ : ℝ), τ ∈ ({0, 1} : Set ℝ) →
          Continuous fun u : ℝ => (A u k (τ, 0)).2 := fun k τ hτ =>
        (h.contDiff_height k (pair_subset_Icc hτ)).continuous.comp
          (continuous_id.prodMk continuous_const)
      have hdc : Continuous d := ((hc j t ht).sub (hc j' t' ht')).abs
      obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)) hdc.continuousOn
      have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < d u := by
        intro u hu
        have hsame : connectedComponentIn X (A u j (t, 0)).1 =
            connectedComponentIn X (A u j' (t', 0)).1 := by
          rw [h.connectedComponentIn_end hu j ht, h.connectedComponentIn_end hu j' ht', h0]
        refine abs_pos.2 fun hz => hne ?_
        exact (h.2.2 u hu).end_height j j' t ht t' ht' hsame (sub_eq_zero.1 hz)
      exact ⟨d u₀, hpos u₀ hu₀, fun u hu _ _ => hmin hu⟩
    · refine ⟨1, one_pos, fun u hu hsame _ => absurd ?_ h0⟩
      rw [← h.connectedComponentIn_end hu j ht, ← h.connectedComponentIn_end hu j' ht', hsame]
  have hmem : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ ({0, 1} : Set ℝ) := by
    intro b
    cases b <;> simp
  choose g hg hgap using fun x : Fin m × Fin m × Bool × Bool =>
    key x.1 x.2.1 (if x.2.2.1 then (1 : ℝ) else 0) (if x.2.2.2 then (1 : ℝ) else 0)
      (hmem _) (hmem _)
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le g hg
  refine ⟨δ, hδ, fun u hu j j' t ht t' ht' hsame hne => ?_⟩
  have hb : ∀ τ ∈ ({0, 1} : Set ℝ), ∃ b : Bool, τ = if b then (1 : ℝ) else 0 := by
    rintro τ (rfl | rfl)
    · exact ⟨false, by simp⟩
    · exact ⟨true, by simp⟩
  obtain ⟨b, rfl⟩ := hb t ht
  obtain ⟨b', rfl⟩ := hb t' ht'
  exact (hδi (j, j', b, b')).trans (hgap (j, j', b, b') u hu hsame hne)

/-- **Distinct heights over a component, with a uniform width.**  Along a family of germs of
tangles there is `ε > 0` such that at all times two points of the parts `|s| ≤ ε` of the
transversals at ends over one connected component of the end locus have the same height only if
they lie on the same end. -/
theorem IsTangleGermFamily.exists_pos_forall_end_height
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ),
      ∀ t' ∈ ({0, 1} : Set ℝ), ∀ s s' : ℝ, |s| ≤ ε → |s'| ≤ ε →
      connectedComponentIn X (A u j (t, 0)).1 = connectedComponentIn X (A u j' (t', 0)).1 →
      (A u j (t, s)).2 = (A u j' (t', s')).2 → j = j' ∧ t = t' := by
  obtain ⟨g, hg, hgap⟩ := h.exists_pos_forall_le_abs_height_sub
  have key : ∀ (j : Fin m) (t : ℝ), t ∈ ({0, 1} : Set ℝ) → ∃ ε : ℝ, 0 < ε ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| ≤ ε → |(A u j (t, s)).2 - (A u j (t, 0)).2| < g / 2 := by
    intro j t ht
    have hgs : Continuous fun q : ℝ × ℝ => (A q.1 j (t, q.2)).2 :=
      (h.contDiff_height j (pair_subset_Icc ht)).continuous
    have hgs0 : Continuous fun q : ℝ × ℝ => (A q.1 j (t, 0)).2 :=
      hgs.comp (continuous_fst.prodMk continuous_const)
    have hP : IsOpen {q : ℝ × ℝ | |(A q.1 j (t, q.2)).2 - (A q.1 j (t, 0)).2| < g / 2} :=
      isOpen_lt (hgs.sub hgs0).abs continuous_const
    exact exists_pos_forall_mem_of_isOpen hP fun u _ => by
      show |(A u j (t, 0)).2 - (A u j (t, 0)).2| < g / 2
      rw [sub_self, abs_zero]
      exact half_pos hg
  choose ε0 hε0 hnear0 using fun j => key j 0 (by simp)
  choose ε1 hε1 hnear1 using fun j => key j 1 (by simp)
  obtain ⟨δ0, hδ0, hδ0i⟩ := NormalBand.exists_pos_forall_le ε0 hε0
  obtain ⟨δ1, hδ1, hδ1i⟩ := NormalBand.exists_pos_forall_le ε1 hε1
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s : ℝ, |s| ≤ min δ0 δ1 →
      |(A u j (t, s)).2 - (A u j (t, 0)).2| < g / 2 := by
    intro u hu j t ht s hs
    rcases ht with rfl | rfl
    · exact hnear0 j u hu s (hs.trans ((min_le_left _ _).trans (hδ0i j)))
    · exact hnear1 j u hu s (hs.trans ((min_le_right _ _).trans (hδ1i j)))
  refine ⟨min δ0 δ1, lt_min hδ0 hδ1, fun u hu j j' t ht t' ht' s s' hs hs' hsame heq => ?_⟩
  by_contra hne
  have h1 := hgap u hu j j' t ht t' ht' hsame hne
  have h2 := hnear u hu j t ht s hs
  have h3 := hnear u hu j' t' ht' s' hs'
  rw [heq] at h2
  have h4 : |(A u j (t, 0)).2 - (A u j' (t', 0)).2| ≤
      |(A u j' (t', s')).2 - (A u j (t, 0)).2| + |(A u j' (t', s')).2 - (A u j' (t', 0)).2| := by
    have e : (A u j (t, 0)).2 - (A u j' (t', 0)).2 =
        -((A u j' (t', s')).2 - (A u j (t, 0)).2) + ((A u j' (t', s')).2 - (A u j' (t', 0)).2) := by
      ring
    rw [e]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith


/-! ### Closed bands and arcs -/

/-- **Closed bands stay away from the arcs, with a uniform width.**  Along a family of germs of
tangles there is `ε > 0` such that at all times no point of the parts `|x| ≤ ε` of the
transversals of the closed components lies on such a part of a transversal of an arc. -/
theorem IsTangleGermFamily.exists_pos_forall_closed_ne_arc [T2Space S]
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s x : ℝ) (j : Fin m),
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x' : ℝ, |x| ≤ ε → |x'| ≤ ε → C u i (s, x) ≠ A u j (t, x') := by
  have key : ∀ (i : Fin n) (j : Fin m), ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x x' : ℝ, |x| ≤ ε → |x'| ≤ ε →
        C u i (s, x) ≠ A u j (t, x') := by
    intro i j
    -- the points `(u, s, t, x, x')` with `t ∈ [0, 1]`
    set D : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := {p | p.2.2.1 ∈ Icc (0 : ℝ) 1} with hD
    have hDc : IsClosed D := isClosed_Icc.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
    set F : ℝ × ℝ × ℝ × ℝ × ℝ → (S × ℝ) × (S × ℝ) := fun p =>
      (C p.1 i (p.2.1, p.2.2.2.1), A p.1 j (p.2.2.1, p.2.2.2.2)) with hF
    have hF1 : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ => C p.1 i (p.2.1, p.2.2.2.1) :=
      (h.1 i).continuous.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
    have hF2 : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => A p.1 j (p.2.2.1, p.2.2.2.2)) D := by
      have hι : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ => (p.1, (p.2.2.1, p.2.2.2.2)) :=
        continuous_fst.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      exact (h.2.1 j).continuousOn.comp hι.continuousOn fun p hp => ⟨mem_univ _, hp, mem_univ _⟩
    have hFc : ContinuousOn F D := hF1.continuousOn.prodMk hF2
    have hZ : IsClosed (D ∩ F ⁻¹' Set.diagonal (S × ℝ)) :=
      hFc.preimage_isClosed_of_isClosed hDc isClosed_diagonal
    set K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
      Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) with hK
    have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_singleton.prod isCompact_singleton)))
    have hsub : K ⊆ (D ∩ F ⁻¹' Set.diagonal (S × ℝ))ᶜ := by
      rintro ⟨u, s, t, x, x'⟩ ⟨hu, -, ht, hx, hx'⟩ ⟨-, hmem⟩
      have hx0 : x = 0 := hx
      have hx0' : x' = 0 := hx'
      subst hx0 hx0'
      exact (h.2.2 u hu).closed_ne_arc i s j t ht hmem
    obtain ⟨δ, hδ, hδsub⟩ := hKc.exists_thickening_subset_open hZ.isOpen_compl hsub
    refine ⟨δ / 2, by positivity, fun u hu s hs t ht x x' hx hx' heq => ?_⟩
    have hmem : ((u, s, t, x, x') : ℝ × ℝ × ℝ × ℝ × ℝ) ∈ Metric.thickening δ K := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(u, s, t, 0, 0), ⟨hu, hs, ht, rfl, rfl⟩, ?_⟩
      have hd : dist ((u, s, t, x, x') : ℝ × ℝ × ℝ × ℝ × ℝ) (u, s, t, 0, 0) = max |x| |x'| := by
        simp [Prod.dist_eq]
      rw [hd]
      exact max_lt (by linarith) (by linarith)
    exact hδsub hmem ⟨ht, heq⟩
  choose ε hε hne using key
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le (fun x : Fin n × Fin m => ε x.1 x.2)
    (fun x => hε x.1 x.2)
  refine ⟨δ, hδ, fun u hu i s x j t ht x' hx hx' => ?_⟩
  set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀
  have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hs : s = s₀ + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
    rw [zsmul_eq_mul, mul_one] at this
    exact this.symm
  rw [hs, apply_add_int_of_periodic ((h.2.2 u hu).closed.2.1 i)]
  exact hne i j u hu s₀ hs₀mem t ht x x' (hx.trans (hδi (i, j))) (hx'.trans (hδi (i, j)))


/-! ### Thin bands of arcs on the rectangle -/

section Rect

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- The change of width sends the rectangle `[0, 1] × [-1, 1]` into the strip over `[0, 1]`. -/
theorem bandRect_subset_preimage_widthAffine (w : ℝ) :
    bandRect ⊆ widthAffine 0 w ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) :=
  fun _ hp => ⟨hp.1, mem_univ _⟩

/-- The rectangle `[0, 1] × [-1, 1]` has unique differentials. -/
theorem uniqueMDiffOn_bandRect : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) bandRect :=
  ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn

/-- The thin band of a map which is smooth on the strip over `[0, 1]` is smooth on the
rectangle. -/
theorem contMDiffOn_thinBand_bandRect {a : Fin m → ℝ × ℝ → M} {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ)) (w : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (thinBand w a j) bandRect :=
  ha.comp (contDiff_widthAffine 0 w).contMDiff.contMDiffOn
    (bandRect_subset_preimage_widthAffine w)

/-- The differential of a thin band along the rectangle is injective where the differential of
the map along the strip over `[0, 1]` is. -/
theorem injective_mfderivWithin_thinBand_bandRect {a : Fin m → ℝ × ℝ → M} {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ)) {w : ℝ} (hw : w ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (a j) (Icc (0 : ℝ) 1 ×ˢ univ)
      (widthAffine 0 w p))) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (thinBand w a j) bandRect p) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p := uniqueMDiffOn_bandRect p hp
  have hsub := bandRect_subset_preimage_widthAffine w
  have hmem : widthAffine 0 w p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hp.1, mem_univ _⟩
  have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (a j) (Icc (0 : ℝ) 1 ×ˢ univ)
      (widthAffine 0 w p) := (ha (widthAffine 0 w p) hmem).mdifferentiableWithinAt (by simp)
  have hfd := hasFDerivAt_widthAffine 0 w p
  have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w) bandRect p :=
    hfd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have hf' : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine 0 w) bandRect p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hfd.hasFDerivWithinAt.fderivWithin hu.uniqueDiffWithinAt
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (thinBand w a j) bandRect p =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (widthAffine 0 w p)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    have := mfderivWithin_comp p hg hf hsub hu
    rw [hf'] at this
    exact this
  rw [hcomp]
  exact hinj.comp (injective_fderiv_widthAffine hw)

end Rect

/-- **Thin bands of a germ of a tangle.**  The thin bands of width `w` of a germ of a tangle
parametrise a boundary tangle as soon as, up to a width `ε ≥ w`: the thin closed bands are
pairwise disjoint embedded annuli, the arcs are immersed, embedded, pairwise disjoint and
disjoint from the closed bands, the heights are strictly increasing along the ends, and the
ends over one component of the end locus have disjoint ranges of heights. -/
theorem IsTangleGerm.isTangleParam_thinBand {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGerm I X c a) {w ε : ℝ} (hw : 0 < w) (hwε : w ≤ ε)
    (hclosed : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (thinBand w c))
    (hinj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |x| ≤ ε → Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, x)))
    (heq : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ x x' : ℝ, |x| ≤ ε → |x'| ≤ ε →
      a j (t, x) = a j' (t', x') → j = j' ∧ t = t' ∧ x = x')
    (hne : ∀ (i : Fin n) (s x : ℝ) (j : Fin m), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x' : ℝ, |x| ≤ ε →
      |x'| ≤ ε → c i (s, x) ≠ a j (t, x'))
    (hmono : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (a j (t, s)).2) (Icc (-ε) ε))
    (hheight : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ), ∀ s s' : ℝ, |s| ≤ ε →
      |s'| ≤ ε →
      connectedComponentIn X (a j (t, 0)).1 = connectedComponentIn X (a j' (t', 0)).1 →
      (a j (t, s)).2 = (a j' (t', s')).2 → j = j' ∧ t = t') :
    IsTangleParam I X (thinBand w c) (thinBand w a) := by
  have habs : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → |w * s| ≤ ε := fun s hs => by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le (abs_le.2 hs)).trans hwε
  have hmem : ∀ s : ℝ, s ∈ Icc (-1 : ℝ) 1 → w * s ∈ Icc (-ε) ε := fun s hs => abs_le.1 (habs s hs)
  have happ : ∀ (j : Fin m) (p : ℝ × ℝ), thinBand w a j p = a j (p.1, w * p.2) := fun j p =>
    thinBand_apply w a j p.1 p.2
  have hbdry : ∀ (j : Fin m) (p : ℝ × ℝ), p ∈ bandRect →
      (thinBand w a j p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) := fun j p hp => by
    rw [happ]
    exact h.mem_boundary_iff j p.1 hp.1 (w * p.2)
  have hends : ∀ p ∈ bandSystemSet (thinBand w c) (thinBand w a),
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), ∃ s ∈ Icc (-1 : ℝ) 1,
        p = a j (t, w * s) := by
    rintro p (⟨i, s, t, ht, rfl⟩ | hp) hpb
    · exact absurd hpb (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hclosed.2.2.2.2 i s t ht))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨q, hq, rfl⟩ := hj
      exact ⟨j, q.1, (hbdry j q hq).1 hpb, q.2, hq.2, happ j q⟩
  refine ⟨⟨hclosed, fun j => contMDiffOn_thinBand_bandRect (h.contMDiffOn j) w, fun j p hp => ?_,
    fun j j' p hp p' hp' hpp => ?_, hbdry, ?_⟩, fun j t ht s hs => ?_, fun j t ht => ?_,
    fun p hp q hq hpb hqb hcomp hpq => ?_⟩
  · refine injective_mfderivWithin_thinBand_bandRect (h.contMDiffOn j) hw.ne' hp ?_
    have e : widthAffine 0 w p = (p.1, w * p.2) := by simp [widthAffine]
    rw [e]
    exact hinj j p.1 hp.1 (w * p.2) (habs p.2 hp.2)
  · rw [happ, happ] at hpp
    obtain ⟨hj, h1, h2⟩ := heq j j' p.1 hp.1 p'.1 hp'.1 (w * p.2) (w * p'.2) (habs p.2 hp.2)
      (habs p'.2 hp'.2) hpp
    exact ⟨hj, Prod.ext h1 (mul_left_cancel₀ hw.ne' h2)⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, hqe⟩ := hj
    rw [happ, thinBand_apply] at hqe
    exact hne i s (w * t) j q.1 hq.1 (w * q.2) (habs t (abs_le.1 ht)) (habs q.2 hq.2) hqe.symm
  · have h1 := h.end_vertical j t ht (w * s)
    have h2 : thinBand w a j (t, 0) = a j (t, 0) := by rw [happ, mul_zero]
    rw [happ, h2]
    exact ⟨h1.1 ▸ h1.2, h1.1⟩
  · intro s hs s' hs' hss'
    show (thinBand w a j (t, s)).2 < (thinBand w a j (t, s')).2
    rw [happ, happ]
    exact hmono j t ht (hmem s hs) (hmem s' hs') (mul_lt_mul_of_pos_left hss' hw)
  · obtain ⟨j, t, ht, s, hs, rfl⟩ := hends p hp hpb
    obtain ⟨j', t', ht', s', hs', rfl⟩ := hends q hq hqb
    rw [(h.end_vertical j t ht (w * s)).1, (h.end_vertical j' t' ht' (w * s')).1] at hcomp
    obtain ⟨rfl, rfl⟩ := hheight j j' t ht t' ht' (w * s) (w * s') (habs s hs) (habs s' hs')
      hcomp hpq
    have := (hmono j t ht).injOn (hmem s hs) (hmem s' hs') hpq
    rw [this]

end Skein.KRel

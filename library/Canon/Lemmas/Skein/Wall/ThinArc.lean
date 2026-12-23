/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.StripSlice

/-!
# Thin bands along the arcs of a family of germs of tangles

The components with ends of a germ of a tangle (`Skein.KRel.IsTangleGerm`) are maps of the strip
`[0, 1] × ℝ` which are controlled only along their cores `t ↦ a j (t, 0)`.  This file shows that
for a smooth family of germs the control extends to the bands of a width which does not depend
on the time: near the cores the arcs of the family are immersions of the strip, and they are
injective and pairwise disjoint.  (That they do not meet the closed components is
`Skein.KRel.IsTangleGermFamily.exists_pos_forall_closed_ne_arc`.)

The first part has the two compactness arguments for the slices of a map of a product
`P × E₂` which is smooth on `univ ×ˢ s`: injectivity of the differentials within `s` of the
slices spreads from a compact set to the points of `univ ×ˢ s` at a positive distance, and
injectivity of the slices spreads from the zero level of a continuous function to a positive
level.  The second part applies them to families of maps of the strip into a manifold, and the
third part reads the results for families of germs of tangles.

## Main results

* `Skein.KRel.exists_pos_forall_injective_mfderivWithin_slice_prod`,
  `Skein.KRel.exists_pos_forall_eq_slice_prod`: immersion and injectivity of the slices near a
  compact set, uniformly.
* `Skein.KRel.exists_pos_forall_injective_mfderivWithin_of_arcs`,
  `Skein.KRel.exists_pos_forall_eq_of_arcs`: a family of arcs on the strip which are immersed
  and embedded along their cores is so on bands of a uniform width.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_injective_mfderivWithin`,
  `Skein.KRel.IsTangleGermFamily.exists_pos_forall_arc_eq`: the same for a smooth family of
  germs of tangles.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KRel

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-! ### Uniform statements near a compact set -/

/-- Immersion near a compact set, uniformly.  If the differentials within `D` of the slices of a
map of `P × E₂` that is smooth on `univ ×ˢ D` are injective at the points of a compact subset
`K₀` of `univ ×ˢ D`, they are injective at all points of `univ ×ˢ D` within some positive
distance of `K₀`. -/
theorem exists_pos_forall_injective_mfderivWithin_slice_prod [FiniteDimensional ℝ E₂] {D : Set E₂}
    (hD : UniqueDiffOn ℝ D) {Φ : P × E₂ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, P × E₂) I ∞ Φ (univ ×ˢ D)) {K₀ : Set (P × E₂)}
    (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ univ ×ˢ D)
    (hinj : ∀ x ∈ K₀, Function.Injective
      (mfderivWithin 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x.1, q)) D x.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.thickening δ K₀ ∩ univ ×ˢ D, Function.Injective
      (mfderivWithin 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x.1, q)) D x.2) := by
  have key : ∀ x₀ ∈ K₀, ∃ u : Set (P × E₂), IsOpen u ∧ x₀ ∈ u ∧ u ∩ univ ×ˢ D ⊆
      {x | Function.Injective (mfderivWithin 𝓘(ℝ, E₂) I (fun q : E₂ => Φ (x.1, q)) D x.2)} :=
    fun x₀ hx₀ => mem_nhdsWithin.1
      (eventually_injective_mfderivWithin_slice_prod hD hΦ (hK₀D hx₀) (hinj x₀ hx₀))
  choose! u hu using key
  have hVo : IsOpen (⋃ x₀ ∈ K₀, u x₀) := isOpen_biUnion fun x₀ hx₀ => (hu x₀ hx₀).1
  have hsub : K₀ ⊆ ⋃ x₀ ∈ K₀, u x₀ := fun x hx => mem_biUnion hx (hu x hx).2.1
  obtain ⟨δ, hδ, hδsub⟩ := hK₀.exists_thickening_subset_open hVo hsub
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨x₀, hx₀, hxu⟩ := mem_iUnion₂.1 (hδsub hx.1)
  exact (hu x₀ hx₀).2.2 ⟨hxu, hx.2⟩

/-- Embedding near the zero level, uniformly.  Let `Φ j` be finitely many maps of `P × E₂` that
are smooth on `univ ×ˢ D`, for a convex set `D`, let `K` be a compact subset of `univ ×ˢ D` and
`h` a continuous level function.  Suppose that two points of `K` at level `≤ 0` with the same
parameter and the same image lie on the same map and coincide, and that the differentials within
`D` of the slices are injective at the points of `K` at level `≤ 0`.  Then two points of `K` at
level `≤ ε` with the same parameter and the same image lie on the same map and coincide, for
some `ε > 0`. -/
theorem exists_pos_forall_eq_slice_prod [T2Space M] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E₂]
    {m : ℕ} {D : Set E₂} (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) {Φ : Fin m → P × E₂ → M}
    (hΦ : ∀ j, ContMDiffOn 𝓘(ℝ, P × E₂) I ∞ (Φ j) (univ ×ˢ D)) {K : Set (P × E₂)}
    (hK : IsCompact K) (hKD : K ⊆ univ ×ˢ D) {h : P × E₂ → ℝ} (hh : Continuous h)
    (h0 : ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → x.1 = y.1 → Φ i x = Φ j y →
      i = j ∧ x = y)
    (hinj : ∀ j, ∀ x ∈ K, h x ≤ 0 → Function.Injective
      (mfderivWithin 𝓘(ℝ, E₂) I (fun q : E₂ => Φ j (x.1, q)) D x.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, ∀ x ∈ K, ∀ y ∈ K, h x ≤ ε → h y ≤ ε → x.1 = y.1 → Φ i x = Φ j y →
      i = j ∧ x = y := by
  -- the maps on the subspace `univ ×ˢ D`
  set Ψ : Fin m → ((univ : Set P) ×ˢ D : Set (P × E₂)) → P × M :=
    fun j x => ((x : P × E₂).1, Φ j x) with hΨ
  have hΨc : ∀ j, Continuous (Ψ j) := fun j =>
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((hΦ j).continuousOn.comp_continuous continuous_subtype_val fun x => x.2)
  set K' : Set ((univ : Set P) ×ˢ D : Set (P × E₂)) := Subtype.val ⁻¹' K with hK'
  have hK'c : IsCompact K' := by
    rw [Subtype.isCompact_iff, hK', Subtype.image_preimage_coe, inter_eq_right.2 hKD]
    exact hK
  have hh' : Continuous fun x : ((univ : Set P) ×ˢ D : Set (P × E₂)) => h x :=
    hh.comp continuous_subtype_val
  have h0' : ∀ i j, ∀ x ∈ K', ∀ y ∈ K', h x ≤ 0 → h y ≤ 0 → Ψ i x = Ψ j y →
      i = j ∧ ∃ (k : ℤ) (U : Set ((univ : Set P) ×ˢ D : Set (P × E₂))), IsOpen U ∧
        InjOn (Ψ i) U ∧ x ∈ U ∧ (fun _ : ℤ => id) k y ∈ U := by
    intro i j x hx y hy hx0 hy0 heq
    simp only [hΨ, Prod.mk.injEq] at heq
    obtain ⟨hij, hxy⟩ := h0 i j x hx y hy hx0 hy0 heq.1 heq.2
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_prodMk_of_injective_mfderivWithin_slice_prod hD
      hconv (hΦ i) (x₀ := (x : P × E₂)) x.2 (hinj i x hx hx0)
    refine ⟨hij, 0, Subtype.val ⁻¹' interior U₀, isOpen_interior.preimage continuous_subtype_val,
      fun a ha b hb hab => ?_, mem_interior_iff_mem_nhds.2 hU₀, ?_⟩
    · exact Subtype.ext (hU₀inj ⟨interior_subset ha, a.2⟩ ⟨interior_subset hb, b.2⟩ hab)
    · rw [← Subtype.ext hxy]
      exact mem_interior_iff_mem_nhds.2 hU₀
  obtain ⟨ε, hε, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc
    (fun _ => continuous_id) hK'c hh' h0'
  refine ⟨ε, hε, fun i j x hx y hy hxε hyε h1 heq => ?_⟩
  obtain ⟨hij, -, U, -, hUinj, hxU, hyU⟩ := hmain i j ⟨x, hKD hx⟩ hx ⟨y, hKD hy⟩ hy hxε hyε
    (Prod.ext h1 heq)
  subst hij
  exact ⟨rfl, congrArg Subtype.val (hUinj hxU hyU (Prod.ext h1 heq))⟩

/-! ### Families of arcs on the strip -/

/-- Immersion near the cores of arcs, with a uniform width.  Let `A u j`, `u ∈ [0, 1]`, be a
family of maps of the closed strip `[0, 1] × ℝ`, jointly smooth in `u` and the point of the
strip, whose differentials within the strip are injective along the cores `t ↦ A u j (t, 0)`.
Then there is `ε > 0` such that the differential of `A u j` within the strip is injective at
every point `(t, s)` of the strip with `|s| ≤ ε`. -/
theorem exists_pos_forall_injective_mfderivWithin_of_arcs {m : ℕ} {A : ℝ → Fin m → ℝ × ℝ → M}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A u j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| ≤ ε →
      Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A u j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, s)) := by
  have key : ∀ j : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ s : ℝ, |s| ≤ ε → Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A u j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, s)) := by
    intro j
    set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ {0}) with hK₀
    have hK₀c : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
    have hK₀D : K₀ ⊆ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ) :=
      fun x hx => ⟨mem_univ _, hx.2.1, mem_univ _⟩
    obtain ⟨δ, hδ, hδP⟩ := exists_pos_forall_injective_mfderivWithin_slice_prod
      uniqueDiffOn_strip (hA j) hK₀c hK₀D (by
        rintro ⟨u, t, s⟩ ⟨hu, ht, hs⟩
        have hs0 : s = 0 := hs
        subst hs0
        exact himm u hu j t ht)
    refine ⟨δ / 2, by positivity, fun u hu t ht s hs => ?_⟩
    have hx : ((u, (t, s)) : ℝ × ℝ × ℝ) ∈ Metric.thickening δ K₀ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(u, (t, 0)), ⟨hu, ht, rfl⟩, ?_⟩
      have hd : dist ((u, (t, s)) : ℝ × ℝ × ℝ) (u, (t, 0)) = |s| := by
        simp [Prod.dist_eq]
      rw [hd]
      linarith
    exact hδP (u, (t, s)) ⟨hx, mem_univ _, ht, mem_univ _⟩
  choose ε hε hεi using key
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun u hu j t ht s hs => hεi j u hu t ht s (hs.trans (hδi j))⟩

/-- Injectivity near the cores of arcs, with a uniform width.  Let `A u j`, `u ∈ [0, 1]`, be a
family of maps of the closed strip `[0, 1] × ℝ`, jointly smooth in `u` and the point of the
strip, whose differentials within the strip are injective along the cores `t ↦ A u j (t, 0)`
and whose cores are embedded and pairwise disjoint.  Then there is `ε > 0` such that two points
`(t, s)`, `(t', s')` of the strip with `|s|, |s'| ≤ ε` have the same image under `A u j` and
`A u j'` only if `j = j'` and the points coincide. -/
theorem exists_pos_forall_eq_of_arcs [T2Space M] {m : ℕ} {A : ℝ → Fin m → ℝ × ℝ → M}
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (A u j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      A u j (t, 0) = A u j' (t', 0) → j = j' ∧ t = t') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ∀ s s' : ℝ, |s| ≤ ε → |s'| ≤ ε → A u j (t, s) = A u j' (t', s') →
        j = j' ∧ t = t' ∧ s = s' := by
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1) with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKD : K ⊆ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx => ⟨mem_univ _, hx.2.1, mem_univ _⟩
  have hhc : Continuous fun x : ℝ × ℝ × ℝ => |x.2.2| := (continuous_snd.comp continuous_snd).abs
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_pos_forall_eq_slice_prod uniqueDiffOn_strip
    convex_strip hA hK hKD hhc
    (by
      rintro i j ⟨u, t, s⟩ ⟨hu, ht, -⟩ ⟨u', t', s'⟩ ⟨-, ht', -⟩ hs hs' huu heq
      have hs0 : s = 0 := abs_nonpos_iff.1 hs
      have hs0' : s' = 0 := abs_nonpos_iff.1 hs'
      have huu' : u = u' := huu
      subst hs0 hs0' huu'
      obtain ⟨hij, htt⟩ := hinj u hu i j t ht t' ht' heq
      exact ⟨hij, by rw [htt]⟩)
    (by
      rintro j ⟨u, t, s⟩ ⟨hu, ht, -⟩ hs
      have hs0 : s = 0 := abs_nonpos_iff.1 hs
      subst hs0
      exact himm u hu j t ht)
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun u hu j j' t ht t' ht' s s' hs hs' heq => ?_⟩
  have hs1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
  have hs1' : |s'| ≤ 1 := hs'.trans (min_le_right _ _)
  obtain ⟨hjj, hxy⟩ := hmain j j' (u, t, s) ⟨hu, ht, abs_le.1 hs1⟩ (u, t', s')
    ⟨hu, ht', abs_le.1 hs1'⟩ (hs.trans (min_le_left _ _)) (hs'.trans (min_le_left _ _)) rfl heq
  simp only [Prod.mk.injEq, true_and] at hxy
  exact ⟨hjj, hxy.1, hxy.2⟩

end Slices

/-! ### Families of germs of tangles -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : Set S} {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
  {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The arcs of a smooth family of germs of tangles are immersions of the strip near their
cores, with a width which does not depend on the time: the differential of `A u j` within the
strip `[0, 1] × ℝ` is injective at the points `(t, a)` with `|a| ≤ ε`. -/
theorem IsTangleGermFamily.exists_pos_forall_injective_mfderivWithin
    (h : IsTangleGermFamily I X C A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, |a| ≤ ε →
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (A u j)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, a)) :=
  exists_pos_forall_injective_mfderivWithin_of_arcs h.contMDiffOn
    fun _ hu j t ht => (h.isTangleGerm hu).injective_mfderivWithin j t ht

/-- The arcs of a smooth family of germs of tangles are injective and pairwise disjoint near
their cores, with a width which does not depend on the time: two points `(t, a)`, `(t', a')` of
the strip with `|a|, |a'| ≤ ε` have the same image under `A u j` and `A u j'` only if `j = j'`
and the points are equal. -/
theorem IsTangleGermFamily.exists_pos_forall_arc_eq [T2Space S]
    (h : IsTangleGermFamily I X C A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ∀ a a' : ℝ, |a| ≤ ε → |a'| ≤ ε → A u j (t, a) = A u j' (t', a') →
        j = j' ∧ t = t' ∧ a = a' :=
  exists_pos_forall_eq_of_arcs h.contMDiffOn
    (fun _ hu j t ht => (h.isTangleGerm hu).injective_mfderivWithin j t ht)
    fun _ hu => (h.isTangleGerm hu).arc_injective

end Family

end Skein.KRel

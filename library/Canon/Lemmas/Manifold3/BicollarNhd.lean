/-
Bicollar neighbourhoods of subsets of a topological space: constructions and transport.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Bicollar neighbourhoods

A bicollar neighbourhood of a subset `S` of a space `M`, relative to a subset `B` (the boundary of
`M`), is an embedding `h : S × [-1, 1] → M` with `h (x, 0) = x` whose image is a neighbourhood of
`S` and which carries the part of `S × [-1, 1]` over `S ∩ B` onto the part of its image in `B`.
The statements of this file are written out with these four clauses, so that they do not depend on
a definition file.

* `Topology.IsBicollared e`: the map `e` extends to an embedding of the product of its domain
  with `[-1, 1]`; no neighbourhood is asked for.

* `Manifold3.image_fst_mem_eq_range_inter_iff`: the last clause says that `h (x, t) ∈ B` if and
  only if `x ∈ B`.
* `Manifold3.exists_bicollarNhd_of_isOpenEmbedding_real`: an open embedding of `X × ℝ` gives a
  bicollar neighbourhood of its zero level.
* `Manifold3.exists_bicollarNhd_image_homeomorph`: transport along a homeomorphism.
* `Manifold3.exists_bicollarNhd_subset_of_isOpen`: a compact set with a bicollar neighbourhood has
  one inside any given open set that contains it.
* `Manifold3.exists_isOpenEmbedding_real_of_bicollarNhd`: a compact set with a bicollar
  neighbourhood is the zero level of an open embedding of its product with the line.
-/

open Set Topology

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `e : X → Y` extends to an embedded product: there is a topological embedding `b` of
`X × [-1, 1]` into `Y` whose restriction to the middle level `X × {0}` is `e`.  This is weaker
than having a bicollar neighbourhood, since the image of `b` is not asked to be a neighbourhood
of the image of `e`; it serves as an obstruction (a Möbius band in a solid torus has no such
product) and as the first step towards a bicollar neighbourhood.  For a subset `S` of `Y` it is
applied to the inclusion `Subtype.val : S → Y`. -/
def IsBicollared (e : X → Y) : Prop :=
  ∃ b : X × Icc (-1 : ℝ) 1 → Y, IsEmbedding b ∧ ∀ (x : X) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 →
    b (x, t) = e x

end Topology

namespace Manifold3

/-- For an injective map `h` on a product `S × T` with `S` a subset of `M`, the image of the
part of `S × T` over `S ∩ B` is the part of the image of `h` in `B` exactly when `h (x, t)`
lies in `B` if and only if `x` does. -/
theorem image_fst_mem_eq_range_inter_iff {M : Type*} {S : Set M} {T : Type*} {B : Set M}
    {h : S × T → M} (hinj : Function.Injective h) :
    h '' {p | (p.1 : M) ∈ B} = range h ∩ B ↔ ∀ (x : S) (t : T), h (x, t) ∈ B ↔ (x : M) ∈ B := by
  constructor
  · intro heq x t
    constructor
    · intro hx
      have hmem : h (x, t) ∈ range h ∩ B := ⟨mem_range_self _, hx⟩
      rw [← heq] at hmem
      obtain ⟨⟨x', t'⟩, hx', hxt⟩ := hmem
      have hp := hinj hxt
      rw [Prod.mk.injEq] at hp
      rw [← hp.1]
      exact hx'
    · intro hx
      have hmem : h (x, t) ∈ h '' {p | (p.1 : M) ∈ B} := ⟨(x, t), hx, rfl⟩
      rw [heq] at hmem
      exact hmem.2
  · intro hiff
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, hx, rfl⟩
      exact ⟨mem_range_self _, (hiff x t).2 hx⟩
    · rintro ⟨⟨⟨x, t⟩, rfl⟩, hy⟩
      exact ⟨(x, t), (hiff x t).1 hy, rfl⟩

variable {M : Type*} [TopologicalSpace M]

/-- The open part `h (S × (-1, 1))` of a bicollar neighbourhood is still a neighbourhood of `S`. -/
theorem image_Ioo_mem_nhdsSet {S : Set M} {h : S × Icc (-1 : ℝ) 1 → M} (hh : IsEmbedding h)
    (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) (hnhds : range h ∈ 𝓝ˢ S)
    {δ : ℝ} (hδ : 0 < δ) : h '' {p | (p.2 : ℝ) ∈ Ioo (-δ) δ} ∈ 𝓝ˢ S := by
  have hO : IsOpen {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (-δ) δ} :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  obtain ⟨V, hV, hVO⟩ := hh.isInducing.isOpen_iff.1 hO
  obtain ⟨V', hV', hSV', hV'r⟩ := mem_nhdsSet_iff_exists.1 hnhds
  rw [mem_nhdsSet_iff_exists]
  refine ⟨V ∩ V', hV.inter hV', fun x hx => ⟨?_, hSV' hx⟩, ?_⟩
  · have h1 : ((⟨x, hx⟩ : S), (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)) ∈ h ⁻¹' V := by
      rw [hVO]
      exact ⟨by simpa using hδ, hδ⟩
    have h2 : h ((⟨x, hx⟩ : S), (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)) = x := h0 ⟨x, hx⟩ _ rfl
    rw [← h2]
    exact h1
  · rintro y ⟨hyV, hyV'⟩
    obtain ⟨p, rfl⟩ := hV'r hyV'
    have hp : p ∈ h ⁻¹' V := hyV
    rw [hVO] at hp
    exact ⟨p, hp, rfl⟩

/-- An open embedding `c` of `X × ℝ` into `M` gives a bicollar neighbourhood of its zero level
`c (X × {0})`, relative to any set `B` that contains `c (x, t)` exactly when it contains
`c (x, 0)`. -/
theorem exists_bicollarNhd_of_isOpenEmbedding_real {X : Type*} [TopologicalSpace X]
    {c : X × ℝ → M} (hc : IsOpenEmbedding c) {B : Set M}
    (hB : ∀ x t, c (x, t) ∈ B ↔ c (x, 0) ∈ B) :
    ∃ h : (range fun x => c (x, 0)) × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (y : range fun x => c (x, 0)) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (y, t) = y) ∧
      range h ∈ 𝓝ˢ (range fun x => c (x, 0)) ∧ h '' {p | (p.1 : M) ∈ B} = range h ∩ B := by
  have he₀ : IsEmbedding fun x => c (x, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let φ : X ≃ₜ range fun x => c (x, 0) := he₀.toHomeomorph
  have hφ : ∀ y : range fun x => c (x, 0), c (φ.symm y, 0) = y := by
    intro y
    have h1 : φ (φ.symm y) = y := φ.apply_symm_apply y
    exact congrArg Subtype.val h1
  have hh : IsEmbedding fun p : (range fun x => c (x, 0)) × Icc (-1 : ℝ) 1 =>
      c (φ.symm p.1, (p.2 : ℝ)) :=
    hc.isEmbedding.comp (φ.symm.isEmbedding.prodMap IsEmbedding.subtypeVal)
  refine ⟨fun p => c (φ.symm p.1, (p.2 : ℝ)), hh, ?_, ?_, ?_⟩
  · intro y t ht
    simp only [ht]
    exact hφ y
  · rw [mem_nhdsSet_iff_exists]
    refine ⟨c '' (univ ×ˢ Ioo (-1 : ℝ) 1), hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo), ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨(x, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨(φ x, ⟨t, ht.1.le, ht.2.le⟩), ?_⟩
      simp
  · rw [image_fst_mem_eq_range_inter_iff hh.injective]
    intro y t
    rw [hB, hφ]

/-- A homeomorphism `e : M ≃ₜ N` carries a bicollar neighbourhood of `S` relative to `B` to a
bicollar neighbourhood of `e '' S` relative to `e '' B`. -/
theorem exists_bicollarNhd_image_homeomorph {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    {B S : Set M}
    (H : ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ S ∧ h '' {p | (p.1 : M) ∈ B} = range h ∩ B) :
    ∃ h : (e '' S) × Icc (-1 : ℝ) 1 → N, IsEmbedding h ∧
      (∀ (x : e '' S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ (e '' S) ∧ h '' {p | (p.1 : N) ∈ e '' B} = range h ∩ e '' B := by
  obtain ⟨h, hh, h0, hnhds, hB⟩ := H
  let ψ : S ≃ₜ e '' S := e.image S
  have hψ : ∀ y : e '' S, e (ψ.symm y : M) = y := by
    intro y
    have h1 : ψ (ψ.symm y) = y := ψ.apply_symm_apply y
    exact congrArg Subtype.val h1
  have hh' : IsEmbedding fun p : (e '' S) × Icc (-1 : ℝ) 1 => e (h (ψ.symm p.1, p.2)) :=
    e.isEmbedding.comp (hh.comp (ψ.symm.isEmbedding.prodMap IsEmbedding.id))
  refine ⟨fun p => e (h (ψ.symm p.1, p.2)), hh', ?_, ?_, ?_⟩
  · intro y t ht
    simp only [h0 _ t ht]
    exact hψ y
  · obtain ⟨V, hV, hSV, hVr⟩ := mem_nhdsSet_iff_exists.1 hnhds
    rw [mem_nhdsSet_iff_exists]
    refine ⟨e '' V, e.isOpenMap _ hV, image_mono hSV, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨x, t⟩, rfl⟩ := hVr hy
    refine ⟨(ψ x, t), ?_⟩
    simp
  · rw [image_fst_mem_eq_range_inter_iff hh.injective] at hB
    rw [image_fst_mem_eq_range_inter_iff hh'.injective]
    intro y t
    rw [e.injective.mem_set_image, hB, ← e.injective.mem_set_image (s := B), hψ]

/-- A compact set with a bicollar neighbourhood has a bicollar neighbourhood inside any open set
that contains it: bicollars can be made thin. -/
theorem exists_bicollarNhd_subset_of_isOpen {B S : Set M} (hS : IsCompact S)
    (H : ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ S ∧ h '' {p | (p.1 : M) ∈ B} = range h ∩ B)
    {U : Set M} (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ S ∧ h '' {p | (p.1 : M) ∈ B} = range h ∩ B ∧ range h ⊆ U := by
  obtain ⟨h, hh, h0, hnhds, hB⟩ := H
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hV : IsOpen (h ⁻¹' U) := hU.preimage hh.continuous
  have hsubV : (univ : Set S) ×ˢ ({mid} : Set (Icc (-1 : ℝ) 1)) ⊆ h ⁻¹' U := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht' : t = mid := ht
    subst ht'
    show h (x, mid) ∈ U
    rw [h0 x mid rfl]
    exact hSU x.2
  obtain ⟨u, v, hu, hv, huniv, hmid, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV hsubV
  have hu' : u = univ := eq_univ_of_univ_subset huniv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv mid (hmid rfl)
  set δ : ℝ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem : ∀ t : Icc (-1 : ℝ) 1, δ * (t : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    intro t
    have h1 := t.2.1
    have h2 := t.2.2
    constructor <;> nlinarith
  let s : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t => ⟨δ * (t : ℝ), hmem t⟩
  have hs : IsEmbedding s := by
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    intro t t' htt
    have : δ * (t : ℝ) = δ * (t' : ℝ) := congrArg Subtype.val htt
    exact Subtype.ext (mul_left_cancel₀ hδ0.ne' this)
  have hh' : IsEmbedding fun p : S × Icc (-1 : ℝ) 1 => h (p.1, s p.2) :=
    hh.comp (IsEmbedding.id.prodMap hs)
  refine ⟨fun p => h (p.1, s p.2), hh', ?_, ?_, ?_, ?_⟩
  · intro x t ht
    refine h0 x (s t) ?_
    simp [s, ht]
  · refine Filter.mem_of_superset (image_Ioo_mem_nhdsSet hh h0 hnhds hδ0) ?_
    rintro _ ⟨⟨x, t⟩, ht, rfl⟩
    have ht' : (t : ℝ) ∈ Ioo (-δ) δ := ht
    have hmem' : (t : ℝ) / δ ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hδ0]; linarith [ht'.1]
      · rw [div_le_iff₀ hδ0]; linarith [ht'.2]
    refine ⟨(x, ⟨(t : ℝ) / δ, hmem'⟩), ?_⟩
    have : s ⟨(t : ℝ) / δ, hmem'⟩ = t := Subtype.ext (by simp [s]; field_simp)
    simp [this]
  · rw [image_fst_mem_eq_range_inter_iff hh.injective] at hB
    rw [image_fst_mem_eq_range_inter_iff hh'.injective]
    intro x t
    exact hB x (s t)
  · rintro _ ⟨⟨x, t⟩, rfl⟩
    have hst : s t ∈ v := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 := t.2.1
      have h2 := t.2.2
      have : |δ * (t : ℝ) - 0| ≤ δ := by
        rw [sub_zero, abs_mul, abs_of_pos hδ0]
        have : |(t : ℝ)| ≤ 1 := abs_le.2 ⟨h1, h2⟩
        nlinarith
      simpa [s, mid] using lt_of_le_of_lt this hδε
    have : (x, s t) ∈ u ×ˢ v := ⟨by rw [hu']; trivial, hst⟩
    exact huv this

/-- A compact set with a bicollar neighbourhood is the zero level of an open embedding of its
product with the line: the part of a thin bicollar that lies in the interior of the bicollar
neighbourhood is open, and its parameter interval is stretched to `ℝ`.  No condition on a
boundary is needed. -/
theorem exists_isOpenEmbedding_real_of_bicollarNhd {S : Set M} (hS : IsCompact S)
    {h : S × Icc (-1 : ℝ) 1 → M} (hh : IsEmbedding h)
    (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) (hnhds : range h ∈ 𝓝ˢ S) :
    ∃ c : S × ℝ → M, IsOpenEmbedding c ∧ ∀ x : S, c (x, 0) = x := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hSW : S ⊆ interior (range h) := subset_interior_iff_mem_nhdsSet.2 hnhds
  have hU : IsOpen (h ⁻¹' interior (range h)) := isOpen_interior.preimage hh.continuous
  have hsubU : (univ : Set S) ×ˢ ({mid} : Set (Icc (-1 : ℝ) 1)) ⊆ h ⁻¹' interior (range h) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have ht' : t = mid := ht
    subst ht'
    show h (x, mid) ∈ interior (range h)
    rw [h0 x mid rfl]
    exact hSW x.2
  obtain ⟨u, v, hu, hv, huniv, hmid, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU hsubU
  have hu' : u = univ := eq_univ_of_univ_subset huniv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv mid (hmid rfl)
  set δ : ℝ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- the open part of the thin bicollar
  have hV : IsOpen {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (-δ) δ} :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
  have hVU : {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (-δ) δ} ⊆ h ⁻¹' interior (range h) := by
    rintro ⟨x, t⟩ ht
    have ht' : (t : ℝ) ∈ Ioo (-δ) δ := ht
    refine huv ⟨by rw [hu']; exact mem_univ _, hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |(t : ℝ) - 0| < ε
    rw [sub_zero, abs_lt]
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hopen : IsOpen (h '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (-δ) δ}) := by
    obtain ⟨O, hO, hOV⟩ := hh.isInducing.isOpen_iff.1 hV
    have : h '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (-δ) δ} = O ∩ interior (range h) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨?_, hVU hp⟩
        have : p ∈ h ⁻¹' O := by rw [hOV]; exact hp
        exact this
      · rintro ⟨hyO, hyW⟩
        obtain ⟨p, rfl⟩ := interior_subset hyW
        have hp : p ∈ h ⁻¹' O := hyO
        rw [hOV] at hp
        exact ⟨p, hp, rfl⟩
    rw [this]
    exact hO.inter isOpen_interior
  -- the reparametrisation of the line
  have hτ : ∀ r : ℝ, δ * ((Homeomorph.unitBall r : Metric.ball (0 : ℝ) 1) : ℝ) ∈ Ioo (-δ) δ := by
    intro r
    have hr := (Homeomorph.unitBall r : Metric.ball (0 : ℝ) 1).2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
    constructor <;> nlinarith [hr.1, hr.2]
  have hτI : ∀ r : ℝ, δ * ((Homeomorph.unitBall r : Metric.ball (0 : ℝ) 1) : ℝ) ∈
      Icc (-1 : ℝ) 1 := by
    intro r
    have := hτ r
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  let γ : ℝ → Icc (-1 : ℝ) 1 := fun r =>
    ⟨δ * ((Homeomorph.unitBall r : Metric.ball (0 : ℝ) 1) : ℝ), hτI r⟩
  have hγ : IsEmbedding γ := by
    have h1 : IsEmbedding fun r : ℝ => δ * ((Homeomorph.unitBall r : Metric.ball (0 : ℝ) 1) : ℝ) :=
      (Homeomorph.mulLeft₀ δ hδ0.ne').isEmbedding.comp
        (IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding)
    exact h1.codRestrict _ hτI
  have hc : IsEmbedding fun p : S × ℝ => h (p.1, γ p.2) :=
    hh.comp (IsEmbedding.id.prodMap hγ)
  have hrange : range (fun p : S × ℝ => h (p.1, γ p.2)) =
      h '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Ioo (-δ) δ} := by
    ext y
    constructor
    · rintro ⟨⟨x, r⟩, rfl⟩
      exact ⟨(x, γ r), hτ r, rfl⟩
    · rintro ⟨⟨x, t⟩, ht, rfl⟩
      have ht' : (t : ℝ) ∈ Ioo (-δ) δ := ht
      have hb : (t : ℝ) / δ ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor
        · rw [lt_div_iff₀ hδ0]; linarith [ht'.1]
        · rw [div_lt_iff₀ hδ0]; linarith [ht'.2]
      refine ⟨(x, Homeomorph.unitBall.symm ⟨(t : ℝ) / δ, hb⟩), ?_⟩
      have : γ (Homeomorph.unitBall.symm ⟨(t : ℝ) / δ, hb⟩) = t := by
        apply Subtype.ext
        show δ * ((Homeomorph.unitBall (Homeomorph.unitBall.symm ⟨(t : ℝ) / δ, hb⟩) :
          Metric.ball (0 : ℝ) 1) : ℝ) = t
        rw [Homeomorph.apply_symm_apply]
        field_simp
      show h (x, γ (Homeomorph.unitBall.symm ⟨(t : ℝ) / δ, hb⟩)) = h (x, t)
      rw [this]
  refine ⟨fun p => h (p.1, γ p.2), ⟨hc, ?_⟩, ?_⟩
  · rw [hrange]
    exact hopen
  · intro x
    refine h0 x (γ 0) ?_
    show δ * ((Homeomorph.unitBall (0 : ℝ) : Metric.ball (0 : ℝ) 1) : ℝ) = 0
    rw [Homeomorph.coe_unitBall_apply_zero, mul_zero]

end Manifold3

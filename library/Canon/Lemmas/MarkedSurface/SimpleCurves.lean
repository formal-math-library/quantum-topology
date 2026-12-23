/-
A curve diagram without crossings is a finite union of simple closed curves and simple arcs.
-/
import Canon.Lemmas.MarkedSurface.OpenArcCover
import Canon.Lemmas.Topology.OpenArcFinite
import Canon.Lemmas.Topology.OpenArcEnds

/-!
# Diagrams without crossings are unions of simple curves

A curve diagram `K` without crossings is, away from the marked points, a one-dimensional
manifold with a finite atlas, hence a finite disjoint union of open arcs and circles.  The
closure of each open arc adds its one or two end points, which are marked.  So `K` is a finite
union of simple closed curves that avoid the marked points and of simple arcs between marked
points, any two of which meet at most in marked points:
`MarkedSurface.IsCurveDiagram.exists_finite_simple_curves`.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A member of a finite disjoint open cover is closed. -/
private theorem isClosed_of_mem_cover {X : Type*} [TopologicalSpace X] {𝒞 : Set (Set X)}
    (hdisj : 𝒞.PairwiseDisjoint id) (hcov : ⋃₀ 𝒞 = Set.univ) (hopen : ∀ Y ∈ 𝒞, IsOpen Y)
    {Y : Set X} (hY : Y ∈ 𝒞) : IsClosed Y := by
  have hcompl : Yᶜ = ⋃₀ (𝒞 \ {Y}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨Y', hY', hxY'⟩ : x ∈ ⋃₀ 𝒞 := hcov ▸ Set.mem_univ x
      exact ⟨Y', ⟨hY', fun h => hx (h ▸ hxY')⟩, hxY'⟩
    · rintro ⟨Y', ⟨hY', hne⟩, hxY'⟩ hxY
      exact Set.disjoint_left.1 (hdisj hY' hY hne) hxY' hxY
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_sUnion fun Y' hY' => hopen Y' hY'.1

/-- The closure of a closed subset of `K \ M`, taken in the surface, gains marked points only. -/
private theorem closure_image_diff {M K : Set S} (hKcl : IsClosed K) {Y : Set ↥(K \ M)}
    (hY : IsClosed Y) : closure (Subtype.val '' Y) \ M = Subtype.val '' Y := by
  ext x
  constructor
  · rintro ⟨hx, hxM⟩
    have hsub : Subtype.val '' Y ⊆ K := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2.1
    have hxK : x ∈ K := closure_minimal hsub hKcl hx
    have h1 : (⟨x, hxK, hxM⟩ : ↥(K \ M)) ∈ closure Y := closure_subtype.2 hx
    rw [hY.closure_eq] at h1
    exact ⟨_, h1, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨subset_closure ⟨y, hy, rfl⟩, y.2.2⟩

/-- A curve diagram without crossings is a finite union of simple closed curves that
avoid the marked points and of simple arcs between marked points, any two of which meet at
most in marked points.  A simple closed curve is the image of an embedding of the circle; a
simple arc is the image of a path that starts and ends at marked points, avoids the marked
points in between, and is injective except that its two end points may agree. -/
theorem IsCurveDiagram.exists_finite_simple_curves [T2Space S] {M K : Set S}
    (hK : IsCurveDiagram M K) (hc : ∀ p, ¬ IsCrossing M K p) :
    ∃ 𝒞 : Set (Set S), 𝒞.Finite ∧ ⋃₀ 𝒞 = K ∧
      (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → C ∩ C' ⊆ M) ∧
      ∀ C ∈ 𝒞, (C ∩ M = ∅ ∧ ∃ γ : Circle → S, IsEmbedding γ ∧ Set.range γ = C) ∨
        ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = C ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
          (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
          ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨F, hFfin, hFemb, hFcov⟩ := hK.exists_finite_cover_isOpenEmbedding hc
  obtain ⟨𝒞₀, h𝒞fin, hdisj, hunion, hmem⟩ :=
    OpenArc.exists_finite_pairwiseDisjoint_of_finite hFfin hFemb
  rw [hFcov] at hunion
  have hKcl : IsClosed K := hK.isCompact.isClosed
  have hclosed : ∀ Y ∈ 𝒞₀, IsClosed Y := fun Y hY =>
    isClosed_of_mem_cover hdisj hunion (fun Y' hY' => (hmem Y' hY').1) hY
  have hkey : ∀ Y ∈ 𝒞₀, closure (Subtype.val '' Y) \ M = Subtype.val '' Y := fun Y hY =>
    closure_image_diff hKcl (hclosed Y hY)
  have hsubK : ∀ Y : Set ↥(K \ M), closure (Subtype.val '' Y) ⊆ K := by
    intro Y
    refine closure_minimal ?_ hKcl
    rintro _ ⟨y, -, rfl⟩
    exact y.2.1
  refine ⟨(fun Y : Set ↥(K \ M) => closure (Subtype.val '' Y)) '' 𝒞₀, h𝒞fin.image _, ?_, ?_, ?_⟩
  · -- the union is the diagram
    apply Set.Subset.antisymm
    · rintro x ⟨_, ⟨Y, -, rfl⟩, hx⟩
      exact hsubK Y hx
    · intro p hp
      by_cases hpM : p ∈ M
      · have h1 : p ∈ closure (K \ M) := hK.mem_closure_diff ⟨hp, hpM⟩
        have h2 : K \ M = ⋃ Y ∈ 𝒞₀, Subtype.val '' Y := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
          constructor
          · intro hx
            obtain ⟨Y, hY, hxY⟩ : (⟨x, hx⟩ : ↥(K \ M)) ∈ ⋃₀ 𝒞₀ := hunion ▸ Set.mem_univ _
            exact ⟨Y, hY, _, hxY, rfl⟩
          · rintro ⟨Y, -, y, -, rfl⟩
            exact y.2
        rw [h2, h𝒞fin.closure_biUnion] at h1
        obtain ⟨Y, hY, hpY⟩ := Set.mem_iUnion₂.1 h1
        exact ⟨_, ⟨Y, hY, rfl⟩, hpY⟩
      · obtain ⟨Y, hY, hxY⟩ : (⟨p, hp, hpM⟩ : ↥(K \ M)) ∈ ⋃₀ 𝒞₀ := hunion ▸ Set.mem_univ _
        exact ⟨_, ⟨Y, hY, rfl⟩, subset_closure ⟨_, hxY, rfl⟩⟩
  · -- two different members meet in marked points only
    rintro _ ⟨Y, hY, rfl⟩ _ ⟨Y', hY', rfl⟩ hne x ⟨hx, hx'⟩
    by_contra hxM
    have hYY' : Y ≠ Y' := fun h => hne (by rw [h])
    obtain ⟨y, hy, hyx⟩ : x ∈ Subtype.val '' Y := by
      rw [← hkey Y hY]
      exact ⟨hx, hxM⟩
    obtain ⟨y', hy', hyx'⟩ : x ∈ Subtype.val '' Y' := by
      rw [← hkey Y' hY']
      exact ⟨hx', hxM⟩
    have hyy' : y = y' := Subtype.ext (hyx.trans hyx'.symm)
    exact Set.disjoint_left.1 (hdisj hY hY' hYY') hy (hyy' ▸ hy')
  · -- every member is a simple closed curve or a simple arc
    rintro _ ⟨Y, hY, rfl⟩
    beta_reduce
    rcases (hmem Y hY).2 with ⟨χ, hχ, hχY⟩ | ⟨γ, hγ, hγY⟩
    · -- an open arc
      right
      set K' : Set S := closure (Subtype.val '' Y)
      have hK'M : K' \ M = Subtype.val '' Y := hkey Y hY
      have hcomp : IsCompact K' := hK.isCompact.of_isClosed_subset isClosed_closure (hsubK Y)
      have hfin : (K' ∩ M).Finite :=
        hK.finite_marked.subset (Set.inter_subset_inter_left M (hsubK Y))
      have hcl : ∀ m ∈ K' ∩ M, m ∈ closure (K' \ M) := by
        intro m hm
        rw [hK'M]
        exact hm.1
      have hχmem : ∀ t, (χ t).1 ∈ K' \ M := by
        intro t
        rw [hK'M]
        exact ⟨χ t, hχY ▸ Set.mem_range_self t, rfl⟩
      have hsub : ∀ z : ↥(K' \ M), z.1 ∈ K \ M := fun z => ⟨hsubK Y z.2.1, z.2.2⟩
      set ι : ↥(K' \ M) → ↥(K \ M) := fun z => ⟨z.1, hsub z⟩
      have hιc : Continuous ι := continuous_subtype_val.subtype_mk _
      set χ' : ℝ → ↥(K' \ M) := fun t => ⟨(χ t).1, hχmem t⟩
      have hχ'c : Continuous χ' :=
        (continuous_subtype_val.comp hχ.continuous).subtype_mk _
      have hcompχ : ι ∘ χ' = χ := rfl
      have hemb : IsEmbedding χ' := IsEmbedding.of_comp hχ'c hιc (hcompχ ▸ hχ.isEmbedding)
      have hsurj : Set.range χ' = Set.univ := by
        refine Set.eq_univ_of_forall fun z => ?_
        obtain ⟨y, hy, hyz⟩ : z.1 ∈ Subtype.val '' Y := hK'M ▸ z.2
        obtain ⟨t, rfl⟩ : y ∈ Set.range χ := hχY ▸ hy
        exact ⟨t, Subtype.ext hyz⟩
      have hopen : IsOpenEmbedding χ' := ⟨hemb, hsurj ▸ isOpen_univ⟩
      exact OpenArc.exists_continuous_unitInterval_of_isOpenEmbedding_diff hcomp hfin hcl hopen
        hsurj
    · -- a circle
      left
      have hrange : Set.range (Subtype.val ∘ γ) = Subtype.val '' Y := by
        rw [Set.range_comp, hγY]
      have hcompact : IsCompact (Subtype.val '' Y) := by
        rw [← hrange]
        exact isCompact_range (continuous_subtype_val.comp hγ.continuous)
      have hD : closure (Subtype.val '' Y) = Subtype.val '' Y := hcompact.isClosed.closure_eq
      refine ⟨?_, Subtype.val ∘ γ, IsEmbedding.subtypeVal.comp hγ, by rw [hD, hrange]⟩
      rw [hD]
      refine Set.eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨y, -, rfl⟩, hyM⟩
      exact y.2.2 hyM

end MarkedSurface


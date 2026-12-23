/-
A space obtained by attaching solid tori to a Hausdorff space is Hausdorff.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Topology.SolidTorusRadial

/-!
# Attaching solid tori keeps the Hausdorff property

* `Manifold3.IsDehnFillingGluing.t2Space`: if `j : N → M` and `g i : D² × S¹ → M` are gluing maps
  that exhibit `M` as `N` with solid tori attached, and `N` is a Hausdorff space, then `M` is a
  Hausdorff space.

Two points of `N` are separated in `M` by spreading disjoint open sets of `N` radially into the
solid tori; the other pairs of points are separated inside the open solid tori.
-/

open Set Metric Topology

namespace Manifold3

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {j : N → M} {g : ι → closedBall (0 : ℂ) 1 × Circle → M} {T : ι → Set N} {c : ι → Circle → N}

/-- A space obtained from a Hausdorff space by attaching solid tori is a Hausdorff space. -/
theorem IsDehnFillingGluing.t2Space [T2Space N] (h : IsDehnFillingGluing j g T c) : T2Space M := by
  obtain ⟨hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  -- a point of a solid torus lies in the image of `N` only if it lies on the boundary torus
  have hseam : ∀ i (x : closedBall (0 : ℂ) 1 × Circle), g i x ∈ range j → ‖(x.1 : ℂ)‖ = 1 := by
    intro i x hx
    have h1 : g i x ∈ range j ∩ range (g i) := ⟨hx, mem_range_self x⟩
    rw [hint i, ← hbd i] at h1
    obtain ⟨y, hy, hxy⟩ := h1
    rwa [(hg i).injective hxy] at hy
  have hgik : ∀ i k x y, g i x = g k y → i = k := by
    intro i k x y hxy
    by_contra hik
    exact Set.disjoint_left.mp (hdis i k hik) (mem_range_self x) ⟨y, hxy.symm⟩
  -- a set is open as soon as its traces on `N` and on the solid tori are
  have hopen : ∀ E : Set M, IsOpen (j ⁻¹' E) → (∀ i, IsOpen (g i ⁻¹' E)) → IsOpen E := by
    intro E h1 h2
    rw [← isClosed_compl_iff]
    have h3 : Eᶜ = j '' (j ⁻¹' Eᶜ) ∪ ⋃ i, g i '' (g i ⁻¹' Eᶜ) := by
      simp_rw [image_preimage_eq_inter_range]
      rw [← inter_iUnion, ← inter_union_distrib_left, hcov, inter_univ]
    rw [h3]
    exact (hj.isClosedMap _ (h1.isClosed_compl)).union
      (isClosed_iUnion_of_finite fun i => (hg i).isClosedMap _ (h2 i).isClosed_compl)
  -- open subsets of the interiors of the solid tori are open
  have hinner : ∀ i (O : Set (closedBall (0 : ℂ) 1 × Circle)), IsOpen O →
      (∀ x ∈ O, ‖(x.1 : ℂ)‖ < 1) → IsOpen (g i '' O) := by
    intro i O hO hO1
    refine hopen _ ?_ fun k => ?_
    · have : j ⁻¹' (g i '' O) = ∅ := by
        ext n
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x hx hxn
        exact absurd (hseam i x ⟨n, hxn.symm⟩) (ne_of_lt (hO1 x hx))
      rw [this]
      exact isOpen_empty
    · by_cases hik : k = i
      · subst hik
        rw [preimage_image_eq _ (hg k).injective]
        exact hO
      · have : g k ⁻¹' (g i '' O) = ∅ := by
          ext y
          simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
          intro x _ hxy
          exact hik (hgik i k x y hxy).symm
        rw [this]
        exact isOpen_empty
  -- the gluing homeomorphisms of the boundary tori
  have hex : ∀ i, ∃ a : {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} ≃ₜ T i,
      ∀ p, j (a p) = g i p := by
    intro i
    refine exists_homeomorph_of_range_eq_image (b := g i ∘ Subtype.val)
      ((hg i).isEmbedding.comp IsEmbedding.subtypeVal) hj.isEmbedding ?_
    rw [range_comp, Subtype.range_coe]
    exact hbd i
  choose a ha using hex
  -- the trace on the `i`-th solid torus of the neighbourhood of the filled space spanned by `O`
  let S : ι → Set N → Set (closedBall (0 : ℂ) 1 × Circle) := fun i O =>
    {x | ∃ hx : (x.1 : ℂ) ≠ 0, (a i (Complex.solidTorusRadial ⟨x, hx⟩) : N) ∈ O}
  let E : Set N → Set M := fun O => j '' O ∪ ⋃ i, g i '' S i O
  have hSopen : ∀ i O, IsOpen O → IsOpen (S i O) := by
    intro i O hO
    have h1 : IsOpen {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have h2 : S i O = Subtype.val '' ((fun x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0}
        => (a i (Complex.solidTorusRadial x) : N)) ⁻¹' O) := by
      ext x
      constructor
      · rintro ⟨hx, hxO⟩
        exact ⟨⟨x, hx⟩, hxO, rfl⟩
      · rintro ⟨⟨y, hy⟩, hyO, rfl⟩
        exact ⟨hy, hyO⟩
    rw [h2]
    refine h1.isOpenMap_subtype_val _ (hO.preimage ?_)
    exact continuous_subtype_val.comp ((a i).continuous.comp Complex.continuous_solidTorusRadial)
  have hS : ∀ i O x n, g i x = j n → (x ∈ S i O ↔ n ∈ O) := by
    intro i O x n hxn
    have h1 : ‖(x.1 : ℂ)‖ = 1 := hseam i x ⟨n, hxn.symm⟩
    have hx : (x.1 : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have h2 : (a i (Complex.solidTorusRadial ⟨x, hx⟩) : N) = n := by
      apply hj.injective
      rw [ha, Complex.solidTorusRadial_of_norm_eq_one ⟨x, hx⟩ h1, hxn]
    constructor
    · rintro ⟨hx', hO⟩
      rwa [h2] at hO
    · intro hn
      exact ⟨hx, by rwa [h2]⟩
  have hEj : ∀ O, j ⁻¹' E O = O := by
    intro O
    ext n
    constructor
    · rintro (⟨n', hn', hnn⟩ | hn)
      · rwa [← hj.injective hnn]
      · obtain ⟨i, x, hx, hxn⟩ := mem_iUnion.mp hn
        exact (hS i O x n hxn).mp hx
    · intro hn
      exact Or.inl ⟨n, hn, rfl⟩
  have hEg : ∀ i O, g i ⁻¹' E O = S i O := by
    intro i O
    ext x
    constructor
    · rintro (⟨n, hn, hnx⟩ | hx)
      · exact (hS i O x n hnx.symm).mpr hn
      · obtain ⟨k, y, hy, hyx⟩ := mem_iUnion.mp hx
        have hki := hgik k i y x hyx
        subst hki
        rwa [← (hg k).injective hyx]
    · intro hx
      exact Or.inr (mem_iUnion.mpr ⟨i, x, hx, rfl⟩)
  have hEopen : ∀ O, IsOpen O → IsOpen (E O) := by
    intro O hO
    refine hopen _ ?_ fun i => ?_
    · rw [hEj]
      exact hO
    · rw [hEg]
      exact hSopen i O hO
  -- every point lies in the image of `N` or in the interior of a solid torus
  have hpt : ∀ m : M, m ∉ range j → ∃ i x, ‖(x.1 : ℂ)‖ < 1 ∧ g i x = m := by
    intro m hm
    have h1 : m ∈ range j ∪ ⋃ i, range (g i) := by rw [hcov]; exact mem_univ m
    rcases h1 with h1 | h1
    · exact absurd h1 hm
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp h1
      refine ⟨i, x, lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.1.2) fun h => hm ?_, rfl⟩
      have : g i x ∈ j '' T i := by
        rw [← hbd i]; exact ⟨x, h, rfl⟩
      exact image_subset_range _ _ this
  have key : ∀ x y : M, x ≠ y → (x ∈ range j ∨ y ∉ range j) →
      ∃ U W : Set M, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ y ∈ W ∧ Disjoint U W := by
    intro x y hxy hcase
    by_cases hx : x ∈ range j
    · by_cases hy : y ∈ range j
      · -- both points in the image of `N`
        obtain ⟨n₁, rfl⟩ := hx
        obtain ⟨n₂, rfl⟩ := hy
        have hn : n₁ ≠ n₂ := fun h => hxy (by rw [h])
        obtain ⟨O₁, O₂, hO₁, hO₂, h1, h2, hd⟩ := t2_separation hn
        refine ⟨E O₁, E O₂, hEopen O₁ hO₁, hEopen O₂ hO₂, Or.inl ⟨n₁, h1, rfl⟩,
          Or.inl ⟨n₂, h2, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        intro m hm1 hm2
        by_cases hm : m ∈ range j
        · obtain ⟨n, rfl⟩ := hm
          have e1 : n ∈ j ⁻¹' E O₁ := hm1
          have e2 : n ∈ j ⁻¹' E O₂ := hm2
          rw [hEj] at e1 e2
          exact Set.disjoint_left.mp hd e1 e2
        · obtain ⟨i, p, -, rfl⟩ := hpt m hm
          have e1 : p ∈ g i ⁻¹' E O₁ := hm1
          have e2 : p ∈ g i ⁻¹' E O₂ := hm2
          rw [hEg] at e1 e2
          obtain ⟨_, e1⟩ := e1
          obtain ⟨_, e2⟩ := e2
          exact Set.disjoint_left.mp hd e1 e2
      · -- a point in the image of `N` and a point in the interior of a solid torus
        obtain ⟨i, q, hq, rfl⟩ := hpt y hy
        obtain ⟨r, hqr, hr1⟩ := exists_between hq
        refine ⟨(g i '' {p | ‖(p.1 : ℂ)‖ ≤ r})ᶜ, g i '' {p | ‖(p.1 : ℂ)‖ < r}, ?_, ?_, ?_,
          ⟨q, hqr, rfl⟩, ?_⟩
        · exact ((hg i).isClosedMap _ (isClosed_le (by fun_prop) continuous_const)).isOpen_compl
        · exact hinner i _ (isOpen_lt (by fun_prop) continuous_const)
            fun p hp => lt_trans hp hr1
        · rintro ⟨p, hp, hpx⟩
          have := hseam i p (hpx ▸ hx)
          have hp' : ‖(p.1 : ℂ)‖ ≤ r := hp
          linarith
        · rw [Set.disjoint_left]
          rintro m hm ⟨p, hp, rfl⟩
          exact hm ⟨p, le_of_lt (show ‖(p.1 : ℂ)‖ < r from hp), rfl⟩
    · -- both points in the interiors of solid tori
      have hy : y ∉ range j := hcase.resolve_left hx
      obtain ⟨i, p, hp, rfl⟩ := hpt x hx
      obtain ⟨k, q, hq, rfl⟩ := hpt y hy
      by_cases hik : i = k
      · subst hik
        have hpq : p ≠ q := fun h => hxy (by rw [h])
        obtain ⟨O₁, O₂, hO₁, hO₂, h1, h2, hd⟩ := t2_separation hpq
        have hb : IsOpen {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ < 1} :=
          isOpen_lt (by fun_prop) continuous_const
        refine ⟨g i '' (O₁ ∩ {x | ‖(x.1 : ℂ)‖ < 1}), g i '' (O₂ ∩ {x | ‖(x.1 : ℂ)‖ < 1}),
          hinner i _ (hO₁.inter hb) fun x hx => hx.2, hinner i _ (hO₂.inter hb) fun x hx => hx.2,
          ⟨p, ⟨h1, hp⟩, rfl⟩, ⟨q, ⟨h2, hq⟩, rfl⟩, ?_⟩
        rw [Set.disjoint_image_iff (hg i).injective]
        exact hd.mono inter_subset_left inter_subset_left
      · refine ⟨g i '' {x | ‖(x.1 : ℂ)‖ < 1}, g k '' {x | ‖(x.1 : ℂ)‖ < 1},
          hinner i _ (isOpen_lt (by fun_prop) continuous_const) fun x hx => hx,
          hinner k _ (isOpen_lt (by fun_prop) continuous_const) fun x hx => hx,
          ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, ?_⟩
        exact (hdis i k hik).mono (image_subset_range _ _) (image_subset_range _ _)
  refine ⟨fun x y hxy => ?_⟩
  by_cases hx : x ∈ range j
  · exact key x y hxy (Or.inl hx)
  · by_cases hy : y ∈ range j
    · obtain ⟨U, W, hU, hW, h1, h2, hd⟩ := key y x hxy.symm (Or.inl hy)
      exact ⟨W, U, hW, hU, h2, h1, hd.symm⟩
    · exact key x y hxy (Or.inr hy)

end Manifold3

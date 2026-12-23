import Canon.Lemmas.SingularHomology.DetectionBoundary
import Canon.Lemmas.SingularHomology.DetectionDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local homology of a manifold with boundary off the boundary

Let `Y` be a Hausdorff space with charts in the closed half space of `ℝⁿ`: open embeddings of open
subsets of `Y` into `EuclideanHalfSpace n`.  This file computes the homology of `Y` along the
subsets which correspond to compact convex subsets of a chart that miss the boundary hyperplane
(Hatcher, Lemma 3.27, the convex case, with coefficients): it is the local homology at any of
their points, and vanishes above degree `n`.

## Main results

* `AlgebraicTopology.relativeHomology.isIso_map_id_compl_of_isOpenEmbedding`,
  `AlgebraicTopology.relativeHomology.isIso_map_id_compl_preimage_of_isOpenEmbedding`: an open
  embedding carries the restriction maps `H_n(X | A; R) → H_n(X | B; R)`.
* `AlgebraicTopology.relativeHomology.isIso_map_compl_of_convex`: for a bounded convex subset `C`
  of a real normed space `E` and `a ∈ C`, the restriction `H_i(E | C; R) → H_i(E | a; R)` is an
  isomorphism.
* `AlgebraicTopology.homologyAlong.isIso_restrict_singleton_of_convex_of_interior`: for a compact
  convex piece `A` of a chart off the boundary hyperplane and `y ∈ A`, the restriction
  `H_i(Y | A; R) → H_i(Y | y; R)` is an isomorphism.
* `AlgebraicTopology.homologyAlong.isZero_singleton_of_interior`,
  `AlgebraicTopology.homologyAlong.isZero_of_convex_of_interior`: the local homology at a point
  off the boundary vanishes outside degree `n`, and the homology along a compact convex piece off
  the boundary vanishes above degree `n`.
* `AlgebraicTopology.exists_mem_nhds_isIso_restrict_of_interior`: a point off the boundary has a
  compact neighbourhood `A` with all restrictions `H_i(Y | A; R) → H_i(Y | y; R)`, `y ∈ A`,
  isomorphisms.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Transport

variable {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]

/-- **Restrictions are carried by open embeddings.**  Let `g : W → X` be an open embedding and let
`B ⊆ A` be closed subsets of `X` with `A` inside the range of `g`.  Then the restriction
`H_n(X, X ∖ A; R) → H_n(X, X ∖ B; R)` is an isomorphism as soon as the restriction
`H_n(W, W ∖ g⁻¹(A); R) → H_n(W, W ∖ g⁻¹(B); R)` is one. -/
theorem relativeHomology.isIso_map_id_compl_of_isOpenEmbedding (g : C(W, X))
    (hg : Topology.IsOpenEmbedding g) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAg : A ⊆ range g) (hBA : B ⊆ A)
    (hm : Set.MapsTo (ContinuousMap.id X) Aᶜ Bᶜ)
    (hm' : Set.MapsTo (ContinuousMap.id W) (g ⁻¹' A)ᶜ (g ⁻¹' B)ᶜ) (n : ℕ)
    (h : IsIso (relativeHomology.map R (ContinuousMap.id W) (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ (g ⁻¹' B)ᶜ) (mapsTo_univ _ _) hm' n)) :
    IsIso (relativeHomology.map R (ContinuousMap.id X) (subset_univ Aᶜ) (subset_univ Bᶜ)
      (mapsTo_univ _ _) hm n) := by
  have hgA : Set.MapsTo g (g ⁻¹' A)ᶜ Aᶜ := fun _ hw => hw
  have hgB : Set.MapsTo g (g ⁻¹' B)ᶜ Bᶜ := fun _ hw => hw
  have iA := relativeHomology.isIso_map_of_isOpenEmbedding R g hg hA hAg rfl hgA n
  have iB := relativeHomology.isIso_map_of_isOpenEmbedding R g hg hB (hBA.trans hAg) rfl hgB n
  have hsq : relativeHomology.map R g (subset_univ (g ⁻¹' A)ᶜ) (subset_univ Aᶜ)
        (mapsTo_univ g univ) hgA n ≫
      relativeHomology.map R (ContinuousMap.id X) (subset_univ Aᶜ) (subset_univ Bᶜ)
        (mapsTo_univ _ _) hm n =
      relativeHomology.map R (ContinuousMap.id W) (subset_univ (g ⁻¹' A)ᶜ)
        (subset_univ (g ⁻¹' B)ᶜ) (mapsTo_univ _ _) hm' n ≫
      relativeHomology.map R g (subset_univ (g ⁻¹' B)ᶜ) (subset_univ Bᶜ)
        (mapsTo_univ g univ) hgB n := by
    have e1 := relativeHomology.map_comp R g (ContinuousMap.id X) (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ Aᶜ) (subset_univ Bᶜ) (mapsTo_univ g univ) hgA (mapsTo_univ _ _) hm n
    have e2 := relativeHomology.map_comp R (ContinuousMap.id W) g (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ (g ⁻¹' B)ᶜ) (subset_univ Bᶜ) (mapsTo_univ _ _) hm' (mapsTo_univ g univ) hgB n
    rw [← e1, ← e2]
    exact relativeHomology.map_congr R rfl _ _ _ _ _ _ n
  have hcomp : IsIso (relativeHomology.map R g (subset_univ (g ⁻¹' A)ᶜ) (subset_univ Aᶜ)
        (mapsTo_univ g univ) hgA n ≫
      relativeHomology.map R (ContinuousMap.id X) (subset_univ Aᶜ) (subset_univ Bᶜ)
        (mapsTo_univ _ _) hm n) := by
    rw [hsq]
    infer_instance
  exact IsIso.of_isIso_comp_left (relativeHomology.map R g (subset_univ (g ⁻¹' A)ᶜ)
    (subset_univ Aᶜ) (mapsTo_univ g univ) hgA n) _

/-- The converse of `relativeHomology.isIso_map_id_compl_of_isOpenEmbedding`: the restriction in
the source of an open embedding is an isomorphism when the restriction in its target is one. -/
theorem relativeHomology.isIso_map_id_compl_preimage_of_isOpenEmbedding (g : C(W, X))
    (hg : Topology.IsOpenEmbedding g) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAg : A ⊆ range g) (hBA : B ⊆ A)
    (hm : Set.MapsTo (ContinuousMap.id X) Aᶜ Bᶜ)
    (hm' : Set.MapsTo (ContinuousMap.id W) (g ⁻¹' A)ᶜ (g ⁻¹' B)ᶜ) (n : ℕ)
    (h : IsIso (relativeHomology.map R (ContinuousMap.id X) (subset_univ Aᶜ) (subset_univ Bᶜ)
      (mapsTo_univ _ _) hm n)) :
    IsIso (relativeHomology.map R (ContinuousMap.id W) (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ (g ⁻¹' B)ᶜ) (mapsTo_univ _ _) hm' n) := by
  have hgA : Set.MapsTo g (g ⁻¹' A)ᶜ Aᶜ := fun _ hw => hw
  have hgB : Set.MapsTo g (g ⁻¹' B)ᶜ Bᶜ := fun _ hw => hw
  have iA := relativeHomology.isIso_map_of_isOpenEmbedding R g hg hA hAg rfl hgA n
  have iB := relativeHomology.isIso_map_of_isOpenEmbedding R g hg hB (hBA.trans hAg) rfl hgB n
  have hsq : relativeHomology.map R (ContinuousMap.id W) (subset_univ (g ⁻¹' A)ᶜ)
        (subset_univ (g ⁻¹' B)ᶜ) (mapsTo_univ _ _) hm' n ≫
      relativeHomology.map R g (subset_univ (g ⁻¹' B)ᶜ) (subset_univ Bᶜ)
        (mapsTo_univ g univ) hgB n =
      relativeHomology.map R g (subset_univ (g ⁻¹' A)ᶜ) (subset_univ Aᶜ)
        (mapsTo_univ g univ) hgA n ≫
      relativeHomology.map R (ContinuousMap.id X) (subset_univ Aᶜ) (subset_univ Bᶜ)
        (mapsTo_univ _ _) hm n := by
    have e1 := relativeHomology.map_comp R g (ContinuousMap.id X) (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ Aᶜ) (subset_univ Bᶜ) (mapsTo_univ g univ) hgA (mapsTo_univ _ _) hm n
    have e2 := relativeHomology.map_comp R (ContinuousMap.id W) g (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ (g ⁻¹' B)ᶜ) (subset_univ Bᶜ) (mapsTo_univ _ _) hm' (mapsTo_univ g univ) hgB n
    rw [← e1, ← e2]
    exact relativeHomology.map_congr R rfl _ _ _ _ _ _ n
  have hcomp : IsIso (relativeHomology.map R (ContinuousMap.id W) (subset_univ (g ⁻¹' A)ᶜ)
        (subset_univ (g ⁻¹' B)ᶜ) (mapsTo_univ _ _) hm' n ≫
      relativeHomology.map R g (subset_univ (g ⁻¹' B)ᶜ) (subset_univ Bᶜ)
        (mapsTo_univ g univ) hgB n) := by
    rw [hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (relativeHomology.map R g (subset_univ (g ⁻¹' B)ᶜ)
    (subset_univ Bᶜ) (mapsTo_univ g univ) hgB n)

end Transport

section Convex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local homology of a bounded convex set in a normed space.**  For a bounded convex subset `C`
of a real normed space `E` and a point `a` of `C`, the restriction
`H_i(E, E ∖ C; R) → H_i(E, E ∖ a; R)` is an isomorphism. -/
theorem relativeHomology.isIso_map_compl_of_convex {C : Set E} (hC : Convex ℝ C)
    (hCb : Bornology.IsBounded C) {a : E} (haC : a ∈ C)
    (hm : MapsTo (ContinuousMap.id E) Cᶜ {a}ᶜ) (i : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id E) (subset_univ Cᶜ) (subset_univ {a}ᶜ)
      (mapsTo_univ _ _) hm i) := by
  have key : ∀ (B B' : Set E) (_ : B = univ \ C) (_ : B' = univ \ {a})
      (hm : MapsTo (ContinuousMap.id E) B B'),
      IsIso (relativeHomology.map R (ContinuousMap.id E) (subset_univ B) (subset_univ B')
        (mapsTo_univ _ _) hm i) := by
    rintro _ _ rfl rfl hm
    exact relativeHomology.isIso_map_sdiff_of_starLike R (S := univ) haC hCb
      (fun _ _ _ _ _ => mem_univ _)
      (fun p _ hpC t ht hq => hpC (by
        have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
        have h := hC haC hq (a := 1 - t⁻¹) (b := t⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ ht))
          (inv_nonneg.2 ht0.le) (by ring)
        have h2 : (1 - t⁻¹) • a + t⁻¹ • (a + t • (p - a)) = p := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul, sub_smul, one_smul]
          abel
        rwa [h2] at h)) hm i
  exact key _ _ (compl_eq_univ_sdiff C) (compl_eq_univ_sdiff {a}) hm

end Convex

section Interior

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ} [NeZero n]

/-- **The part of a chart off the boundary is a Euclidean chart.**  For a chart `φ` of a space `Y`
in the closed half space of `ℝⁿ` (an open embedding of an open subset `U`), the part `V` of `U`
which `φ` maps to the open half space has two open embeddings: the inclusion into `Y`, and the
chart followed by the inclusion of the half space, into `ℝⁿ` (taken in the universe of `Y`). -/
theorem exists_isOpenEmbedding_of_interior {U : Set Y} (hU : IsOpen U)
    (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ) :
    ∃ (g₁ : C(↥(φ ⁻¹' {q | 0 < q.1 0}), Y))
      (g₂ : C(↥(φ ⁻¹' {q | 0 < q.1 0}), ULift.{u} (EuclideanSpace ℝ (Fin n)))),
      Topology.IsOpenEmbedding g₁ ∧ Topology.IsOpenEmbedding g₂ ∧ (∀ w, g₁ w = (w.1 : Y)) ∧
        ∀ w, g₂ w = ULift.up (φ w.1).1 := by
  have hcoord : Continuous fun q : EuclideanHalfSpace n => q.1 0 :=
    (EuclideanSpace.proj (0 : Fin n)).continuous.comp continuous_subtype_val
  have hV : IsOpen (φ ⁻¹' {q | 0 < q.1 0}) :=
    (isOpen_lt continuous_const hcoord).preimage hφ.continuous
  refine ⟨⟨fun w => (w.1 : Y), continuous_subtype_val.comp continuous_subtype_val⟩,
    ⟨fun w => ULift.up (φ w.1).1, continuous_uliftUp.comp
      (continuous_subtype_val.comp (hφ.continuous.comp continuous_subtype_val))⟩,
    hU.isOpenEmbedding_subtypeVal.comp hV.isOpenEmbedding_subtypeVal, ?_, fun _ => rfl,
    fun _ => rfl⟩
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hφ.isOpen_range
  refine ⟨(Homeomorph.ulift (X := EuclideanSpace ℝ (Fin n))).symm.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal.comp
      (hφ.isEmbedding.comp Topology.IsEmbedding.subtypeVal)), ?_⟩
  have hrange : range (fun w : ↥(φ ⁻¹' {q | 0 < q.1 0}) =>
      (ULift.up (φ w.1).1 : ULift.{u} (EuclideanSpace ℝ (Fin n)))) =
      ULift.down ⁻¹' (O ∩ {x : EuclideanSpace ℝ (Fin n) | 0 < x 0}) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      have h1 : φ w.1 ∈ Subtype.val ⁻¹' O := hOeq ▸ mem_range_self w.1
      exact ⟨h1, w.2⟩
    · rintro ⟨hzO, hz0⟩
      have h1 : (⟨z.down, le_of_lt hz0⟩ : EuclideanHalfSpace n) ∈ range φ := by
        rw [← hOeq]
        exact hzO
      obtain ⟨v, hv⟩ := h1
      refine ⟨⟨v, ?_⟩, ?_⟩
      · change 0 < (φ v).1 0
        rw [hv]
        exact hz0
      · change ULift.up (φ v).1 = z
        rw [hv]
  exact hrange ▸ (hO.inter (isOpen_lt continuous_const
    (EuclideanSpace.proj (0 : Fin n)).continuous)).preimage continuous_uliftDown

/-- **Local homology of a convex piece off the boundary.**  Let `φ` be a chart of a Hausdorff
space `Y`: an open embedding of an open subset `U` into the closed half space of `ℝⁿ`.  Let `K`
be a compact convex subset of the range of `φ` which misses the boundary hyperplane, and let
`A ⊆ Y` be the corresponding subset of `U`.  Then for every point `y` of `A` the restriction
`H_i(Y | A; R) → H_i(Y | y; R)` is an isomorphism: the part of the chart over the open half space
is an open embedding into `ℝⁿ`, which carries both groups to those of `ℝⁿ` along the convex set
`K` and along a point of it. -/
theorem homologyAlong.isIso_restrict_singleton_of_convex_of_interior [T2Space Y] {U : Set Y}
    (hU : IsOpen U) (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ)
    {K : Set (EuclideanHalfSpace n)} (hK : IsCompact K) (hKc : Convex ℝ (Subtype.val '' K))
    (hKU : K ⊆ range φ) (hpos : ∀ p ∈ K, 0 < p.1 0) {y : Y}
    (hy : y ∈ Subtype.val '' (φ ⁻¹' K)) (i : ℕ) :
    IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i) := by
  obtain ⟨u, hu, hyu⟩ := id hy
  obtain ⟨g₁, g₂, hg₁, hg₂, h₁, h₂⟩ := exists_isOpenEmbedding_of_interior hU φ hφ
  -- the sets
  have hcompact : IsCompact (φ ⁻¹' K) := (hφ.isInducing.isCompact_preimage_iff hKU).2 hK
  have hA₁ : IsClosed (Subtype.val '' (φ ⁻¹' K) : Set Y) :=
    (hcompact.image continuous_subtype_val).isClosed
  have hA₁g : (Subtype.val '' (φ ⁻¹' K) : Set Y) ⊆ range g₁ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, hpos _ hv⟩, h₁ _⟩
  have hA₂c : IsCompact (ULift.up '' (Subtype.val '' K) :
      Set (ULift.{u} (EuclideanSpace ℝ (Fin n)))) :=
    (hK.image continuous_subtype_val).image continuous_uliftUp
  have hA₂g : (ULift.up '' (Subtype.val '' K) : Set (ULift.{u} (EuclideanSpace ℝ (Fin n)))) ⊆
      range g₂ := by
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := hKU hk
    exact ⟨⟨v, hpos _ hk⟩, h₂ _⟩
  have hA₂conv : Convex ℝ (ULift.up '' (Subtype.val '' K) :
      Set (ULift.{u} (EuclideanSpace ℝ (Fin n)))) :=
    hKc.linear_image (ULift.moduleEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin n))).symm.toLinearMap
  have hpre : g₁ ⁻¹' (Subtype.val '' (φ ⁻¹' K)) = g₂ ⁻¹' (ULift.up '' (Subtype.val '' K)) := by
    ext w
    constructor
    · rintro ⟨v, hv, hvw⟩
      have hvw' : v = w.1 := Subtype.ext (hvw.trans (h₁ w))
      change g₂ w ∈ ULift.up '' (Subtype.val '' K)
      rw [h₂]
      exact ⟨_, ⟨φ w.1, hvw' ▸ hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, hkw⟩
      have hkw' : k = φ w.1 := Subtype.ext (congrArg ULift.down (hkw.trans (h₂ w)))
      change g₁ w ∈ Subtype.val '' (φ ⁻¹' K)
      rw [h₁]
      exact ⟨w.1, (show φ w.1 ∈ K from hkw' ▸ hk), rfl⟩
  -- the point
  have hw₀ : g₁ ⟨u, hpos _ hu⟩ = y := (h₁ _).trans hyu
  have hpt : g₁ ⁻¹' {y} = g₂ ⁻¹' {g₂ ⟨u, hpos _ hu⟩} := by
    ext w
    constructor
    · intro hw
      have h1 : w = ⟨u, hpos _ hu⟩ := hg₁.injective ((show g₁ w = y from hw).trans hw₀.symm)
      rw [h1]
      rfl
    · intro hw
      have h1 : w = ⟨u, hpos _ hu⟩ := hg₂.injective hw
      rw [h1]
      exact hw₀
  have hmem₂ : g₂ ⟨u, hpos _ hu⟩ ∈ (ULift.up '' (Subtype.val '' K) :
      Set (ULift.{u} (EuclideanSpace ℝ (Fin n)))) := by
    rw [h₂]
    exact ⟨_, ⟨φ u, hu, rfl⟩, rfl⟩
  -- the model computation
  have hmE : MapsTo (ContinuousMap.id (ULift.{u} (EuclideanSpace ℝ (Fin n))))
      (ULift.up '' (Subtype.val '' K))ᶜ {g₂ ⟨u, hpos _ hu⟩}ᶜ := fun z hz hza =>
    hz ((show z = g₂ ⟨u, hpos _ hu⟩ from hza) ▸ hmem₂)
  have hE := relativeHomology.isIso_map_compl_of_convex R hA₂conv hA₂c.isBounded hmem₂ hmE i
  -- back along the chart
  have hmW : MapsTo (ContinuousMap.id ↥(φ ⁻¹' {q | 0 < q.1 0}))
      (g₂ ⁻¹' (ULift.up '' (Subtype.val '' K)))ᶜ (g₂ ⁻¹' {g₂ ⟨u, hpos _ hu⟩})ᶜ := fun w hw hwa =>
    hw (show g₂ w ∈ ULift.up '' (Subtype.val '' K) by
      rw [show g₂ w = g₂ ⟨u, hpos _ hu⟩ from hwa]
      exact hmem₂)
  have hW := relativeHomology.isIso_map_id_compl_preimage_of_isOpenEmbedding R g₂ hg₂
    hA₂c.isClosed isClosed_singleton hA₂g (singleton_subset_iff.2 hmem₂) hmE hmW i hE
  have conv : ∀ (S S' T T' : Set ↥(φ ⁻¹' {q | 0 < q.1 0})) (_ : S = S') (_ : T = T')
      (hm : MapsTo (ContinuousMap.id ↥(φ ⁻¹' {q | 0 < q.1 0})) Sᶜ Tᶜ)
      (hm' : MapsTo (ContinuousMap.id ↥(φ ⁻¹' {q | 0 < q.1 0})) S'ᶜ T'ᶜ),
      IsIso (relativeHomology.map R (ContinuousMap.id ↥(φ ⁻¹' {q | 0 < q.1 0}))
        (subset_univ Sᶜ) (subset_univ Tᶜ) (mapsTo_univ _ _) hm i) →
      IsIso (relativeHomology.map R (ContinuousMap.id ↥(φ ⁻¹' {q | 0 < q.1 0}))
        (subset_univ S'ᶜ) (subset_univ T'ᶜ) (mapsTo_univ _ _) hm' i) := by
    rintro _ _ _ _ rfl rfl _ _ h
    exact h
  have hmY : MapsTo (ContinuousMap.id Y) (Subtype.val '' (φ ⁻¹' K))ᶜ {y}ᶜ := fun z hz hzy =>
    hz ((show z = y from hzy) ▸ hy)
  have hmW' : MapsTo (ContinuousMap.id ↥(φ ⁻¹' {q | 0 < q.1 0}))
      (g₁ ⁻¹' (Subtype.val '' (φ ⁻¹' K)))ᶜ (g₁ ⁻¹' {y})ᶜ := fun w hw hwy =>
    hw (show g₁ w ∈ Subtype.val '' (φ ⁻¹' K) by
      rw [show g₁ w = y from hwy]
      exact hy)
  exact relativeHomology.isIso_map_id_compl_of_isOpenEmbedding R g₁ hg₁ hA₁ isClosed_singleton
    hA₁g (singleton_subset_iff.2 hy) hmY hmW' i
    (conv _ _ _ _ hpre.symm hpt.symm hmW hmW' hW)

/-- **The local homology at a point off the boundary.**  If a chart of a Hausdorff space `Y` (an
open embedding of an open subset into the closed half space of `ℝⁿ`) sends the point `v` to the
open half space, then `H_i(Y | v; R) = 0` in every degree `i ≠ n`. -/
theorem homologyAlong.isZero_singleton_of_interior [T2Space Y] {U : Set Y} (hU : IsOpen U)
    (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ) (v : U)
    (hv : 0 < (φ v).1 0) {i : ℕ} (hi : i ≠ n) :
    IsZero (homologyAlong R ({(v : Y)} : Set Y) i) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, h₁, h₂⟩ := exists_isOpenEmbedding_of_interior hU φ hφ
  refine relativeHomology.isZero_compl_of_isOpenEmbedding R g₁ hg₁ g₂ hg₂ isClosed_singleton ?_
    (A₂ := {g₂ ⟨v, hv⟩}) isClosed_singleton ?_ ?_ i ?_
  · rintro _ rfl
    exact ⟨⟨v, hv⟩, h₁ _⟩
  · rintro _ rfl
    exact mem_range_self _
  · ext w
    constructor
    · intro hw
      have h1 : w = ⟨v, hv⟩ := hg₁.injective ((show g₁ w = (v : Y) from hw).trans (h₁ ⟨v, hv⟩).symm)
      rw [h1]
      rfl
    · intro hw
      have h1 : w = ⟨v, hv⟩ := hg₂.injective hw
      rw [h1]
      exact h₁ _
  · exact homologyAlong.isZero_singleton_of_ne_finrank R _ (by
      rw [(ULift.moduleEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin n))).finrank_eq,
        finrank_euclideanSpace_fin]
      exact hi)

/-- **Vanishing above the dimension for a convex piece off the boundary.**  Let `φ` be a chart of
a Hausdorff space `Y` in the closed half space of `ℝⁿ`, `K` a compact convex subset of its range
which misses the boundary hyperplane, and `A ⊆ Y` the corresponding subset.  Then
`H_i(Y | A; R) = 0` for every `i > n`. -/
theorem homologyAlong.isZero_of_convex_of_interior [T2Space Y] {U : Set Y} (hU : IsOpen U)
    (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ)
    {K : Set (EuclideanHalfSpace n)} (hK : IsCompact K) (hKc : Convex ℝ (Subtype.val '' K))
    (hKU : K ⊆ range φ) (hpos : ∀ p ∈ K, 0 < p.1 0) {i : ℕ} (hi : n < i) :
    IsZero (homologyAlong R (Subtype.val '' (φ ⁻¹' K)) i) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · exact relativeHomology.isZero_of_subset R (subset_univ _) (by simp) i
  · obtain ⟨v, rfl⟩ := hKU hk
    have hy : (v : Y) ∈ Subtype.val '' (φ ⁻¹' K) := ⟨v, hk, rfl⟩
    have := homologyAlong.isIso_restrict_singleton_of_convex_of_interior R hU φ hφ hK hKc hKU
      hpos hy i
    exact (homologyAlong.isZero_singleton_of_interior R hU φ hφ v (hpos _ hk) hi.ne').of_iso
      (asIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i))

/-- **Small balls off the boundary.**  If a chart of a Hausdorff space `Y` (an open embedding of
an open subset into the closed half space of `ℝⁿ`) sends the point `u` to the open half space,
then `u` has a compact neighbourhood `A` in `Y` such that for every point `y` of `A` the
restriction `H_i(Y | A; R) → H_i(Y | y; R)` is an isomorphism in every degree: the part of the
chart domain over a small closed ball about the image of `u`. -/
theorem exists_mem_nhds_isIso_restrict_of_interior [T2Space Y] {U : Set Y} (hU : IsOpen U)
    (φ : U → EuclideanHalfSpace n) (hφ : Topology.IsOpenEmbedding φ) (u : U)
    (hu : 0 < (φ u).1 0) :
    ∃ A ∈ 𝓝 (u : Y), IsCompact A ∧ ∀ (y : Y) (hy : y ∈ A) (i : ℕ),
      IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_closedBall_chart hU φ hφ u
  have hr : 0 < min (ε / 2) ((φ u).1 0 / 2) := lt_min (half_pos hε) (half_pos hu)
  obtain ⟨hK, hKc, hKU, hnhds⟩ := h _ hr ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hpos : ∀ q ∈ (Subtype.val ⁻¹' Metric.closedBall (φ u).1 (min (ε / 2) ((φ u).1 0 / 2)) :
      Set (EuclideanHalfSpace n)), 0 < q.1 0 := by
    intro q hq
    have h1 : ‖q.1 - (φ u).1‖ ≤ min (ε / 2) ((φ u).1 0 / 2) := by
      rw [← dist_eq_norm]
      exact hq
    have h2 : |q.1 0 - (φ u).1 0| ≤ ‖q.1 - (φ u).1‖ := by
      simpa using PiLp.norm_apply_le (q.1 - (φ u).1) 0
    have h3 := (abs_le.1 (h2.trans (h1.trans (min_le_right _ _)))).1
    linarith
  exact ⟨_, hnhds, ((hφ.isInducing.isCompact_preimage_iff hKU).2 hK).image continuous_subtype_val,
    fun y hy i => homologyAlong.isIso_restrict_singleton_of_convex_of_interior R hU φ hφ hK hKc
      hKU hpos hy i⟩

end Interior

end AlgebraicTopology

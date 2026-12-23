import Canon.Lemmas.SingularHomology.DetectionInterior
import Canon.Lemmas.SingularHomology.DetectionSupport
import Canon.Lemmas.SingularHomology.DetectionUnion

/-!
# Homology along compact subsets of a chart domain

Let `Y` be a Hausdorff space and let `φ` be a chart of `Y`: an open embedding of an open subset
`U` into the closed half space of `ℝⁿ`.  The subsets of `U` which correspond to compact convex
subsets of the range of `φ` are the chart-convex pieces.  Their homology vanishes above degree
`n`, and the restrictions `H_n(Y | A; R) → H_n(Y | x; R)` to their points are injective.  By the
union step and the compactness of the supports of singular chains the same vanishing, and the
detection of classes of degree `n` by points, hold for every compact subset of `U`.

## Main results

* `AlgebraicTopology.exists_mem_chartConvexPieces_mem_nhds`: every point of a chart domain has
  arbitrarily small neighbourhoods which are chart-convex pieces.
* `AlgebraicTopology.vanishesAlongAbove_and_isDetectedAlong_of_subset_chart`: every compact
  subset of a chart domain has vanishing homology above degree `n`, and its classes of degree `n`
  are detected by points.
-/

open CategoryTheory Limits Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y] {n : ℕ} [NeZero n]

/-- The chart-convex pieces of a chart `φ : U → EuclideanHalfSpace n` of a space `Y`: the subsets
of `U` which correspond under `φ` to the compact convex subsets of the range of `φ`. -/
def chartConvexPieces {U : Set Y} (φ : U → EuclideanHalfSpace n) : Set (Set Y) :=
  {A | ∃ K : Set (EuclideanHalfSpace n), IsCompact K ∧ Convex ℝ (Subtype.val '' K) ∧
    K ⊆ range φ ∧ A = Subtype.val '' (φ ⁻¹' K)}

variable {U : Set Y} {φ : U → EuclideanHalfSpace n}

/-- A chart-convex piece is compact. -/
theorem isCompact_of_mem_chartConvexPieces (hφ : Topology.IsOpenEmbedding φ) {A : Set Y}
    (hA : A ∈ chartConvexPieces φ) : IsCompact A := by
  obtain ⟨K, hK, -, hKU, rfl⟩ := hA
  exact ((hφ.isInducing.isCompact_preimage_iff hKU).2 hK).image continuous_subtype_val

omit [TopologicalSpace Y] in
/-- A chart-convex piece lies in the chart domain. -/
theorem subset_of_mem_chartConvexPieces {A : Set Y} (hA : A ∈ chartConvexPieces φ) : A ⊆ U := by
  obtain ⟨K, -, -, -, rfl⟩ := hA
  rintro _ ⟨y, -, rfl⟩
  exact y.2

omit [TopologicalSpace Y] in
/-- The intersection of two chart-convex pieces of one chart is a chart-convex piece. -/
theorem inter_mem_chartConvexPieces {A B : Set Y} (hA : A ∈ chartConvexPieces φ)
    (hB : B ∈ chartConvexPieces φ) : A ∩ B ∈ chartConvexPieces φ := by
  obtain ⟨K, hK, hKc, hKU, rfl⟩ := hA
  obtain ⟨K', hK', hKc', -, rfl⟩ := hB
  have : T2Space (EuclideanHalfSpace n) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  refine ⟨K ∩ K', hK.inter hK', ?_, inter_subset_left.trans hKU, ?_⟩
  · rw [image_inter Subtype.val_injective]
    exact hKc.inter hKc'
  · rw [preimage_inter, image_inter Subtype.val_injective]

/-- Every point of a chart domain has arbitrarily small neighbourhoods which are chart-convex
pieces: the parts of the chart domain over small closed balls of the half space. -/
theorem exists_mem_chartConvexPieces_mem_nhds (hU : IsOpen U) (hφ : Topology.IsOpenEmbedding φ)
    (y : U) {O : Set Y} (hO : IsOpen O) (hyO : (y : Y) ∈ O) :
    ∃ A ∈ chartConvexPieces φ, A ∈ 𝓝 (y : Y) ∧ A ⊆ O := by
  -- the image of `O` in the half space is the trace of an open subset of `ℝⁿ`
  obtain ⟨G, hG, hGeq⟩ := isOpen_induced_iff.1
    (hφ.isOpenMap _ (hO.preimage continuous_subtype_val))
  have hmem : (φ y).1 ∈ G := by
    have h : φ y ∈ Subtype.val ⁻¹' G := hGeq ▸ mem_image_of_mem φ hyO
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG _ hmem
  have hcl : Topology.IsClosedEmbedding
      (Subtype.val : EuclideanHalfSpace n → EuclideanSpace ℝ (Fin n)) :=
    IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin n)).continuous))
  have hK : IsCompact (Subtype.val ⁻¹' Metric.closedBall (φ y).1 (ε / 2) :
      Set (EuclideanHalfSpace n)) :=
    hcl.isCompact_preimage (isCompact_closedBall _ _)
  have hKc : Convex ℝ (Subtype.val '' (Subtype.val ⁻¹' Metric.closedBall (φ y).1 (ε / 2) :
      Set (EuclideanHalfSpace n))) := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' Metric.closedBall (φ y).1 (ε / 2) :
        Set (EuclideanHalfSpace n)) =
        {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x 0} ∩ Metric.closedBall (φ y).1 (ε / 2) := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.2, hk⟩
      · rintro ⟨hx, hxB⟩
        exact ⟨⟨x, hx⟩, hxB, rfl⟩
    rw [himg]
    exact (EuclideanHalfSpace.convex (n := n)).inter (convex_closedBall _ _)
  have hKO : (Subtype.val ⁻¹' Metric.closedBall (φ y).1 (ε / 2) : Set (EuclideanHalfSpace n)) ⊆
      φ '' (Subtype.val ⁻¹' O) := by
    intro k hk
    have h : k ∈ Subtype.val ⁻¹' G :=
      hball (Metric.closedBall_subset_ball (half_lt_self hε) hk)
    rwa [hGeq] at h
  refine ⟨Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹' Metric.closedBall (φ y).1 (ε / 2))),
    ⟨_, hK, hKc, hKO.trans (image_subset_range _ _), rfl⟩, ?_, ?_⟩
  · have hopen : IsOpen (Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹' Metric.ball (φ y).1 (ε / 2))) :
        Set Y) :=
      hU.isOpenMap_subtype_val _
        ((Metric.isOpen_ball.preimage continuous_subtype_val).preimage hφ.continuous)
    exact Filter.mem_of_superset
      (hopen.mem_nhds ⟨y, Metric.mem_ball_self (half_pos hε), rfl⟩)
      (image_mono (preimage_mono (preimage_mono Metric.ball_subset_closedBall)))
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', huu'⟩ := hKO hu
    rw [← hφ.injective huu']
    exact hu'

variable [T2Space Y]

/-- The restriction of the homology along a chart-convex piece to any of its points is injective,
in every degree. -/
theorem injective_restrict_of_mem_chartConvexPieces (hU : IsOpen U)
    (hφ : Topology.IsOpenEmbedding φ) {A : Set Y} (hA : A ∈ chartConvexPieces φ) {x : Y}
    (hx : x ∈ A) (i : ℕ) :
    Function.Injective (homologyAlong.restrict R (singleton_subset_iff.2 hx) i).hom := by
  obtain ⟨K, hK, hKc, hKU, rfl⟩ := hA
  by_cases hb : ∃ p ∈ K, p.1 0 = 0
  · have hz := relativeHomology.isZero_compl_of_convex_of_boundary R hU φ hφ hK hKc hKU hb i
    have := ModuleCat.isZero_iff_subsingleton.1 hz
    exact fun a b _ => Subsingleton.elim a b
  · have hpos : ∀ p ∈ K, 0 < p.1 0 := fun p hp =>
      lt_of_le_of_ne p.2 (fun h => hb ⟨p, hp, h.symm⟩)
    have := homologyAlong.isIso_restrict_singleton_of_convex_of_interior R hU φ hφ hK hKc hKU
      hpos hx i
    exact (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The homology along a chart-convex piece vanishes above the dimension, and its classes in the
dimension are detected by points. -/
theorem vanishesAlongAbove_and_isDetectedAlong_of_mem_chartConvexPieces (hU : IsOpen U)
    (hφ : Topology.IsOpenEmbedding φ) {A : Set Y} (hA : A ∈ chartConvexPieces φ) :
    VanishesAlongAbove R n A ∧ IsDetectedAlong R n A := by
  have hA' := hA
  obtain ⟨K, hK, hKc, hKU, rfl⟩ := hA
  constructor
  · intro i hi α
    by_cases hb : ∃ p ∈ K, p.1 0 = 0
    · have hz := relativeHomology.isZero_compl_of_convex_of_boundary R hU φ hφ hK hKc hKU hb i
      have := ModuleCat.isZero_iff_subsingleton.1 hz
      exact Subsingleton.elim _ _
    · have hpos : ∀ p ∈ K, 0 < p.1 0 := fun p hp =>
        lt_of_le_of_ne p.2 (fun h => hb ⟨p, hp, h.symm⟩)
      have hz := homologyAlong.isZero_of_convex_of_interior R hU φ hφ hK hKc hKU hpos hi
      have := ModuleCat.isZero_iff_subsingleton.1 hz
      exact Subsingleton.elim _ _
  · intro α hα
    rcases (Subtype.val '' (φ ⁻¹' K) : Set Y).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact homologyAlong.eq_zero_of_empty R he n α
    · exact injective_restrict_of_mem_chartConvexPieces R hU hφ hA' hx n
        ((hα x hx).trans (map_zero _).symm)

/-- **Compact subsets of a chart domain.**  Let `φ` be a chart of a Hausdorff space `Y`, an open
embedding of an open subset `U` into the closed half space of `ℝⁿ`.  Every class of the homology
along a compact subset `A` of `U` is the restriction of a class along a finite union `N` of
chart-convex pieces, each of which contains a point of `A`. -/
theorem homologyAlong.exists_biUnion_chartConvexPieces_restrict_eq (hU : IsOpen U)
    (hφ : Topology.IsOpenEmbedding φ) {A : Set Y} (hA : IsCompact A) (hAU : A ⊆ U) (i : ℕ)
    (α : homologyAlong R A i) :
    ∃ (t : Finset Y) (P : Y → Set Y), (∀ a ∈ t, a ∈ A ∧ a ∈ P a ∧ P a ∈ chartConvexPieces φ) ∧
      ∃ (hAN : A ⊆ ⋃ a ∈ t, P a) (β : homologyAlong R (⋃ a ∈ t, P a) i),
        (homologyAlong.restrict R hAN i).hom β = α := by
  classical
  obtain ⟨O, hO, hAO, hext⟩ := homologyAlong.exists_isOpen_forall_exists_restrict_eq R A i α
  have hex : ∀ a : Y, ∃ P : Set Y, a ∈ A → (P ∈ chartConvexPieces φ ∧ P ∈ 𝓝 a ∧ P ⊆ O) := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨P, hP, hPa, hPO⟩ := exists_mem_chartConvexPieces_mem_nhds hU hφ ⟨a, hAU ha⟩ hO
        (hAO ha)
      exact ⟨P, fun _ => ⟨hP, hPa, hPO⟩⟩
    · exact ⟨∅, fun h => absurd h ha⟩
  choose P hP using hex
  obtain ⟨t, ht⟩ := hA.elim_nhds_subcover' (fun a _ => P a) (fun a ha => (hP a ha).2.1)
  have hAN : A ⊆ ⋃ a ∈ t.image Subtype.val, P a := by
    intro x hx
    obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨a, Finset.mem_image_of_mem _ hat, hxa⟩
  have hNO : (⋃ a ∈ t.image Subtype.val, P a) ⊆ O := by
    intro x hx
    obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 hx
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hat
    exact (hP a' a'.2).2.2 hxa
  obtain ⟨β, hβ⟩ := hext _ hAN hNO
  refine ⟨t.image Subtype.val, P, fun a hat => ?_, hAN, β, hβ⟩
  obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hat
  exact ⟨a'.2, mem_of_mem_nhds (hP a' a'.2).2.1, (hP a' a'.2).1⟩

/-- **Compact subsets of a chart domain.**  Let `φ` be a chart of a Hausdorff space `Y`, an open
embedding of an open subset `U` into the closed half space of `ℝⁿ`.  For every compact subset
`A` of `U` the homology `H_i(Y | A; R)` vanishes for `i > n`, and a class of `H_n(Y | A; R)`
whose restrictions to all points of `A` vanish is zero. -/
theorem vanishesAlongAbove_and_isDetectedAlong_of_subset_chart (hU : IsOpen U)
    (hφ : Topology.IsOpenEmbedding φ) {A : Set Y} (hA : IsCompact A) (hAU : A ⊆ U) :
    VanishesAlongAbove R n A ∧ IsDetectedAlong R n A := by
  have hfin : ∀ (t : Finset Y) (P : Y → Set Y), (∀ a ∈ t, P a ∈ chartConvexPieces φ) →
      VanishesAlongAbove R n (⋃ a ∈ t, P a) ∧ IsDetectedAlong R n (⋃ a ∈ t, P a) :=
    fun t P hP => vanishesAlongAbove_and_isDetectedAlong_biUnion R
      (fun K hK => (isCompact_of_mem_chartConvexPieces hφ hK).isClosed)
      (fun K hK K' hK' => inter_mem_chartConvexPieces hK hK')
      (fun K hK => vanishesAlongAbove_and_isDetectedAlong_of_mem_chartConvexPieces R hU hφ hK)
      t P hP
  constructor
  · intro i hi α
    obtain ⟨t, P, hP, hAN, β, rfl⟩ :=
      homologyAlong.exists_biUnion_chartConvexPieces_restrict_eq R hU hφ hA hAU i α
    rw [(hfin t P fun a ha => (hP a ha).2.2).1 i hi β]
    exact map_zero _
  · intro α hα
    obtain ⟨t, P, hP, hAN, β, rfl⟩ :=
      homologyAlong.exists_biUnion_chartConvexPieces_restrict_eq R hU hφ hA hAU n α
    have hβ : β = 0 := by
      refine (hfin t P fun a ha => (hP a ha).2.2).2 β fun x hx => ?_
      obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 hx
      obtain ⟨haA, haP, hPa⟩ := hP a hat
      have hPN : P a ⊆ ⋃ a ∈ t, P a := subset_biUnion_of_mem (u := P) hat
      -- the restriction of `β` to the piece `P a` vanishes, since it vanishes at `a`
      have h1 : (homologyAlong.restrict R hPN n).hom β = 0 := by
        refine injective_restrict_of_mem_chartConvexPieces R hU hφ hPa haP n ?_
        rw [homologyAlong.restrict_restrict, map_zero]
        have h2 := hα a haA
        rwa [homologyAlong.restrict_restrict] at h2
      have h3 := homologyAlong.restrict_restrict R hPN (singleton_subset_iff.2 hxa) n β
      rw [h1, map_zero] at h3
      exact h3.symm
    rw [hβ]
    exact map_zero _

end AlgebraicTopology

/-
The skein algebra of a marked surface is presented, as an abelian group, by the curve diagrams
and the local relations alone.
-/
import Canon.Lemmas.MarkedSurface.Basis.SphereComponents
import Canon.Lemmas.FurtherNotions.OpenSurface.StateModule

/-!
# The local relations present the skein algebra

The skein algebra of a marked surface `(S, M)` is presented as a commutative ring on the curve
diagrams.  This file shows that, on every marked surface, its relations between sums of
diagrams all follow from ambient isotopy and the reductions (C), (U), (P), (M): every function on
the curve diagrams with values in an abelian group that obeys these local relations extends to an
additive map on the skein algebra (`MarkedSurface.ObeysLocalRelations.exists_addMonoidHom`).

If no component of the surface is a sphere with exactly one marked point, the additive map is
read off on the basis of irreducible diagrams.  On such a sphere a loop bounds a disc without
marked points and also a disc with one, so that (U) and (P) give `4 = 0` and there is no basis over
`ℤ`.  Then the marked points in question are forgotten: the irreducible diagrams miss these
spheres, and the skein algebra maps to that of the surface without these marked points, taken
modulo `4` (`MarkedSurface.SkeinAlgebra.exists_ringHom_sdiff`).

## Main definition

* `MarkedSurface.ObeysLocalRelations M v`: the function `v` on diagrams obeys the local relations.

## Main statement

* `MarkedSurface.ObeysLocalRelations.exists_addMonoidHom`: such a function extends to an additive
  map on the skein algebra.
-/

open Set Metric
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {A : Type*} [AddCommGroup A] {M : Set S}

/-- A function on the curve diagrams of the marked surface `(S, M)` with values in an abelian
group *obeys the local relations*: it takes the same value on ambient isotopic diagrams, it is
additive over the two resolutions of a crossing (C), it is multiplied by `-2` when a loop that
bounds a disc without marked points and off the rest of the diagram is added (U), by `2` when
such a loop bounds a disc with exactly one marked point (P), and it vanishes on diagrams with a
monogon (M). -/
structure ObeysLocalRelations (M : Set S) (v : Set S → A) : Prop where
  /-- Invariance under ambient isotopy. -/
  isotopy : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → AmbientIsotopic M K K' →
    v K = v K'
  /-- Relation (C): a crossing is the sum of its two resolutions. -/
  resolution : ∀ K K₁ K₂ p, IsCurveDiagram M K → IsCurveDiagram M K₁ → IsCurveDiagram M K₂ →
    IsResolution M K p K₁ K₂ → v K = v K₁ + v K₂
  /-- Relation (U): a loop bounding a disc without marked points is `-2`. -/
  loop : ∀ K K', IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' ∅ →
    v K = (-2 : ℤ) • v K'
  /-- Relation (P): a loop bounding a disc with exactly one marked point is `2`. -/
  puncture : ∀ K K' p, IsCurveDiagram M K → IsCurveDiagram M K' → IsLoopRemoval M K K' {p} →
    v K = (2 : ℤ) • v K'
  /-- Relation (M): a diagram with a monogon is `0`. -/
  monogon : ∀ K, IsCurveDiagram M K → HasMonogon M K → v K = 0

/-- An additive map on the skein algebra which agrees on the irreducible diagrams with a function
that obeys the local relations agrees with it on all curve diagrams. -/
theorem ObeysLocalRelations.map_mk_eq [T2Space S] {v : Set S → A} (hv : ObeysLocalRelations M v)
    (hM : IsClosed M) (f : SkeinAlgebra M →+ A)
    (hf : ∀ K, IsIrreducible M K → f (SkeinAlgebra.mk M K) = v K) :
    ∀ K, IsCurveDiagram M K → f (SkeinAlgebra.mk M K) = v K := by
  refine IsCurveDiagram.induction_reduction hM (P := fun K => f (SkeinAlgebra.mk M K) = v K)
    hf ?_ ?_ ?_
  · intro K K₁ K₂ p hK hK₁ hK₂ hr h₁ h₂
    rw [SkeinAlgebra.mk_eq_add_of_isResolution hK hK₁ hK₂ hr, map_add, h₁, h₂,
      hv.resolution K K₁ K₂ p hK hK₁ hK₂ hr]
  · rintro K K' Q hK hK' hl (rfl | ⟨p, rfl⟩) h'
    · have h2 : (-2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' =
          (-2 : ℤ) • SkeinAlgebra.mk M K' := by simp
      rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK hK' hl, h2, map_zsmul, h',
        hv.loop K K' hK hK' hl]
    · have h2 : (2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' =
          (2 : ℤ) • SkeinAlgebra.mk M K' := by simp
      rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hK hK' hl, h2, map_zsmul, h',
        hv.puncture K K' p hK hK' hl]
  · intro K hK hm
    rw [SkeinAlgebra.mk_eq_zero_of_hasMonogon hK hm, map_zero, hv.monogon K hK hm]

/-! ### Forgetting marked points on spheres -/

/-- The two resolutions of a diagram at a crossing pass through the same marked points as the
diagram. -/
theorem IsResolution.inter_marked_eq {K K₁ K₂ : Set S} {p : S} (h : IsResolution M K p K₁ K₂) :
    K₁ ∩ M = K ∩ M ∧ K₂ ∩ M = K ∩ M := by
  obtain ⟨e, -, -, -, hM, hK, hK₁, hK₂, h₁, h₂⟩ := h
  rw [image_inter_source_eq_iff] at hK hK₁ hK₂
  have key : ∀ (ε : ℝ) (L : Set S), (∀ x ∈ e.source, (x ∈ L ↔ e x ∈ smoothing ε)) →
      L \ e.source = K \ e.source → L ∩ M = K ∩ M := by
    intro ε L hL hd
    ext x
    refine and_congr_left fun hx => ?_
    by_cases hxe : x ∈ e.source
    · have h1 := hM x ⟨hxe, hx⟩
      rw [hL x hxe, hK x hxe]
      exact ⟨fun h => h.elim And.right fun h => (h1.ne' h.1).elim, fun h => Or.inl ⟨h1.le, h⟩⟩
    · have h1 : x ∈ L \ e.source ↔ x ∈ K \ e.source := by rw [hd]
      simpa [hxe] using h1
  exact ⟨key 1 K₁ hK₁ h₁, key (-1) K₂ hK₂ h₂⟩

/-- Forgetting some marked points: there is a ring homomorphism from the skein algebra of `(S, M)`
to that of `(S, M \ X)` modulo `4` which sends the class of a diagram that misses `X` to its
class.  Diagrams that meet `X` are sent to `0`, and for a loop around a point of `X` the relations
(P) and (U) agree modulo `4`. -/
theorem SkeinAlgebra.exists_ringHom_sdiff {X : Set S} (hX : X ⊆ M) :
    ∃ ρ : SkeinAlgebra M →+* SkeinAlgebra (M \ X) ⧸ Ideal.span {(4 : SkeinAlgebra (M \ X))},
      ∀ K, IsCurveDiagram M K → Disjoint K X →
        ρ (SkeinAlgebra.mk M K) = Ideal.Quotient.mk _ (SkeinAlgebra.mk (M \ X) K) := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {(4 : SkeinAlgebra (M \ X))}) with hq
  have h4 : q 4 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self 4)
  have hdiag : ∀ K, IsCurveDiagram M K → Disjoint K X → IsCurveDiagram (M \ X) K := by
    intro K hK h
    refine hK.congr_marked ?_
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2, Set.disjoint_left.1 h hx.1⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
  -- whether a diagram misses `X` is seen from its marked points
  have hmarked : ∀ {K K' : Set S}, K ∩ M = K' ∩ M → (Disjoint K X ↔ Disjoint K' X) := by
    intro K K' h
    have h1 : ∀ L : Set S, Disjoint L X ↔ Disjoint (L ∩ M) X := fun L => by
      rw [Set.disjoint_left, Set.disjoint_left]
      exact ⟨fun h x hx => h hx.1, fun h x hx hxX => h ⟨hx, hX hxX⟩ hxX⟩
    rw [h1 K, h1 K', h]
  have hloop : ∀ {K K' Q : Set S}, IsLoopRemoval M K K' Q → K ∩ M = K' ∩ M := by
    rintro K K' Q ⟨B, C, hB, rfl, -, hBM, hQC⟩
    rw [union_inter_distrib_right]
    refine union_eq_self_of_subset_right fun x hx => ?_
    have h1 : x ∈ Q ∩ C := ⟨hBM ▸ ⟨hB.circle_subset_disc hx.1, hx.2⟩, hx.1⟩
    rw [hQC] at h1
    exact h1.elim
  suffices h : ∃ ρ : SkeinAlgebra M →+* SkeinAlgebra (M \ X) ⧸ Ideal.span {4},
      ∀ K, IsCurveDiagram M K →
        ρ (SkeinAlgebra.mk M K) = if Disjoint K X then q (SkeinAlgebra.mk (M \ X) K) else 0 by
    obtain ⟨ρ, hρ⟩ := h
    exact ⟨ρ, fun K hK h => (hρ K hK).trans (if_pos h)⟩
  refine SkeinAlgebra.exists_lift (M := M)
    (fun K => if Disjoint K X then q (SkeinAlgebra.mk (M \ X) K) else 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro K K' hK hK' h
    have h1 := hmarked h.inter_marked_eq
    by_cases hd : Disjoint K X
    · have hd' := h1.1 hd
      rw [if_pos hd, if_pos hd', SkeinAlgebra.mk_eq_of_ambientIsotopic (hdiag K hK hd)
        (hdiag K' hK' hd')]
      obtain ⟨H, hH, h0, hfix, hK⟩ := h
      exact ⟨H, hH, h0, fun t x hx => hfix t x hx.1, hK⟩
    · rw [if_neg hd, if_neg fun h => hd (h1.2 h)]
  · intro K K₁ K₂ p hK hK₁ hK₂ h
    have h1 := hmarked h.inter_marked_eq.1
    have h2 := hmarked h.inter_marked_eq.2
    by_cases hd : Disjoint K X
    · rw [if_pos hd, if_pos (h1.2 hd), if_pos (h2.2 hd), ← map_add,
        SkeinAlgebra.mk_eq_add_of_isResolution (hdiag K hK hd) (hdiag K₁ hK₁ (h1.2 hd))
          (hdiag K₂ hK₂ (h2.2 hd))]
      obtain ⟨e, hp, h0, ht, hM, hrest⟩ := h
      exact ⟨e, hp, h0, ht, fun x hx => hM x ⟨hx.1, hx.2.1⟩, hrest⟩
    · rw [if_neg hd, if_neg fun h => hd (h1.1 h), if_neg fun h => hd (h2.1 h), add_zero]
  · intro K K' hK hK' h
    have h1 := hmarked (hloop h)
    by_cases hd : Disjoint K X
    · rw [if_pos hd, if_pos (h1.1 hd), SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval
        (hdiag K hK hd) (hdiag K' hK' (h1.1 hd)), map_mul, map_neg, map_ofNat]
      obtain ⟨B, C, hB, hKC, hBK, hBM, hQ⟩ := h
      refine ⟨B, C, hB, hKC, hBK, ?_, hQ⟩
      exact subset_eq_empty (inter_subset_inter_right B sdiff_subset) hBM
    · rw [if_neg hd, if_neg fun h => hd (h1.2 h), mul_zero]
  · intro K K' p hK hK' h
    have h1 := hmarked (hloop h)
    by_cases hd : Disjoint K X
    · rw [if_pos hd, if_pos (h1.1 hd)]
      obtain ⟨B, C, hB, hKC, hBK, hBM, hQ⟩ := h
      by_cases hp : p ∈ X
      · -- the marked point is forgotten: the loop bounds a disc without marked points
        have h2 : IsLoopRemoval (M \ X) K K' ∅ := by
          refine ⟨B, C, hB, hKC, hBK, ?_, empty_inter C⟩
          rw [eq_empty_iff_forall_notMem]
          rintro x ⟨hxB, hxM, hxX⟩
          have h3 : x ∈ B ∩ M := ⟨hxB, hxM⟩
          rw [hBM] at h3
          exact hxX (mem_singleton_iff.1 h3 ▸ hp)
        rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval (hdiag K hK hd)
          (hdiag K' hK' (h1.1 hd)) h2, map_mul, map_neg, map_ofNat]
        rw [map_ofNat] at h4
        linear_combination (-(q (SkeinAlgebra.mk (M \ X) K'))) * h4
      · rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval (p := p) (hdiag K hK hd)
          (hdiag K' hK' (h1.1 hd)), map_mul, map_ofNat]
        refine ⟨B, C, hB, hKC, hBK, ?_, hQ⟩
        rw [← inter_sdiff_assoc, hBM]
        exact sdiff_eq_left.2 (disjoint_singleton_left.2 hp)
    · rw [if_neg hd, if_neg fun h => hd (h1.2 h), mul_zero]
  · intro K hK h
    by_cases hd : Disjoint K X
    · rw [if_pos hd, SkeinAlgebra.mk_eq_zero_of_hasMonogon (hdiag K hK hd), map_zero]
      obtain ⟨B, C, K', p, hB, hK', hKC, hBK, hBM, hpC⟩ := h
      refine ⟨B, C, K', p, hB, hK', hKC, hBK, ?_, hpC⟩
      rw [← inter_sdiff_assoc, hBM]
      refine sdiff_eq_left.2 (disjoint_singleton_left.2 fun hpX => ?_)
      exact Set.disjoint_left.1 hd (hKC ▸ Or.inr hpC) hpX
    · rw [if_neg hd]
  · intro K₁ K₂ hK₁ hK₂ hK h
    have h1 : Disjoint (K₁ ∪ K₂) X ↔ Disjoint K₁ X ∧ Disjoint K₂ X := disjoint_union_left
    by_cases hd : Disjoint (K₁ ∪ K₂) X
    · obtain ⟨hd₁, hd₂⟩ := h1.1 hd
      rw [if_pos hd, if_pos hd₁, if_pos hd₂, ← map_mul, SkeinAlgebra.mk_union_of_transverse
        (hdiag K₁ hK₁ hd₁) (hdiag K₂ hK₂ hd₂) (hdiag _ hK hd)]
      refine ⟨fun p hp hpM => h.1 p hp fun hpM' => hpM ⟨hpM', Set.disjoint_left.1 hd₁ hp.1⟩,
        fun p hp hpM => h.2 p hp hpM.1⟩
    · rw [if_neg hd]
      by_cases hd₁ : Disjoint K₁ X
      · rw [if_neg fun hd₂ => hd (h1.2 ⟨hd₁, hd₂⟩), mul_zero]
      · rw [if_neg hd₁, zero_mul]
  · rw [if_pos (empty_disjoint X), SkeinAlgebra.mk_empty, map_one]

/-! ### The universal property -/

/-- A function that is constant on the ambient isotopy classes of irreducible diagrams extends to
a linear map on the module of states. -/
theorem StateModule.exists_linearMap {v : Set S → A} (hv : ∀ K K', IsIrreducible M K →
    IsIrreducible M K' → AmbientIsotopic M K K' → v K = v K') :
    ∃ θ : StateModule M →ₗ[ℤ] A, ∀ K (hK : IsIrreducible M K),
      θ (StateModule.of M hK) = v K :=
  ⟨Finsupp.linearCombination ℤ (Quot.lift (fun K => v K.1) fun K K' => hv K.1 K'.1 K.2 K'.2),
    fun _ hK => (Finsupp.linearCombination_single ℤ 1 (IrrClass.mk M hK)).trans (one_smul ℤ _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
  [IsManifold I ∞ S] {v : Set S → A}

/-- A function that obeys the local relations extends to an additive map on the skein algebra, if
no connected component of the marked surface is a sphere with exactly one marked point. -/
theorem ObeysLocalRelations.exists_addMonoidHom_of_ncard_ne_one (hv : ObeysLocalRelations M v)
    (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S, Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ f : SkeinAlgebra M →+ A, ∀ K, IsCurveDiagram M K → f (SkeinAlgebra.mk M K) = v K := by
  obtain ⟨Φ, hΦ⟩ := FurtherNotions.OpenSurface.exists_linearMap_stateModule hSM hS
  obtain ⟨θ, hθ⟩ := StateModule.exists_linearMap fun K K' hK hK' h =>
    hv.isotopy K K' hK.1 hK'.1 h
  refine ⟨(θ.comp Φ).toAddMonoidHom,
    hv.map_mk_eq hSM.finite.isClosed (θ.comp Φ).toAddMonoidHom fun K hK => ?_⟩
  change θ (Φ (SkeinAlgebra.mk M K)) = v K
  rw [hΦ K hK, hθ K hK]

/-- **The local relations present the skein algebra.**  On a marked surface every function on the
curve diagrams with values in an abelian group that obeys the local relations extends to an additive
map on the skein algebra. -/
theorem ObeysLocalRelations.exists_addMonoidHom (hv : ObeysLocalRelations M v)
    (hSM : IsMarkedSurface I S M) :
    ∃ f : SkeinAlgebra M →+ A, ∀ K, IsCurveDiagram M K → f (SkeinAlgebra.mk M K) = v K := by
  -- the marked points that are the only ones on a sphere
  set X : Set S := {p | Nonempty (connectedComponent p ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ connectedComponent p ∩ M = {p}} with hX
  have hXM : X ⊆ M := fun p hp => by
    have h1 : p ∈ connectedComponent p ∩ M := by
      rw [hp.2]
      exact mem_singleton p
    exact h1.2
  have hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ (M \ X)).ncard ≠ 1 := by
    intro x hx h
    obtain ⟨p, hp⟩ := ncard_eq_one.1 h
    have hpx : p ∈ connectedComponent x ∩ (M \ X) := by
      rw [hp]
      exact mem_singleton p
    have hcomp : connectedComponent x = connectedComponent p := connectedComponent_eq hpx.1
    refine hpx.2.2 ⟨hcomp ▸ hx, Subset.antisymm (fun r hr => ?_) ?_⟩
    · by_cases hrX : r ∈ X
      · have h1 : p ∈ connectedComponent r ∩ M :=
          ⟨connectedComponent_eq hr.1 ▸ mem_connectedComponent, hpx.2.1⟩
        rw [hrX.2] at h1
        exact (mem_singleton_iff.1 h1).symm
      · rw [← hp, hcomp]
        exact ⟨hr.1, hr.2, hrX⟩
    · exact singleton_subset_iff.2 ⟨mem_connectedComponent, hpx.2.1⟩
  rcases X.eq_empty_or_nonempty with hX0 | ⟨p₀, hp₀⟩
  · rw [hX0, sdiff_empty] at hS
    exact hv.exists_addMonoidHom_of_ncard_ne_one hSM hS
  have hSM' : IsMarkedSurface I S (M \ X) := ⟨hSM.1, hSM.2.subset sdiff_subset⟩
  -- the spheres form an open and closed set, which irreducible diagrams miss
  have hloc : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I S
  have hfin : X.Finite := hSM.finite.subset hXM
  set U : Set S := ⋃ p ∈ X, connectedComponent p with hU
  have hUclopen : IsClopen U := hfin.isClopen_biUnion fun p _ =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hXU : X ⊆ U := fun p hp => mem_biUnion hp mem_connectedComponent
  have hmiss : ∀ K, IsIrreducible (M \ X) K → Disjoint K U := by
    intro K hK
    refine disjoint_iUnion₂_right.2 fun p hp => hK.disjoint_connectedComponent hSM' hp.1 ?_
    refine Subsingleton.anti (t := {p}) subsingleton_singleton ?_
    rw [← hp.2]
    exact inter_subset_inter_right _ sdiff_subset
  have hmiss' : ∀ K, IsIrreducible M K → Disjoint K U := by
    intro K hK
    refine disjoint_iUnion₂_right.2 fun p hp => hK.disjoint_connectedComponent hSM hp.1 ?_
    rw [hp.2]
    exact subsingleton_singleton
  have hdiag : ∀ K, IsIrreducible (M \ X) K → IsCurveDiagram M K := by
    intro K hK
    refine hK.1.congr_marked ?_
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, fun h =>
      Set.disjoint_left.1 (hmiss K hK) hx.1 (hXU h)⟩⟩
  -- on such diagrams the function is annihilated by `4`
  have h4 : ∀ K, IsIrreducible (M \ X) K → (4 : ℤ) • v K = 0 := by
    intro K hK
    obtain ⟨L, hL, h1, h2⟩ := exists_isLoopRemoval_pair I (hdiag K hK) hp₀.1 hp₀.2
      ((hmiss K hK).mono_right (subset_biUnion_of_mem (u := connectedComponent) hp₀))
    have h3 := (hv.puncture L K p₀ hL (hdiag K hK) h2).symm.trans (hv.loop L K hL (hdiag K hK) h1)
    rw [← sub_eq_zero, ← sub_smul] at h3
    exact h3
  obtain ⟨Φ, hΦ⟩ := FurtherNotions.OpenSurface.exists_linearMap_stateModule hSM' hS
  obtain ⟨θ, hθ⟩ := StateModule.exists_linearMap (M := M \ X) (v := v) fun K K' hK hK' h =>
    hv.isotopy K K' (hdiag K hK) (hdiag K' hK') (h.of_disjoint hUclopen (hmiss K hK)
      fun x hx => by_cases (fun hxX : x ∈ X => Or.inr (hXU hxX)) fun hxX => Or.inl ⟨hx, hxX⟩)
  have hθ4 : ∀ x, (4 : ℤ) • θ x = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, smul_zero]
    | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]
    | single c n =>
      obtain ⟨K, hK, rfl⟩ := c.exists_eq_mk
      have h1 : (Finsupp.single (IrrClass.mk (M \ X) hK) n : StateModule (M \ X)) =
          n • StateModule.of (M \ X) hK := by
        rw [StateModule.of, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, hθ K hK, smul_comm, h4 K hK, smul_zero]
  -- the additive map modulo `4`
  obtain ⟨ρ, hρ⟩ := SkeinAlgebra.exists_ringHom_sdiff hXM
  let q : SkeinAlgebra (M \ X) →+ SkeinAlgebra (M \ X) ⧸ Ideal.span {(4 : SkeinAlgebra (M \ X))} :=
    (Ideal.Quotient.mk _).toAddMonoidHom
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : q.ker ≤ (θ.comp Φ).toAddMonoidHom.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
    have h1 : y * 4 = (4 : ℤ) • y := by
      rw [zsmul_eq_mul, mul_comm]
      norm_num
    change θ (Φ (y * 4)) = 0
    rw [h1, map_smul, map_smul, hθ4]
  refine ⟨(q.liftOfSurjective hq ⟨_, hker⟩).comp ρ.toAddMonoidHom,
    hv.map_mk_eq hSM.finite.isClosed _ fun K hK => ?_⟩
  have hKX : Disjoint K X := (hmiss' K hK).mono_right hXU
  have hK' : IsIrreducible (M \ X) K := by
    -- a disc with its boundary on the diagram misses the spheres
    have hdisc : ∀ {B C : Set S}, IsDisk B C → C ⊆ K → B ∩ (M \ X) = B ∩ M := by
      intro B C hB hC
      refine Subset.antisymm (inter_subset_inter_right B sdiff_subset) fun x hx =>
        ⟨hx.1, hx.2, fun hxX => ?_⟩
      obtain ⟨c, hc⟩ := SkeinAlgebra.nonempty_of_isDisk hB
      exact Set.disjoint_left.1 (hmiss' K hK) (hC hc) (hB.isPreconnected_disc.subset_isClopen
        hUclopen ⟨x, hx.1, hXU hxX⟩ (hB.circle_subset_disc hc))
    refine ⟨hK.1.congr_marked ?_, fun p hp hpM => hK.2.1 p hp fun h =>
      hpM ⟨h, Set.disjoint_left.1 hKX hp⟩, ?_, ?_, ?_⟩
    · ext x
      exact ⟨fun hx => ⟨hx.1, hx.2, Set.disjoint_left.1 hKX hx.1⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
    · rintro K' ⟨B, C, hB, rfl, hBK, hBM, hQ⟩
      exact hK.2.2.1 K' ⟨B, C, hB, rfl, hBK, hdisc hB subset_union_right ▸ hBM, hQ⟩
    · rintro K' p ⟨B, C, hB, rfl, hBK, hBM, hQ⟩
      exact hK.2.2.2.1 K' p ⟨B, C, hB, rfl, hBK, hdisc hB subset_union_right ▸ hBM, hQ⟩
    · rintro ⟨B, C, K', p, hB, hK', rfl, hBK, hBM, hp⟩
      exact hK.2.2.2.2 ⟨B, C, K', p, hB, hK', rfl, hBK, hdisc hB subset_union_right ▸ hBM, hp⟩
  change q.liftOfSurjective hq ⟨_, hker⟩ (ρ (SkeinAlgebra.mk M K)) = v K
  rw [hρ K hK.1 hKX]
  refine (q.liftOfRightInverse_comp_apply _ _ ⟨_, hker⟩ (SkeinAlgebra.mk (M \ X) K)).trans ?_
  change θ (Φ (SkeinAlgebra.mk (M \ X) K)) = v K
  rw [hΦ K hK', hθ K hK']

end MarkedSurface

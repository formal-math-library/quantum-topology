/-
Manifolds with torus ends drilled along circles.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CoreCoordinates

/-!
# Drilling

The complement of the cores of disjoint open solid tori in a manifold with torus ends has one
more end for each of them.

## Main definitions

* `SeibergWitten.TorsionSide.TorusTubes`: disjoint open solid tori away from the ends.
* `SeibergWitten.TorsionSide.TorusTubes.drill`: the complement of their cores.
* `SeibergWitten.TorsionSide.Drilling`: a piece identified with that complement.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace SeibergWitten.TorsionSide

/-- Left cancellation of local diffeomorphisms. -/
theorem isLocalDiffeomorph_of_comp_left {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I : ModelWithCorners ℝ E₁ H₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {H₃ : Type*} [TopologicalSpace H₃] {K : ModelWithCorners ℝ E₃ H₃}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H₁ X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₂ Y]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace H₃ Z] {m : WithTop ℕ∞}
    {g : Y → Z} {f : X → Y} (hf : Continuous f) (hg : IsLocalDiffeomorph J K m g)
    (h : IsLocalDiffeomorph I K m (g ∘ f)) : IsLocalDiffeomorph I J m f := by
  intro x
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp J Y (h x) (hg (f x)).localInverse_isLocalDiffeomorphAt) ?_
  filter_upwards [hf.continuousAt.eventually (hg (f x)).localInverse_eventuallyEq_left] with y hy
  exact hy

/-- Disjoint open solid tori in a manifold with torus ends, away from its ends. -/
structure TorusTubes (M : TorusManifold) (n : ℕ) where
  /-- The solid tori. -/
  tube : Fin n → C(Circle × ℂ, M.carrier)
  /-- They are open and embedded. -/
  isOpenEmbedding_tube : ∀ i, Topology.IsOpenEmbedding (tube i)
  /-- They are smooth, as are their inverses. -/
  isLocalDiffeomorph_tube :
    ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tube i)
  /-- They are disjoint. -/
  disjoint_tube : Pairwise fun i j => Disjoint (range (tube i)) (range (tube j))
  /-- They avoid the ends. -/
  disjoint_tube_torusEnd : ∀ i j, Disjoint (range (tube i)) (range (M.torusEnd j))

namespace TorusTubes

variable {M : TorusManifold} {n : ℕ}

/-- All solid tori but the first. -/
def tail (T : TorusTubes M (n + 1)) : TorusTubes M n where
  tube i := T.tube i.succ
  isOpenEmbedding_tube _ := T.isOpenEmbedding_tube _
  isLocalDiffeomorph_tube _ := T.isLocalDiffeomorph_tube _
  disjoint_tube _ _ h := T.disjoint_tube fun e => h (Fin.succ_injective _ e)
  disjoint_tube_torusEnd _ := T.disjoint_tube_torusEnd _

variable (T : TorusTubes M n)

/-- The union of the cores. -/
def coreSet : Set M.carrier :=
  ⋃ i, T.tube i '' {q | q.2 = 0}

theorem isClosed_coreSet : IsClosed T.coreSet := by
  refine isClosed_iUnion_of_finite fun i => (IsCompact.image ?_ (T.tube i).continuous).isClosed
  have h : {q : Circle × ℂ | q.2 = 0} = univ ×ˢ {0} := by ext; simp
  rw [h]
  exact isCompact_univ.prod isCompact_singleton

theorem tube_mem_coreSet_iff (i : Fin n) (q : Circle × ℂ) :
    T.tube i q ∈ T.coreSet ↔ q.2 = 0 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, q, h, rfl⟩⟩
  obtain ⟨j, q', hq', e⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by
    by_contra hne
    exact disjoint_left.1 (T.disjoint_tube hne) ⟨q', rfl⟩ ⟨q, e.symm⟩
  rwa [← (T.isOpenEmbedding_tube j).injective e]

theorem torusEnd_notMem_coreSet (j : Fin M.numEnds) (p : Torus × ℝ) :
    M.torusEnd j p ∉ T.coreSet := fun h => by
  obtain ⟨i, q, -, e⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (T.disjoint_tube_torusEnd i j) ⟨q, rfl⟩ ⟨p, e.symm⟩

/-- The complement of the cores. -/
def complement : TopologicalSpace.Opens M.carrier :=
  ⟨T.coreSetᶜ, T.isClosed_coreSet.isOpen_compl⟩

/-- The ends of the complement, in the manifold. -/
def endMap : Fin n ⊕ Fin M.numEnds → C(Torus × ℝ, M.carrier) :=
  Sum.elim (fun i => (T.tube i).comp coreCoordinates) M.torusEnd

theorem endMap_mem_complement :
    ∀ (x : Fin n ⊕ Fin M.numEnds) (p : Torus × ℝ), T.endMap x p ∈ T.complement
  | Sum.inl i, p => fun h => snd_coreCoordinates_ne_zero p ((T.tube_mem_coreSet_iff i _).1 h)
  | Sum.inr j, p => T.torusEnd_notMem_coreSet j p

/-- An end in the complement. -/
def drillEnd (x : Fin n ⊕ Fin M.numEnds) : C(Torus × ℝ, T.complement) :=
  ⟨fun p => ⟨T.endMap x p, T.endMap_mem_complement x p⟩, (T.endMap x).continuous.subtype_mk _⟩

theorem isOpenEmbedding_endMap :
    ∀ x : Fin n ⊕ Fin M.numEnds, Topology.IsOpenEmbedding (T.endMap x)
  | Sum.inl i => (T.isOpenEmbedding_tube i).comp isOpenEmbedding_coreCoordinates
  | Sum.inr j => M.isOpenEmbedding_torusEnd j

theorem isLocalDiffeomorph_endMap :
    ∀ x : Fin n ⊕ Fin M.numEnds, IsLocalDiffeomorph endModel (𝓡 3) ∞ (T.endMap x)
  | Sum.inl i => (T.isLocalDiffeomorph_tube i).comp' isLocalDiffeomorph_coreCoordinates
  | Sum.inr j => M.isLocalDiffeomorph_torusEnd j

theorem disjoint_endMap :
    Pairwise fun x y => Disjoint (range (T.endMap x)) (range (T.endMap y)) := by
  have hl : ∀ i, range ((T.tube i).comp coreCoordinates) ⊆ range (T.tube i) := fun i =>
    range_comp_subset_range coreCoordinates (T.tube i)
  rintro (i | i) (j | j) h
  · exact (T.disjoint_tube fun e => h (congrArg Sum.inl e)).mono (hl i) (hl j)
  · exact (T.disjoint_tube_torusEnd i j).mono_left (hl i)
  · exact ((T.disjoint_tube_torusEnd j i).mono_left (hl j)).symm
  · exact M.disjoint_torusEnd fun e => h (congrArg Sum.inr e)

theorem isClosed_image_drillEnd (x : Fin n ⊕ Fin M.numEnds) :
    IsClosed (T.drillEnd x '' {p | 0 ≤ p.2}) := by
  obtain ⟨C, hC, hCeq⟩ : ∃ C, IsClosed C ∧
      C ∩ T.complement = T.endMap x '' {p | 0 ≤ p.2} := by
    obtain i | j := x
    · refine ⟨T.tube i '' univ ×ˢ Metric.closedBall 0 1, ((isCompact_univ.prod
        (isCompact_closedBall (0 : ℂ) 1)).image (T.tube i).continuous).isClosed, ?_⟩
      show _ = (T.tube i ∘ coreCoordinates) '' _
      rw [image_comp, image_coreCoordinates_nonneg]
      ext m
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hm⟩
        exact ⟨q, ⟨fun h => hm ((T.tube_mem_coreSet_iff i q).2 h),
          mem_closedBall_zero_iff.1 hq.2⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 hq.2⟩, rfl⟩,
          fun h => hq.1 ((T.tube_mem_coreSet_iff i q).1 h)⟩
    · refine ⟨_, M.isClosed_image_torusEnd j, inter_eq_left.2 ?_⟩
      rintro _ ⟨p, -, rfl⟩
      exact T.torusEnd_notMem_coreSet j p
  convert hC.preimage continuous_subtype_val using 1
  ext u
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hCeq.ge ⟨p, hp, rfl⟩).1
  · intro hu
    obtain ⟨p, hp, e⟩ := hCeq.le ⟨hu, u.2⟩
    exact ⟨p, hp, Subtype.ext e⟩

theorem isCompact_compl_drillEnd :
    IsCompact (⋃ x, T.drillEnd x '' {p | 0 < p.2})ᶜ := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  set K := (⋃ j, M.torusEnd j '' {p | 0 < p.2})ᶜ ∩
    (⋃ i, T.tube i '' univ ×ˢ Metric.ball 0 1)ᶜ with hK
  suffices h : Subtype.val '' (⋃ x, T.drillEnd x '' {p | 0 < p.2})ᶜ = K by
    rw [h, hK]
    exact M.isCompact_compl.inter_right (isOpen_iUnion fun i =>
      (T.isOpenEmbedding_tube i).isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 h
      exact hu (mem_iUnion.2 ⟨Sum.inr j, p, hp, Subtype.ext e⟩)
    · obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      have hq0 : q.2 ≠ 0 := fun h0 => u.2 (by
        rw [← e]
        exact (T.tube_mem_coreSet_iff i q).2 h0)
      obtain ⟨p, hp, rfl⟩ :=
        image_coreCoordinates_pos.ge ⟨hq0, mem_ball_zero_iff.1 hq.2⟩
      exact hu (mem_iUnion.2 ⟨Sum.inl i, p, hp, Subtype.ext e⟩)
  · rintro ⟨hM, hT⟩
    have hm : m ∈ T.complement := fun h => by
      obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
      exact hT (mem_iUnion.2 ⟨i, q, ⟨mem_univ _, by
        rw [show q.2 = 0 from hq]; exact Metric.mem_ball_self one_pos⟩, e⟩)
    refine ⟨⟨m, hm⟩, fun h => ?_, rfl⟩
    obtain ⟨i | j, p, hp, e⟩ := mem_iUnion.1 h
    · refine hT (mem_iUnion.2 ⟨i, coreCoordinates p, ⟨mem_univ _, ?_⟩, congrArg Subtype.val e⟩)
      exact mem_ball_zero_iff.2 (image_coreCoordinates_pos.le ⟨p, hp, rfl⟩).2
    · exact hM (mem_iUnion.2 ⟨j, p, hp, congrArg Subtype.val e⟩)

/-- **The complement of the cores**, one more end for each. -/
def drill : TorusManifold where
  carrier := T.complement
  orientation := M.orientation.restrictOpens T.complement
  numEnds := n + M.numEnds
  torusEnd j := T.drillEnd (finSumFinEquiv.symm j)
  isOpenEmbedding_torusEnd _ := .of_comp _ T.complement.2.isOpenEmbedding_subtypeVal
    (T.isOpenEmbedding_endMap _)
  isLocalDiffeomorph_torusEnd _ := isLocalDiffeomorph_of_comp_left
    (T.drillEnd _).continuous (Manifold.isLocalDiffeomorph_subtype_val T.complement)
    (T.isLocalDiffeomorph_endMap _)
  disjoint_torusEnd i j h := disjoint_left.2 fun x ⟨p, hp⟩ ⟨p', hp'⟩ =>
    disjoint_left.1 (T.disjoint_endMap fun e => h (finSumFinEquiv.symm.injective e))
      ⟨p, congrArg Subtype.val hp⟩ ⟨p', congrArg Subtype.val hp'⟩
  isClosed_image_torusEnd _ := T.isClosed_image_drillEnd _
  isCompact_compl := by
    rw [finSumFinEquiv.symm.surjective.iUnion_comp fun x => T.drillEnd x '' {p | 0 < p.2}]
    exact T.isCompact_compl_drillEnd

end TorusTubes

/-- An identification of a piece with the complement of the cores of solid tori. -/
structure Drilling {M : TorusManifold} {n : ℕ} (T : TorusTubes M n) (E : TorusManifold) where
  /-- The inclusion. -/
  incl : C(E.carrier, M.carrier)
  /-- It is open. -/
  isOpenEmbedding_incl : Topology.IsOpenEmbedding incl
  /-- It is smooth, as is its inverse. -/
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ incl
  /-- It preserves orientation. -/
  preserves_incl : E.orientation.Preserves M.orientation incl
  /-- Its image is the complement of the cores. -/
  range_incl : range incl = T.coreSetᶜ
  /-- The ends. -/
  endEquiv : Fin n ⊕ Fin M.numEnds ≃ Fin E.numEnds
  /-- They are those of the solid tori and of the manifold. -/
  incl_torusEnd : ∀ x p, incl (E.torusEnd (endEquiv x) p) = T.endMap x p

namespace Drilling

variable {M : TorusManifold}

/-- The complement of the cores is drilled. -/
def drill {n : ℕ} (T : TorusTubes M n) : Drilling T T.drill where
  incl := ⟨Subtype.val, continuous_subtype_val⟩
  isOpenEmbedding_incl := T.complement.2.isOpenEmbedding_subtypeVal
  isLocalDiffeomorph_incl := Manifold.isLocalDiffeomorph_subtype_val T.complement
  preserves_incl := M.orientation.restrictOpens_preserves T.complement
  range_incl := Subtype.range_val
  endEquiv := finSumFinEquiv
  incl_torusEnd x p :=
    congrArg (fun y => T.endMap y p) (finSumFinEquiv.symm_apply_apply x)

/-- A manifold is drilled along no tubes. -/
def refl (T : TorusTubes M 0) : Drilling T M where
  incl := ContinuousMap.id _
  isOpenEmbedding_incl := Topology.IsOpenEmbedding.id
  isLocalDiffeomorph_incl := (Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph
  preserves_incl := Manifold.Orientation.Preserves.id M.orientation
  range_incl := by simp [TorusTubes.coreSet]
  endEquiv := Equiv.emptySum (Fin 0) (Fin M.numEnds)
  incl_torusEnd
    | Sum.inr j, p => rfl

end Drilling

end SeibergWitten.TorsionSide

end

import Canon.Other.Proofs.Lemmas.Manifold.PushInterior
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Loops in the interior of a manifold with boundary

The interior of a topological manifold with boundary is injective on fundamental groups, a map of
a compact space into it that is null-homotopic in the manifold is null-homotopic in it, and a
properly embedded surface that is not π₁-injective has a loop in its interior that is null in the
interior of the manifold but not in the interior of the surface.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.interior_map_injective`
* `Canon.IsProperlyEmbeddedSurface.exists_interior_not_injective`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

section Kernel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps kill the same loops. -/
theorem map_eq_refl_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) {x : X}
    (q : Path.Homotopic.Quotient x x) (hq : q.map g = .refl (g x)) : q.map f = .refl (f x) := by
  obtain ⟨F⟩ := h
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  have h := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F γ)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_map, hq,
    Path.Homotopic.Quotient.trans_refl] at h
  let e := Path.Homotopic.Quotient.mk (F.evalAt x)
  calc (Path.Homotopic.Quotient.mk γ).map f
      = ((Path.Homotopic.Quotient.mk γ).map f).trans (e.trans e.symm) := by
        rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    _ = .refl (f x) := by
        rw [← Path.Homotopic.Quotient.trans_assoc, h, Path.Homotopic.Quotient.trans_symm]

end Kernel

namespace IsTopologicalManifoldWithBoundary

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A compact set together with the interior retracts up to homotopy into the interior. -/
theorem exists_push_union (hX : IsTopologicalManifoldWithBoundary n X) {C : Set X}
    (hC : IsCompact C) :
    ∃ G : C(↥(manifoldInterior n X ∪ C), manifoldInterior n X),
      (G.comp (⟨Set.inclusion subset_union_left, continuous_inclusion _⟩ :
          C(manifoldInterior n X, ↥(manifoldInterior n X ∪ C)))).Homotopic
        (ContinuousMap.id _) := by
  obtain ⟨F, hF0, -, hFint, hFC⟩ :=
    hX.exists_push_into_interior isOpen_univ hC (subset_univ C)
  refine ⟨⟨fun z ↦ ⟨F (1, z), z.2.elim (hFint 1 _) (hFC _)⟩,
    (F.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩,
    ⟨{ toFun := fun q ↦ ⟨F (unitInterval.symm q.1, q.2), hFint _ _ q.2.2⟩
       continuous_toFun := (F.continuous.comp ((unitInterval.continuous_symm.comp
        continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun z ↦ by simp
       map_one_left := fun z ↦ by simp [hF0] }⟩⟩

/-- The interior of a manifold with boundary is injective on fundamental groups. -/
theorem interior_map_injective (hX : IsTopologicalManifoldWithBoundary n X)
    (x : manifoldInterior n X) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior n X, X)) x) := by
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl] at hq
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 hq
  obtain ⟨G, hG⟩ := hX.exists_push_union (isCompact_range H.continuous)
  refine (fundamentalGroup_map_injective_iff _ _).1 (fundamentalGroup_map_injective_of_comp
    (fundamentalGroup_map_injective_of_homotopic hG.symm (fundamentalGroup_map_id_injective x)))
    (Path.Homotopic.Quotient.mk p) ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq]
  exact ⟨{
    toFun := fun r ↦ ⟨H r, Or.inr (mem_range_self r)⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left := fun t ↦ Subtype.ext (by simp)
    map_one_left := fun t ↦ Subtype.ext (by simp)
    prop' := fun t s hs ↦ Subtype.ext (H.prop' t s hs) }⟩

/-- A map of a compact space into the interior that is null-homotopic in the manifold is
null-homotopic in the interior. -/
theorem nullhomotopic_interior (hX : IsTopologicalManifoldWithBoundary n X) {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [Nonempty K] (R : C(K, manifoldInterior n X))
    (hR : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldInterior n X, X)).comp R).Nullhomotopic) : R.Nullhomotopic := by
  obtain ⟨y, ⟨H⟩⟩ := hR
  let k : K := Classical.arbitrary K
  obtain ⟨G, hG⟩ := hX.exists_push_union (isCompact_range H.continuous)
  let i : C(manifoldInterior n X, ↥(manifoldInterior n X ∪ range H)) :=
    ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩
  have hi : (i.comp R).Nullhomotopic := by
    refine ⟨⟨y, Or.inr ⟨(1, k), H.apply_one k⟩⟩, ⟨{
      toFun := fun q ↦ ⟨H q, Or.inr (mem_range_self q)⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (by simp [i])
      map_one_left := fun z ↦ Subtype.ext (by simp) }⟩⟩
  obtain ⟨z, hz⟩ := hi.comp_right G
  exact ⟨z, (hG.symm.comp (ContinuousMap.Homotopic.refl R)).trans hz⟩

end IsTopologicalManifoldWithBoundary

namespace IsProperlyEmbeddedSurface

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The interior points of a properly embedded surface are those in the interior of the
manifold. -/
theorem mem_interior_iff (hS : IsProperlyEmbeddedSurface S) (x : S) :
    x ∈ manifoldInterior 2 S ↔ (x : M) ∈ manifoldInterior 3 M := by
  refine ⟨fun hx ↦ not_not.1 fun h ↦ ?_, fun hx ↦ not_not.1 fun h ↦ ?_⟩
  · obtain ⟨y, hy, e⟩ := hS.boundary_eq.ge ⟨x.2, h⟩
    exact hy (Subtype.ext e.symm ▸ hx)
  · exact (hS.boundary_eq.le ⟨x, h, rfl⟩).2 hx

/-- The interior of a properly embedded surface, read in the manifold, is injective on
fundamental groups in the surface. -/
theorem interior_inclusion_injective (hS : IsProperlyEmbeddedSurface S)
    (x : ↥(S ∩ manifoldInterior 3 M)) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ :
        C(↥(S ∩ manifoldInterior 3 M), S)) x) := by
  let a : C(↥(S ∩ manifoldInterior 3 M), manifoldInterior 2 S) :=
    ⟨fun z ↦ ⟨Set.inclusion inter_subset_left z, (hS.mem_interior_iff _).2 z.2.2⟩,
      (continuous_inclusion _).subtype_mk _⟩
  let b : C(manifoldInterior 2 S, ↥(S ∩ manifoldInterior 3 M)) :=
    ⟨fun z ↦ ⟨z.1.1, z.1.2, (hS.mem_interior_iff _).1 z.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  rw [fundamentalGroup_map_injective_iff]
  intro q hq
  have ha : Function.Injective (FundamentalGroup.map a x) := by
    refine fundamentalGroup_map_injective_of_comp (g := b) ?_
    exact fundamentalGroup_map_id_injective x
  refine (fundamentalGroup_map_injective_iff _ _).1 ha q ?_
  refine (fundamentalGroup_map_injective_iff _ _).1
    (hS.isSurface.interior_map_injective (a x)) _ ?_
  rw [← Path.Homotopic.Quotient.map_comp]
  exact hq

/-- A map of a compact space into the interior part of the surface that is null-homotopic in the
surface is null-homotopic in its interior part. -/
theorem nullhomotopic_interior (hS : IsProperlyEmbeddedSurface S) {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] (R : C(K, ↥(S ∩ manifoldInterior 3 M)))
    (hR : ((⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ :
      C(↥(S ∩ manifoldInterior 3 M), S)).comp R).Nullhomotopic) : R.Nullhomotopic := by
  let b : C(manifoldInterior 2 S, ↥(S ∩ manifoldInterior 3 M)) :=
    ⟨fun z ↦ ⟨z.1.1, z.1.2, (hS.mem_interior_iff _).1 z.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let a : C(↥(S ∩ manifoldInterior 3 M), manifoldInterior 2 S) :=
    ⟨fun z ↦ ⟨Set.inclusion inter_subset_left z, (hS.mem_interior_iff _).2 z.2.2⟩,
      (continuous_inclusion _).subtype_mk _⟩
  exact (hS.isSurface.nullhomotopic_interior (a.comp R) hR).comp_right b

/-- A properly embedded surface that is not π₁-injective has in its interior part a loop that is
null-homotopic in the interior of the manifold and not in that part. -/
theorem exists_interior_not_injective (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hS : IsProperlyEmbeddedSurface S) (h : ¬ IsPi1Injective S) :
    ∃ y : ↥(S ∩ manifoldInterior 3 M), ¬ Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ :
        C(↥(S ∩ manifoldInterior 3 M), manifoldInterior 3 M)) y) := by
  obtain ⟨x, hx⟩ := not_forall.1 h
  rw [fundamentalGroup_map_injective_iff] at hx
  push Not at hx
  obtain ⟨q, hq, hne⟩ := hx
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨F, hF0, -, -, hFC⟩ := hS.isSurface.exists_push_into_interior isOpen_univ
    (isCompact_range p.continuous) (subset_univ _)
  let φ : C(S, S) := F.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
  have hφ : (ContinuousMap.id S).Homotopic φ :=
    ⟨{ toFun := F, continuous_toFun := F.continuous, map_zero_left := hF0
       map_one_left := fun z ↦ rfl }⟩
  have hint : ∀ t, (φ (p t) : M) ∈ S ∩ manifoldInterior 3 M := fun t ↦
    ⟨(φ (p t)).2, (hS.mem_interior_iff _).1 (hFC _ (mem_range_self t))⟩
  let y : ↥(S ∩ manifoldInterior 3 M) := ⟨φ x, p.source ▸ hint 0⟩
  let p' : Path y y :=
    { toFun := fun t ↦ ⟨φ (p t), hint t⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (φ.continuous.comp p.continuous)).subtype_mk _
      source' := Subtype.ext (by simp [y])
      target' := Subtype.ext (by simp [y]) }
  refine ⟨y, fun hinj ↦ hne ?_⟩
  let j : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let j' : C(manifoldInterior 3 M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hM' : (Path.Homotopic.Quotient.mk p).map (j.comp φ) = .refl ((j.comp φ) x) :=
    map_eq_refl_of_homotopic (g := j)
      ((ContinuousMap.Homotopic.refl j).comp hφ.symm) (Path.Homotopic.Quotient.mk p) hq
  have hp' : Path.Homotopic.Quotient.mk p' = .refl y := by
    refine (fundamentalGroup_map_injective_iff _ _).1 hinj (Path.Homotopic.Quotient.mk p') ?_
    refine (fundamentalGroup_map_injective_iff _ _).1 (hM.interior_map_injective _) _ ?_
    rw [← Path.Homotopic.Quotient.map_comp]
    exact hM'
  refine (fundamentalGroup_map_injective_iff _ _).1
    (fundamentalGroup_map_injective_of_homotopic hφ (fundamentalGroup_map_id_injective x))
    (Path.Homotopic.Quotient.mk p) ?_
  have := congrArg (fun r ↦ Path.Homotopic.Quotient.map r
    (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ :
      C(↥(S ∩ manifoldInterior 3 M), S))) hp'
  exact this

end IsProperlyEmbeddedSurface

end Canon

end

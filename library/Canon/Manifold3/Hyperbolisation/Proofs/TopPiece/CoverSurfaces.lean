/-
Real classes and Euler characteristics of finite covers of surfaces.
-/
import Canon.Bridge.Proofs.Topology.SurfaceDoubleCover
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Manifold3.Fibration.Proofs.BoundaryClasses
import Canon.Manifold3.Fibration.Proofs.BoundarySurface

/-!
# Finite covers and classes

A map whose image on fundamental groups has finite index is injective on real first classes.  So
a connected surface that covers another finitely has at least as many classes, hence no larger an
Euler characteristic.

## Main results

* `Canon.RealFirstCohomology.injective_map_of_finiteIndex`
* `Canon.IsCoveringMap.eulerChar_le`
* `Canon.IsCoveringMap.exists_hasEulerChar_le`
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- A map whose image on fundamental groups has finite index is injective on real classes. -/
theorem RealFirstCohomology.injective_map_of_finiteIndex {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (f : C(X, Y))
    (x : X) [(FundamentalGroup.map f x).range.FiniteIndex] :
    Injective (RealFirstCohomology.map f) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => AddMonoidHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ := (Hurewicz.hurewiczIso (f x)).toLinearEquiv.surjective a
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective b.toMul
  obtain ⟨k, hk, -, δ, hδ⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := (FundamentalGroup.map f x).range) Subgroup.FiniteIndex.index_ne_zero γ
  set c : AbelianizedFundamentalGroup X x := Additive.ofMul (Abelianization.of δ)
  have hc : AbelianizedFundamentalGroup.map f x c = k • b := by
    show Additive.ofMul (Abelianization.map (FundamentalGroup.map f x) (Abelianization.of δ)) = _
    rw [Abelianization.map_of, hδ, map_pow, ofMul_pow, show Abelianization.of γ = b.toMul from hγ]
    rfl
  have h := DFunLike.congr_fun hu ((Hurewicz.toHomology x).hom c)
  change u (singularHomologyMap 1 f ((Hurewicz.toHomology x).hom c)) = 0 at h
  rw [Hurewicz.toHomology_naturality, hc, map_nsmul] at h
  erw [map_nsmul u] at h
  rw [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h
  exact h.resolve_left hk.ne'

/-- A connected surface that covers a connected surface finitely has no larger an Euler
characteristic. -/
theorem IsCoveringMap.eulerChar_le {E S : Type} [TopologicalSpace E] [TopologicalSpace S]
    [CompactSpace E] [CompactSpace S] [ConnectedSpace E] [ConnectedSpace S] {q : E → S}
    (hq : IsCoveringMap q) (hfin : ∀ s, (q ⁻¹' {s}).Finite) (hS : IsOrientableManifold 2 S)
    {a b : ℤ} (ha : HasEulerChar E a) (hb : HasEulerChar S b) : a ≤ b := by
  have := hS.1.t2Space
  have : T2Space E := hq.t2Space
  have hEm := hS.1.of_isLocalHomeomorph hq.isLocalHomeomorph
  have hE := hS.of_isLocalHomeomorph hEm hq.isLocalHomeomorph
  have := hS.1.locallyPathConnectedSpace
  have := hEm.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace E := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have : (FundamentalGroup.map ⟨q, hq.continuous⟩ e).range.FiniteIndex :=
    ⟨by
      rw [← hq.natCard_fiber_eq_index_range_map e]
      exact (Nat.card_pos_iff.2 ⟨⟨⟨e, rfl⟩⟩, (hfin _).to_subtype⟩).ne'⟩
  have hinj := RealFirstCohomology.injective_map_of_finiteIndex ⟨q, hq.continuous⟩ e
  have := addGroup_fg_singularHomology_one (X := E) hEm.hasConvexNhds
  have := RealFirstCohomology.finiteDimensional E
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  obtain ⟨g, k, -, hχ, hr, hk⟩ := hE.exists_type_eulerChar
  obtain ⟨g', k', -, hχ', hr', hk'⟩ := hS.exists_type_eulerChar
  rw [ha.unique hχ, hb.unique hχ']
  rw [hr, hr'] at hle
  have hbd : k = 0 ↔ k' = 0 := by
    rw [hk, hk', eq_empty_iff_forall_notMem, eq_empty_iff_forall_notMem]
    have hpre := preimage_manifoldInterior (E := E) hq.isLocalHomeomorph
    refine ⟨fun h s hs => ?_, fun h x hx => h (q x) fun hi => hx (hpre.le hi)⟩
    obtain ⟨x, rfl⟩ := hq.surjective_of_pathConnectedSpace s
    exact h x fun hi => hs (hpre.ge hi)
  simp only [surfaceEulerChar]
  omega

/-- A compact surface that covers finitely a surface none of whose components has more than `c`
has at most `c` for each of its components. -/
theorem IsCoveringMap.exists_hasEulerChar_le {E S : Type} [TopologicalSpace E] [TopologicalSpace S]
    [CompactSpace E] [CompactSpace S] {q : E → S} (hq : IsCoveringMap q)
    (hfin : ∀ s, (q ⁻¹' {s}).Finite) (hS : IsOrientableManifold 2 S) {c : ℤ}
    (hc : ∀ (s : S) (w : ℤ), HasEulerChar (connectedComponent s) w → w ≤ c) :
    ∃ w, HasEulerChar E w ∧ w ≤ Nat.card (ConnectedComponents E) * c := by
  classical
  have := hS.1.t2Space
  have : T2Space E := hq.t2Space
  have hEm := hS.1.of_isLocalHomeomorph hq.isLocalHomeomorph
  have := hS.1.locallyPathConnectedSpace
  have := hEm.locallyPathConnectedSpace
  have := hEm.finite_connectedComponents
  let _ := Fintype.ofFinite (ConnectedComponents E)
  let A : ConnectedComponents E → Set E := fun d => ConnectedComponents.mk ⁻¹' {d}
  have hA : ∀ d, IsClopen (A d) := fun d =>
    (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  have key : ∀ d, ∃ w, HasEulerChar (A d) w ∧ w ≤ c := fun d => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
    have hAx : A (ConnectedComponents.mk x) = connectedComponent x :=
      connectedComponents_preimage_singleton
    have hmaps : MapsTo q (A (ConnectedComponents.mk x)) (connectedComponent (q x)) := hAx ▸
      hq.continuous.mapsTo_connectedComponent x
    have hC : IsClopen (connectedComponent (q x)) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have : CompactSpace (A (ConnectedComponents.mk x)) :=
      isCompact_iff_compactSpace.1 (hA _).1.isCompact
    have : CompactSpace (connectedComponent (q x)) :=
      isCompact_iff_compactSpace.1 hC.1.isCompact
    have : ConnectedSpace (A (ConnectedComponents.mk x)) :=
      isConnected_iff_connectedSpace.1 (hAx ▸ isConnected_connectedComponent)
    have : ConnectedSpace (connectedComponent (q x)) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    set r : A (ConnectedComponents.mk x) → connectedComponent (q x) :=
      fun z => ⟨q z, hmaps z.2⟩
    have hr : IsLocalHomeomorph r := IsLocalHomeomorph.of_comp (g := Subtype.val)
      (hq.isLocalHomeomorph.comp (hA _).2.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      hC.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
    have hrfin : ∀ s, (r ⁻¹' {s}).Finite := fun s =>
      ((hfin s).preimage Subtype.val_injective.injOn).subset fun z hz => congrArg Subtype.val hz
    have hrc : IsCoveringMap r := isCoveringMap_iff_isCoveringMapOn_univ.2 <|
      hr.continuous.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun s _ => hrfin s)
        (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hr)
    have hCm := hS.1.of_isOpenEmbedding hC.2.isOpenEmbedding_subtypeVal
    have hCor := hS.of_isLocalHomeomorph hCm hC.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hDor := hCor.of_isLocalHomeomorph (hCm.of_isLocalHomeomorph hr) hr
    obtain ⟨g, b, -, hD, -⟩ := hDor.exists_type_eulerChar
    obtain ⟨g', b', -, hC', -⟩ := hCor.exists_type_eulerChar
    exact ⟨_, hD, (IsCoveringMap.eulerChar_le hrc hrfin hCor hD hC').trans (hc _ _ hC')⟩
  choose w hw hwc using key
  refine ⟨∑ d, w d, (HasEulerChar.iUnion_sum A (fun d => (hA d).2) Finset.univ
    (fun d _ d' _ h => (disjoint_singleton.2 h).preimage _) w fun d _ => hw d).of_homeomorph
      ((Homeomorph.setCongr (eq_univ_of_forall fun z => mem_iUnion₂.2
        ⟨_, Finset.mem_univ _, rfl⟩)).trans (Homeomorph.Set.univ E)), ?_⟩
  simpa using Finset.sum_le_card_nsmul Finset.univ w c fun d _ => hwc d

end Canon

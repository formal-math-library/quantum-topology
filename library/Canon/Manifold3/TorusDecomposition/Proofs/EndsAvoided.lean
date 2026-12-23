/-
A flat side between two tori that carry its group holds no other end.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryCount
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces
import Canon.Manifold3.TorusDecomposition.Proofs.FlatSideEnds
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Union

/-!
# A side carried by a torus avoids the other ends

Let a connected flat side between a torus and the torus of an end be π₁-injective, with the loops
at its frontier coming from there.  If it held another end, cutting that end off would leave a
compact manifold with two boundary tori, one carrying the group, and a further boundary component,
which half lives forces to be a sphere.

## Main results

* `Canon.TwoSidedCut.closure_subset_compl_ends_of_flatSide`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Metric
open scoped Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusUniqueness (connectedComponentIn_eq_of_isClopen
  image_connectedComponentIn_preimage)

namespace Canon

/-- A connected closed part of a closed set with closed rest is a component of it, also inside a
set that holds all of them. -/
private theorem connectedComponentIn_eq_of_split {M : Type*} [TopologicalSpace M] {T P Q : Set M}
    (hP : IsClosed P) (hQ : IsClosed Q) (hPc : IsPreconnected P) (hd : Disjoint P Q)
    (hsub : P ∪ Q ⊆ T) {y : T} (hy : (y : M) ∈ P) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' (P ∪ Q) : Set T) y = P := by
  rw [image_connectedComponentIn_preimage (A := P ∪ Q) (.inl hy), inter_eq_left.2 hsub,
    connectedComponentIn_eq_of_isClopen subset_union_left ⟨hP.preimage continuous_subtype_val, ?_⟩
      hy, hPc.connectedComponentIn hy]
  convert (hQ.preimage (continuous_subtype_val (p := (· ∈ P ∪ Q)))).isOpen_compl using 1
  exact ext fun z => ⟨fun h h' => hd.ne_of_mem h h' rfl, fun h => z.2.resolve_right h⟩

namespace TwoSidedCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **A flat side carried by its tori avoids the ends.**  The side lies off the ends if none of
their surfaces is a sphere. -/
theorem closure_subset_compl_ends_of_flatSide (hor : IsOrientableManifold 3 M) (C : TwoSidedCut M)
    (hC : Nonempty (C.surface ≃ₜ Circle × Circle)) {ι : Type*} [Finite ι] (D : ι → TwoSidedCut M)
    {i : ι} (hD : Nonempty ((D i).surface ≃ₜ Circle × Circle))
    (hs : ∀ j, manifoldInterior 2 (D j).surface = univ)
    (hconn : ∀ j, PreconnectedSpace (D j).surface)
    (hsph : ∀ j, IsEmpty ((D j).surface ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hne' : ∀ j, Nonempty (D j).surface)
    (hcl : ∀ j, IsClosed ((D j).collar '' (univ ×ˢ Iic 0)))
    (hCD : ∀ j, Disjoint C.surface ((D j).collar '' (univ ×ˢ Iic 0)))
    (hDD : Pairwise fun j k =>
      Disjoint ((D j).collar '' (univ ×ˢ Iic 0)) ((D k).collar '' (univ ×ˢ Iic 0)))
    (hcpt : IsCompact (⋃ j, (D j).collar '' (univ ×ˢ Iio 0))ᶜ)
    {U : Set M} (hU : IsFlatSide U) (hfr : frontier U = C.surface ∪ (D i).surface)
    (hpre : IsPreconnected U) (hne : U.Nonempty)
    (hsub : Disjoint (closure U) ((D i).collar '' (univ ×ˢ Iio 0)))
    (hUi : IsPi1Injective (closure U))
    (hloop : ∀ (z : M), z ∈ C.surface ∪ (D i).surface → ∀ l : Path z z, (∀ t, l t ∈ closure U) →
      ∃ η : Path z z, (∀ t, η t ∈ C.surface ∪ (D i).surface) ∧ qmk l = qmk η) :
    closure U ⊆ (⋃ j, (D j).collar '' (univ ×ˢ Iio 0))ᶜ := by
  classical
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  intro x hx hxN
  obtain ⟨j₁, hj₁⟩ := mem_iUnion.1 hxN
  let N : ι → Set M := fun j => (D j).collar '' (univ ×ˢ Iio 0)
  let E : ι → Set M := fun j => (D j).collar '' (univ ×ˢ Iic 0)
  have hNE : ∀ j, N j ⊆ E j := fun j => image_mono (prod_mono subset_rfl Iio_subset_Iic_self)
  have hNo : ∀ j, IsOpen (N j) := fun j =>
    (D j).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hsE : ∀ j, (D j).surface ⊆ E j := fun j y hy =>
    ⟨(⟨y, hy⟩, 0), ⟨trivial, self_mem_Iic⟩, (D j).collar_zero _⟩
  have hclU : closure U = U ∪ (C.surface ∪ (D i).surface) := by
    rw [← hfr, closure_eq_self_union_frontier]
  -- another end is inside the side or away from it
  have hdic : ∀ j, j ≠ i → E j ⊆ U ∨ Disjoint (closure U) (E j) := fun j hj => by
    have hEc : IsPreconnected (E j) := by
      have := hconn j
      exact (isPreconnected_univ.prod isPreconnected_Iic).image _
        (D j).isOpenEmbedding.continuous.continuousOn
    have hoff : Disjoint (E j) (frontier U) := by
      rw [hfr, disjoint_union_right]
      exact ⟨(hCD j).symm, (hDD hj).mono_right (hsE i)⟩
    refine (hEc.subset_or_subset hU.1 isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) fun y hy => ?_).imp id fun h =>
        (disjoint_left.2 fun y hy hyc => h hy hyc).symm
    by_cases hyc : y ∈ closure U
    · exact .inl ((hclU.subset hyc).resolve_right fun h =>
        disjoint_left.1 hoff hy (hfr.symm.subset h))
    · exact .inr hyc
  have hj₁i : j₁ ≠ i := fun h => disjoint_left.1 hsub hx (h ▸ hj₁)
  have hj₁U : E j₁ ⊆ U := (hdic j₁ hj₁i).resolve_right fun h =>
    disjoint_left.1 h hx (hNE j₁ hj₁)
  let ι' := {j // j ≠ i ∧ E j ⊆ U}
  let D' : ι' → TwoSidedCut M := fun j => D j.1
  obtain ⟨hU', hfr'⟩ := hU.sdiff_ends D' (fun j => hs j.1) (fun j => hcl j.1)
    (fun j k h => hDD fun e => h (Subtype.ext e)) fun j => j.2.2
  set U' := U \ ⋃ j, (D' j).collar '' (univ ×ˢ Iic 0)
  set T := closure U'
  have hTU : T ⊆ closure U := closure_mono sdiff_subset
  have hmemT : ∀ y ∈ closure U, (∀ j : ι', y ∉ N j.1) → y ∈ T := fun y hy hyN => by
    by_cases hyU : y ∈ U
    · by_cases hyE : y ∈ ⋃ j, (D' j).collar '' (univ ×ˢ Iic 0)
      · obtain ⟨j, ⟨⟨s, t⟩, ⟨-, ht : t ≤ 0⟩, rfl⟩⟩ := mem_iUnion.1 hyE
        obtain rfl : t = 0 := ht.eq_or_lt.resolve_right fun ht' =>
          hyN j ⟨(s, t), ⟨trivial, ht'⟩, rfl⟩
        refine frontier_subset_closure (hfr'.symm.subset (.inr (mem_iUnion_of_mem j ?_)))
        rw [(D' j).collar_zero]
        exact s.2
      · exact subset_closure ⟨hyU, hyE⟩
    · exact frontier_subset_closure (hfr'.symm.subset (.inl
        (hU.1.frontier_eq.symm ▸ ⟨hy, hyU⟩)))
  have hTN : T ⊆ (⋃ j, N j)ᶜ := fun y hy hyN => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyN
    obtain ⟨z, hzN, hzU⟩ := _root_.mem_closure_iff.1 hy _ (hNo j) hj
    rcases eq_or_ne j i with rfl | hji
    · exact disjoint_left.1 hsub (subset_closure hzU.1) hzN
    rcases hdic j hji with h | h
    · exact hzU.2 (mem_iUnion_of_mem ⟨j, hji, h⟩ (hNE j hzN))
    · exact disjoint_left.1 h (subset_closure hzU.1) (hNE j hzN)
  have hTcpt : IsCompact T := hcpt.of_isClosed_subset isClosed_closure hTN
  -- the side retracts onto it
  obtain ⟨r, hr, hrN⟩ := exists_retraction_ends D' (fun j => hcl j.1)
    fun j k h => hDD fun e => h (Subtype.ext e)
  have hrT : ∀ y ∈ closure U, r y ∈ T := fun y hy => by
    by_cases h : ∃ j : ι', y ∈ N j.1
    · obtain ⟨j, hj⟩ := h
      exact frontier_subset_closure (hfr'.symm.subset (.inr (mem_iUnion_of_mem j (hrN j y hj))))
    · push Not at h
      rw [hr y h]
      exact hmemT y hy h
  have hrid : ∀ y ∈ T, r y = y := fun y hy => hr y fun j hj =>
    hTN hy (mem_iUnion_of_mem j.1 hj)
  have hTconn : IsConnected T := by
    have h : T = r '' closure U := by
      refine Subset.antisymm (fun y hy => ⟨y, hTU hy, hrid y hy⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hrT y hy
    exact h ▸ IsConnected.image ⟨hne.closure, hpre.closure⟩ r r.continuous.continuousOn
  obtain ⟨z₁, hz₁⟩ := hne' j₁
  obtain ⟨φC⟩ := hC
  obtain ⟨φD⟩ := hD
  have hCcl := C.isCompact.isClosed
  have hDcl := fun j => (D j).isCompact.isClosed
  have hCDs : ∀ j, Disjoint C.surface (D j).surface := fun j => (hCD j).mono_right (hsE j)
  have hDDs : ∀ j k, j ≠ k → Disjoint (D j).surface (D k).surface := fun j k h =>
    (hDD h).mono (hsE j) (hsE k)
  have hFr : frontier U' = C.surface ∪ ((D i).surface ∪ ⋃ j : ι', (D j.1).surface) := by
    rw [hfr', hfr, union_assoc]
  -- the boundary components of what is left
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTcpt
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hTconn
  have hTor : IsOrientableManifold 3 T := hU'.isOrientableManifold (by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hTconn.nonempty.ne_empty (show closure U' = ∅ by rw [h, closure_empty])) hor
  have hB : manifoldBoundary 3 T = Subtype.val ⁻¹' frontier U' := hU'.manifoldBoundary_eq
  have hcomp : ∀ (P Q : Set M), IsClosed P → IsClosed Q → IsPreconnected P → Disjoint P Q →
      frontier U' = P ∪ Q → ∀ y : T, (y : M) ∈ P →
      Subtype.val '' connectedComponentIn (manifoldBoundary 3 T) y = P := by
    intro P Q hP hQ hPc hd hPQ y hy
    rw [hB, hPQ]
    exact connectedComponentIn_eq_of_split hP hQ hPc hd (hPQ ▸ frontier_subset_closure) hy
  let homeo : ∀ {P : Set M} {y : T},
      Subtype.val '' connectedComponentIn (manifoldBoundary 3 T) y = P →
      connectedComponentIn (manifoldBoundary 3 T) y ≃ₜ P := fun h =>
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)
  obtain ⟨a, ha⟩ : C.surface.Nonempty := ⟨_, (φC.symm (1, 1)).2⟩
  obtain ⟨c, hc⟩ : (D i).surface.Nonempty := ⟨_, (φD.symm (1, 1)).2⟩
  let mk : ∀ y, y ∈ frontier U' → manifoldBoundary 3 T := fun y hy =>
    ⟨⟨y, frontier_subset_closure hy⟩, hB.symm ▸ hy⟩
  have hCp : IsPreconnected C.surface := by
    rw [isPreconnected_iff_preconnectedSpace]
    exact φC.symm.surjective.denseRange.preconnectedSpace φC.symm.continuous
  have hDp : ∀ j, IsPreconnected (D j).surface := fun j =>
    isPreconnected_iff_preconnectedSpace.2 (hconn j)
  have hrest : IsClosed (⋃ j : ι', (D j.1).surface) := isClosed_iUnion_of_finite fun j => hDcl j.1
  have hca : Subtype.val '' connectedComponentIn (manifoldBoundary 3 T)
      (mk a (hFr.symm.subset (.inl ha))).1 = C.surface :=
    hcomp _ _ hCcl ((hDcl i).union hrest) hCp
      (disjoint_union_right.2 ⟨hCDs i, disjoint_iUnion_right.2 fun j => hCDs j.1⟩) hFr _ ha
  have hcc : Subtype.val '' connectedComponentIn (manifoldBoundary 3 T)
      (mk c (hFr.symm.subset (.inr (.inl hc)))).1 = (D i).surface :=
    hcomp _ _ (hDcl i) (hCcl.union hrest) (hDp i)
      (disjoint_union_right.2 ⟨(hCDs i).symm, disjoint_iUnion_right.2 fun j =>
        hDDs i j.1 (Ne.symm j.2.1)⟩) (hFr.trans (union_left_comm _ _ _)) _ hc
  let k₁ : ι' := ⟨j₁, hj₁i, hj₁U⟩
  have hcb : Subtype.val '' connectedComponentIn (manifoldBoundary 3 T)
      (mk z₁ (hFr.symm.subset (.inr (.inr (mem_iUnion_of_mem k₁ hz₁))))).1 = (D j₁).surface := by
    refine hcomp _ (C.surface ∪ ((D i).surface ∪ ⋃ j ∈ {j : ι' | j ≠ k₁}, (D j.1).surface))
      (hDcl j₁) (hCcl.union ((hDcl i).union
        ((toFinite _).isClosed_biUnion fun j _ => hDcl j.1))) (hDp j₁)
      (disjoint_union_right.2 ⟨(hCDs j₁).symm, disjoint_union_right.2 ⟨hDDs j₁ i hj₁i,
        disjoint_iUnion₂_right.2 fun j hj => hDDs j₁ j.1 fun e => hj (Subtype.ext e.symm)⟩⟩)
      (hFr.trans (ext fun y => ?_)) _ hz₁
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | h | ⟨j, h⟩)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · by_cases hj : j = k₁
        · subst hj
          exact .inl h
        · exact .inr (.inr (.inr ⟨j, hj, h⟩))
    · rintro (h | h | h | ⟨j, -, h⟩)
      exacts [.inr (.inr ⟨k₁, h⟩), .inl h, .inr (.inl h), .inr (.inr ⟨j, h⟩)]
  -- the first torus carries the group
  have hnot : ∀ {u w : manifoldBoundary 3 T} {P : Set M},
      Subtype.val '' connectedComponentIn (manifoldBoundary 3 T) u.1 = P →
      (w.1 : M) ∉ P → w ∉ connectedComponent u := fun {u w P} h hw hwu =>
    hw (h.subset ⟨w.1, by rw [connectedComponentIn_eq_image u.2]; exact ⟨w, hwu, rfl⟩, rfl⟩)
  have haT : a ∈ T := frontier_subset_closure (hFr.symm.subset (.inl ha))
  have hsurj : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 T, T))
      (mk a (hFr.symm.subset (.inl ha)))) := fun γ => by
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    obtain ⟨η, hη, hl⟩ := hloop a (.inl ha) (l.map continuous_subtype_val) fun w => hTU (l w).2
    have hηC : ∀ w, η w ∈ C.surface :=
      Piece.forall_mem_left hCcl (hDcl i) (hCDs i) η hη ha
    have hηT : ∀ w, η w ∈ T := fun w =>
      frontier_subset_closure (hFr.symm.subset (.inl (hηC w)))
    refine ⟨FundamentalGroup.fromPath (qmk
      { toFun := fun w => mk (η w) (hFr.symm.subset (.inl (hηC w)))
        continuous_toFun := (η.continuous.subtype_mk hηT).subtype_mk _
        source' := Subtype.ext (Subtype.ext η.source)
        target' := Subtype.ext (Subtype.ext η.target) }), ?_⟩
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
    let la : Path (⟨a, hTU haT⟩ : closure U)
        ⟨a, hTU haT⟩ :=
      { toFun := fun w => ⟨η w, hTU (hηT w)⟩
        continuous_toFun := η.continuous.subtype_mk _
        source' := Subtype.ext η.source
        target' := Subtype.ext η.target }
    let lb : Path (⟨a, hTU haT⟩ : closure U)
        ⟨a, hTU haT⟩ :=
      { toFun := fun w => ⟨(l w : M), hTU (l w).2⟩
        continuous_toFun := (continuous_subtype_val.comp l.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun q : T => (q : M)) l.source :)
        target' := Subtype.ext (congrArg (fun q : T => (q : M)) l.target :) }
    obtain ⟨H⟩ : la.Homotopic lb := Path.Homotopic.Quotient.eq.1 (hUi _
      (a₁ := FundamentalGroup.fromPath (qmk la)) (a₂ := FundamentalGroup.fromPath (qmk lb))
      (congrArg FundamentalGroup.fromPath hl.symm))
    let R : C(closure U, T) := ⟨fun y => ⟨r y, hrT y y.2⟩, by fun_prop⟩
    refine ⟨(H.map R).pathCast (Subtype.ext (hrid a haT).symm)
      (Subtype.ext (hrid a haT).symm) |>.cast ?_ ?_⟩
    · exact Path.ext (funext fun w => Subtype.ext (hrid _ (hηT w)))
    · exact Path.ext (funext fun w => Subtype.ext (hrid _ (l w).2))
  obtain ⟨S⟩ := NormalSurfaces.TorusUniqueness.nonempty_sphere_of_surjective_of_two_tori hTor
    (b := mk z₁ (hFr.symm.subset (.inr (.inr (mem_iUnion_of_mem k₁ hz₁)))))
    ((homeo hca).trans φC) hsurj ((homeo hcc).trans φD)
    (hnot hca (disjoint_right.1 (hCDs i) hc)) (hnot hca (disjoint_right.1 (hCDs j₁) hz₁))
    (hnot hcc (disjoint_right.1 (hDDs i j₁ (Ne.symm hj₁i)) hz₁))
  exact (hsph j₁).false ((homeo hcb).symm.trans S)

end TwoSidedCut

end Canon

end

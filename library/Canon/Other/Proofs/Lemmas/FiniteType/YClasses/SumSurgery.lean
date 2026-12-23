import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SummandSurgery
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Symm
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Unique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedConnected

/-!
# Connected sum respects `Y_n`-equivalence

A graph clasper in a summand misses some disc, so surgery on it in the summand is surgery in the
connected sum; a sum is determined by its summands up to orientation-preserving homeomorphism once
homeomorphic smooth three-manifolds are diffeomorphic. So connected sums of `Y_n`-equivalent
manifolds are `Y_n`-equivalent.

## Main results

* `Canon.IsYSurgery.exists_isOrientedConnectedSum`
* `Canon.IsYEquivalent.isOrientedConnectedSum`
* `Canon.SphereYClass.mk_congr_isOrientedConnectedSum`
-/

noncomputable section

open Set Metric Topology Function Filter
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : ManifoldOrientation (𝓡 3) M} (G : GraphClasper o)

/-- The region of a graph clasper is not the whole manifold: just off the outer face of a box of
a constituent lies a point of no piece. -/
theorem exists_notMem_region (v : Fin G.numConstituents) : ∃ x, x ∉ G.region := by
  classical
  by_contra! hall
  let p : ℝ → V := fun t => !₂[-3 - t, 0, 0]
  have hreg : p 0 ∈ (G.kind v).region := by
    have hs : p 0 ∈ slab := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [p, Matrix.cons_val_two, Matrix.head_cons]
    cases G.kind v with
    | node => exact mem_iUnion.2 ⟨0, p 0, hs, by ext i; simp [nodeTurn]⟩
    | leaf => exact ⟨hs, by norm_num [p]⟩
    | diskLeaf => exact hs
  have hdom : ∀ t : ℝ, 0 ≤ t → p t ∈ (G.kind v).domain := fun t ht => by
    cases G.kind v with
    | leaf => exact .inl (by simp [p]; linarith)
    | node => trivial
    | diskLeaf => trivial
  have hout : ∀ t : ℝ, 0 < t → p t ∉ (G.kind v).region := fun t ht hm => by
    have key : p t ∉ slab := fun h => by linarith [h.1.1, show p t 0 = -3 - t by simp [p]]
    cases hk : G.kind v with
    | node =>
      rw [hk] at hm
      obtain ⟨j, q, ⟨h₀, h₁, h₂⟩, e⟩ := mem_iUnion.1 hm
      have e0 := congrArg (fun x : V => x 0) e
      fin_cases j <;> simp [nodeTurn, p, show (-1 : Fin 3) = 2 from rfl,
          show (-2 : Fin 3) = 1 from rfl] at e0 <;>
        first
        | linarith [h₀.1, h₀.2]
        | linarith [h₁.1, h₁.2]
        | linarith [h₂.1, h₂.2]
    | leaf => rw [hk] at hm; exact key hm.1
    | diskLeaf => rw [hk] at hm; exact key hm
  set c := G.constituentChart v
  set C := (⋃ (w) (_ : w ≠ v), G.constituentChart w '' (G.kind w).region) ∪
    ⋃ e, G.edgeChart e '' edgeRegion with hC
  have hCc : IsClosed C :=
    (isClosed_iUnion_of_finite fun w => isClosed_iUnion_of_finite fun _ =>
      (G.isCompact_image_constituent_region w).isClosed).union
      (isClosed_iUnion_of_finite fun e => (G.isCompact_image_edgeRegion e).isClosed)
  have hinj : InjOn c (G.kind v).domain :=
    injOn_iff_injective.2 (G.constituentChart_isPositiveEmbeddingOn v).1.injective
  have hin : ∀ t : ℝ, 0 < t → c (p t) ∈ C := fun t ht => by
    rcases hall (c (p t)) with h | h
    · obtain ⟨w, hw⟩ := mem_iUnion.1 h
      refine .inl (mem_iUnion₂.2 ⟨w, ?_, hw⟩)
      rintro rfl
      obtain ⟨q, hq, e⟩ := hw
      exact hout t ht (hinj ((G.kind w).region_subset_domain hq) (hdom t ht.le) e ▸ hq)
    · exact .inr h
  have hlim : c (p 0) ∈ C := by
    refine hCc.mem_of_tendsto (b := 𝓝[>] (0 : ℝ)) ?_
      (eventually_nhdsWithin_of_forall hin)
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((G.constituentChart_isPositiveEmbeddingOn v).2.1.continuousOn.continuousAt
      ((G.kind v).isOpen_chartDomain.mem_nhds (hdom 0 le_rfl))).comp
      (f := p) (by fun_prop : Continuous p).continuousAt
  rcases hlim with h | h
  · obtain ⟨w, hwv, hw⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (G.constituents_disjoint hwv) hw (mem_image_of_mem c hreg)
  · obtain ⟨e, he⟩ := mem_iUnion.1 h
    obtain ⟨j, hj⟩ := mem_iUnion.1 (G.inter_subset v e ⟨mem_image_of_mem c hreg, he⟩)
    obtain ⟨-, q, ⟨q', ⟨h₀, h₁, h₂⟩, rfl⟩, e'⟩ := mem_iUnion.1 hj
    have hq := G.turn_model_mem v j (.inr (⟨h₀, h₁, h₂⟩ : q' ∈ joint))
    have e0 := congrArg (fun x : V => x 0)
      (hinj ((G.kind v).region_subset_domain hq) (hdom 0 le_rfl) e')
    simp only [Constituent.turn] at e0
    generalize Fin.castLE (G.kind v).numEnds_le j = k at e0
    fin_cases k <;> simp [nodeTurn, p, show (-1 : Fin 3) = 2 from rfl,
          show (-2 : Fin 3) = 1 from rfl] at e0 <;>
      first
      | linarith [h₀.1, h₀.2]
      | linarith [h₁.1, h₁.2]
      | linarith [h₂.1, h₂.2]

end GraphClasper

variable {m n : ℕ} {M M' X X' P P' Q Q' : ClosedOrientedManifold 3}

/-- Closed manifolds have a closed connected sum along given discs. -/
theorem exists_closed_connectedSum {i : V → M.carrier} {j : V → X.carrier}
    (hi : IsOrientedDisc M.orientation i) (hj : IsOrientedDisc (-X.orientation) j) :
    ∃ (Q : ClosedOrientedManifold 3) (ψ₁ : puncturedAt (𝓡 3) (i 0) → Q.carrier)
      (ψ₂ : puncturedAt (𝓡 3) (j 0) → Q.carrier),
      IsOrientedConnectedSumBy M.orientation X.orientation Q.orientation i j ψ₁ ψ₂ := by
  obtain ⟨S, t, c, hm, o, ψ₁, ψ₂, h⟩ := exists_isOrientedConnectedSumBy (m := 2) hi hj
  have := h.t2Space
  have := h.compactSpace
  exact ⟨{ carrier := S, orientation := o }, ψ₁, ψ₂, h⟩

/-- Closed connected manifolds have a closed connected sum. -/
theorem exists_isOrientedConnectedSum_closed [ConnectedSpace M.carrier]
    [ConnectedSpace X.carrier] :
    ∃ Q : ClosedOrientedManifold 3,
      IsOrientedConnectedSum M.orientation X.orientation Q.orientation := by
  obtain ⟨i, hi, -⟩ := exists_isOrientedDisc (m := 2) M.orientation
    (x := Classical.arbitrary M.carrier) BoundarylessManifold.isInteriorPoint
  obtain ⟨j, hj, -⟩ := exists_isOrientedDisc (m := 2) (-X.orientation)
    (x := Classical.arbitrary X.carrier) BoundarylessManifold.isInteriorPoint
  obtain ⟨Q, ψ₁, ψ₂, h⟩ := exists_closed_connectedSum hi hj
  exact ⟨Q, inferInstance, inferInstance, i, j, ψ₁, ψ₂, h⟩

/-- Two connected sums of the same manifolds are orientation-preservingly homeomorphic. -/
theorem IsOrientedConnectedSum.areOrientedHomeomorphic_of_same
    (h : IsOrientedConnectedSum M.orientation X.orientation Q.orientation)
    (h' : IsOrientedConnectedSum M.orientation X.orientation Q'.orientation) :
    AreOrientedHomeomorphic Q.orientation Q'.orientation := by
  obtain ⟨f, hf⟩ := h.exists_diffeomorph (by norm_num) h'
    (f₁ := Diffeomorph.refl (𝓡 3) M.carrier ∞) (isOrientationPreserving_id _)
    (f₂ := Diffeomorph.refl (𝓡 3) X.carrier ∞) (isOrientationPreserving_id _)
  exact ⟨f.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
    (f.contMDiff.mdifferentiable (by simp)) hf⟩

/-- Connected sums of orientation-preservingly homeomorphic manifolds are orientation-preservingly
homeomorphic. -/
theorem IsOrientedConnectedSum.areOrientedHomeomorphic
    (h : IsOrientedConnectedSum M.orientation X.orientation P.orientation)
    (h' : IsOrientedConnectedSum M'.orientation X'.orientation P'.orientation)
    (e : AreOrientedHomeomorphic M.orientation M'.orientation)
    (e' : AreOrientedHomeomorphic X.orientation X'.orientation) :
    AreOrientedHomeomorphic P.orientation P'.orientation := by
  have := h'.1
  have := h'.2.1
  obtain ⟨φ, hφ⟩ := e
  obtain ⟨χ, hχ⟩ := e'
  have : ConnectedSpace M.carrier := φ.symm.surjective.connectedSpace φ.symm.continuous
  have : ConnectedSpace X.carrier := χ.symm.surjective.connectedSpace χ.symm.continuous
  obtain ⟨f₁, hf₁⟩ := exists_diffeomorph_of_homeomorph M.orientation M'.orientation φ hφ
  obtain ⟨f₂, hf₂⟩ := exists_diffeomorph_of_homeomorph X.orientation X'.orientation χ hχ
  obtain ⟨f, hf⟩ := h.exists_diffeomorph (by norm_num) h' hf₁ hf₂
  exact ⟨f.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
    (f.contMDiff.mdifferentiable (by simp)) hf⟩

/-- A manifold obtained by a graph surgery is connected exactly when the manifold operated on
is. -/
theorem IsYSurgery.connectedSpace_iff (h : IsYSurgery m M M') :
    ConnectedSpace M.carrier ↔ ConnectedSpace M'.carrier := by
  obtain ⟨G, hc, -, -, τ, hτ, σ, ψ, g⟩ := h
  refine ⟨fun _ => g.connectedSpace, fun _ => ?_⟩
  have := g.preconnectedSpace_iff.2 inferInstance
  exact { toNonempty := ⟨G.constituentChart ⟨0, hc.1⟩ 0⟩ }

/-- A graph surgery on a summand is a graph surgery of the same degree on the connected sum, and
gives a connected sum with the surgered summand. -/
theorem IsYSurgery.exists_isOrientedConnectedSum (hG : IsYSurgery m M M')
    (h : IsOrientedConnectedSum M.orientation X.orientation Q.orientation) :
    ∃ Q' : ClosedOrientedManifold 3,
      IsOrientedConnectedSum M'.orientation X.orientation Q'.orientation ∧
        IsYSurgery m Q Q' := by
  obtain ⟨hM, hX, i₁, i₂, χ₁, χ₂, h⟩ := h
  have hM' : ConnectedSpace M'.carrier := hG.connectedSpace_iff.1 hM
  obtain ⟨G, hcon, hall, hnum, τ, hτ, σ, ψ, g⟩ := hG
  -- a disc off the clasper
  obtain ⟨x, hx⟩ := G.exists_notMem_region ⟨0, hcon.1⟩
  let W : TopologicalSpace.Opens M.carrier := ⟨G.regionᶜ, G.isCompact_region.isClosed.isOpen_compl⟩
  obtain ⟨k, hk, -⟩ := exists_isOrientedDisc (m := 2) (M.orientation.restrict W)
    (x := (⟨x, hx⟩ : W)) BoundarylessManifold.isInteriorPoint
  set j : V → M.carrier := fun v => k v with hjdef
  have hj : IsOrientedDisc M.orientation j :=
    .of_isOrientationPreserving (W.isOpen.isOpenEmbedding_subtypeVal.comp hk.isOpenEmbedding)
      (fun v => (hk.isLocalDiffeomorph v).comp (K := 𝓡 3) (P := M.carrier)
        (W.isLocalDiffeomorph_val _))
      ((M.orientation.isOrientationPreserving_restrict W).comp
        (fun v => hk.preservesOrientationAt v)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
        (hk.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)))
  have hτG : ∀ i, range (τ i) ⊆ G.region := fun i => (hτ.2 i).1.trans interior_subset
  have hd : range j ⊆ (⋃ i, coreCircle (τ i))ᶜ := by
    rintro _ ⟨v, rfl⟩ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact (k v).2 (hτG i (coreCircle_subset_range _ hi))
  have hj0 : ∀ i, j 0 ∉ range (τ i) := fun i hi => (k 0).2 (hτG i hi)
  -- the sum along that disc
  obtain ⟨g₁, hg₁, e₁⟩ := h.disc₁.exists_diffeomorph_eqOn (by norm_num) hj
  obtain ⟨φ₁, φ₂, hQ⟩ := h.exists_comp_diffeomorph hg₁
    (g₂ := Diffeomorph.refl (𝓡 3) X.carrier ∞) (isOrientationPreserving_id _)
    hj e₁ h.disc₂ (fun v _ => rfl)
  obtain ⟨Q', χ₁', χ₂', hQ'⟩ := exists_closed_connectedSum (g.isOrientedDisc hj hd) h.disc₂
  refine ⟨Q', ⟨hM', hX, _, _, _, _, hQ'⟩, ?_⟩
  classical
  have : Nonempty Q.carrier := ⟨χ₂ ⟨i₂ (EuclideanSpace.single 0 1), fun e => by
    simpa using h.disc₂.isOpenEmbedding.injective (mem_singleton_iff.1 e)⟩⟩
  let F : M.carrier → Q.carrier := fun a =>
    if ha : a = j 0 then Classical.arbitrary Q.carrier else φ₁ ⟨a, ha⟩
  have hF : ∀ a : puncturedAt (𝓡 3) (j 0), F a = φ₁ a := fun a => dif_neg a.2
  have hsub : G.region ⊆ ({j 0}ᶜ : Set M.carrier) :=
    fun a ha e =>
    (k 0).2 ((show a = (k 0 : M.carrier) from mem_singleton_iff.1 e) ▸ ha)
  exact ⟨G.transport (hQ.isOpenPush₁ hF) hsub, G.isConnected_transport _ _ hcon,
    G.isAllowable_transport _ _ hall, (G.numNodes_transport _ _).trans hnum,
    fun i => F ∘ τ i, G.isSurgeryLink_transport _ _ hτ,
    g.isFramedSurgery_connectedSum hQ hQ' hd hj0 hF⟩

/-- Connected sums of `Y_n`-equivalent manifolds with the same manifold are `Y_n`-equivalent. -/
theorem IsYEquivalent.isOrientedConnectedSum
    (h : IsYEquivalent n M M')
    (hQ : IsOrientedConnectedSum M.orientation X.orientation Q.orientation)
    (hQ' : IsOrientedConnectedSum M'.orientation X.orientation Q'.orientation) :
    IsYEquivalent n Q Q' := by
  suffices key : (ConnectedSpace M.carrier ↔ ConnectedSpace M'.carrier) ∧
      ∀ Q Q' : ClosedOrientedManifold 3,
        IsOrientedConnectedSum M.orientation X.orientation Q.orientation →
        IsOrientedConnectedSum M'.orientation X.orientation Q'.orientation →
        IsYEquivalent n Q Q' from key.2 Q Q' hQ hQ'
  clear hQ hQ'
  induction h with
  | rel A B h =>
    rcases h with h | ⟨f, hf⟩
    · refine ⟨h.connectedSpace_iff, fun Q Q' hQ hQ' => ?_⟩
      obtain ⟨R, hR, hQR⟩ := h.exists_isOrientedConnectedSum hQ
      exact .trans _ _ _ (.rel _ _ (.inl hQR))
        (.rel _ _ (.inr (hR.areOrientedHomeomorphic_of_same hQ')))
    · exact ⟨⟨fun _ => f.surjective.connectedSpace f.continuous,
          fun _ => f.symm.surjective.connectedSpace f.symm.continuous⟩,
        fun Q Q' hQ hQ' => .rel _ _ (.inr (hQ.areOrientedHomeomorphic hQ' ⟨f, hf⟩
          (AreOrientedHomeomorphic.refl _)))⟩
  | refl A =>
    exact ⟨Iff.rfl, fun Q Q' hQ hQ' => .rel _ _ (.inr (hQ.areOrientedHomeomorphic_of_same hQ'))⟩
  | symm A B _ ih => exact ⟨ih.1.symm, fun Q Q' hQ hQ' => .symm _ _ (ih.2 Q' Q hQ' hQ)⟩
  | trans A B C _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun Q Q' hQ hQ' => ?_⟩
    have := ih.1.1 hQ.1
    have := hQ.2.1
    obtain ⟨R, hR⟩ := exists_isOrientedConnectedSum_closed (M := B) (X := X)
    exact .trans _ _ _ (ih.2 Q R hQ hR) (ih'.2 R Q' hR hQ')

/-- Connected sum respects `Y_n`-equivalence of homology spheres in both summands. -/
theorem SphereYClass.mk_congr_isOrientedConnectedSum
    (M M' N N' P P' : OrientedHomologySphere)
    (h : IsOrientedConnectedSum M.orientation N.orientation P.orientation)
    (h' : IsOrientedConnectedSum M'.orientation N'.orientation P'.orientation)
    (eM : mk n M = mk n M') (eN : mk n N = mk n N') : mk n P = mk n P' := by
  obtain ⟨R, hR⟩ := exists_orientedHomologySphere_connectedSum M' N
  refine mk_eq_mk_iff.2 (.trans _ _ _
    ((mk_eq_mk_iff.1 eM).isOrientedConnectedSum h hR) ?_)
  exact (mk_eq_mk_iff.1 eN).isOrientedConnectedSum hR.symm h'.symm

end Canon

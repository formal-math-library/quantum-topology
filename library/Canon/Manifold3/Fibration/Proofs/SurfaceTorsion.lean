/-
An element of order two in the group of a compact surface.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.FibreIndex
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.NotFree
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCoverRange

/-!
# Elements of order two in surface groups

Only the group of order two has an element of order two among the groups of compact connected
surfaces: the cover of the element is either non-compact, so with free group, or compact, so the
group is finite, and of the surface words only one square presents a nontrivial finite group.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.nonempty_mulEquiv_zmod_two_of_sq_eq_one`
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SurfaceWord

/-- The group of one square is the group of order two. -/
theorem nonempty_mulEquiv_squaresWord_one :
    Nonempty (PresentedGroup {squaresWord 1} ≃* Multiplicative (ZMod 2)) := by
  have hw : squaresWord 1 = FreeGroup.of (0 : Fin 1) ^ 2 := by simp [squaresWord]
  have hrel : ∀ r ∈ ({squaresWord 1} : Set (FreeGroup (Fin 1))),
      FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (1 : ZMod 2)) r = 1 := fun r hr => by
    rw [mem_singleton_iff.1 hr, hw, map_pow, FreeGroup.lift_apply_of]
    decide
  let f := PresentedGroup.toGroup hrel
  let a : PresentedGroup {squaresWord 1} := PresentedGroup.of 0
  have ha : a * a = 1 := by
    rw [← pow_two, show a ^ 2 = PresentedGroup.mk {squaresWord 1} (squaresWord 1) from
      ((congrArg (PresentedGroup.mk {squaresWord 1}) hw).trans (map_pow _ _ _)).symm]
    exact PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure (mem_singleton _))
  have hall : ∀ x : PresentedGroup {squaresWord 1}, x = 1 ∨ x = a := fun x => by
    have hx : x ∈ Subgroup.closure (range (PresentedGroup.of (rels := {squaresWord 1}))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Or.inr (by rw [Subsingleton.elim i 0])
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy => rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [ha]
    | inv x _ hx =>
      rcases hx with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right ha)
  have hfa : f a = Multiplicative.ofAdd 1 := PresentedGroup.toGroup.of hrel
  refine ⟨MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).2 fun x hx => ?_, fun y => ?_⟩⟩
  · rcases hall x with rfl | rfl
    · rfl
    · rw [hfa] at hx
      exact absurd hx (by decide)
  · have hy : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    rcases hy y with rfl | rfl
    exacts [⟨1, map_one f⟩, ⟨a, hfa⟩]

/-- A finite group of a surface word is trivial or of order two. -/
theorem subsingleton_or_zmod_two_of_surfaceWord {G : Type*} [Group G] [Finite G]
    (h : (∃ g, Nonempty (G ≃* PresentedGroup {orientableWord g})) ∨
      ∃ k, 1 ≤ k ∧ Nonempty (G ≃* PresentedGroup {squaresWord k})) :
    Subsingleton G ∨ Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have : Finite (Additive (Abelianization G)) :=
    Finite.of_surjective (fun g => Additive.ofMul (Abelianization.of g))
      fun a => (QuotientGroup.mk_surjective a.toMul).imp fun g hg => congrArg Additive.ofMul hg
  have hzero : ∀ m : ℕ, Finite (Fin m → ℤ) → m = 0 := fun m hm => by
    by_contra hm0
    exact @Infinite.not_finite ℤ _ (Finite.of_injective (fun z : ℤ => fun _ : Fin m => z)
      fun z z' h => congrFun h ⟨0, Nat.pos_of_ne_zero hm0⟩)
  rcases h with ⟨g, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · obtain ⟨a⟩ := nonempty_addEquiv_abelianization_orientableWord g
    let b := (MulEquiv.toAdditive e.abelianizationCongr).trans a
    obtain rfl : g = 0 := by
      by_contra hg
      have := hzero g (Finite.of_surjective (fun z => fun i => b z (i, 0)) fun v =>
        ⟨b.symm fun p => v p.1, funext fun i => by simp⟩)
      exact hg this
    refine Or.inl (e.toEquiv.subsingleton_congr.2 ⟨fun u v => ?_⟩)
    induction u using QuotientGroup.induction_on with | _ u =>
    induction v using QuotientGroup.induction_on with | _ v =>
    exact congrArg _ (Subsingleton.elim u v)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨a⟩ := nonempty_addEquiv_abelianization_squaresWord n
    let b := (MulEquiv.toAdditive e.abelianizationCongr).trans a
    obtain rfl : n = 0 := hzero n (Finite.of_surjective (fun z => (b z).1) fun v =>
      ⟨b.symm (v, 0), by simp⟩)
    obtain ⟨d⟩ := nonempty_mulEquiv_squaresWord_one
    exact Or.inr ⟨e.trans d⟩

/-- **Elements of order two.**  A compact connected surface with an element of order two in its
fundamental group has the group of order two. -/
theorem IsTopologicalManifoldWithBoundary.nonempty_mulEquiv_zmod_two_of_sq_eq_one {S : Type}
    [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    (hS : IsTopologicalManifoldWithBoundary 2 S) (x : S) {γ : FundamentalGroup S x}
    (hne : γ ≠ 1) (hsq : γ ^ 2 = 1) :
    Nonempty (FundamentalGroup S x ≃* Multiplicative (ZMod 2)) := by
  rcases (manifoldBoundary 2 S).eq_empty_or_nonempty with hb | hb
  swap
  · have := hS.isFreeGroup_of_manifoldBoundary_nonempty hb x
    have := isMulTorsionFree_of_isFreeGroup (G := FundamentalGroup S x)
    exact absurd (pow_left_injective two_ne_zero (hsq.trans (one_pow 2).symm)) hne
  have := hS.t2Space
  have := hS.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨cs, hcs⟩ := exists_chartedSpace_isManifold_of_surface (manifoldBoundary_eq_empty_iff.1 hb)
  obtain ⟨W, _, p, hp, hps, hW⟩ := (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners
    (𝓡 2) S).exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨Y, _, π, hπ, e, hY, hrange⟩ := (IsUniversalCover.mk hp hps hW
    ).exists_isCoveringMap_range_eq x (Subgroup.zpowers γ)
  let _ := hπ.isLocalHomeomorph.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin 2))
  have : IsManifold (𝓡 2) ∞ Y := hπ.isLocalHomeomorph.isManifold_pullbackChartedSpace (𝓡 2) ∞
  have : T2Space Y := hπ.t2Space
  have := hS.secondCountable
  have : SecondCountableTopology Y := secondCountableTopology_of_isCoveringMap hπ
  have hinj : Injective (FundamentalGroup.mapOfEq ⟨π, hπ.continuous⟩ e.2) := by
    intro u v huv
    have hxa : (⟨π, hπ.continuous⟩ : C(Y, S)) (e : Y) = x := e.2
    have huv' := ((FundamentalGroup.mapOfEq_apply _ hxa u).symm.trans huv).trans
      (FundamentalGroup.mapOfEq_apply _ hxa v)
    exact hπ.injective_path_homotopic_map _ _ (eq_of_heq
      (((Path.Homotopic.Quotient.cast_heq _ _).symm.trans (heq_of_eq huv')).trans
        (Path.Homotopic.Quotient.cast_heq _ _)))
  have hcard : Nat.card (Subgroup.zpowers γ) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hsq hne]
  have hcyc : IsCyclic (Subgroup.zpowers γ) := inferInstance
  obtain ⟨d⟩ := nonempty_mulEquiv_squaresWord_one
  let eY : FundamentalGroup Y (e : Y) ≃* PresentedGroup {squaresWord 1} :=
    (((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)).trans
      ((zmodCyclicMulEquiv hcyc).symm.trans
        (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv))).trans d.symm
  by_cases hYc : CompactSpace Y
  · -- a compact cover makes the group finite
    have := (hπ x).1
    have : CompactSpace (π ⁻¹' {x}) :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hπ.continuous).isCompact
    have : Finite (π ⁻¹' {x}) := finite_of_compact_of_discrete
    have hidx : (Subgroup.zpowers γ).index ≠ 0 := by
      rw [← hrange, ← hπ.natCard_fiber_eq_index_range_mapOfEq e]
      exact Nat.card_ne_zero.2 ⟨⟨e⟩, this⟩
    have : Finite (FundamentalGroup S x) := Nat.finite_of_card_ne_zero <| by
      rw [← (Subgroup.zpowers γ).card_mul_index, hcard]
      exact mul_ne_zero two_ne_zero hidx
    rcases subsingleton_or_zmod_two_of_surfaceWord (SurfaceCells.surfaceGroup_of_forall_mem_interior
      (I := 𝓡 2) (F := S) finrank_euclideanSpace_fin
      (fun _ => BoundarylessManifold.isInteriorPoint) x).1 with h | h
    · exact absurd (Subsingleton.elim γ 1) hne
    · exact h
  · have : NoncompactSpace Y := not_compactSpace_iff.1 hYc
    have := isFreeGroup_of_noncompact_surface_of_presentation (I := 𝓡 2) (X := Y)
      finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint)
      (finite_singleton _) eY
    exact ((SurfaceWord.not_mulEquiv_squaresWord le_rfl).false eY).elim

end Canon

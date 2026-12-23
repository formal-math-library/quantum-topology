import Canon.Other.Proofs.Lemmas.Combinatorics.IntegerLine
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftLoops
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Topology.UrysohnsLemma

/-!
# The bounded surface of a map to the circle

A map to the circle without lift gives, through its action on the line, a π₁-injective surface
off which it has a lift. Damping that lift near the closed components gives a map with the same
values on the boundary and a lift off the components which meet the boundary.

## Main results

* `Canon.exists_boundedSurface`
-/

noncomputable section

open Set Filter Topology Function Path
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- A homomorphism to the integers that has a labelling of `W` by its translations kills the loops
of `W`. -/
theorem Labelling.eq_one_of_loop {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {W : Set M}
    (L : Labelling (fun (g : FundamentalGroup M x₀) (n : ℤ) => (φ g).toAdd + n) W) {x : M}
    (p : Path x₀ x) (q : Path x x) (hq : ∀ t, q t ∈ W) :
    φ (FundamentalGroup.fromPath (.mk ((p.trans q).trans p.symm))) = 1 := by
  have hx : x ∈ W := q.source ▸ hq 0
  set g := FundamentalGroup.fromPath (Homotopic.Quotient.mk ((p.trans q).trans p.symm))
  have h : g.toPath.trans (.mk p) = (Homotopic.Quotient.mk p).trans (.mk q) := by
    show (Homotopic.Quotient.mk ((p.trans q).trans p.symm)).trans (.mk p) = _
    rw [Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
      Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans, Homotopic.Quotient.trans_refl]
  have h1 := L.map_loop x hx g (.mk p)
  rw [h, L.map_path x x hx hx _ q hq] at h1
  refine inv_eq_one.1 (Multiplicative.toAdd.injective ?_)
  rw [← map_inv]
  simpa using h1

/-- A map to the circle with a lift off a closed set is replaced by one with a lift off a closed
part of it that it agrees with on a given closed set away from the rest. -/
theorem exists_circleMap_lift_off [NormalSpace M] (f : C(M, Circle)) {θ : M → ℝ} {A B K : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hK : IsClosed K) (hAB : Disjoint A B)
    (hAK : Disjoint A K) (hθ : ContinuousOn θ (A ∪ B)ᶜ)
    (hθf : ∀ x ∉ A ∪ B, Circle.exp (θ x) = f x) :
    ∃ f' : C(M, Circle), EqOn f' f K ∧
      ∃ θ' : M → ℝ, ContinuousOn θ' Bᶜ ∧ ∀ x ∉ B, Circle.exp (θ' x) = f' x := by
  classical
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hA (hB.union hK)
    (disjoint_union_right.2 ⟨hAB, hAK⟩)
  let η : C(M, ℝ) := ⟨fun x => max 0 (min 1 (3 * u x - 1)), by fun_prop⟩
  let θ' : M → ℝ := fun x => η x * θ x
  have hη0 : ∀ x, u x < 1 / 3 → η x = 0 := fun x hx =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hη1 : ∀ x, 2 / 3 < u x → η x = 1 := fun x hx => by
    show max 0 (min 1 (3 * u x - 1)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hc : ContinuousOn θ' Bᶜ := fun x hx => by
    by_cases hxA : x ∈ A
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_lt u.continuous continuous_const).mem_nhds
        (show u x < 1 / 3 by rw [hu0 hxA]; norm_num)] with y hy
      simp [θ', hη0 y hy]
    · exact ((η.continuous.continuousAt.mul (hθ.continuousAt
        ((hA.union hB).isOpen_compl.mem_nhds (not_or.2 ⟨hxA, hx⟩ :))))).continuousWithinAt
  let F : M → Circle := fun x => if x ∈ B then f x else Circle.exp (θ' x)
  have hFB : ∀ x, 2 / 3 < u x → F x = f x := fun x hx => by
    by_cases hxB : x ∈ B
    · exact if_pos hxB
    · have hxA : x ∉ A := fun hxA => by
        rw [hu0 hxA] at hx
        norm_num at hx
      show (if x ∈ B then f x else Circle.exp (θ' x)) = f x
      rw [if_neg hxB, show θ' x = θ x by simp [θ', hη1 x hx]]
      exact hθf x (not_or.2 ⟨hxA, hxB⟩ :)
  have h1 : ∀ x ∈ B ∪ K, 2 / 3 < u x := fun x hx => by
    rw [hu1 hx]
    norm_num
  have hF : Continuous F := continuous_iff_continuousAt.2 fun x => by
    by_cases hxB : x ∈ B
    · exact f.continuous.continuousAt.congr (by
        filter_upwards [(isOpen_lt continuous_const u.continuous).mem_nhds (h1 x (.inl hxB))]
          with y hy using (hFB y hy).symm)
    · exact (Circle.exp.continuous.continuousAt.comp
        (hc.continuousAt (hB.isOpen_compl.mem_nhds hxB))).congr (by
          filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy using (if_neg hy).symm)
  exact ⟨⟨F, hF⟩, fun x hx => hFB x (h1 x (.inr hx)), θ', hc, fun x hx => (if_neg hx).symm⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- In a compact connected manifold a map to the circle without lift gives a π₁-injective surface,
each component of which meets the boundary, and a map with the same values on the boundary that
has a lift off the surface. -/
theorem exists_boundedSurface [CompactSpace M] [T2Space M] [ConnectedSpace M] (f : C(M, Circle))
    (hf : ¬ ∃ θ : C(M, ℝ), ∀ x, Circle.exp (θ x) = f x) :
    ∃ (S : Set M) (f' : C(M, Circle)), IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      (∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) ∧
      EqOn f' f (manifoldBoundary 3 M) ∧
      ∃ θ : M → ℝ, ContinuousOn θ Sᶜ ∧ ∀ x ∉ S, Circle.exp (θ x) = f' x := by
  classical
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨φ, hφf⟩ := exists_windingHom f x₀
  have hφ : φ ≠ 1 := fun h1 => hf <| exists_circleLift_of_loops f fun x q =>
    map_loop_eq_one_of_conjugate f (PathConnectedSpace.somePath x₀ x) q
      ((hφf _).1 (by rw [h1]; rfl))
  let act : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ φ
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (φ g).toAdd + n := fun _ _ => rfl
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h => by
      rw [intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
  have hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h hab hba => by
      rw [intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
  obtain ⟨S, hS, -, -, ⟨-, hinj⟩, -⟩ := exists_reduced_surface_of_action isTree_intLine
    hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) fun n => by
      by_contra! hall
      refine hφ (MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_)
      have := hall g
      rw [hsmul] at this
      simpa using this
  obtain ⟨hS, ⟨L⟩, -⟩ := hS
  -- the lift off the whole surface
  have : LocallyPathConnectedSpace ↥Sᶜ := hS.1.isOpen_compl.locallyPathConnectedSpace
  obtain ⟨θ₀, hθ₀⟩ := exists_circleLift_of_loops (X := ↥Sᶜ)
    (f.comp ⟨Subtype.val, continuous_subtype_val⟩) fun x q =>
      map_loop_eq_one_of_conjugate f (PathConnectedSpace.somePath x₀ x.1)
        (q.map continuous_subtype_val) ((hφf _).1 ((show Labelling
          (fun (g : FundamentalGroup M x₀) (n : ℤ) => (φ g).toAdd + n) Sᶜ from L).eq_one_of_loop
            _ _ fun t => (q t).2))
  -- the closed components
  set 𝒞 := {C | ∃ x ∈ S, connectedComponentIn S x = C ∧ C ∩ manifoldBoundary 3 M = ∅}
  have h𝒞 : 𝒞.Finite := hS.finite_components.subset fun C ⟨x, hx, hC, _⟩ => ⟨x, hx, hC⟩
  have hA : IsClosed (⋃₀ 𝒞) := by
    rw [sUnion_eq_biUnion]
    exact h𝒞.isClosed_biUnion fun D ⟨w, _, hw, _⟩ => hw ▸ (hS.isClosed_component w).1
  have hcomp : ∀ y ∈ S \ ⋃₀ 𝒞, connectedComponentIn S y ⊆ S \ ⋃₀ 𝒞 := fun y hy z hz =>
    ⟨connectedComponentIn_subset S y hz, fun ⟨D, hD, hzD⟩ => hy.2 ⟨D, hD, by
      obtain ⟨w, -, rfl, -⟩ := hD
      rw [connectedComponentIn_eq hzD, ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hy.1⟩⟩
  have hsub : ⋃₀ 𝒞 ⊆ S := sUnion_subset fun D ⟨w, _, hw, _⟩ =>
    hw ▸ connectedComponentIn_subset S w
  have hB : IsClosed (S \ ⋃₀ 𝒞) := by
    have heq : S \ ⋃₀ 𝒞 = S ∩ ⋂ D ∈ 𝒞, S \ D := by
      ext y
      simp only [Set.mem_sdiff, mem_sUnion, not_exists, not_and, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun D hD => ⟨h.1, h.2 D hD⟩⟩, fun h => ⟨h.1, fun D hD => (h.2 D hD).2⟩⟩
    rw [heq]
    exact hS.1.inter (isClosed_biInter fun D ⟨w, _, hw, _⟩ => hw ▸ (hS.isClosed_component w).2)
  obtain ⟨f', hf', hlift⟩ := exists_circleMap_lift_off f
    (θ := extend Subtype.val θ₀ 0) hA hB isClosed_manifoldBoundary disjoint_sdiff_right
    (disjoint_sUnion_left.2 fun D ⟨w, _, _, hwb⟩ => disjoint_iff_inter_eq_empty.2 hwb)
    (by
      rw [union_sdiff_cancel hsub]
      exact continuousOn_iff_continuous_domRestrict.2
        (θ₀.continuous.congr fun y => (Subtype.val_injective.extend_apply θ₀ 0 y).symm))
    fun x hx => by
      rw [union_sdiff_cancel hsub] at hx
      exact (congrArg Circle.exp (Subtype.val_injective.extend_apply θ₀ 0 ⟨x, hx⟩)).trans (hθ₀ _)
  refine ⟨S \ ⋃₀ 𝒞, f', hS.of_isClosed sdiff_subset hB ?_,
    hinj.of_components_subset sdiff_subset hcomp, fun x hx => ?_, hf', hlift⟩
  · rw [Set.sdiff_sdiff_right_self]
    exact hS.1.inter hA
  · have heq : connectedComponentIn (S \ ⋃₀ 𝒞) x = connectedComponentIn S x :=
      Subset.antisymm (connectedComponentIn_mono x sdiff_subset)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx.1) (hcomp x hx))
    rw [heq, nonempty_iff_ne_empty]
    exact fun h => hx.2 ⟨_, ⟨x, hx.1, rfl, h⟩, mem_connectedComponentIn hx.1⟩

end Canon

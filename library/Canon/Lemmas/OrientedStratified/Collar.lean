/-
Collars of stratified manifolds with boundary.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Collared
import Canon.Lemmas.OrientedStratified.FrontierFinite
import Canon.Lemmas.OrientedStratified.Interior

/-!
# Properties of collars

* `OrientedStratified.StratifiedEmbedding.isOpenEmbedding`: a collar is an open embedding.
* `OrientedStratified.boundary_isFrontierFinite_of_collars`,
  `OrientedStratified.meets_interior_of_collars`: two collars with slices covering the boundary
  give the conditions on the boundary of a stratified manifold with boundary.
* `OrientedStratified.Stratification.IsOrientedIsoAt.of_comp_left`: cancelling an isomorphism on
  the left.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified

namespace Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {S : Stratification C n X} {S' : Stratification C n Y} {S'' : Stratification C n Z}

/-- If `g` is an isomorphism at `φ x` and `g ∘ φ` one at `x`, with `φ` continuous there, then
`φ` is an isomorphism at `x`. -/
theorem IsOrientedIsoAt.of_comp_left {φ : X → Y} {g : Y → Z} {x : X}
    (h : S'.IsOrientedIsoAt S'' g (φ x)) (h' : S.IsOrientedIsoAt S'' (g ∘ φ) x)
    (hφ : ContinuousAt φ x) : S.IsOrientedIsoAt S' φ x := by
  obtain ⟨ψ, hψ, -, -, hleft⟩ := h.exists_inverse
  exact (h'.comp hψ).congr ((hφ.eventually hleft).mono fun y hy => hy.symm)

/-- An injective map that is everywhere an isomorphism is an open embedding. -/
theorem isOpenEmbedding_of_isOrientedIsoAt {f : X → Y} (hf : Function.Injective f)
    (h : ∀ x, S.IsOrientedIsoAt S' f x) : IsOpenEmbedding f :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun x => (h x).1.continuousAt) hf
    (IsOpenMap.of_nhds_le fun x => (h x).map_nhds.ge)

end Stratification

/-- The two spaces `A` and `B` as a family. -/
def twoSpaces (A B : Type u) : Bool → Type u
  | false => A
  | true => B

instance twoSpaces.instTopologicalSpace (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] :
    ∀ b, TopologicalSpace (twoSpaces A B b)
  | false => ‹TopologicalSpace A›
  | true => ‹TopologicalSpace B›

variable {n : ℕ}

/-- A collar is an open embedding. -/
theorem StratifiedEmbedding.isOpenEmbedding {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    {T : Stratification halfSpace n E} {S : Stratification halfSpace n X} (c : StratifiedEmbedding T S) :
    IsOpenEmbedding c.toFun :=
  Stratification.isOpenEmbedding_of_isOrientedIsoAt c.injective c.isOrientedIsoAt

variable {M N : Mfd.{u} n} {X : Type u} [TopologicalSpace X]
  {S : Stratification halfSpace (n + 1) X} (c : StratifiedEmbedding M.strat.prodHalf S)
  (d : StratifiedEmbedding N.strat.prodHalf.rev S)

/-- The incoming collar sends exactly the slice at `0` to the boundary. -/
theorem StratifiedEmbedding.mem_interior_iff_in (p : M.carrier × (Ici 0 : Set ℝ)) :
    c.toFun p ∈ S.interior ↔ 0 < (p.2 : ℝ) := by
  rw [Stratification.mem_interior_iff_of_isOrientedIsoAt (c.isOrientedIsoAt p),
    Stratification.mem_interior_prodHalf_iff]

/-- The outgoing collar sends exactly the slice at `0` to the boundary. -/
theorem StratifiedEmbedding.mem_interior_iff_out (p : N.carrier × (Ici 0 : Set ℝ)) :
    d.toFun p ∈ S.interior ↔ 0 < (p.2 : ℝ) := by
  rw [Stratification.mem_interior_iff_of_isOrientedIsoAt (d.isOrientedIsoAt p),
    Stratification.interior_rev, Stratification.mem_interior_prodHalf_iff]

variable (hb : S.interiorᶜ = range (fun y => c.toFun (y, halfLineZero)) ∪
  range (fun y => d.toFun (y, halfLineZero)))

include hb

/-- With two collars covering the boundary, its strata satisfy the frontier and finiteness
conditions. -/
theorem boundary_isFrontierFinite_of_collars : S.IsFrontierFinite S.interiorᶜ := by
  let E := twoSpaces (M.carrier × (Ici 0 : Set ℝ)) (N.carrier × (Ici 0 : Set ℝ))
  let T : ∀ b, Stratification halfSpace (n + 1) (E b) := fun
    | false => M.strat.prodHalf
    | true => N.strat.prodHalf.rev
  let f : ∀ b, E b → X := fun
    | false => c.toFun
    | true => d.toFun
  have hiso : ∀ b p, (T b).IsOrientedIsoAt S (f b) p := fun
    | false, p => c.isOrientedIsoAt p
    | true, p => d.isOrientedIsoAt p
  refine Stratification.isFrontierFinite_of_cover T f
    (fun
      | false => c.isOpenEmbedding
      | true => d.isOpenEmbedding)
    (fun x hx => ?_) (fun b j p => Stratification.mem_stratum_iff (hiso b p).2.1.self_of_nhds j)
    fun b => ?_
  · rw [hb] at hx
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨false, _, rfl⟩
    · exact ⟨true, _, rfl⟩
  · cases b
    · have h : c.toFun ⁻¹' S.interiorᶜ = univ ×ˢ {halfLineZero} := by
        ext p
        simp only [mem_preimage, mem_compl_iff, c.mem_interior_iff_in, mem_prod, mem_univ,
          true_and, mem_singleton_iff, not_lt]
        exact ⟨fun h => Subtype.ext (le_antisymm h p.2.2), fun h => h ▸ le_rfl⟩
      show M.strat.prodHalf.IsFrontierFinite (c.toFun ⁻¹' S.interiorᶜ)
      rw [h]
      exact M.isFrontierFinite.prodHalf isPreconnected_singleton
    · have h : d.toFun ⁻¹' S.interiorᶜ = univ ×ˢ {halfLineZero} := by
        ext p
        simp only [mem_preimage, mem_compl_iff, d.mem_interior_iff_out, mem_prod, mem_univ,
          true_and, mem_singleton_iff, not_lt]
        exact ⟨fun h => Subtype.ext (le_antisymm h p.2.2), fun h => h ▸ le_rfl⟩
      show N.strat.prodHalf.IsFrontierFinite (d.toFun ⁻¹' S.interiorᶜ)
      rw [h]
      exact N.isFrontierFinite.prodHalf isPreconnected_singleton

/-- With two collars covering the boundary, every stratum reaches the interior. -/
theorem meets_interior_of_collars {T : Set X} (hT : T ∈ S.strataIn univ) :
    (T ∩ S.interior).Nonempty := by
  obtain ⟨j, x, hx, rfl⟩ := hT
  by_cases hxi : x ∈ S.interior
  · exact ⟨x, mem_connectedComponentIn hx, hxi⟩
  let one : (Ici 0 : Set ℝ) := ⟨1, mem_Ici.2 zero_le_one⟩
  have hpre : IsPreconnected (univ : Set (Ici 0 : Set ℝ)) := by
    have : PreconnectedSpace (Ici 0 : Set ℝ) :=
      Subtype.preconnectedSpace isPreconnected_Ici
    exact isPreconnected_univ
  rcases (hb.le hxi) with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨c.toFun (y, one), ?_, (c.mem_interior_iff_in _).2 one_pos⟩
    refine ((hpre.image _ (Continuous.prodMk_right y).continuousOn).image _
      c.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
      ⟨_, ⟨halfLineZero, trivial, rfl⟩, rfl⟩ ?_ ⟨_, ⟨one, trivial, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
    have hj := (Stratification.mem_stratum_iff
      (c.isOrientedIsoAt (y, halfLineZero)).2.1.self_of_nhds j).1 hx.1
    refine ⟨(Stratification.mem_stratum_iff (c.isOrientedIsoAt (y, t)).2.1.self_of_nhds j).2 ?_,
      trivial⟩
    cases j with
    | zero => exact absurd hj.1 id
    | succ i =>
      have h' := (Stratification.mem_stratumOf_prodSkeleton (p := (y, halfLineZero))).1 hj
      exact (Stratification.mem_stratumOf_prodSkeleton (p := (y, t))).2 h'
  · refine ⟨d.toFun (y, one), ?_, (d.mem_interior_iff_out _).2 one_pos⟩
    refine ((hpre.image _ (Continuous.prodMk_right y).continuousOn).image _
      d.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
      ⟨_, ⟨halfLineZero, trivial, rfl⟩, rfl⟩ ?_ ⟨_, ⟨one, trivial, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
    have hj := (Stratification.mem_stratum_iff
      (d.isOrientedIsoAt (y, halfLineZero)).2.1.self_of_nhds j).1 hx.1
    refine ⟨(Stratification.mem_stratum_iff (d.isOrientedIsoAt (y, t)).2.1.self_of_nhds j).2 ?_,
      trivial⟩
    cases j with
    | zero => exact absurd hj.1 id
    | succ i =>
      have h' := (Stratification.mem_stratumOf_prodSkeleton (p := (y, halfLineZero))).1 hj
      exact (Stratification.mem_stratumOf_prodSkeleton (p := (y, t))).2 h'

end OrientedStratified

end

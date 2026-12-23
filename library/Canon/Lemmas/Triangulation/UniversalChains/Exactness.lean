/-
Exactness of the simplicial chains of the universal covering of an aspherical triangulated space.
-/
import Canon.Lemmas.Triangulation.UniversalChains.LiftedSubdivision
import Canon.Lemmas.Torsion.AugmentedExact

/-!
# Exactness over the group ring

If a triangulated space is a retract of a space covered by a convex set, the chains of lifted
simplices over the group ring of its fundamental group form an exact augmented complex: a cycle
becomes a cycle of fine tuples in the convex set, which bounds a cone, and a fine subdivision of
the cone has a label chain with that boundary.

* `TriangulationB.exists_mulVec_eq_of_cycle`: a cycle is a boundary.
* `TriangulationB.isAugmentedExact_universalBoundary`: the complex is exact.
-/

open Finsupp TupleComplex SingularSubdivision

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : C(C, X)} {hC : Convex ℝ C} {c₀ : C}
  {x₀ : X} {hf : f c₀ = x₀} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  {L : ∀ n, T.Simplex n → FundamentalGroup X x₀ → C(Splx n, C)}
  (hrange : ∀ n s g t, f (L n s g t) = Simplex.toSingular s t)
  (hface : ∀ n (s : T.Simplex (n + 1)) g (k : Fin (n + 2)), (L (n + 1) s g).comp (face n k) =
      L n (s.face k) (T.edgeLoop γ (s.vertex 0) ((s.face k).vertex 0) * g))
  (hzero : ∀ (s : T.Simplex 0) g,
    T.pointLabel f hC c₀ hf γ (L 0 s g (stdSimplex.vertex 0)) = (s.vertex 0, g))

include hrange hface hzero in
/-- A chain whose subdivided lifts are cycles is a boundary. -/
theorem exists_mulVec_eq_of_cycle {k : ℕ}
    (z : T.Simplex k → MonoidAlgebra ℤ (FundamentalGroup X x₀))
    (hz : ∀ j, bdry C k (T.liftSubdiv L j k z) = 0) :
    ∃ y, (T.universalBoundary γ k).mulVec y = z := by
  classical
  choose j₀ hj₀ using fun (s : T.Simplex k) (g : FundamentalGroup X x₀) =>
    T.exists_forall_labelChain_liftSubdiv_single γ hrange hface hzero k s g
  choose m₀ hm₀ using fun (s : T.Simplex k) (g : FundamentalGroup X x₀) =>
    T.exists_forall_isFine_map f (L k s g)
  let j := Finset.univ.sup fun s => (z s).coeff.support.sup fun g => max (j₀ s g) (m₀ s g)
  have hj : ∀ s, ∀ g ∈ (z s).coeff.support, max (j₀ s g) (m₀ s g) ≤ j := fun s g hg =>
    (Finset.le_sup (f := fun g => max (j₀ s g) (m₀ s g)) hg).trans
      (Finset.le_sup (f := fun s => (z s).coeff.support.sup fun g => max (j₀ s g) (m₀ s g))
        (Finset.mem_univ s))
  set c : Chain C (k + 1) := T.liftSubdiv L j k z with hcdef
  have hlabel : T.labelChain f hC c₀ hf γ k c = z := by
    rw [hcdef]
    conv_rhs => rw [T.eq_sum_smul_single z]
    conv_lhs => rw [T.eq_sum_smul_single z]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun g hg => ?_
    rw [map_smul, map_smul, hj₀ s g j ((le_max_left _ _).trans (hj s g hg))]
  have hfine : ∀ w ∈ c.support, T.IsFine f w := by
    intro w hw
    rw [hcdef, T.eq_sum_smul_single z, map_sum] at hw
    obtain ⟨s, -, hws⟩ := Finset.mem_biUnion.1 (support_finsetSum hw)
    rw [map_sum] at hws
    obtain ⟨g, hg, hwg⟩ := Finset.mem_biUnion.1 (support_finsetSum hws)
    rw [map_smul, liftSubdiv_single, one_smul] at hwg
    exact hm₀ s g j ((le_max_right _ _).trans (hj s g hg)) w (support_smul hwg)
  obtain ⟨m, hm⟩ := T.exists_forall_isFine_sd_iterate f hC (cone c₀ (k + 1) c)
  obtain ⟨H, hH, hHfine⟩ := exists_bdry_eq_sub_sd_iterate (ctr := hC.tupleCentre) c (hz j)
    (fun v => T.IsFine f v) (fun w hw => ⟨{v : C | (v : E) ∈ convexHull ℝ
      (Set.range fun i => (w i : E))}, fun i => subset_convexHull ℝ _ ⟨i, rfl⟩,
      fun l v hv => hC.tupleCentre_mem (convex_convexHull ℝ _) l v hv,
      fun v hv => (hfine w hw).of_mem_convexHull hv⟩) m
  set d := (sd hC.tupleCentre (k + 2))^[m] (cone c₀ (k + 1) c)
  refine ⟨T.labelChain f hC c₀ hf γ (k + 1) (H + d), ?_⟩
  rw [← T.labelChain_bdry f hC c₀ hf γ (H + d) fun w hw =>
      (Finset.mem_union.1 (support_add hw)).elim (hHfine w) (hm m le_rfl w),
    map_add, hH, bdry_sd_iterate, bdry_cone, hz j, map_zero, sub_zero, sub_add_cancel, hlabel]

/-- **Exactness over the group ring.** The simplicial chains of the universal covering of a
triangulated retract of a space covered by a convex set form an exact augmented complex. -/
theorem isAugmentedExact_universalBoundary (hC : Convex ℝ C) {Y : Type*} [TopologicalSpace Y]
    {p : C(C, Y)} (hp : IsCoveringMap p) (i : C(X, Y)) (r : C(Y, X)) (hri : ∀ x, r (i x) = x)
    (c₀ : C) (hc₀ : p c₀ = i x₀) :
    Torsion.IsAugmentedExact (augmentation x₀) (T.universalBoundary γ) := by
  have hf : (r.comp p) c₀ = x₀ := by rw [ContinuousMap.comp_apply, hc₀, hri]
  obtain ⟨L, hrange, hface, hzero⟩ := T.exists_simplexLifts hC hp i r hri c₀ hc₀ γ hf
  refine ⟨T.universalBoundary_mul γ, T.augmentation_universalBoundary γ, ?_, fun z hz => ?_,
    fun n z hz => ?_⟩
  · have : Nonempty X := ⟨x₀⟩
    obtain ⟨v⟩ := T.nonempty_fin_numVertices
    exact ⟨⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩⟩
  · refine T.exists_mulVec_eq_of_cycle (f := r.comp p) (hC := hC) (c₀ := c₀) (hf := hf) γ hrange
      hface hzero z fun j => ?_
    rw [T.bdry_liftSubdiv_zero j z, hz, single_zero]
  · refine T.exists_mulVec_eq_of_cycle (f := r.comp p) (hC := hC) (c₀ := c₀) (hf := hf) γ hrange
      hface hzero z fun j => ?_
    rw [← T.liftSubdiv_universalBoundary γ hface, hz, map_zero]

end TriangulationB

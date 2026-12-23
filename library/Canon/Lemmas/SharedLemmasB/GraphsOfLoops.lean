/-
Ribbon graphs without coupons in a manifold are graphs of loops.
-/
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Topology.ManifoldGraph.Basic

/-!
# Ribbon graphs without coupons

A ribbon graph without ends and without coupons in an oriented 3-manifold consists of annuli. Their
cores are the loops of a graph in the manifold that has no vertex, and the two graphs have the same
points.

## Main results

* `SharedLemmasB.annular_eq_true`: a closed ribbon diagram without coupons has annuli only.
* `SharedLemmasB.exists_manifoldGraph_support_eq`: the graph of loops.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

namespace SharedLemmasB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A ribbon of a closed diagram without coupons is an annulus. -/
theorem annular_eq_true {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : D.graph.coupons = 0) (r : Fin D.graph.ribbons) : D.graph.annular r = true := by
  by_contra hr
  obtain ⟨top, a, ha, -⟩ := D.free_end (r, true)
    ⟨by simpa using hr, fun c => (Fin.cast h c).elim0⟩
  cases top <;> exact ha

/-- A closed curve has the point and the velocity of a parameter in the unit interval. -/
theorem exists_mem_Ico {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : ℝ → V}
    (h : Function.Periodic γ 1) (s : ℝ) :
    ∃ t ∈ Ico (0 : ℝ) 1, γ s = γ t ∧ deriv γ s = deriv γ t := by
  refine ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
  have hn : (fun x => γ (x + ⌊s⌋)) = γ := funext fun x => by simpa using (h.int_mul ⌊s⌋) x
  have hs : Int.fract s + ⌊s⌋ = s := Int.fract_add_floor s
  constructor
  · conv_lhs => rw [← hs]
    exact congrFun hn _
  · conv_lhs => rw [← hs, ← deriv_comp_add_const, hn]

/-- **A ribbon graph without coupons is a graph of loops**: a graph in the manifold without vertices
has the same points. -/
theorem exists_manifoldGraph_support_eq (T : InManifold C o) (hT : T.coupons = ∅) :
    ∃ Γ : ManifoldGraph I M, Γ.V = ∅ ∧ Γ.nE = 0 ∧ Γ.support = T.support := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · refine ⟨{ V := ∅
              finite_V := finite_empty
              nE := 0
              nC := 0
              edge := fun i => i.elim0
              loop := fun j => j.elim0
              contMDiffOn_edge := fun i => i.elim0
              mfderivWithin_edge_ne_zero := fun i => i.elim0
              contMDiff_loop := fun j => j.elim0
              mfderiv_loop_ne_zero := fun j => j.elim0
              periodic_loop := fun j => j.elim0
              edge_end_mem := fun i => i.elim0
              cell_notMem := fun c => (c.elim Fin.elim0 Fin.elim0 : False).elim
              cell_inj := fun c => (c.elim Fin.elim0 Fin.elim0 : False).elim
              valence_ne_two := fun _ hv => hv.elim
              valence_ext := fun _ hv => hv.elim }, rfl, rfl, ?_⟩
    rw [InManifold.void_support]
    refine eq_empty_of_forall_notMem ?_
    rintro x (hx | hx)
    · exact hx
    · obtain ⟨c, -⟩ := mem_iUnion.1 hx
      exact c.elim Fin.elim0 Fin.elim0
  set D := P.diagram
  have h0 : D.graph.coupons = 0 := by
    by_contra hc
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
    let c : Fin D.graph.coupons := Fin.cast hn.symm 0
    have hm : (P.chart ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
        P.graph.coupons := ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
    rw [hT] at hm
    exact hm
  have hper := fun r => (D.annular_periodic r (annular_eq_true h0 r)).1
  have hmem : ∀ r s, D.strand r s ∈ P.nhd := fun r s => by
    obtain ⟨t, ht, h, -⟩ := exists_mem_Ico (hper r) s
    exact P.support_subset_nhd
      (Or.inl (mem_iUnion.2 ⟨r, t, Ico_subset_Icc_self ht, h.symm⟩))
  have hchart : ∀ r s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ P.chart (D.strand r s) := fun r s =>
    (P.contMDiffOn_chart _ (hmem r s)).contMDiffAt (P.isOpen_nhd.mem_nhds (hmem r s))
  have hstrand : ∀ r, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (D.strand r) := fun r =>
    (D.strand_contDiff r).contMDiff
  refine ⟨{ V := ∅
            finite_V := finite_empty
            nE := 0
            nC := D.graph.ribbons
            edge := fun i => i.elim0
            loop := fun r s => P.chart (D.strand r s)
            contMDiffOn_edge := fun i => i.elim0
            mfderivWithin_edge_ne_zero := fun i => i.elim0
            contMDiff_loop := fun r s => (hchart r s).comp s (hstrand r s)
            mfderiv_loop_ne_zero := fun r s => ?_
            periodic_loop := fun r s => congrArg P.chart (hper r s)
            edge_end_mem := fun i => i.elim0
            cell_notMem := fun c s hs => ?_
            cell_inj := fun c c' s s' hs hs' h => ?_
            valence_ne_two := fun _ hv => hv.elim
            valence_ext := fun _ hv => hv.elim }, rfl, rfl, ?_⟩
  · intro h
    obtain ⟨t, ht, -, hd⟩ := exists_mem_Ico (hper r) s
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart _ (hmem r s)
    have hc := mfderiv_comp s ((hchart r s).mdifferentiableAt (by simp))
      ((hstrand r).mdifferentiableAt (by simp))
    have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (D.strand r) s (1 : ℝ) : ℝ × ℝ × ℝ) =
        deriv (D.strand r) s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := D.strand r) (x := s)
    have h1 : A (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (D.strand r) s (1 : ℝ)) = 0 :=
      (hA _).trans ((DFunLike.congr_fun hc (1 : ℝ)).symm.trans (DFunLike.congr_fun h (1 : ℝ)))
    exact (D.framing_independent r t (Ico_subset_Icc_self ht)).ne_zero 0
      (hd.symm.trans (hv.symm.trans (A.map_eq_zero_iff.1 h1)))
  · obtain i | r := c
    · exact i.elim0
    rintro (hx | hx)
    · exact hx
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart _ (hmem r s)
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hchart r s).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        (fun w => ?_) (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))) hx
    obtain ⟨v, hv⟩ := A.surjective w
    exact ⟨v, (hA v).symm.trans hv⟩
  · obtain i | r := c
    · exact i.elim0
    obtain i | r' := c'
    · exact i.elim0
    have hs : s ∈ Ico (0 : ℝ) 1 := hs
    have hs' : s' ∈ Ico (0 : ℝ) 1 := hs'
    obtain ⟨rfl, rfl | ⟨-, h1⟩⟩ := D.strand_injective r r' s s' (Ico_subset_Icc_self hs)
      (Ico_subset_Icc_self hs') (P.injOn_chart (hmem r s) (hmem r' s') h)
    · exact ⟨rfl, rfl⟩
    · refine (h1.not_lt (abs_sub_lt_iff.2 ⟨?_, ?_⟩)).elim <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  · rw [InManifold.Drawing.support_graph]
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.elim
      obtain ⟨i | r, s, -, rfl⟩ := mem_iUnion.1 hx
      · exact i.elim0
      obtain ⟨t, ht, hst, -⟩ := exists_mem_Ico (hper r) s
      exact ⟨_, Or.inl (mem_iUnion.2 ⟨r, t, Ico_subset_Icc_self ht, rfl⟩),
        congrArg P.chart hst.symm⟩
    · rintro ⟨p, hp | hp, rfl⟩
      · obtain ⟨r, s, -, rfl⟩ := mem_iUnion.1 hp
        exact Or.inr (mem_iUnion.2 ⟨Sum.inr r, s, mem_univ _, rfl⟩)
      · obtain ⟨c, -⟩ := mem_iUnion.1 hp
        exact (Fin.cast h0 c).elim0

end SharedLemmasB

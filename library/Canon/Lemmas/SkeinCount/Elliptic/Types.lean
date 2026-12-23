/-
The topological types of the curves about an elliptic crossing.
-/
import Canon.Lemmas.SkeinCount.Elliptic.Topology
import Canon.Lemmas.SkeinCount.Path.Types
import Canon.Lemmas.Topology.FinitePieces

/-!
# Types about an elliptic crossing

## Main results

* `SkeinsOnBranes.Elliptic.topologicalType_disc`: the disc has the Euler characteristic one and one
  boundary circle.
* `SkeinsOnBranes.Elliptic.topologicalType_smoothed`: the annuli, and the disc with a node at its
  centre, have the Euler characteristic zero and two boundary circles.
-/

open Set AlgebraicTopology
open Canon.Models.CayleyDisc Canon.Models.Annulus
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- If no node lies on the boundary, then the boundary circles of the smoothed domain are those of
the normalised domain. -/
theorem NodalMap.card_quot_isBoundaryStep_eq (u : NodalMap E X)
    (h : ∀ q ∈ (𝓡∂ 2).boundary u.carrier, ∀ r, s(q, r) ∉ u.nodes) :
    Nat.card (Quot u.IsBoundaryStep) =
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary u.carrier)) := by
  obtain ⟨n, γ, hγ⟩ := exists_isBoundaryLoops u.orientation u.orientation_eq
  let f : Quot u.IsBoundaryStep → ConnectedComponents ((𝓡∂ 2).boundary u.carrier) :=
    Quot.lift ConnectedComponents.mk fun p q hpq => by
      obtain ⟨c, hc, hc', h0, -, h1⟩ := hpq
      have h2 : c 1 = q := (h1.resolve_left (h _ (hc' 1).1 _)).1
      have h3 : Continuous fun θ => (⟨c θ, (hc' θ).1⟩ : (𝓡∂ 2).boundary u.carrier) :=
        hc.continuous.subtype_mk _
      refine (ConnectedComponents.coe_eq_coe'.2 ?_).symm
      exact (isPreconnected_range h3).subset_connectedComponent ⟨0, Subtype.ext h0⟩
        ⟨1, Subtype.ext h2⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨p⟩ ⟨q⟩ hpq
    obtain ⟨⟨k, a⟩, ⟨-, hp⟩, -⟩ := hγ.2 p p.2
    have hc := (hγ.isClopen_range k).connectedComponent_subset (x := p) ⟨a, hp⟩
    obtain ⟨θ, hθ⟩ := hc (ConnectedComponents.coe_eq_coe'.1 hpq.symm)
    have hper : Function.Periodic (γ k) 1 := fun θ => ((hγ.1 k).2 θ).1
    obtain ⟨b, hb, hθb⟩ := hper.exists_mem_Ioc one_pos θ a
    exact Quot.sound (isBoundaryStep_of_loops hγ hb.1 (fun θ _ => h _ ((hγ.1 k).2 θ).2.1) hp
      (Or.inr ⟨hθb.symm.trans hθ, h _ ((hγ.1 k).2 b).2.1⟩))
  · intro c
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨Quot.mk _ p, rfl⟩

namespace Elliptic

theorem card_boundary_ann : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary Ann)) = 2 := by
  let a : Bool → Circ → Ann := fun b s => (s, bif b then 1 else 0)
  have ha (b : Bool) : Continuous (a b) := Continuous.prodMk_left _
  have h : (𝓡∂ 2).boundary Ann = ⋃ b, range (a b) := by
    rw [boundary_ann]
    ext p
    rw [mem_iUnion, Bool.exists_bool]
    refine or_congr ⟨fun hp => ⟨p.1, ?_⟩, ?_⟩ ⟨fun hp => ⟨p.1, ?_⟩, ?_⟩
    · exact Prod.ext rfl (Subtype.ext hp.symm)
    · rintro ⟨s, rfl⟩
      rfl
    · exact Prod.ext rfl (Subtype.ext hp.symm)
    · rintro ⟨s, rfl⟩
      rfl
  rw [h, FinitePieces.card_connectedComponents (fun b => isConnected_range (ha b))
    fun b => (isCompact_range (ha b)).isClosed]
  · simp
  · intro b b' hb
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨s', h'⟩
    have h2 := congrArg Prod.snd h'
    cases b <;> cases b' <;> simp [a] at hb h2

theorem card_boundary_surface :
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary Surface)) = 1 := by
  have h : val '' (𝓡∂ 2).boundary Surface = Metric.sphere 0 1 := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp)
    · intro hv
      exact ⟨⟨v, Metric.sphere_subset_closedBall hv⟩,
        (mem_boundary_iff _).2 (mem_sphere_zero_iff_norm.1 hv), rfl⟩
  have h1 : IsPreconnected ((𝓡∂ 2).boundary Surface) := by
    refine (Topology.IsInducing.subtypeVal
      (t := Metric.closedBall (0 : ℂ) 1)).isPreconnected_image.1 ?_
    exact h ▸ (isConnected_sphere (by simp) 0 zero_le_one).isPreconnected
  have h2 : ((𝓡∂ 2).boundary Surface).Nonempty :=
    (h ▸ NormedSpace.sphere_nonempty.2 zero_le_one : (val '' _).Nonempty).of_image
  have := isConnected_iff_connectedSpace.1 ⟨h2, h1⟩
  exact Nat.card_unique

theorem topologicalType_disc (t : ℝ) :
    (disc t ∅ (isNodeSet_empty _)).topologicalType = (1, 1) := by
  refine Prod.ext ?_ (congrArg₂ (· + ·) ((NodalMap.card_quot_isBoundaryStep_eq
    (disc t ∅ (isNodeSet_empty _)) fun _ _ _ => Finset.notMem_empty _).trans card_boundary_surface)
      rfl)
  show eulerCharacteristic Surface - _ = (1 : ℤ)
  rw [Hyperbolic.isHomologyFinite_surface.2]
  rfl

open Classical in
theorem topologicalType_smoothed (g : ℝ) : (smoothed g).topologicalType = (0, 2) := by
  refine Prod.ext (smoothedEuler_smoothed g) ?_
  unfold smoothed
  split_ifs
  · show Nat.card _ + Finset.card _ = 1 + 1
    refine congrArg₂ (· + ·) ((NodalMap.card_quot_isBoundaryStep_eq
      (disc 0 {s(Disc.middle, Disc.middle)} isNodeSet_middle) fun q hq r hr => ?_).trans
        card_boundary_surface) ?_
    · obtain rfl : q = Disc.middle :=
        (Sym2.eq_iff.1 (Finset.mem_singleton.1 hr)).elim And.left And.left
      exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary Disc.middle_mem_interior hq
    · rw [Finset.filter_singleton, if_pos (Sym2.mk_isDiag_iff.2 rfl), Finset.card_singleton]
  · exact congrArg₂ (· + ·) ((NodalMap.card_quot_isBoundaryStep_eq (annulus _) fun _ _ _ =>
      Finset.notMem_empty _).trans card_boundary_ann) rfl

end Elliptic

end SkeinsOnBranes

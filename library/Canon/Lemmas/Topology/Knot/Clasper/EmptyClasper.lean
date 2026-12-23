import Canon.Topology.Knot.Clasper.Basic

/-!
# The clasper without constituents

`Clasper.emptyClasper γ` is the clasper of the link `γ` with no constituent and no edge.  Its
replacement by basic claspers is empty, and surgery on the empty framed link gives back the
manifold.
-/

noncomputable section

namespace Clasper

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M}

/-- The clasper without constituents for a link. -/
def emptyClasper (γ : P.Link) : Clasper γ where
  Constituent := Empty
  kind := Empty.elim
  Edge := Empty
  target x := x.1.elim
  piece c := c.elim
  piece_tame c := c.elim
  band e := e.elim
  piece_injective x := x.1.elim
  band_injective x := x.1.elim
  end_mem e := e.elim
  band_meets e := e.elim
  mem_interior := ⟨fun c => c.elim, fun e => e.elim⟩
  disjoint_link := ⟨fun c => c.elim, fun e => e.elim⟩
  diskLeaf_meets c := c.elim
  card_ends c := c.elim
  output c := c.1.elim
  target_output c := c.1.elim

/-- The empty clasper has the empty surface. -/
theorem emptyClasper_surface (γ : P.Link) : (emptyClasper γ).surface = ∅ := by
  simp [Clasper.surface, emptyClasper]

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

/-- The empty replacement of the clasper without constituents by basic claspers. -/
def emptyReplacement (γ : P.Link) : (emptyClasper γ).BasicReplacement o :=
  { nbhd := ∅
    surface_subset := by simp [emptyClasper_surface]
    basic := fun e => e.elim
    nbhd_subset := fun e => e.elim
    disjoint := fun e => e.elim
    basic_ne_link := fun e => e.elim
    nodeChart := fun c => c.elim
    nodeChart_injective := fun c => c.elim
    nodeChart_mem := fun c => c.elim
    nodeChart_piece := fun c => c.elim
    range_nodeChart_subset := fun c => c.elim
    nodeChart_ne_link := fun c => c.elim
    nodeChart_disjoint := fun c => c.elim
    nodeChart_inter_surface := fun c => c.elim
    edge_mem := fun e => e.elim
    edge_subset := fun e => e.elim
    leaf_eq := fun e => e.elim
    diskLeaf_eq := fun e => e.elim
    node_eq := fun c => c.elim
    box_eq := fun c => c.elim }

/-- The replacement of the empty clasper has no components. -/
theorem isEmpty_emptyReplacement_ι (γ : P.Link) : IsEmpty (emptyReplacement o γ).link.ι :=
  ⟨fun x => x.1.elim⟩

/-- Every point is outside the tubes of the empty replacement. -/
theorem mem_tubeExterior_emptyReplacement (γ : P.Link) (x : M) :
    x ∈ (emptyReplacement o γ).link.tubeExterior := by
  have := isEmpty_emptyReplacement_ι o γ
  simp [FramedLink.tubeExterior]

/-- Surgery on the empty framed link gives back the manifold. -/
def emptySurgeryHomeo (γ : P.Link) : M ≃ₜ (emptyReplacement o γ).Surgery :=
  have hι := isEmpty_emptyReplacement_ι o γ
  have hall := mem_tubeExterior_emptyReplacement o γ
  { toFun := fun x => Quot.mk _ (.inl ⟨x, hall x⟩)
    invFun := Quot.lift (Sum.elim (fun p => p.1) fun p => (hι.false p.1).elim)
      fun _ _ ⟨k, _⟩ => (hι.false k).elim
    left_inv := fun _ => rfl
    right_inv := by
      refine Quot.ind ?_
      rintro (p | p)
      · rfl
      · exact (hι.false p.1).elim
    continuous_toFun := continuous_quot_mk.comp
      (continuous_inl.comp (continuous_id.subtype_mk hall))
    continuous_invFun := continuous_quot_lift _ (continuous_sum_dom.2
      ⟨continuous_subtype_val, continuous_of_const fun p => (hι.false p.1).elim⟩) }

end Clasper

end

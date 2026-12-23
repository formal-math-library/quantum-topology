import Canon.Lemmas.Geometry.Manifold.SmoothArc.Star
import Canon.Lemmas.Topology.ManifoldGraph.Local

/-!
# A graph is determined by its subspace

A graph in a Hausdorff manifold is given by parametrised pieces, but the subspace that it occupies
already determines it: the vertices are the points of the subspace on the boundary and the points
where it has a star of a number of arcs other than two, the valencies are these numbers, and the
edges and loops are the connected pieces into which the vertices cut the subspace.

## Main results

* `ManifoldGraph.V_eq_of_support_eq`: graphs with the same support have the same vertices.
* `ManifoldGraph.valence_eq_of_support_eq`: they have the same valencies at their vertices.
* `ManifoldGraph.exists_equiv_image_path_eq_of_support_eq`: their edges and loops correspond, as
  subspaces of the manifold.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace ManifoldGraph

open Manifold

/-- The points of a piece that are no vertices. -/
theorem path_image_cellInterior (Γ : ManifoldGraph I M) (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    Γ.path c '' Γ.dom c \ Γ.V = Γ.path c '' cellInterior c := by
  rcases c with i | j
  · ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hV⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      refine ⟨t, ⟨lt_of_le_of_ne ht'.1 ?_, lt_of_le_of_ne ht'.2 ?_⟩, rfl⟩
      · rintro rfl
        exact hV (Γ.edge_zero_mem i)
      · rintro rfl
        exact hV (Γ.edge_one_mem i)
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, fun h => Γ.edge_notMem i ht (Or.inl h)⟩
  · ext x
    constructor
    · rintro ⟨⟨t, -, rfl⟩, -⟩
      exact ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, Γ.loop_fract j t⟩
    · rintro ⟨t, -, rfl⟩
      exact ⟨⟨t, mem_univ _, rfl⟩, fun h => Γ.loop_notMem j t (Or.inl h)⟩

/-- The support without the vertices consists of the inner points of the pieces. -/
theorem support_sdiff_V (Γ : ManifoldGraph I M) :
    Γ.support \ Γ.V = ⋃ c, Γ.path c '' cellInterior c := by
  rw [support, union_sdiff_left, iUnion_sdiff]
  exact iUnion_congr Γ.path_image_cellInterior

/-- The inner points of a piece form a nonempty connected set. -/
theorem isConnected_image_cellInterior (Γ : ManifoldGraph I M) (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    IsConnected (Γ.path c '' cellInterior c) := by
  rcases c with i | j
  · exact (isConnected_Ioo zero_lt_one).image _
      ((Γ.continuousOn_edge i).mono Ioo_subset_Icc_self)
  · exact (isConnected_Ico zero_lt_one).image _ (Γ.contMDiff_loop j).continuous.continuousOn

variable [T2Space M]

/-- The points of a piece form a closed set. -/
theorem isClosed_image_dom (Γ : ManifoldGraph I M) (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    IsClosed (Γ.path c '' Γ.dom c) := by
  rcases c with i | j
  · exact (Γ.isCompact_edge_image i le_rfl le_rfl).isClosed
  · change IsClosed (Γ.loop j '' univ)
    rw [Γ.loop_image_univ j]
    exact (Γ.isCompact_loop_image j 0 1).isClosed

/-- A piece is the closure of its inner points. -/
theorem closure_image_cellInterior (Γ : ManifoldGraph I M) (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    closure (Γ.path c '' cellInterior c) = Γ.path c '' Γ.dom c := by
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (Γ.path_image_cellInterior c ▸ sdiff_subset) (Γ.isClosed_image_dom c)
  · rcases c with i | j
    · have h := ContinuousOn.image_closure (f := Γ.edge i) (s := Ioo (0 : ℝ) 1)
        (by rw [closure_Ioo zero_ne_one]; exact Γ.continuousOn_edge i)
      rw [closure_Ioo zero_ne_one] at h
      exact h
    · refine subset_trans ?_ subset_closure
      rintro x ⟨t, -, rfl⟩
      exact ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, Γ.loop_fract j t⟩

omit [T2Space M] in
/-- A star which avoids a set avoids the empty set. -/
theorem hasStarAt_empty {S V : Set M} {v : M} {n : ℕ} (h : HasStarAt I S V v n) :
    HasStarAt I S ∅ v n := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  exact ⟨γ, h1, h2, h3, h4.trans fun y hy => ⟨hy.1, notMem_empty y⟩⟩

/-- Graphs with the same support have the same vertices. -/
theorem V_eq_of_support_eq {Γ Γ' : ManifoldGraph I M} (h : Γ.support = Γ'.support) :
    Γ.V = Γ'.V := by
  suffices key : ∀ Δ Δ' : ManifoldGraph I M, Δ.support = Δ'.support → Δ.V ⊆ Δ'.V from
    Subset.antisymm (key Γ Γ' h) (key Γ' Γ h.symm)
  intro Δ Δ' hΔ v hv
  have hs : v ∈ Δ'.support := hΔ ▸ Or.inl hv
  by_contra hv'
  have h2 := hasStarAt_empty ((Δ'.isCurveAt_of_notMem hs hv').hasStarAt_two
    (Δ'.finite_V.subset sdiff_subset).isClosed)
  have hn := hasStarAt_empty (Δ.hasStarAt_valence hv)
  rw [hΔ] at hn
  exact Δ.valence_ne_two v hv (hn.unique h2)

/-- Graphs with the same support have the same valency at each vertex. -/
theorem valence_eq_of_support_eq {Γ Γ' : ManifoldGraph I M} (h : Γ.support = Γ'.support) {v : M}
    (hv : v ∈ Γ.V) : Γ.valence v = Γ'.valence v := by
  have hn := hasStarAt_empty (Γ.hasStarAt_valence hv)
  rw [h] at hn
  exact hn.unique (hasStarAt_empty (Γ'.hasStarAt_valence (V_eq_of_support_eq h ▸ hv)))

/-- A connected part of a graph that contains no vertex lies in one piece. -/
theorem exists_subset_image_cellInterior {Γ : ManifoldGraph I M} {S : Set M} (hS : IsConnected S)
    (hsub : S ⊆ Γ.support \ Γ.V) : ∃ c, S ⊆ Γ.path c '' cellInterior c := by
  have hcov : S ⊆ ⋃ d ∈ (Finset.univ : Finset (Fin Γ.nE ⊕ Fin Γ.nC)), Γ.path d '' Γ.dom d := by
    intro x hx
    rcases (hsub hx).1 with hV | hd
    · exact absurd hV (hsub hx).2
    · simpa using mem_iUnion.1 hd
  obtain ⟨d, -, hd⟩ := exists_subset_of_isPreconnected_of_finite_closed_cover hS.isPreconnected
    hS.nonempty Finset.univ (fun d => Γ.path d '' Γ.dom d) (fun d _ => Γ.isClosed_image_dom d) hcov
    fun a _ b _ hab => eq_empty_of_forall_notMem fun x ⟨hx, hxa, hxb⟩ => by
      obtain ⟨s, hs, hsx⟩ := (Γ.path_image_cellInterior a).subset ⟨hxa, (hsub hx).2⟩
      obtain ⟨t, ht, htx⟩ := (Γ.path_image_cellInterior b).subset ⟨hxb, (hsub hx).2⟩
      exact hab (Γ.cell_inj a b s t hs ht (hsx.trans htx.symm)).1
  exact ⟨d, fun x hx => (Γ.path_image_cellInterior d).subset ⟨hd hx, (hsub hx).2⟩⟩

/-- The inner points of a piece of one graph are inner points of one piece of another graph with
the same support. -/
theorem exists_image_cellInterior_subset {Γ Γ' : ManifoldGraph I M} (h : Γ.support = Γ'.support)
    (c : Fin Γ.nE ⊕ Fin Γ.nC) :
    ∃ c', Γ.path c '' cellInterior c ⊆ Γ'.path c' '' cellInterior c' :=
  exists_subset_image_cellInterior (Γ.isConnected_image_cellInterior c) <| by
    rw [← h, ← V_eq_of_support_eq h, support_sdiff_V]
    exact subset_iUnion (fun d => Γ.path d '' cellInterior d) c

/-- For graphs with the same support there is a correspondence of the edges and loops under which
corresponding ones are the same subspace, edges corresponding to edges and loops to loops. -/
theorem exists_equiv_image_path_eq_of_support_eq {Γ Γ' : ManifoldGraph I M}
    (h : Γ.support = Γ'.support) :
    ∃ σ : Fin Γ.nE ⊕ Fin Γ.nC ≃ Fin Γ'.nE ⊕ Fin Γ'.nC,
      ∀ c, Γ'.path (σ c) '' Γ'.dom (σ c) = Γ.path c '' Γ.dom c ∧ (σ c).isLeft = c.isLeft := by
  choose f hf using exists_image_cellInterior_subset h
  choose g hg using exists_image_cellInterior_subset h.symm
  have self : ∀ (Δ : ManifoldGraph I M) (a b : Fin Δ.nE ⊕ Fin Δ.nC),
      Δ.path a '' cellInterior a ⊆ Δ.path b '' cellInterior b → a = b := fun Δ a b hab => by
    obtain ⟨x, hx⟩ := (Δ.isConnected_image_cellInterior a).nonempty
    obtain ⟨t, ht, htx⟩ := hab hx
    obtain ⟨s, hs, hsx⟩ := hx
    exact (Δ.cell_inj a b s t hs ht (hsx.trans htx.symm)).1
  have hgf : ∀ c, g (f c) = c := fun c => (self Γ c _ ((hf c).trans (hg (f c)))).symm
  have hfg : ∀ c, f (g c) = c := fun c => (self Γ' c _ ((hg c).trans (hf (g c)))).symm
  refine ⟨⟨f, g, hgf, hfg⟩, fun c => ?_⟩
  have heq : Γ'.path (f c) '' Γ'.dom (f c) = Γ.path c '' Γ.dom c := by
    rw [← closure_image_cellInterior, ← closure_image_cellInterior]
    refine congrArg closure (Subset.antisymm ?_ (hf c))
    have := hg (f c)
    rwa [hgf c] at this
  refine ⟨heq, ?_⟩
  change (f c).isLeft = c.isLeft
  have hmeets : ∀ (Δ : ManifoldGraph I M) (a : Fin Δ.nE ⊕ Fin Δ.nC),
      (Δ.path a '' Δ.dom a ∩ Δ.V).Nonempty ↔ a.isLeft = true := by
    intro Δ a
    rcases a with i | j
    · exact iff_of_true ⟨Δ.edge i 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, Δ.edge_zero_mem i⟩ rfl
    · refine iff_of_false ?_ (by simp)
      rintro ⟨x, ⟨t, -, rfl⟩, hV⟩
      exact Δ.loop_notMem j t (Or.inl hV)
  have h1 := hmeets Γ c
  have h2 := hmeets Γ' (f c)
  rw [heq, ← V_eq_of_support_eq h, h1] at h2
  exact (Bool.eq_iff_iff.2 h2).symm

end ManifoldGraph

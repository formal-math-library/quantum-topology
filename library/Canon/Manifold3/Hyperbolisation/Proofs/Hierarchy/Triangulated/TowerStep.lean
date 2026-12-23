/-
One level of a tower of polyhedral cuts.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.GraphNowhereDense
import Canon.Bridge.Proofs.PiecewiseLinear.LinearPullback
import Canon.Manifold3.Hierarchy.Proofs.WitnessInjective
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerCut

/-!
# One level of a tower of cuts

If the components of what a normal polyhedral cut leaves of a level have towers, so has the level:
the graphs below are carried down by the projection and the rim is added; a fine triangulation of
the level is pulled back, and the edges of the surface in the carried-down graphs are the new
traces on both copies. A ball whose patterned part is connected and not empty has towers.

## Main results

* `Manifold3.Hyperbolisation.hasTowers_of_ball`.
* `Manifold3.Hyperbolisation.hasTowers_of_cut`.
-/

open Set Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon
open scoped Pointwise

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A S C L P : Set E} {A' : Set (E × ℝ)}

/-- A finite union of polyhedral graphs is one. -/
theorem isPolyhedralGraph_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {f : ι → Set E}
    (hf : ∀ i ∈ s, IsPolyhedralGraph (f i)) : IsPolyhedralGraph (⋃ i ∈ s, f i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using isPolyhedralGraph_empty (E := E)
  | @insert i t _ _ ih =>
    rw [biUnion_insert]
    exact (hf i (mem_insert _ _)).union (ih fun j hj => hf j (mem_insert_of_mem _ hj))

omit [FiniteDimensional ℝ E] in
/-- A full polyhedral graph is a union of edges and vertices. -/
theorem _root_.Manifold3.IsPolyhedralGraph.isEdgeUnion {B : Set E} (hB : IsPolyhedralGraph B)
    {K : SimplicialComplex ℝ E} (hfull : IsFullIn K B) : IsEdgeUnion K B :=
  IsEdgeUnion.of_forall_exists fun x hx => by
    obtain ⟨s, hs, hsB, hxs⟩ := hfull.exists_face hx
    exact ⟨s, hs, hB.card_le_two hfull hs hsB, hfull.convexHull_subset hs hsB, hxs⟩

omit [FiniteDimensional ℝ E] in
/-- A finite complex has a compact space. -/
theorem compactSpace_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    CompactSpace K.space :=
  isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))

/-- **A ball has towers.** -/
theorem hasTowers_of_ball (h : IsTowerLevel A C L P)
    (e : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ A)
    (hconn : IsPreconnected (closure (boundary 3 A \ Subtype.val ⁻¹' C)))
    (hne : ¬ setBoundary A ⊆ C) : HasTowers A C L P := by
  refine ⟨∅, ∅, finite_empty, fun B hB => hB.elim, isPolyhedralGraph_empty, empty_subset _,
    fun z hz => hz.elim, (by simp), fun K hK hKA _ G hG _ _ _ _ _ => ?_⟩
  subst hKA
  have hCc := GluingSpines.isCompact_of_isCompactPolyhedron h.cusp
  have hLc := GluingSpines.isCompact_of_isCompactPolyhedron h.sides
  exact .ball e (hCc.isClosed.preimage continuous_subtype_val)
    (hLc.isClosed.preimage continuous_subtype_val) hconn
    (Pattern.patterned_diff_traces_nonempty hK hG hCc.isClosed fun hsub => hne (by
      rintro _ ⟨z, hz, rfl⟩
      exact hsub hz))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The surface is the closure of what a finite set leaves of its rim, on the rim. -/
theorem mem_closure_rim_diff_finite (hp : IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set A))
    {z : E} (hz : z ∈ S ∩ setBoundary A) {F : Set E} (hF : F.Finite) :
    z ∈ closure ((S ∩ setBoundary A) \ (F ∪ {z})) := by
  obtain ⟨hzS, x, hx, rfl⟩ := hz
  have hcl : (x : E) ∈ closure ((S ∩ setBoundary A) \ {(x : E)}) := by
    refine closure_mono ?_ (_root_.mem_closure_image (f := (Subtype.val : A → E)) (x := x)
      continuous_subtype_val.continuousAt (Pattern.mem_closure_rim_diff hp ⟨hzS, hx⟩))
    rintro _ ⟨w, ⟨⟨hwS, hwb⟩, hwx⟩, rfl⟩
    exact ⟨⟨hwS, w, hwb, rfl⟩, fun h => hwx (Subtype.ext h)⟩
  have hopen : IsOpen (F \ {(x : E)})ᶜ := hF.sdiff.isClosed.isOpen_compl
  refine closure_mono ?_ (hopen.inter_closure ⟨fun h => h.2 rfl, hcl⟩)
  rintro w ⟨hwF, hw, hwx⟩
  exact ⟨hw, fun h => h.elim (fun h => hwF ⟨h, hwx⟩) hwx⟩

variable {H : Set E}

/-- The traces below a component-wise family of levels with towers: one family of polyhedra and
one graph for all components. -/
theorem exists_below {C' L' P' : Set (E × ℝ)} (h : IsTowerLevel A' C' L' P')
    (hchild : ∀ x ∈ A', HasTowers (connectedComponentIn A' x) (connectedComponentIn A' x ∩ C')
      (connectedComponentIn A' x ∩ L') (connectedComponentIn A' x ∩ P')) :
    ∃ (ℬ : Set (Set (E × ℝ))) (G₁ : Set (E × ℝ)), ℬ.Finite ∧
      (∀ B ∈ ℬ, IsCompactPolyhedron B ∧ B ⊆ A') ∧ IsPolyhedralGraph G₁ ∧
      G₁ ⊆ setBoundary A' ∧ (∀ z ∈ G₁, z ∈ closure (G₁ \ (P' ∪ {z}))) ∧
      G₁ ∩ C' ∩ outerBoundary A' C' ⊆ L' ∧
      ∀ K' : SimplicialComplex ℝ (E × ℝ), K'.faces.Finite → K'.space = A' →
        (∀ B ∈ ℬ, IsFullIn K' B) → ∀ G, IsEdgeUnion K' G → G₁ ⊆ G → G ⊆ setBoundary A' →
          G ∩ C' ⊆ G₁ ∪ L' →
          ∀ Ω, Pattern.IsOrientedBy K' Ω → ∀ x : K'.space,
            Pattern.HasCutTower (connectedComponent x)
              ((Pattern.complexMarking K' C' L' G (Pattern.boundaryLeft K' Ω)).restrict
                (connectedComponent x)) := by
  classical
  have hA : IsClosed A' := (GluingSpines.isCompact_of_isCompactPolyhedron
    h.isCompactPolyhedron).isClosed
  have : CompactSpace A' := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron)
  have := h.isManifold.toOther.locallyPathConnectedSpace
  have : Finite (ConnectedComponents A') := finite_of_compact_of_discrete
  set 𝒰 : Set (Set (E × ℝ)) := (connectedComponentIn A') '' A'
  have h𝒰 : 𝒰.Finite := by
    refine (finite_range fun c : ConnectedComponents A' =>
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
    dsimp only
    rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hx]
  have hclopen : ∀ U ∈ 𝒰, IsClopen (Subtype.val ⁻¹' U : Set A') ∧ U ⊆ A' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, connectedComponentIn_subset _ _⟩
    rw [connectedComponentIn_eq_image hx, preimage_image_eq _ Subtype.val_injective]
    exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hcomp : ∀ U ∈ 𝒰, HasTowers U (U ∩ C') (U ∩ L') (U ∩ P') := by
    rintro _ ⟨x, hx, rfl⟩
    exact hchild x hx
  choose ℬ G hℬ hℬU hG hGb hGacc hGfr hstep using hcomp
  refine ⟨⋃ U, ⋃ hU : U ∈ 𝒰, ℬ U hU, ⋃ U, ⋃ hU : U ∈ 𝒰, G U hU,
    h𝒰.biUnion' fun U hU => hℬ U hU, fun B hB => ?_, ?_, ?_, fun z hz => ?_, fun z hz => ?_,
    fun K' hK' hsp hfull T hT hGT hTb hTC Ω hΩ x => ?_⟩
  · obtain ⟨U, hU, hB⟩ := mem_iUnion₂.1 hB
    exact ⟨(hℬU U hU B hB).1, (hℬU U hU B hB).2.trans (hclopen U hU).2⟩
  · have := isPolyhedralGraph_biUnion (f := fun U => if hU : U ∈ 𝒰 then G U hU else ∅) h𝒰
      fun U hU => by simpa [hU] using hG U hU
    convert this using 1
    exact iUnion₂_congr fun U hU => by simp [hU]
  · refine iUnion₂_subset fun U hU => (hGb U hU).trans ?_
    rw [setBoundary_of_isClopen (hclopen U hU).1 (hclopen U hU).2]
    exact inter_subset_right
  · obtain ⟨U, hU, hz⟩ := mem_iUnion₂.1 hz
    refine closure_mono ?_ (hGacc U hU z hz)
    rintro w ⟨hw, hwn⟩
    have hwU : w ∈ U := setBoundary_subset U (hGb U hU hw)
    exact ⟨mem_iUnion₂.2 ⟨U, hU, hw⟩, fun h => hwn (h.imp_left fun h => ⟨hwU, h⟩)⟩
  · obtain ⟨⟨hz, hzC⟩, hzo⟩ := hz
    obtain ⟨U, hU, hz⟩ := mem_iUnion₂.1 hz
    have hzU : z ∈ U := setBoundary_subset U (hGb U hU hz)
    refine (hGfr U hU ⟨⟨hz, hzU, hzC⟩, ?_⟩).2
    rw [outerBoundary_inter (hclopen U hU).1 (hclopen U hU).2 hA]
    exact ⟨hzU, hzo⟩
  · subst hsp
    obtain ⟨K, hK, hKsub, hKsp, hmem, hKfull, hKedge, hKbd, htower⟩ :=
      Pattern.exists_componentComplex hK' x
    refine htower C' L' T _ ?_
    set U := connectedComponentIn K'.space (x : E × ℝ)
    have hU : U ∈ 𝒰 := ⟨x, x.2, rfl⟩
    suffices hgoal : Pattern.HasCutTower K.space
        (Pattern.complexMarking K (U ∩ C') (U ∩ L') (U ∩ T) (Pattern.boundaryLeft K Ω)) by
      have hleft : {σ : (unitInterval → K.space) × (unitInterval → K.space) |
            (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈ Pattern.boundaryLeft K Ω} =
          {σ | (Subtype.val ∘ σ.1, Subtype.val ∘ σ.2) ∈ Pattern.boundaryLeft K' Ω} :=
        Set.ext fun σ => Pattern.mem_boundaryLeft_subcomplex_iff hKsub hmem Ω (σ.1 _).2
      rw [← hKsp] at hgoal
      simp only [Pattern.complexMarking, hleft] at hgoal
      exact hgoal
    refine hstep U hU K hK hKsp (fun B hB => ?_) _ (hKsp ▸ hKedge T hT) (fun z hz => ?_)
      (fun z hz => ?_) (fun z hz => ?_) Ω (hΩ.mono hK' hKsub)
    · have := hKfull B (hfull B (mem_iUnion₂.2 ⟨U, hU, hB⟩))
      rwa [hKsp, inter_eq_right.2 (hℬU U hU B hB).2] at this
    · exact ⟨setBoundary_subset U (hGb U hU hz), hGT (mem_iUnion₂.2 ⟨U, hU, hz⟩)⟩
    · rw [setBoundary_of_isClopen (hclopen U hU).1 (hclopen U hU).2]
      exact ⟨hz.1, hTb hz.2⟩
    · obtain ⟨⟨hzU, hz⟩, -, hzC⟩ := hz
      rcases hTC ⟨hz, hzC⟩ with h | h
      · obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 h
        have hzV' : z ∈ V := setBoundary_subset V (hGb V hV hzV)
        obtain ⟨y, hy, rfl⟩ := hV
        have heq : connectedComponentIn K'.space y = U :=
          (connectedComponentIn_eq hzV').trans (connectedComponentIn_eq hzU).symm
        clear_value U
        subst heq
        exact .inl hzV
      · exact .inr ⟨hzU, h⟩

/-- The traces above a cut: those below carried down off the surface and the rim, and the traces
below come back from them. -/
theorem exists_above (h : IsTowerLevel A C L P) (hb : IsPolyhedralBand A S H)
    (ht : IsTransverseBand S H P) (hrimL : S ∩ C ∩ outerBoundary A C ⊆ L)
    (hA' : IsBandCut A S A') {G₁ : Set (E × ℝ)} (hG : IsPolyhedralGraph G₁)
    (hGb : G₁ ⊆ setBoundary A')
    (hGacc : ∀ z ∈ G₁, z ∈ closure (G₁ \ (A' ∩ Prod.fst ⁻¹' (P ∪ S ∩ setBoundary A) ∪ {z})))
    (hGfr : G₁ ∩ (A' ∩ Prod.fst ⁻¹' C) ∩ outerBoundary A' (A' ∩ Prod.fst ⁻¹' C) ⊆
      A' ∩ Prod.fst ⁻¹' newSides C L S) :
    ∃ G₀ : Set E, IsPolyhedralGraph G₀ ∧ G₀ ⊆ setBoundary A ∧
      (∀ z ∈ G₀, z ∈ closure (G₀ \ (P ∪ {z}))) ∧ G₀ ∩ C ∩ outerBoundary A C ⊆ L ∧
      S ∩ setBoundary A ⊆ G₀ ∧ Prod.fst '' G₁ \ (S ∪ P) ⊆ G₀ ∧
      G₀ ⊆ Prod.fst '' G₁ ∪ S := by
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hSc : IsClosed S :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hb.surface_isCompactPolyhedron).isClosed
  have hPc : IsClosed P := (GluingSpines.isCompact_of_isCompactPolyhedron h.graph.1).isClosed
  have hbd : IsClosed (setBoundary A) := (GluingSpines.isCompact_of_isCompactPolyhedron
    (CommonTriangulation.isCompactPolyhedron_boundary h.isCompactPolyhedron h.isManifold)).isClosed
  obtain ⟨hR, 𝒯, h𝒯, h2, hR𝒯⟩ := exists_rim_graph h.isCompactPolyhedron
    hb.surface_isCompactPolyhedron hSA h.isManifold hb.witness.1
  have hRg : IsPolyhedralGraph (S ∩ setBoundary A) := ⟨hR, 𝒯, h𝒯, h2, hR𝒯.subset⟩
  set X := Prod.fst '' G₁
  have hX : IsPolyhedralGraph X :=
    hG.image hA'.isCompactPolyhedron (hGb.trans (setBoundary_subset _))
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)
  have hXc : IsClosed X := (GluingSpines.isCompact_of_isCompactPolyhedron hX.1).isClosed
  have hZ : IsPolyhedralGraph (closure (X \ (S ∪ P))) := by
    refine hX.mono ?_ (closure_minimal sdiff_subset hXc)
    rw [show X \ (S ∪ P) = X \ (X ∩ (S ∪ P)) from (sdiff_self_inter).symm]
    exact CommonTriangulation.isCompactPolyhedron_closure_diff hX.1
      (CommonTriangulation.isCompactPolyhedron_inter hX.1
        (GluingSpines.isCompactPolyhedron_union hb.surface_isCompactPolyhedron h.graph.1))
      inter_subset_left
  have hXb : X \ (S ∪ P) ⊆ setBoundary A := by
    rintro _ ⟨⟨y, hy, rfl⟩, hyn⟩
    exact ((hA'.mem_setBoundary_iff (setBoundary_subset _ (hGb hy))).1 (hGb hy)).resolve_right
      fun hs => hyn (.inl hs)
  refine ⟨closure (X \ (S ∪ P)) ∪ S ∩ setBoundary A, hZ.union hRg,
    union_subset (closure_minimal hXb hbd) inter_subset_right, fun z hz => ?_, ?_,
    subset_union_right, subset_closure.trans subset_union_left,
    union_subset ((closure_minimal sdiff_subset hXc).trans subset_union_left)
      (inter_subset_left.trans subset_union_right)⟩
  · rcases hz with hz | hz
    · by_cases hzX : z ∈ X \ (S ∪ P)
      · obtain ⟨⟨y, hy, rfl⟩, hyn⟩ := hzX
        have hopen : IsOpen (Prod.fst ⁻¹' (S ∪ P)ᶜ : Set (E × ℝ)) :=
          (hSc.union hPc).isOpen_compl.preimage continuous_fst
        refine closure_mono ?_ (_root_.mem_closure_image continuous_fst.continuousAt
          (hopen.inter_closure ⟨hyn, hGacc y hy⟩))
        rintro _ ⟨w, ⟨hwn, hw, hwy⟩, rfl⟩
        refine ⟨.inl (subset_closure ⟨mem_image_of_mem _ hw, hwn⟩), ?_⟩
        rintro (hwP | hwz)
        · exact hwn (.inr hwP)
        · exact hwy (.inr (hA'.eq_of_fst_eq (setBoundary_subset _ (hGb hw))
            (setBoundary_subset _ (hGb hy)) (fun hs => hwn (.inl hs)) hwz))
      · refine closure_mono (fun w hw => ?_) hz
        exact ⟨.inl (subset_closure hw), fun h => h.elim (fun hp => hw.2 (.inr hp))
          fun hwz => hzX (mem_singleton_iff.1 hwz ▸ hw)⟩
    · refine closure_mono ?_ (mem_closure_rim_diff_finite hb.witness.1 hz ht.1)
      rintro w ⟨hw, hwn⟩
      exact ⟨.inr hw, fun h => hwn (h.imp_left fun hp => ⟨hp, hw.1⟩)⟩
  · rintro z ⟨⟨hz | hz, hzC⟩, hzo⟩
    swap
    · exact hrimL ⟨⟨hz.1, hzC⟩, hzo⟩
    by_cases hzS : z ∈ S
    · exact hrimL ⟨⟨hzS, hzC⟩, hzo⟩
    obtain ⟨y, hy, rfl⟩ := closure_minimal sdiff_subset hXc hz
    have hyA := setBoundary_subset _ (hGb hy)
    have hmem := hGfr ⟨⟨hy, hyA, hzC⟩,
      hA'.mem_outerBoundary h.cusp_subset hSc hb.witness.1 hyA (.inr hzo)⟩
    exact hmem.2.resolve_right fun hn => hzS hn.1.1

/-- The new traces on the surface contain the traces below on the copies and lie over them. -/
theorem exists_edges (hA' : IsBandCut A S A') (hbd : IsClosed (setBoundary A))
    {G₁ : Set (E × ℝ)} (hG : IsPolyhedralGraph G₁) (hGb : G₁ ⊆ setBoundary A')
    {P' : Set (E × ℝ)} (hGacc : ∀ z ∈ G₁, z ∈ closure (G₁ \ (P' ∪ {z})))
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hX : IsFullIn K (Prod.fst '' G₁ ∩ S))
    (hS : IsFullIn K S) :
    ∃ T : Set (Finset E), (∀ t ∈ T, t ∈ K.faces ∧ t.card = 2 ∧ convexHull ℝ (t : Set E) ⊆ S ∧
        ¬ convexHull ℝ (t : Set E) ⊆ setBoundary A) ∧
      (∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ Prod.fst '' G₁) ∧
      ∀ y ∈ G₁, y.1 ∈ S → y.1 ∉ setBoundary A →
        y.1 ∈ ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
  classical
  have hA'c := GluingSpines.isCompact_of_isCompactPolyhedron hA'.isCompactPolyhedron
  have hGA : G₁ ⊆ A' := hGb.trans (setBoundary_subset _)
  refine ⟨{t | t ∈ K.faces ∧ t.card = 2 ∧ (t : Set E) ⊆ Prod.fst '' G₁ ∩ S ∧
      ¬ convexHull ℝ (t : Set E) ⊆ setBoundary A},
    fun t ⟨ht, h2, hts, hb⟩ => ⟨ht, h2,
      hS.convexHull_subset ht (hts.trans inter_subset_right), hb⟩,
    fun t ⟨ht, _, hts, _⟩ => (hX.convexHull_subset ht hts).trans inter_subset_left,
    fun y hy hyS hyb => ?_⟩
  -- near `y` the graph lies over the surface, on one copy
  set r := y.2
  have hop : IsOpen (Prod.fst ⁻¹' (setBoundary A)ᶜ : Set (E × ℝ)) :=
    hbd.isOpen_compl.preimage continuous_fst
  have hcl : y.1 ∈ closure ((Prod.fst '' G₁ ∩ S) \ {y.1}) := by
    have h1 := (hop.inter (show IsOpen {z : E × ℝ | |z.2 - r| < 1} from ?_)).inter_closure
      ⟨⟨hyb, by simp [r]⟩, hGacc y hy⟩
    · refine closure_mono ?_ (_root_.mem_closure_image continuous_fst.continuousAt h1)
      rintro _ ⟨w, ⟨⟨hwb, hwr⟩, hw, hwy⟩, rfl⟩
      have hwS : w.1 ∈ S :=
        ((hA'.mem_setBoundary_iff (hGA hw)).1 (hGb hw)).resolve_left hwb
      refine ⟨⟨mem_image_of_mem _ hw, hwS⟩, fun he => hwy (.inr (Prod.ext he ?_))⟩
      have hwr' : |w.2 - r| < 1 := hwr
      rcases hA'.snd_eq (hGA hw) hwS with e1 | e1 <;>
        rcases hA'.snd_eq (hGA hy) hyS with e2 | e2 <;>
        first
        | exact e1.trans e2.symm
        | (simp only [r, e1, e2] at hwr'; norm_num at hwr')
    · exact isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const
  set M := ⋃ s ∈ {s ∈ K.faces | (s : Set E) ⊆ Prod.fst '' G₁ ∩ S ∧ s.card ≠ 1},
    convexHull ℝ (s : Set E)
  have hM : IsClosed M := (hK.sep _).isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have hV : {v : E | {v} ∈ K.faces}.Finite := finite_singleton_faces hK
  have hyM : y.1 ∈ M := by
    have hop' : IsOpen ({v : E | {v} ∈ K.faces} \ {y.1})ᶜ := hV.sdiff.isClosed.isOpen_compl
    refine closure_minimal ?_ hM (hop'.inter_closure ⟨fun h => h.2 rfl, hcl⟩)
    rintro w ⟨hwV, hw, hwy⟩
    obtain ⟨s, hs, hsX, hws⟩ := hX.exists_face hw
    refine mem_biUnion (x := s) ⟨hs, hsX, fun h1 => ?_⟩ hws
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hws
    exact hwV ⟨hws ▸ hs, hwy⟩
  obtain ⟨s, ⟨hs, hsX, hs1⟩, hys⟩ := mem_iUnion₂.1 hyM
  have hgr : IsPolyhedralGraph (Prod.fst '' G₁) :=
    hG.image hA'.isCompactPolyhedron hGA (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)
  obtain ⟨-, 𝒯, h𝒯, h2, hsub⟩ := hgr
  have hle : s.card ≤ 2 := card_le_two_of_subset_segments (K.indep hs) h𝒯 h2
    (((hX.convexHull_subset hs hsX).trans inter_subset_left).trans hsub)
  have hpos := (K.nonempty_of_mem_faces hs).card_pos
  exact mem_biUnion (x := s) ⟨hs, by omega, hsX, fun hb => hyb (hb hys)⟩ hys

/-- **One level.** A level cut normally along a transverse band has towers, if the components of
what is left have. -/
theorem hasTowers_of_cut (h : IsTowerLevel A C L P) (hor : Canon.IsOrientableManifold 3 A)
    (hirr : IsIrreducible A) (hconn : IsConnected A) (hb : IsPolyhedralBand A S H)
    (hmeet : (S ∩ setBoundary A).Nonempty) (ht : IsTransverseBand S H P)
    (hn : IsNormalCut A C L S) (hA' : IsBandCut A S A')
    (hchild : ∀ x ∈ A', HasTowers (connectedComponentIn A' x)
      (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' C))
      (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' newSides C L S))
      (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' (P ∪ S ∩ setBoundary A)))) :
    HasTowers A C L P := by
  classical
  have h' := isTowerLevel_cut h hb hA'
  obtain ⟨ℬ₁, G₁, hℬ₁, hℬ₁A, hG₁, hG₁b, hG₁acc, hG₁fr, hbelow⟩ := exists_below h' hchild
  obtain ⟨G₀, hG₀, hG₀b, hG₀acc, hG₀fr, hRG₀, hXG₀, hG₀X⟩ :=
    exists_above h hb ht hn.rim_frontier hA' hG₁ hG₁b hG₁acc hG₁fr
  have hSp := hb.surface_isCompactPolyhedron
  have hSc : IsClosed S := (GluingSpines.isCompact_of_isCompactPolyhedron hSp).isClosed
  have hbp := CommonTriangulation.isCompactPolyhedron_boundary h.isCompactPolyhedron h.isManifold
  have hbc : IsClosed (setBoundary A) :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hbp).isClosed
  -- the copies of the surface
  have hpre := hA'.preimage_polyhedron S hSp
  have hcopy : ∀ r : ℝ, r = 0 ∨ r = 1 →
      IsCompactPolyhedron (A' ∩ {z | z.1 ∈ S ∧ z.2 = r}) := fun r hr => by
    have hcl : IsClopen (Subtype.val ⁻¹' {z | z.2 = r} : Set ↥(A' ∩ Prod.fst ⁻¹' S)) := by
      refine ⟨(isClosed_eq continuous_snd continuous_const).preimage continuous_subtype_val, ?_⟩
      have heq : (Subtype.val ⁻¹' {z | z.2 = r} : Set ↥(A' ∩ Prod.fst ⁻¹' S)) =
          Subtype.val ⁻¹' {z : E × ℝ | |z.2 - r| < 1} := by
        ext ⟨z, hz, hzS⟩
        refine ⟨fun hzr => by simp [show z.2 = r from hzr], fun hzr => ?_⟩
        have hzr' : |z.2 - r| < 1 := hzr
        show z.2 = r
        rcases hA'.snd_eq hz hzS with e | e <;> rcases hr with rfl | rfl <;>
          first
          | exact e
          | (rw [e] at hzr'; norm_num at hzr')
      rw [heq]
      exact (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const).preimage
        continuous_subtype_val
    convert isCompactPolyhedron_of_isClopen hpre hcl using 1
    rw [Subtype.image_preimage_coe]
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩, fun hz => ⟨hz.1.1, hz.1.2, hz.2⟩⟩
  obtain ⟨K₀, hK₀, hK₀sp, hfull₀⟩ : ∃ K₀ : SimplicialComplex ℝ (E × ℝ), K₀.faces.Finite ∧
      K₀.space = A' ∧ ∀ B ∈ ℬ₁ ∪ {A' ∩ {z | z.1 ∈ S ∧ z.2 = 0}, A' ∩ {z | z.1 ∈ S ∧ z.2 = 1}},
        IsFullIn K₀ B := by
    set ℬ := ℬ₁ ∪ {A' ∩ {z | z.1 ∈ S ∧ z.2 = 0}, A' ∩ {z | z.1 ∈ S ∧ z.2 = 1}}
    have : Finite ℬ := (hℬ₁.union (toFinite _)).to_subtype
    obtain ⟨K₀, h₁, h₂, h₃⟩ := CommonTriangulation.exists_triangulation hA'.isCompactPolyhedron
      (B := fun B : ℬ => (B : Set (E × ℝ)))
      (fun B => by
        rcases B.2 with hB | hB | hB
        · exact (hℬ₁A _ hB).1
        · exact hB ▸ hcopy 0 (.inl rfl)
        · exact mem_singleton_iff.1 hB ▸ hcopy 1 (.inr rfl))
      (fun B => by
        rcases B.2 with hB | hB | hB
        · exact (hℬ₁A _ hB).2
        · exact hB ▸ inter_subset_left
        · exact mem_singleton_iff.1 hB ▸ inter_subset_left)
    exact ⟨K₀, h₁, h₂, fun B hB => h₃ ⟨B, hB⟩⟩
  let π : E × ℝ →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ
  obtain ⟨V, hV, hVS, hVhyp⟩ := hn.hyperbolic
  set ℬ₀ : Set (Set E) := {S, C, L, setBoundary A, Prod.fst '' G₁ ∩ S} ∪
    (fun σ : Finset (E × ℝ) => π '' convexHull ℝ (σ : Set (E × ℝ))) '' K₀.faces ∪
    (fun v : E => ({v} : Set E)) '' V
  have hG₁A : G₁ ⊆ A' := hG₁b.trans (setBoundary_subset _)
  refine ⟨ℬ₀, G₀, ((toFinite _).union (hK₀.image _)).union (hV.image _), ?_, hG₀, hG₀b, hG₀acc,
    hG₀fr,
    fun K hK hKA hfull G hG hG₀G hGb hGC Ω hΩ => ?_⟩
  · rintro B (((rfl | rfl | rfl | rfl | rfl) | ⟨σ, hσ, rfl⟩) | ⟨v, hv, rfl⟩)
    · exact ⟨hSp, hA'.surface_subset⟩
    · exact ⟨h.cusp, h.cusp_subset.trans (setBoundary_subset _)⟩
    · exact ⟨h.sides, h.sides_subset.trans (h.cusp_subset.trans (setBoundary_subset _))⟩
    · exact ⟨hbp, setBoundary_subset _⟩
    · exact ⟨CommonTriangulation.isCompactPolyhedron_inter
        (hG₁.image hA'.isCompactPolyhedron hG₁A (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)).1 hSp,
        inter_subset_right.trans hA'.surface_subset⟩
    · refine ⟨?_, ?_⟩
      · show IsCompactPolyhedron (π '' convexHull ℝ (σ : Set (E × ℝ)))
        rw [π.image_convexHull]
        exact GluingSpines.isCompactPolyhedron_convexHull (σ.finite_toSet.image _)
      · rintro _ ⟨z, hz, rfl⟩
        exact hA'.mapsTo (hK₀sp ▸ K₀.convexHull_subset_space hσ hz)
    · refine ⟨?_, singleton_subset_iff.2 (hA'.surface_subset (hVS hv).1)⟩
      show IsCompactPolyhedron ({v} : Set E)
      rw [← convexHull_singleton (𝕜 := ℝ) v]
      exact GluingSpines.isCompactPolyhedron_convexHull (finite_singleton v)
  subst hKA
  have hSf : IsFullIn K S := hfull S (.inl (.inl (.inl rfl)))
  have hCf : IsFullIn K C := hfull C (.inl (.inl (.inr (.inl rfl))))
  have hLf : IsFullIn K L := hfull L (.inl (.inl (.inr (.inr (.inl rfl)))))
  have hbdf : IsFullIn K (spaceBoundary K) :=
    hfull (setBoundary K.space) (.inl (.inl (.inr (.inr (.inr (.inl rfl))))))
  have hXf : IsFullIn K (Prod.fst '' G₁ ∩ S) :=
    hfull _ (.inl (.inl (.inr (.inr (.inr (.inr rfl))))))
  obtain ⟨K', hK', hK'sp, hinj, -, hface, hkeep⟩ := exists_linearPullback (q := π) hK hK₀
    (fun σ hσ => hA'.injOn _ (hK₀sp ▸ K₀.convexHull_subset_space hσ) (convex_convexHull ℝ _))
    (fun σ hσ => hfull _ (.inl (.inr ⟨σ, hσ, rfl⟩)))
  rw [hK₀sp] at hK'sp
  subst hK'sp
  set Ac := K'.space ∩ {z : E × ℝ | z.1 ∈ S ∧ z.2 = 0}
  set Bc := K'.space ∩ {z : E × ℝ | z.1 ∈ S ∧ z.2 = 1}
  have hval : ∀ r : ℝ, (Subtype.val ⁻¹' (K'.space ∩ {z : E × ℝ | z.1 ∈ S ∧ z.2 = r}) :
      Set K'.space) = {p | p.1.1 ∈ S ∧ p.1.2 = r} := fun r => by
    ext p
    exact ⟨fun hp => hp.2, fun hp => ⟨p.2, hp⟩⟩
  have hq : IsSimplicialSplitting K K' π S Ac Bc :=
    { finite_faces := hK'
      injOn := hinj
      exists_face := hface
      mapsTo := hA'.mapsTo
      subset_space := hA'.surface_subset
      left_subset := inter_subset_left
      right_subset := inter_subset_left
      isSplitting := (hval 0).symm ▸ (hval 1).symm ▸ hA'.isSplitting
      isFullIn_surface := hSf
      isFullIn_left := (hkeep _ (hfull₀ _ (.inr (.inl rfl)))).1
      isFullIn_right := (hkeep _ (hfull₀ _ (.inr (.inr rfl)))).1 }
  -- the surface
  have : CompactSpace K.space := compactSpace_space hK
  have : CompactSpace K'.space := compactSpace_space hK'
  have : ConnectedSpace K.space := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨c, hc, hc0, -⟩ := hb.exists_collar
  let D : Canon.TwoSidedCut K.space :=
    ⟨Subtype.val ⁻¹' S, c, (hSc.preimage continuous_subtype_val).isCompact, hc, hc0⟩
  have hSconn : IsConnected (Subtype.val ⁻¹' S : Set K.space) := by
    obtain ⟨z, hz⟩ := hb.isConnected.nonempty
    refine ⟨⟨⟨z, hA'.surface_subset hz⟩, hz⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hA'.surface_subset]
    exact hb.isConnected.isPreconnected
  have hmeets : ∀ x ∈ D.surface,
      (connectedComponentIn D.surface x ∩ boundary 3 K.space).Nonempty := fun x hx => by
    obtain ⟨_, hzS, z, hz, rfl⟩ := hmeet
    rw [(show IsPreconnected D.surface from hSconn.isPreconnected).connectedComponentIn hx]
    exact ⟨z, hzS, hz⟩
  have hrim : S ∩ spaceBoundary K ⊆ G := hRG₀.trans hG₀G
  have hLe : IsEdgeUnion K L := (h.graph.mono h.sides h.sides_subset_graph).isEdgeUnion hLf
  obtain ⟨T, hT, hTX, hTcover⟩ := exists_edges hA' hbc hG₁ hG₁b hG₁acc hK hXf hSf
  set G' := Pattern.cutTraces K' π S G T
  set L' := Pattern.cutSides K' π S C L
  set C' := K'.space ∩ π ⁻¹' C
  have hG'c : ∀ y ∈ closure (K'.space ∩ π ⁻¹' (G \ S)), π y ∈ G ∧ y ∈ K'.space := fun y hy =>
    closure_minimal (fun z hz => show π z ∈ G ∧ z ∈ K'.space from ⟨hz.2.1, hz.1⟩)
      (((hG.isCompact hK).isClosed.preimage continuous_fst).inter
        (GluingSpines.isCompact_of_isCompactPolyhedron hA'.isCompactPolyhedron).isClosed) hy
  -- the traces below are traces
  have hlow : G₁ ⊆ G' := by
    have hclosed : IsClosed G' := by
      refine isClosed_closure.union (IsClosed.inter
        (GluingSpines.isCompact_of_isCompactPolyhedron hA'.isCompactPolyhedron).isClosed ?_)
      exact ((hK.subset fun t ht => (hT t ht).1).isClosed_biUnion fun t _ =>
        t.finite_toSet.isClosed_convexHull ℝ).preimage continuous_fst
    intro y hy
    refine closure_minimal (fun z hz => ?_) hclosed (hG₁acc y hy)
    have hzA := hG₁A hz.1
    have hzP : z.1 ∉ P ∪ S ∩ setBoundary K.space := fun hp => hz.2 (.inl ⟨hzA, hp⟩)
    by_cases hzS : z.1 ∈ S
    · exact .inr ⟨hzA, hTcover z hz.1 hzS fun hb => hzP (.inr ⟨hzS, hb⟩)⟩
    · exact .inl (subset_closure ⟨hzA, hG₀G (hXG₀ ⟨mem_image_of_mem _ hz.1,
        fun hs => hs.elim hzS fun hp => hzP (.inl hp)⟩), hzS⟩)
  -- in the cusp part nothing is added but points of the sides
  have hcusp : G' ∩ C' ⊆ G₁ ∪ L' := by
    rintro y ⟨hy, hyA, hyC⟩
    by_cases hnew : y.1 ∈ newSides C L S
    · exact .inr ⟨hyA, hnew⟩
    rcases hy with hy | ⟨-, hyT⟩
    swap
    · obtain ⟨t, htT, hyt⟩ := mem_iUnion₂.1 hyT
      obtain ⟨z, hz, hzy⟩ := hTX t htT hyt
      have hzy' : z.1 = y.1 := hzy
      have hmem := hG₁fr ⟨⟨hz, hG₁A hz, show z.1 ∈ C from hzy' ▸ hyC⟩,
        hA'.mem_outerBoundary h.cusp_subset hSc hb.witness.1 (hG₁A hz)
          (.inl (hzy' ▸ (hT t htT).2.2.1 hyt))⟩
      exact absurd (hzy' ▸ hmem.2) hnew
    have hdown : ∀ w ∈ K'.space, w.1 ∈ G₀ → w.1 ∉ S → w ∈ G₁ := by
      intro w hwA hwG hwS
      obtain ⟨z, hz, hzw⟩ := (hG₀X hwG).resolve_right hwS
      rwa [hA'.eq_of_fst_eq hwA (hG₁A hz) hwS hzw.symm]
    by_cases hyS : y.1 ∈ S
    swap
    · exact .inl (hdown y hyA ((hGC ⟨(hG'c y hy).1, hyC⟩).resolve_right
        fun hl => hnew (.inl hl)) hyS)
    · -- near `y` the boundary lies in the cusp part away from the sides
      left
      have hyo : y.1 ∉ outerBoundary K.space C := fun ho =>
        hnew (.inl (hn.rim_frontier ⟨⟨hyS, hyC⟩, ho⟩))
      have hop : IsOpen (Prod.fst ⁻¹' (outerBoundary K.space C ∪ L)ᶜ : Set (E × ℝ)) :=
        ((isClosed_closure.union (GluingSpines.isCompact_of_isCompactPolyhedron
          h.sides).isClosed).isOpen_compl).preimage continuous_fst
      refine closure_minimal ?_
        (GluingSpines.isCompact_of_isCompactPolyhedron hG₁.1).isClosed
        (hop.inter_closure ⟨fun hn' => hn'.elim hyo fun hl => hnew (.inl hl), hy⟩)
      rintro w ⟨hwo, hwA, hwG, hwS⟩
      have hwC : w.1 ∈ C := by
        by_contra hwC
        exact hwo (.inl (subset_closure ⟨hGb hwG, hwC⟩))
      exact hdown w hwA ((hGC ⟨hwG, hwC⟩).resolve_right fun hl => hwo (.inr hl)) hwS
  have hfront : ∀ y ∈ G', π y ∈ S ∩ C →
      y ∈ L' ∨ π y ∈ closure (spaceBoundary K \ C) := by
    intro y hy hyq
    have hyA : y ∈ K'.space := hy.elim (fun h' => (hG'c y h').2) fun h' => h'.1
    rcases hcusp ⟨hy, hyA, hyq.2⟩ with h1 | h1
    · exact .inl (hG₁fr ⟨⟨h1, hyA, hyq.2⟩,
        hA'.mem_outerBoundary h.cusp_subset hSc hb.witness.1 hyA (.inl hyq.1)⟩)
    · exact .inl h1
  have hcut := Pattern.exists_cut (T := T) hK hbdf hA'.isManifold hq D rfl hb.witness
    (NormalSurfaces.Haken.Hierarchy.isPi1Injective_of_isWitness h.isManifold hb.witness) hmeets
    (GluingSpines.isCompact_of_isCompactPolyhedron h.cusp) h.cusp_subset hG hGb hrim
    (GluingSpines.isCompact_of_isCompactPolyhedron h.sides).isClosed
    (Pattern.locallyConnectedSpace_sides hK hLe) h.sides_subset
    (Pattern.locallyConnectedSpace_patterned hK hbdf hCf)
    (fun _ hx => hn.rim_frontier
      ⟨hx.1, map_mem_closure continuous_subtype_val hx.2 fun _ hy => ⟨⟨_, hy.1, rfl⟩, hy.2⟩⟩)
    hT
    (left := Pattern.boundaryLeft K Ω)
    (left' := Pattern.boundaryLeft K' fun a b c d => Ω (π a) (π b) (π c) (π d))
    (fun α γ hα hγ hAB _ => Pattern.boundaryLeft_pullback_iff hq Ω hα hγ hAB)
    (fun ι _ p L e hinj hp hfaces heq R T' =>
      Pattern.isLeftRule_boundaryLeft hq hK hA'.isManifold (hΩ hK) e hinj hp hfaces heq R T')
    hn.once hn.span hn.rim_arc hn.crossing hn.outside_connected hn.cusp_sides hn.noAnnulus
    (Pattern.vertices_old_rim_of_frontier hq D rfl hrim hfront)
    (by
      have hsides : hq.mapsTo.restrict '' (Pattern.complexMarking K' C' L' G'
        (Pattern.boundaryLeft K' fun a b c d => Ω (π a) (π b) (π c) (π d))).sides =
          (Subtype.val ⁻¹' newSides C L S : Set K.space) := by
        refine Subset.antisymm ?_ fun x hx => ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact hz.2
        · obtain ⟨z, hz⟩ := hq.isSplitting.surjective x
          refine ⟨z, ⟨z.2, ?_⟩, hz⟩
          show π (z : E × ℝ) ∈ newSides C L S
          rw [show π (z : E × ℝ) = (x : E) from congrArg Subtype.val hz]
          exact hx
      rw [hsides]
      exact hn.strips)
    (by
      intro W _ p hp e he
      refine (hVhyp W p hp e he).imp id fun h3 =>
        h3.trans (encard_le_encard (inter_subset_inter_right _ (preimage_mono ?_)))
      intro x hx
      have hfv : IsFullIn K {(x : E)} := hfull _ (.inr ⟨_, hx, rfl⟩)
      obtain ⟨s, hs, hsx, -⟩ := hfv.exists_face (mem_singleton _)
      have hsing : s = {(x : E)} := Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨K.nonempty_of_mem_faces hs, fun z hz => hsx hz⟩
      have hxb : (x : E) ∈ spaceBoundary K := closure_minimal sdiff_subset hbc (hVS hx).2
      exact ⟨show (x : E) ∈ G ∧ {(x : E)} ∈ K.faces from
        ⟨hrim ⟨(hVS hx).1, hxb⟩, hsing ▸ hs⟩, Pattern.mem_patterned_of_mem_closure (hVS hx).2⟩)
    (by
      intro W _ p hp e v he hv hne
      refine (hn.noProduct W p hp e v he hv hne).imp_right fun ⟨w, hw, hwb, hwC⟩ => ?_
      have := h.isManifold.toOther.locallyPathConnectedSpace
      have : LocallyConnectedSpace W :=
        letI : ChartedSpace K.space W :=
          { atlas := univ
            chartAt := fun x => (hp.isCoveringMap.isLocalHomeomorph x).choose
            mem_chart_source := fun x => (hp.isCoveringMap.isLocalHomeomorph x).choose_spec.1
            chart_mem_atlas := fun _ => mem_univ _ }
        ChartedSpace.locallyConnectedSpace K.space W
      have hopenR : IsOpen (connectedComponentIn (p ⁻¹' D.surfaceᶜ) v) :=
        ((hSc.preimage continuous_subtype_val).isOpen_compl.preimage
          hp.isCoveringMap.continuous).connectedComponentIn
      have hopen : IsOpen (p '' connectedComponentIn (p ⁻¹' D.surfaceᶜ) v \
          Subtype.val ⁻¹' C) :=
        (hp.isCoveringMap.isOpenMap _ hopenR).sdiff
          ((GluingSpines.isCompact_of_isCompactPolyhedron h.cusp).isClosed.preimage
            continuous_subtype_val)
      obtain ⟨z, ⟨⟨u, hu, huz⟩, hzC⟩, hzb, hzG⟩ :=
        mem_closure_iff.1 (Pattern.boundary_subset_closure_diff hK hG hwb) _ hopen
          ⟨mem_image_of_mem p hw, hwC⟩
      refine ⟨u, subset_closure hu, ?_⟩
      rw [mem_preimage, huz]
      exact ⟨subset_closure ⟨hzb, hzC⟩, hzG⟩)
  obtain ⟨hG'e, hG'b, ⟨cut⟩⟩ := hcut
  have hlower := hbelow K' hK' rfl (fun B hB => (hkeep B (hfull₀ B (.inl hB))).1) G' hG'e hlow
    hG'b hcusp _ (hΩ.pullback hq hK hA'.isManifold)
  exact .cut h.isManifold hor hirr cut hlower

end Manifold3.Hyperbolisation

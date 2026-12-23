/-
Small homeomorphisms of finite simplicial complexes are homotopic to the identity.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Basic

/-!
# Small homeomorphisms of simplicial complexes

A homeomorphism of a finite simplicial complex that moves no point far from the faces around it and
fixes some vertices, no two of which are neighbours, is homotopic to the identity off these
vertices.

Points first move straight away from the vertex, then to a point of their face near their image,
then to their image, and at last the image of the first way is run back.

## Main results

* `PL.exists_homotopy`: the homotopy, which keeps a subcomplex if the homeomorphism does.
-/

open Set Topology Geometry ContinuousMap
open scoped unitInterval

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {M : Set E} {W : Set (Finset E)}

/-- The vertices of a face are extreme points of it. -/
theorem mem_extremePoints_of_mem_face {s : Finset E} (hs : s ∈ K.faces) {m : E} (hm : m ∈ s) :
    m ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ := by
  classical
  by_contra h
  have hsub : (convexHull ℝ (s : Set E)).extremePoints ℝ ⊆ (s.erase m : Finset E) := fun x hx =>
    Finset.mem_erase.2 ⟨fun hxm => h (hxm ▸ hx), extremePoints_convexHull_subset hx⟩
  have hm' : m ∈ convexHull ℝ ((s.erase m : Finset E) : Set E) :=
    closure_minimal (convexHull_mono hsub) ((s.erase m).finite_toSet.isClosed_convexHull ℝ)
      ((closure_convexHull_extremePoints (s.finite_toSet.isCompact_convexHull ℝ)
        (convex_convexHull ℝ _)).symm ▸ subset_convexHull ℝ _ hm)
  have he := K.down_closed hs (s.erase_subset m)
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨m, hm'⟩))
  exact s.notMem_erase m ((SimplicialComplex.vertex_mem_convexHull_iff
    (K.down_closed hs (Finset.singleton_subset_iff.2 hm) (Finset.singleton_nonempty m)) he).1 hm')

/-- A segment in a face meets a vertex in its ends only. -/
theorem notMem_of_mem_segment (hMK : M ⊆ K.vertices) {s : Finset E} (hs : s ∈ K.faces)
    {a b x : E} (ha : a ∈ convexHull ℝ (s : Set E)) (hb : b ∈ convexHull ℝ (s : Set E))
    (haM : a ∉ M) (hbM : b ∉ M) (hx : x ∈ segment ℝ a b) : x ∉ M := by
  intro hxM
  have hxs := (SimplicialComplex.vertex_mem_convexHull_iff (hMK hxM) hs).1
    ((convex_convexHull ℝ _).segment_subset ha hb hx)
  rcases (mem_extremePoints_iff_forall_segment.1 (mem_extremePoints_of_mem_face hs hxs)).2 a ha b hb
    hx with rfl | rfl
  exacts [haM hxM, hbM hxM]

/-- A finite complex has continuous weights at its vertices: those of a point of a face add up to
one over this face and vanish elsewhere, and are positive over one of the faces. -/
theorem exists_weights (hK : K.faces.Finite) : ∃ β : E → K.space → ℝ,
    (∀ v, Continuous (β v)) ∧ (∀ v x, 0 ≤ β v x) ∧
      (∀ s ∈ K.faces, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) →
        (∀ v ∉ s, β v x = 0) ∧ ∑ v ∈ s, β v x = 1) ∧
      ∀ x : K.space, ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧ ∀ v ∈ s, 0 < β v x := by
  classical
  let V := hK.toFinset.biUnion id
  have hV {s} (hs : s ∈ K.faces) : s ⊆ V :=
    Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 hs)
  -- the distance from the faces away from a vertex
  let L (v : E) : Set K.space := ⋃ s ∈ {s ∈ K.faces | v ∉ s}, (↑) ⁻¹' convexHull ℝ (s : Set E)
  have hL (v : E) : IsClosed (L v) := (hK.subset (sep_subset _ _)).isClosed_biUnion fun s _ =>
    (s.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
  let γ (v : E) (x : K.space) : ℝ := if (L v).Nonempty then Metric.infDist x (L v) else 1
  have hγ (v : E) : Continuous (γ v) := by
    dsimp only [γ]
    split_ifs
    exacts [Metric.continuous_infDist_pt _, continuous_const]
  have hγ0 (v : E) (x : K.space) : 0 ≤ γ v x := by
    dsimp only [γ]
    split_ifs
    exacts [Metric.infDist_nonneg, zero_le_one]
  have hzero {s} (hs : s ∈ K.faces) {x : K.space} (hx : (x : E) ∈ convexHull ℝ (s : Set E)) {v}
      (hv : v ∉ s) : γ v x = 0 := by
    have h : x ∈ L v := mem_biUnion ⟨hs, hv⟩ hx
    exact (if_pos ⟨x, h⟩).trans (Metric.infDist_zero_of_mem h)
  have hpos (x : K.space) : ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧
      ∀ v ∈ s, 0 < γ v x := by
    have hfin : {s ∈ K.faces | (x : E) ∈ convexHull ℝ (s : Set E)}.Finite :=
      hK.subset (sep_subset _ _)
    obtain ⟨s, ⟨hs, hxs⟩, hmin⟩ := hfin.exists_minimal (SimplicialComplex.mem_space_iff.1 x.2)
    refine ⟨s, hs, hxs, fun v hv => ?_⟩
    have hx : x ∉ L v := fun h => by
      obtain ⟨t, ⟨ht, hvt⟩, hxt⟩ := mem_iUnion₂.1 h
      have hst := (K.convexHull_inter_convexHull hs ht).subset ⟨hxs, hxt⟩
      rw [← Finset.coe_inter] at hst
      exact hvt (Finset.inter_subset_right (hmin ⟨K.down_closed hs Finset.inter_subset_left
        (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hst⟩)), hst⟩
          Finset.inter_subset_left hv))
    dsimp only [γ]
    split_ifs with h
    exacts [((hL v).notMem_iff_infDist_pos h).1 hx, one_pos]
  have hsum (x : K.space) : 0 < ∑ v ∈ V, γ v x := by
    obtain ⟨s, hs, -, h⟩ := hpos x
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    exact Finset.sum_pos' (fun v _ => hγ0 v x) ⟨v, hV hs hv, h v hv⟩
  refine ⟨fun v x => γ v x / ∑ w ∈ V, γ w x, fun v => (hγ v).div (continuous_finsetSum _ fun w _ =>
    hγ w) fun x => (hsum x).ne', fun v x => div_nonneg (hγ0 v x) (hsum x).le, fun s hs x hx =>
      ⟨fun v hv => ?_, ?_⟩, fun x => ?_⟩
  · exact div_eq_zero_iff.2 (.inl (hzero hs hx hv))
  · rw [← Finset.sum_div, Finset.sum_subset (hV hs) fun v _ hv => hzero hs hx hv,
      div_self (hsum x).ne']
  · obtain ⟨s, hs, hx, h⟩ := hpos x
    exact ⟨s, hs, hx, fun v hv => div_pos (h v hv) (hsum x)⟩

/-- The map carries points of the faces in `W` to such points. -/
def Keeps (W : Set (Finset E)) (f : C({x : K.space // (x : E) ∉ M}, {x : K.space // (x : E) ∉ M})) :
    Prop :=
  ∀ x, (x.1 : E) ∈ ⋃ s ∈ W, convexHull ℝ (s : Set E) →
    ((f x).1 : E) ∈ ⋃ s ∈ W, convexHull ℝ (s : Set E)

/-- Maps that send every point into a common face are homotopic. -/
theorem homotopicWith_of_face (hMK : M ⊆ K.vertices)
    {f g : C({x : K.space // (x : E) ∉ M}, {x : K.space // (x : E) ∉ M})}
    (h : ∀ x, ∃ s ∈ K.faces, ((f x).1 : E) ∈ convexHull ℝ (s : Set E) ∧
      ((g x).1 : E) ∈ convexHull ℝ (s : Set E))
    (hW : ∀ x, (x.1 : E) ∈ ⋃ s ∈ W, convexHull ℝ (s : Set E) → ∃ s ∈ W,
      ((f x).1 : E) ∈ convexHull ℝ (s : Set E) ∧ ((g x).1 : E) ∈ convexHull ℝ (s : Set E)) :
    HomotopicWith f g (Keeps W) := by
  have hseg (p : I × {x : K.space // (x : E) ∉ M}) :
      AffineMap.lineMap ((f p.2).1 : E) ((g p.2).1 : E) (p.1 : ℝ) ∈
        segment ℝ ((f p.2).1 : E) ((g p.2).1 : E) := by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ p.1.2
  have hK (p : I × {x : K.space // (x : E) ∉ M}) :
      AffineMap.lineMap ((f p.2).1 : E) ((g p.2).1 : E) (p.1 : ℝ) ∈ K.space := by
    obtain ⟨s, hs, hf, hg⟩ := h p.2
    exact K.convexHull_subset_space hs ((convex_convexHull ℝ _).segment_subset hf hg (hseg p))
  have hM (p : I × {x : K.space // (x : E) ∉ M}) :
      AffineMap.lineMap ((f p.2).1 : E) ((g p.2).1 : E) (p.1 : ℝ) ∉ M := by
    obtain ⟨s, hs, hf, hg⟩ := h p.2
    exact notMem_of_mem_segment hMK hs hf hg (f p.2).2 (g p.2).2 (hseg p)
  refine ⟨{ toFun := fun p => ⟨⟨_, hK p⟩, hM p⟩
            continuous_toFun := ?_
            map_zero_left := fun x => by simp
            map_one_left := fun x => by simp
            prop' := fun t x hx => ?_ }⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · obtain ⟨s, hs, hf, hg⟩ := hW x hx
    exact mem_biUnion hs ((convex_convexHull ℝ _).segment_subset hf hg (hseg (t, x)))

/-- Weights that vanish off a face give a point of this face. -/
theorem centerMass_mem {V s : Finset E} (hs : s ⊆ V) {φ : E → ℝ} (h0 : ∀ v, 0 ≤ φ v)
    (hpos : 0 < ∑ v ∈ V, φ v) (hφ : ∀ v ∈ V, v ∉ s → φ v = 0) :
    V.centerMass φ id ∈ convexHull ℝ (s : Set E) := by
  rw [← Finset.centerMass_subset id hs hφ]
  refine Finset.centerMass_mem_convexHull s (fun v _ => h0 v) ?_ fun v hv => hv
  rwa [Finset.sum_subset hs hφ]

/-- Continuous weights give a continuous map. -/
theorem continuous_centerMass {X : Type*} [TopologicalSpace X] {V : Finset E} {φ : X → E → ℝ}
    (hφ : ∀ v, Continuous fun x => φ x v) (h : ∀ x, 0 < ∑ v ∈ V, φ x v) :
    Continuous fun x => V.centerMass (φ x) id := by
  simp only [Finset.centerMass, id]
  exact (Continuous.inv₀ (by fun_prop) fun x => (h x).ne').smul (by fun_prop)

/-- **Small homeomorphisms of finite simplicial complexes.**  The faces have neighbourhoods such
that every homeomorphism which carries them there and fixes some vertices, no two of which are
neighbours, is homotopic to the identity off these vertices.  If it keeps a subcomplex, so does the
homotopy. -/
theorem exists_homotopy (hK : K.faces.Finite) (hMK : M ⊆ K.vertices)
    (hM : ∀ s ∈ K.faces, ((s : Set E) ∩ M).Subsingleton) (hWK : W ⊆ K.faces) :
    ∃ U : Finset E → Set K.space,
      (∀ s ∈ K.faces, IsOpen (U s) ∧
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → x ∈ U s) ∧
      ∀ u : K.space ≃ₜ K.space,
        (∀ s ∈ K.faces, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → u x ∈ U s) →
        (∀ x : K.space, (x : E) ∈ M → u x = x) →
        (∀ x : K.space, (x : E) ∈ ⋃ s ∈ W, convexHull ℝ (s : Set E) →
          (u x : E) ∈ ⋃ s ∈ W, convexHull ℝ (s : Set E)) →
        ∃ G : C(I × {x : K.space // (x : E) ∉ M}, {x : K.space // (x : E) ∉ M}),
          (∀ x, G (0, x) = x) ∧ (∀ x, (G (1, x)).1 = u x.1) ∧
          ∀ t x, (x.1 : E) ∈ ⋃ s ∈ W, convexHull ℝ (s : Set E) →
            ((G (t, x)).1 : E) ∈ ⋃ s ∈ W, convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨β, hβ, hβ0, hβs, hβpos⟩ := exists_weights hK
  let V := hK.toFinset.biUnion id
  have hV {s} (hs : s ∈ K.faces) : s ⊆ V :=
    Finset.subset_biUnion_of_mem id (hK.mem_toFinset.2 hs)
  let ε : ℝ := (V.card + 1 : ℝ)⁻¹
  have hε : 0 < ε := by positivity
  refine ⟨fun s => ⋂ v ∈ V \ s, {x | β v x < ε}, fun s hs => ⟨isOpen_biInter_finset fun v _ =>
    isOpen_lt (hβ v) continuous_const, fun x hx => mem_iInter₂.2 fun v hv => ?_⟩,
      fun u hu hMu hW => ?_⟩
  · exact ((hβs s hs x hx).1 v (Finset.mem_sdiff.1 hv).2).trans_lt hε
  -- the way straight away from the vertices in `M`
  let φ (x : K.space) (v : E) : ℝ := if v ∈ M then 0 else β v x
  have hφ0 (x : K.space) (v : E) : 0 ≤ φ x v := by
    dsimp only [φ]
    split_ifs
    exacts [le_rfl, hβ0 v x]
  have hφ (x : {x : K.space // (x : E) ∉ M}) : 0 < ∑ v ∈ V, φ x.1 v := by
    obtain ⟨s, hs, hx, hpos⟩ := hβpos x.1
    obtain ⟨v, hv, hvM⟩ : ∃ v ∈ s, v ∉ M := by
      by_contra! h
      have hsub := hM s hs
      rw [inter_eq_self_of_subset_left h] at hsub
      exact x.2 (h _ (hsub.convex.convexHull_eq.subset hx))
    exact Finset.sum_pos' (fun v _ => hφ0 x.1 v)
      ⟨v, hV hs hv, (hpos v hv).trans_eq (if_neg hvM).symm⟩
  have hφs (x : {x : K.space // (x : E) ∉ M}) {s : Finset E} (hs : s ∈ K.faces)
      (hx : (x.1 : E) ∈ convexHull ℝ (s : Set E)) : s.filter (· ∉ M) ∈ K.faces ∧
        V.centerMass (φ x.1) id ∈ convexHull ℝ (s.filter (· ∉ M) : Set E) := by
    have h : V.centerMass (φ x.1) id ∈ convexHull ℝ (s.filter (· ∉ M) : Set E) :=
      centerMass_mem ((Finset.filter_subset _ _).trans (hV hs)) (hφ0 x.1) (hφ x) fun v _ hv => by
        dsimp only [φ]
        split_ifs with hvM
        · rfl
        · exact (hβs s hs _ hx).1 v fun hvs => hv (Finset.mem_filter.2 ⟨hvs, hvM⟩)
    refine ⟨K.down_closed hs (Finset.filter_subset _ _) ?_, h⟩
    exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h⟩)
  -- the way to a point close to the image
  let ψ (x : K.space) (v : E) : ℝ := max (β v x - ε) 0
  have hψ (x : K.space) : 0 < ∑ v ∈ V, ψ x v := by
    obtain ⟨s, hs, hx, -⟩ := hβpos x
    obtain ⟨v, hv, h⟩ : ∃ v ∈ s, ε < β v x := by
      by_contra! h
      have h1 := Finset.sum_le_card_nsmul _ _ _ h
      have h2 : (s.card : ℝ) ≤ V.card := by exact_mod_cast Finset.card_le_card (hV hs)
      rw [(hβs s hs x hx).2, nsmul_eq_mul, ← div_eq_mul_inv, one_le_div (by positivity)] at h1
      linarith
    exact Finset.sum_pos' (fun v _ => le_max_right _ _)
      ⟨v, hV hs hv, lt_max_of_lt_left (by linarith)⟩
  have hψs (x : K.space) {s : Finset E} (hs : s ∈ K.faces)
      (hx : x ∈ ⋂ v ∈ V \ s, {x | β v x < ε}) :
      V.centerMass (ψ x) id ∈ convexHull ℝ (s : Set E) :=
    centerMass_mem (hV hs) (fun v => le_max_right _ _) (hψ x) fun v hv hvs =>
      max_eq_right (sub_nonpos.2 (mem_iInter₂.1 hx v (Finset.mem_sdiff.2 ⟨hv, hvs⟩)).le)
  have hρs (x : {x : K.space // (x : E) ∉ M}) {s : Finset E} (hs : s ∈ K.faces)
      (hx : (x.1 : E) ∈ convexHull ℝ (s : Set E)) :
      V.centerMass (φ x.1) id ∈ convexHull ℝ (s : Set E) :=
    convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) (hφs x hs hx).2
  let ρ : C({x : K.space // (x : E) ∉ M}, {x : K.space // (x : E) ∉ M}) :=
    ⟨fun x => ⟨⟨V.centerMass (φ x.1) id, by
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.1.2
      exact K.convexHull_subset_space hs (hρs x hs hx)⟩, fun h => by
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.1.2
      obtain ⟨hs', hx'⟩ := hφs x hs hx
      exact (Finset.mem_filter.1
        ((SimplicialComplex.vertex_mem_convexHull_iff (hMK h) hs').1 hx')).2 h⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_centerMass (fun v => ?_)
        hφ) _) _
      dsimp only [φ]
      split_ifs
      exacts [continuous_const, (hβ v).comp continuous_subtype_val]⟩
  let û : C({x : K.space // (x : E) ∉ M}, {x : K.space // (x : E) ∉ M}) :=
    ⟨fun x => ⟨u x.1, fun h => x.2 (u.injective (hMu (u x.1) h) ▸ h)⟩, by fun_prop⟩
  let τ : C({x : K.space // (x : E) ∉ M}, {x : K.space // (x : E) ∉ M}) :=
    ⟨fun x => ⟨⟨V.centerMass (ψ (û (ρ x)).1) id, by
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.1.2
      exact K.convexHull_subset_space hs (hψs _ hs (hu s hs _ (hρs x hs hx)))⟩, fun h => by
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.1.2
      obtain ⟨hs', hx'⟩ := hφs x hs hx
      have hx'' := hψs _ hs' (hu _ hs' (ρ x).1 hx')
      exact (Finset.mem_filter.1
        ((SimplicialComplex.vertex_mem_convexHull_iff (hMK h) hs').1 hx'')).2 h⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_centerMass (fun v => ?_)
        fun x => hψ _) _) _
      exact (((hβ v).comp (continuous_subtype_val.comp (û.comp ρ).continuous)).sub
        continuous_const).max continuous_const⟩
  have h₁ : HomotopicWith (.id _) ρ (Keeps W) := by
    refine homotopicWith_of_face hMK (fun x => ?_) fun x hx => ?_
    · obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.1.2
      exact ⟨s, hs, hx, hρs x hs hx⟩
    · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
      exact ⟨s, hs, hx, hρs x (hWK hs) hx⟩
  have h₂ : HomotopicWith ρ τ (Keeps W) := by
    refine homotopicWith_of_face hMK (fun x => ?_) fun x hx => ?_
    · obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.1.2
      exact ⟨s, hs, hρs x hs hx, hψs _ hs (hu s hs _ (hρs x hs hx))⟩
    · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
      exact ⟨s, hs, hρs x (hWK hs) hx, hψs _ (hWK hs) (hu s (hWK hs) _ (hρs x (hWK hs) hx))⟩
  have hface (x : K.space) {s : Finset E} (hs : s ∈ K.faces)
      (hx : (x : E) ∈ convexHull ℝ (s : Set E)) :
      V.centerMass (ψ x) id ∈ convexHull ℝ (s : Set E) :=
    hψs x hs (mem_iInter₂.2 fun v hv =>
      ((hβs s hs x hx).1 v (Finset.mem_sdiff.1 hv).2).trans_lt hε)
  have h₃ : HomotopicWith τ (û.comp ρ) (Keeps W) := by
    refine homotopicWith_of_face hMK (fun x => ?_) fun x hx => ?_
    · obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 (û (ρ x)).1.2
      exact ⟨s, hs, hface _ hs hx, hx⟩
    · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (hW (ρ x).1 (mem_biUnion hs (hρs x (hWK hs) hx)))
      exact ⟨t, ht, hface _ (hWK ht) hx, hx⟩
  have h₄ : HomotopicWith (û.comp ρ) û (Keeps W) := by
    obtain ⟨F⟩ := h₁.symm
    exact ⟨{ toFun := fun p => û (F p)
             continuous_toFun := by fun_prop
             map_zero_left := fun x => by simp
             map_one_left := fun x => by simp
             prop' := fun t x hx => hW _ (F.prop' t x hx) }⟩
  obtain ⟨F⟩ := h₁.trans (h₂.trans (h₃.trans h₄))
  exact ⟨F.toContinuousMap, F.apply_zero, fun x => congrArg Subtype.val (F.apply_one x), F.prop'⟩

end PL

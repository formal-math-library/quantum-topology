/-
Edge cocycles of a coned gluing in space are exact.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedGluing
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Cocycles of the coned gluing

In space a cocycle of the coned gluing spreads over the outside of the manifold: at a boundary
vertex it has its value on the edge from the apex, and these agree around the vertex.  Space is
simply connected, so the spread cocycle has a potential and the cocycle is exact.

* `LowDimensionalTopology.Tower.IsFrameCocycle.exists_offsets_of_simplyConnected`: offsets of frames.
* `LowDimensionalTopology.Tower.exists_boundaryTriangle_of_notMem_interior`: the frontier is in boundary
  triangles.
* `LowDimensionalTopology.Tower.isExactCocycle_conedGluing`: **cocycles of the coned gluing are exact**.
-/

open Finset Port.TriangleSurface NormalSurfaces Function Filter Topology
open Port (IsPLManifoldSet topFaces openFace)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- In a simply connected space the changes between path connected frames come from offsets. -/
theorem IsFrameCocycle.exists_offsets_of_simplyConnected {X W ι : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [Group W] {C : ι → Set X} {θ : X → ι → ι → W} {s : X → ι}
    (h : IsFrameCocycle C θ s) :
    ∃ u : ι → W, ∀ i j, IsPathConnected (C i) → IsPathConnected (C j) →
      ∀ x ∈ C i ∩ C j, u i = θ x i j * u j := by
  classical
  have hφ := h.isLocalCocycle
  have x₀ : X := Classical.choice (PathConnectedSpace.nonempty (X := X))
  let u : ι → W := fun i =>
    if hi : IsPathConnected (C i) then
      (θ hi.nonempty.choose (s hi.nonempty.choose) i)⁻¹ *
        (exists_carried hφ (PathConnectedSpace.somePath x₀ hi.nonempty.choose) (1 : W)).choose
    else 1
  have key : ∀ i, IsPathConnected (C i) → ∀ x ∈ C i, ∃ γ : Path x₀ x,
      Carried (fun x y => θ x (s x) (s y)) γ (1 : W) (θ x (s x) i * u i) := by
    intro i hi x hx
    set p := hi.nonempty.choose
    have hz := (exists_carried hφ (PathConnectedSpace.somePath x₀ p) (1 : W)).choose_spec
    obtain ⟨γ, hγ⟩ := hi.joinedIn p hi.nonempty.choose_spec x hx
    refine ⟨(PathConnectedSpace.somePath x₀ p).trans γ, hz.trans hφ ?_⟩
    have hc := h.carried_of_forall_mem (Y := W) hγ (u i)
    rwa [smul_eq_mul, smul_eq_mul,
      show θ p (s p) i * u i = (exists_carried hφ (PathConnectedSpace.somePath x₀ p) (1 : W)).choose
        by rw [show u i = _ from dif_pos hi, mul_inv_cancel_left]] at hc
  refine ⟨u, fun i j hi hj x hx => ?_⟩
  obtain ⟨γ, hγ⟩ := key i hi x hx.1
  obtain ⟨γ', hγ'⟩ := key j hj x hx.2
  have e := hγ.eq_of_homotopic hφ (SimplyConnectedSpace.paths_homotopic γ γ') hγ'
  rw [← h.trans x (s x) i j (h.mem x) hx.1 hx.2, mul_assoc] at e
  exact mul_left_cancel e

/-- A cocycle has one value on a pair of vertices along a chain of faces that hold them. -/
theorem IsClosedFamily.cocycle_eq_of_faceStep {W : Type*} [DecidableEq W] {Q : Finset (Finset W)}
    (h : IsClosedFamily Q) {A : Type*} [AddCommGroup A] {c : Fin Q.card → Fin 4 → Fin 4 → A}
    (hc : IsEdgeCocycle h.gluing c) {u v : W} {t t' : Fin Q.card}
    (hchain : Relation.ReflTransGen (h.FaceStep {u, v}) t t') {i j i' j' : Fin 4}
    (hi : h.vtx t i = u) (hj : h.vtx t j = v) (hi' : h.vtx t' i' = u) (hj' : h.vtx t' j' = v) :
    c t' i' j' = c t i j := by
  induction hchain generalizing i' j' with
  | refl => rw [h.vtx_injective t (hi'.trans hi.symm), h.vtx_injective t (hj'.trans hj.symm)]
  | tail _ hstep ih =>
    obtain ⟨f, rfl, rfl, hsub⟩ := hstep
    obtain ⟨a, ha⟩ := h.exists_vtx_eq (h.faceSet_subset f (hsub (mem_insert_self u {v})))
    obtain ⟨b, hb⟩ := h.exists_vtx_eq
      (h.faceSet_subset f (hsub (mem_insert_of_mem (mem_singleton_self v))))
    have ha' : a ≠ f.2 := h.vtx_mem_faceSet.1 (ha ▸ hsub (mem_insert_self u {v}))
    have hb' : b ≠ f.2 :=
      h.vtx_mem_faceSet.1 (hb ▸ hsub (mem_insert_of_mem (mem_singleton_self v)))
    rw [h.vtx_injective _ (hi'.trans ((h.vtx_vertexMap ha').trans ha).symm),
      h.vtx_injective _ (hj'.trans ((h.vtx_vertexMap hb').trans hb).symm), hc.glued f a b ha' hb',
      ih ha hb]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space) (hdim : Module.finrank ℝ E = 3)

include hX hdim in
/-- **A point of the manifold that is not interior has its face in a boundary triangle.** -/
theorem exists_boundaryTriangle_of_notMem_interior {x : E} {s : Finset E} (hs : s ∈ K.faces)
    (hxs : x ∈ openFace s) (hx : x ∉ interior K.space) :
    ∃ F ∈ boundaryTriangles (topFaces hK 3), s ⊆ F := by
  refine Port.exists_boundaryTriangle_superset hK hX hs hxs ?_
  have hxK := Port.openFace_subset_space hs hxs
  obtain ⟨U, f, hf, hxU⟩ := hX x hxK
  rw [hf.mem_plBoundary_iff ⟨hxK, hxU⟩]
  by_contra h0
  have hpos : 0 < f x 0 := lt_of_le_of_ne (hf.nonneg ⟨hxK, hxU⟩) (Ne.symm h0)
  obtain ⟨W, hW, hWeq⟩ := hf.exists_isOpen
  have : Nonempty E := ⟨x⟩
  have hsub : W ∩ {y : Fin 3 → ℝ | 0 < y 0} ⊆ f '' (K.space ∩ U) :=
    fun y hy => hWeq.symm ▸ ⟨hy.1, le_of_lt (show 0 < y 0 from hy.2)⟩
  have hopen : IsOpen (invFunOn f (K.space ∩ U) '' (W ∩ {y : Fin 3 → ℝ | 0 < y 0})) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq (by rw [Module.finrank_fin_fun, hdim])
      (hW.inter (isOpen_lt continuous_const (continuous_apply 0)))
      (hf.continuousOn_invFunOn.mono hsub) fun a ha b hb e => by
        have := congrArg f e
        rwa [invFunOn_eq (hsub ha), invFunOn_eq (hsub hb)] at this
  refine hx (interior_maximal ?_ hopen ⟨f x, ⟨?_, hpos⟩, ?_⟩)
  · rintro _ ⟨y, hy, rfl⟩
    exact (invFunOn_mem (hsub hy)).1
  · exact (hWeq.subset ⟨x, ⟨hxK, hxU⟩, rfl⟩).1
  · exact hf.injOn.leftInvOn_invFunOn ⟨hxK, hxU⟩

/-- The piece of a frame: that of a tetrahedron, or outside the interior for the frame `none`. -/
def framePiece : Option (Fin (conedTets hK).card) → Set E :=
  fun o => o.elim (interior K.space)ᶜ (conedPiece hK hX)

/-- A boundary vertex sees the apexes around it with one value. -/
private theorem exists_apexValue {A : Type*} [AddCommGroup A]
    {c : Fin (conedTets hK).card → Fin 4 → Fin 4 → A}
    (hc : IsEdgeCocycle (conedGluing hK hX) c) :
    ∃ w : E → A, ∀ q i j a, conedVertex hK hX q i = none → conedVertex hK hX q j = some a →
      w a = c q i j := by
  classical
  let w : E → A := fun a =>
    if h : ∃ q : Fin (conedTets hK).card × Fin 4 × Fin 4,
      conedVertex hK hX q.1 q.2.1 = none ∧ conedVertex hK hX q.1 q.2.2 = some a then
      c h.choose.1 h.choose.2.1 h.choose.2.2
    else 0
  refine ⟨w, fun q i j a hi hj => ?_⟩
  have h : ∃ q : Fin (conedTets hK).card × Fin 4 × Fin 4,
      conedVertex hK hX q.1 q.2.1 = none ∧ conedVertex hK hX q.1 q.2.2 = some a := ⟨(q, i, j), hi, hj⟩
  simp only [w, dif_pos h]
  have hfam := isClosedFamily_conedTets hK hX
  obtain ⟨hn, ha⟩ := h.choose_spec
  generalize h.choose = q' at hn ha
  refine hfam.cocycle_eq_of_faceStep hc (reflTransGen_faceStep_apex (isConeBase_topFaces hK hX)
    (a := a) ?_ ?_ ?_ ?_) hi hj hn ha
  · exact hi ▸ hfam.vtx_mem q i
  · exact hj ▸ hfam.vtx_mem q j
  · exact hn ▸ hfam.vtx_mem _ _
  · exact ha ▸ hfam.vtx_mem _ _

/-- The values at two vertices differ alike in the tetrahedra that hold them. -/
private theorem sub_eq_of_common {A : Type*} [AddCommGroup A]
    {c : Fin (conedTets hK).card → Fin 4 → Fin 4 → A} (hc : IsEdgeCocycle (conedGluing hK hX) c)
    {t t' : Fin (conedTets hK).card} {i j i' j' : Fin 4} {a b : E}
    (hi : conedVertex hK hX t i = some a) (hj : conedVertex hK hX t j = some b)
    (hi' : conedVertex hK hX t' i' = some a) (hj' : conedVertex hK hX t' j' = some b) :
    c t 0 j - c t 0 i = c t' 0 j' - c t' 0 i' := by
  have hfam := isClosedFamily_conedTets hK hX
  have hsub : ∀ s k l, conedVertex hK hX s k = some a → conedVertex hK hX s l = some b →
      ({a, b} : Finset E).map Embedding.some ⊆ hfam.member s := fun s k l hk hl => by
    rw [map_insert, map_singleton, insert_subset_iff, singleton_subset_iff]
    exact ⟨show some a ∈ _ from hk ▸ hfam.vtx_mem s k, show some b ∈ _ from hl ▸ hfam.vtx_mem s l⟩
  have hchain := reflTransGen_faceStep_edge (isConeBase_topFaces hK hX) (insert_nonempty a {b})
    card_le_two (hsub t i j hi hj) (hsub t' i' j' hi' hj')
  rw [map_insert, map_singleton] at hchain
  have e := hfam.cocycle_eq_of_faceStep hc (u := some a) (v := some b) hchain hi hj hi' hj'
  rw [← hc.add t 0 i j, ← hc.add t' 0 i' j', add_sub_cancel_left, add_sub_cancel_left, e]

include hdim in
/-- **Every edge cocycle of the coned gluing is exact.** -/
theorem isExactCocycle_conedGluing {A : Type*} [AddCommGroup A]
    {c : Fin (conedTets hK).card → Fin 4 → Fin 4 → A}
    (hc : IsEdgeCocycle (conedGluing hK hX) c) : IsExactCocycle (conedGluing hK hX) c := by
  classical
  obtain ⟨w, hw⟩ := exists_apexValue hK hX hc
  let face : E → Finset E := fun x =>
    if h : ∃ s, s ∈ K.faces ∧ x ∈ openFace s then h.choose else ∅
  have hface : ∀ {x}, x ∈ K.space → face x ∈ K.faces ∧ x ∈ openFace (face x) := fun {x} hx => by
    have h : ∃ s, s ∈ K.faces ∧ x ∈ openFace s := by
      obtain ⟨s, hs, hxs⟩ := Port.exists_face_mem_openFace K hx
      exact ⟨s, hs, hxs⟩
    simp only [face, dif_pos h]
    exact h.choose_spec
  let rep : E → E := fun x => if h : (face x).Nonempty then h.choose else x
  have hrep : ∀ {x}, x ∈ K.space → rep x ∈ face x := fun {x} hx => by
    simp only [rep, dif_pos (K.nonempty_of_mem_faces (hface hx).1)]
    exact (K.nonempty_of_mem_faces (hface hx).1).choose_spec
  let idx : Fin (conedTets hK).card → E → Fin 4 := fun t a =>
    if h : ∃ i, conedVertex hK hX t i = some a then h.choose else 0
  have hidx : ∀ {t a}, a ∈ realVertices hK hX t → conedVertex hK hX t (idx t a) = some a :=
    fun {t a} ha => by
      simp only [idx, dif_pos ((mem_realVertices hK hX).1 ha)]
      exact ((mem_realVertices hK hX).1 ha).choose_spec
  let pot : E → Option (Fin (conedTets hK).card) → A := fun x o =>
    o.elim (w (rep x)) fun t => c t 0 (idx t (rep x))
  let θ : E → Option (Fin (conedTets hK).card) → Option (Fin (conedTets hK).card) →
      Multiplicative A := fun x o o' => .ofAdd (pot x o' - pot x o)
  let C := framePiece hK hX
  have hcov : ∀ x, ∃ o, x ∈ C o := fun x => by
    by_cases hx : x ∈ interior K.space
    · obtain ⟨t, ht⟩ := (isConvexPieces_conedPiece hK hX).exists_mem ⟨x, interior_subset hx⟩
      exact ⟨some t, ht⟩
    · exact ⟨none, hx⟩
  choose o ho using hcov
  have hsub : ∀ {x t}, x ∈ conedPiece hK hX t → face x ⊆ realVertices hK hX t := fun {x t} hx => by
    have hxK := (isConvexPieces_conedPiece hK hX).subset t hx
    exact Port.face_subset_of_mem (hface hxK).1 (realVertices_mem_faces hK hX t) (hface hxK).2 hx
  -- outside the interior the apex stands in for a tetrahedron
  have hnone : ∀ {y t a b}, y ∈ conedPiece hK hX t → y ∉ interior K.space → a ∈ face y →
      b ∈ face y → w b - w a = c t 0 (idx t b) - c t 0 (idx t a) := by
    intro y t a b hy hy' ha hb
    have hyK := (isConvexPieces_conedPiece hK hX).subset t hy
    obtain ⟨F, hF, hsF⟩ :=
      exists_boundaryTriangle_of_notMem_interior hK hX hdim (hface hyK).1 (hface hyK).2 hy'
    obtain ⟨q, hq⟩ := (isClosedFamily_conedTets hK hX).exists_member_eq
      (mem_coneFamily.2 (.inr ⟨F, hF, rfl⟩))
    have hv : ∀ z ∈ insertNone F, ∃ i, conedVertex hK hX q i = z := fun z hz =>
      (isClosedFamily_conedTets hK hX).exists_vtx_eq (hq.symm ▸ hz)
    obtain ⟨n, hn⟩ := hv none none_mem_insertNone
    obtain ⟨i, hi⟩ := hv (some a) (some_mem_insertNone.2 (hsF ha))
    obtain ⟨j, hj⟩ := hv (some b) (some_mem_insertNone.2 (hsF hb))
    rw [hw q n i a hn hi, hw q n j b hn hj,
      ← sub_eq_of_common hK hX hc hi hj (hidx (hsub hy ha)) (hidx (hsub hy hb)),
      ← hc.add q 0 n i, ← hc.add q 0 n j]
    abel
  have hframes : IsFrameCocycle C θ o := by
    refine ⟨inferInstance, fun i => ?_, ho, fun x i j k _ _ _ => ?_, fun x i j hi hj => ?_⟩
    · cases i with
      | none => exact isOpen_interior.isClosed_compl
      | some t => exact (isConvexPieces_conedPiece hK hX).isClosed t
    · show Multiplicative.ofAdd _ * Multiplicative.ofAdd _ = Multiplicative.ofAdd _
      rw [← ofAdd_add]
      congr 1
      abel
    · cases hi' : i <;> cases hj' : j <;> subst hi' hj'
      · exact Eventually.of_forall fun y _ _ => by simp [θ]
      all_goals
        have hxK : x ∈ K.space := by
          first
            | exact (isConvexPieces_conedPiece hK hX).subset _ hi
            | exact (isConvexPieces_conedPiece hK hX).subset _ hj
        obtain ⟨U, hU, hxU, hUs⟩ := Port.exists_star_nhds hK (hface hxK).1 (hface hxK).2
        filter_upwards [hU.mem_nhds hxU] with y hyU yi yj
        have hyK : y ∈ K.space := by
          first
            | exact (isConvexPieces_conedPiece hK hX).subset _ yi
            | exact (isConvexPieces_conedPiece hK hX).subset _ yj
        obtain ⟨s, hs, hfs, hys⟩ := hUs y ⟨hyK, hyU⟩
        have hxy : rep x ∈ face y := by
          rw [Port.face_eq_of_mem_openFace (hface hyK).1 hs (hface hyK).2 hys]
          exact hfs (hrep hxK)
        refine congrArg Multiplicative.ofAdd ?_
        simp only [pot, Option.elim]
      · rw [sub_eq_sub_iff_sub_eq_sub]
        exact (hnone yj yi hxy (hrep hyK)).symm
      · rw [sub_eq_sub_iff_sub_eq_sub]
        exact hnone yi yj hxy (hrep hyK)
      · rw [sub_eq_sub_iff_sub_eq_sub]
        exact sub_eq_of_common hK hX hc (hidx (hsub yj hxy)) (hidx (hsub yj (hrep hyK)))
          (hidx (hsub yi hxy)) (hidx (hsub yi (hrep hyK)))
  obtain ⟨u, hu⟩ := hframes.exists_offsets_of_simplyConnected
  refine ⟨fun t i => (u (some t)).toAdd + c t 0 i, fun f i hi => ?_, fun t i j => ?_⟩
  · obtain ⟨j, hj, v, hv⟩ := exists_realVertex_face hK hX f
    have hv' := (conedVertex_vertexMap hK hX hj).trans hv
    have hvp := mem_conedPiece hK hX hv
    have hvp' := mem_conedPiece hK hX hv'
    have hpc : ∀ t, IsPathConnected (C (some t)) := fun t =>
      (convex_convexHull ℝ _).isPathConnected ((isConvexPieces_conedPiece hK hX).nonempty t)
    have e := congrArg Multiplicative.toAdd
      (hu (some f.1) (some ((conedGluing hK hX).partner f).1) (hpc _) (hpc _) v ⟨hvp, hvp'⟩)
    have hvK := (isConvexPieces_conedPiece hK hX).subset f.1 hvp
    have hface_v : face v = {v} := Port.face_eq_of_mem_openFace (hface hvK).1
      (K.down_closed (realVertices_mem_faces hK hX f.1) (singleton_subset_iff.2
        ((mem_realVertices hK hX).2 ⟨j, hv⟩)) (singleton_nonempty v)) (hface hvK).2
      (by rw [Port.openFace_singleton]; rfl)
    have hrv : rep v = v := mem_singleton.1 (hface_v ▸ hrep hvK)
    simp only [θ, pot, Option.elim, toAdd_mul, toAdd_ofAdd, hrv,
      conedVertex_injective hK hX _ ((hidx ((mem_realVertices hK hX).2 ⟨j, hv⟩)).trans hv.symm),
      conedVertex_injective hK hX _ ((hidx ((mem_realVertices hK hX).2 ⟨_, hv'⟩)).trans hv'.symm)]
      at e
    show _ + c _ 0 _ = _ + c _ 0 _
    rw [← hc.add _ 0 ((conedGluing hK hX).vertexMap f j) ((conedGluing hK hX).vertexMap f i),
      ← hc.add f.1 0 j i, hc.glued f j i hj hi, e]
    abel
  · show c t i j = (_ + c t 0 j) - (_ + c t 0 i)
    rw [← hc.add t 0 i j]
    abel

end LowDimensionalTopology.Tower

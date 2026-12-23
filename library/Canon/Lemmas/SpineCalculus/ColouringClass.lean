/-
The cohomology class of a colouring of an H-triangulation.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.SpineCalculus.Moves.CellMaps
import Canon.Lemmas.SpineCalculus.PathCocycle
import Mathlib.Topology.Subpath

/-!
# The class of a colouring

Near a point every point lies, in each tetrahedron, on a simplex containing the first one. So the
values of a colouring between chosen vertices of the simplices of two near points form a local
cocycle, and the monodromy of this cocycle is a path cocycle with the values of the colouring on
the edges. Conversely a path cocycle that vanishes on the edges of a triangulated manifold
vanishes on all loops.

## Main results

* `SpineCalculus.exists_represents`: every colouring represents a class.
* `SpineCalculus.eq_of_represents`: it represents only one.
-/

open TuraevViro QuantumHyperbolic Filter Topology Set
open scoped unitInterval Manifold

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

section Nearby

variable [T2Space M] (hT : T.IsQuasiRegular)

/-- Points near `p` have their coordinates in an open set containing those of `p`. -/
theorem eventually_coords_mem {p : M} (t : T.Tet) {O : Set (stdSimplex ℝ (Fin 4))} (hO : IsOpen O)
    (hp : ∀ y, tetMap hT t y = p → y ∈ O) :
    ∀ᶠ q in 𝓝 p, ∀ x, tetMap hT t x = q → x ∈ O := by
  have hc : IsClosed (tetMap hT t '' Oᶜ) :=
    (hO.isClosed_compl.isCompact.image (continuous_tetMap hT t)).isClosed
  have hmem : p ∉ tetMap hT t '' Oᶜ := fun ⟨y, hy, h⟩ => hy (hp y h)
  filter_upwards [hc.isOpen_compl.mem_nhds hmem] with q hq x hx
  exact by_contra fun h => hq ⟨x, h, hx⟩

/-- The coordinates whose support contains a given one form an open set. -/
theorem isOpen_setOf_support_le (y : stdSimplex ℝ (Fin 4)) :
    IsOpen {x : stdSimplex ℝ (Fin 4) |
      ∀ a, (y : Fin 4 → ℝ) a ≠ 0 → (x : Fin 4 → ℝ) a ≠ 0} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun _ =>
    isOpen_ne.preimage ((continuous_apply a).comp continuous_subtype_val)

/-- In every tetrahedron at a point near `p` there is `p`, on a face of the simplex of the
point. -/
theorem eventually_exists_coords (p : M) :
    ∀ᶠ q in 𝓝 p, ∀ t x, tetMap hT t x = q →
      ∃ y, tetMap hT t y = p ∧ ∀ a, (y : Fin 4 → ℝ) a ≠ 0 → (x : Fin 4 → ℝ) a ≠ 0 := by
  refine eventually_all.2 fun t => eventually_coords_mem hT t
    (O := {x : stdSimplex ℝ (Fin 4) |
      ∃ y, tetMap hT t y = p ∧ ∀ a, (y : Fin 4 → ℝ) a ≠ 0 → (x : Fin 4 → ℝ) a ≠ 0}) ?_
    fun y hy => ⟨y, hy, fun a h => h⟩
  rw [show {x : stdSimplex ℝ (Fin 4) |
      ∃ y, tetMap hT t y = p ∧ ∀ a, (y : Fin 4 → ℝ) a ≠ 0 → (x : Fin 4 → ℝ) a ≠ 0} =
    ⋃ (y : stdSimplex ℝ (Fin 4)) (_ : tetMap hT t y = p),
      {x : stdSimplex ℝ (Fin 4) | ∀ a, (y : Fin 4 → ℝ) a ≠ 0 → (x : Fin 4 → ℝ) a ≠ 0} by
    ext x; simp]
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ => isOpen_setOf_support_le y

end Nearby

section Anchor

variable (hT : T.IsQuasiRegular)

/-- The vertices of the simplex of a point. -/
def carrierVertices (q : M) : Set M :=
  descend hT (fun t x => {u | ∃ a, (x : Fin 4 → ℝ) a ≠ 0 ∧ cornerPoint hT t a = u}) q

/-- The vertices of the simplex of a point, in any tetrahedron at the point. -/
theorem mem_carrierVertices_iff (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) (u : M) :
    u ∈ carrierVertices hT (tetMap hT t x) ↔
      ∃ a, (x : Fin 4 → ℝ) a ≠ 0 ∧ cornerPoint hT t a = u := by
  rw [carrierVertices, descend_tetMap hT (fun f x y hx hy => ?_)]
  · rfl
  ext u
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨T.perm f a, by simpa [hy] using ha, cornerPoint_perm hT f ?_⟩
    rintro rfl
    exact ha hx
  · rintro ⟨b, hb, rfl⟩
    have ha : (x : Fin 4 → ℝ) ((T.perm f).symm b) ≠ 0 := by simpa [hy] using hb
    refine ⟨_, ha, ?_⟩
    have hne : (T.perm f).symm b ≠ (T.side (f, false)).2 := fun e => ha (e ▸ hx)
    simpa using (cornerPoint_perm hT f hne).symm

/-- A point has a vertex. -/
theorem carrierVertices_nonempty (q : M) : (carrierVertices hT q).Nonempty := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT q
  obtain ⟨a, ha⟩ : ∃ a, (x : Fin 4 → ℝ) a ≠ 0 := by
    by_contra! h
    exact zero_ne_one (α := ℝ) ((Finset.sum_eq_zero fun a _ => h a).symm.trans x.2.2)
  exact ⟨_, (mem_carrierVertices_iff hT t x _).2 ⟨a, ha, rfl⟩⟩

/-- A chosen vertex of the simplex of a point. -/
def anchor (q : M) : M :=
  (carrierVertices_nonempty hT q).some

/-- The chosen vertex as a corner of a tetrahedron at the point. -/
theorem exists_corner_anchor (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) :
    ∃ a, (x : Fin 4 → ℝ) a ≠ 0 ∧ cornerPoint hT t a = anchor hT (tetMap hT t x) :=
  (mem_carrierVertices_iff hT t x _).1 (carrierVertices_nonempty hT _).some_mem

/-- A vertex of a tetrahedron is its own vertex. -/
theorem eq_of_apply_single_ne_zero {a b : Fin 4} (h : (Pi.single a 1 : Fin 4 → ℝ) b ≠ 0) :
    b = a := by
  by_contra hb
  exact h (Pi.single_eq_of_ne hb _)

end Anchor

section Existence

variable {L : Set M} {G : Type*} [AddCommGroup G] {H : HTriangulation M L} (Φ : H.Colouring G)

/-- The value of a colouring between two vertices of the simplex of a point. -/
def carrierValue (u w q : M) : G :=
  descend H.quasiRegular (fun t x => ∑ a, ∑ b, open Classical in
    if (x : Fin 4 → ℝ) a ≠ 0 ∧ (x : Fin 4 → ℝ) b ≠ 0 ∧
      cornerPoint H.quasiRegular t a = u ∧ cornerPoint H.quasiRegular t b = w
    then Φ.value t a b else 0) q

/-- The value between two vertices in any tetrahedron at the point. -/
theorem carrierValue_eq {t : H.tri.Tet} {x : stdSimplex ℝ (Fin 4)} {a b : Fin 4}
    (ha : (x : Fin 4 → ℝ) a ≠ 0) (hb : (x : Fin 4 → ℝ) b ≠ 0) :
    carrierValue Φ (cornerPoint H.quasiRegular t a) (cornerPoint H.quasiRegular t b)
      (tetMap H.quasiRegular t x) = Φ.value t a b := by
  classical
  rw [carrierValue, descend_tetMap H.quasiRegular (fun f x y hx hy => ?_)]
  · rw [Finset.sum_eq_single a, Finset.sum_eq_single b, if_pos ⟨ha, hb, rfl, rfl⟩]
    · exact fun c _ hc => if_neg fun h => hc (cornerPoint_injective H.quasiRegular t h.2.2.2)
    · simp
    · exact fun c _ hc => Finset.sum_eq_zero fun d _ =>
        if_neg fun h => hc (cornerPoint_injective H.quasiRegular t h.2.2.1)
    · simp
  refine Fintype.sum_equiv (H.tri.perm f) _ _ fun c =>
    Fintype.sum_equiv (H.tri.perm f) _ _ fun d => ?_
  simp only [hy, Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hc : (x : Fin 4 → ℝ) c = 0
  · simp [hc]
  by_cases hd : (x : Fin 4 → ℝ) d = 0
  · simp [hd]
  have hc' : c ≠ (H.tri.side (f, false)).2 := fun e => hc (e ▸ hx)
  have hd' : d ≠ (H.tri.side (f, false)).2 := fun e => hd (e ▸ hx)
  rw [Φ.value_perm f c d hc' hd', cornerPoint_perm H.quasiRegular f hc',
    cornerPoint_perm H.quasiRegular f hd']

/-- The local cocycle of a colouring. -/
def localValue (p q : M) : Multiplicative G :=
  .ofAdd (carrierValue Φ (anchor H.quasiRegular p) (anchor H.quasiRegular q) q)

/-- The values of a colouring near a point form a local cocycle. -/
theorem isLocalCocycle_localValue [T2Space M] : IsLocalCocycle (localValue Φ) where
  self p := by
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq H.quasiRegular p
    obtain ⟨a, ha, hu⟩ := exists_corner_anchor H.quasiRegular t x
    have h : Φ.value t a a = 0 := by simpa using Φ.value_add t a a a
    rw [localValue, ← hu, carrierValue_eq Φ ha ha, h, ofAdd_zero]
  trans p := by
    have hp := eventually_eventually_nhds.2 (eventually_exists_coords H.quasiRegular p)
    filter_upwards [hp] with y hy
    filter_upwards [hy, eventually_exists_coords H.quasiRegular y] with z hz hz'
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq H.quasiRegular z
    obtain ⟨v, rfl, hv⟩ := hz' t x rfl
    obtain ⟨w, rfl, hw⟩ := hy.self_of_nhds t v rfl
    obtain ⟨a, ha, hua⟩ := exists_corner_anchor H.quasiRegular t w
    obtain ⟨b, hb, hub⟩ := exists_corner_anchor H.quasiRegular t v
    obtain ⟨c, hc, huc⟩ := exists_corner_anchor H.quasiRegular t x
    simp only [localValue, ← hua, ← hub, ← huc]
    rw [carrierValue_eq Φ (hv a (hw a ha)) hc, carrierValue_eq Φ (hw a ha) hb,
      carrierValue_eq Φ (hv b hb) hc, ← ofAdd_add, ← Φ.value_add]

/-- **Every colouring is the colouring of a path cocycle.** -/
theorem exists_cocycleColouring_eq_self [T2Space M] :
    ∃ ψ : PathCocycle M G, cocycleColouring H ψ = Φ := by
  have hφ := isLocalCocycle_localValue Φ
  refine ⟨⟨fun {x y} γ => Multiplicative.toAdd
    (hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩).1.value, fun {x y γ γ'} h => ?_,
    fun {x y z} γ γ' => ?_⟩, colouring_ext fun t a b => ?_⟩
  · rw [Path.Homotopic.Quotient.eq.2 h]
  · rw [Path.Homotopic.Quotient.mk_trans, hφ.isCoveringMap.monodromy_trans_apply]
    generalize hp : hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩ = e
    obtain ⟨⟨q, g⟩, hq⟩ := e
    obtain rfl : q = y := hq
    rw [hφ.monodromy_mul_left, toAdd_mul]
  · let seg : I → stdSimplex ℝ (Fin 4) := fun s =>
      ⟨segmentPoint H.quasiRegular.1 t a b s, (segmentPoint H.quasiRegular.1 t a b s).2.1⟩
    choose c hc hu using fun s => exists_corner_anchor H.quasiRegular t (seg s)
    have hh : ∀ r, ∀ᶠ s in 𝓝 r, (Multiplicative.ofAdd (Φ.value t a (c s)) : Multiplicative G) =
        .ofAdd (Φ.value t a (c r)) * localValue Φ
          (edgePath H.tri H.quasiRegular.1 t a b r) (edgePath H.tri H.quasiRegular.1 t a b s) := by
      intro r
      filter_upwards [(edgePath H.tri H.quasiRegular.1 t a b).continuous.continuousAt.eventually
        (eventually_exists_coords H.quasiRegular _)] with s hs
      obtain ⟨y, hy, hle⟩ := hs t (seg s) rfl
      obtain rfl : y = seg r := tetMap_injective H.quasiRegular t (hy.trans rfl)
      change _ = _ * localValue Φ (tetMap H.quasiRegular t (seg r))
        (tetMap H.quasiRegular t (seg s))
      rw [localValue, ← hu r, ← hu s, carrierValue_eq Φ (hle _ (hc r)) (hc s), ← ofAdd_add,
        ← Φ.value_add]
    have h0 : c 0 = a := eq_of_apply_single_ne_zero (by simpa [seg, segmentPoint] using hc 0)
    have h1 : c 1 = b := eq_of_apply_single_ne_zero (by simpa [seg, segmentPoint] using hc 1)
    have key := hφ.monodromy_mk (edgePath H.tri H.quasiRegular.1 t a b)
      (fun s => .ofAdd (Φ.value t a (c s))) hh
    have haa : Φ.value t a a = 0 := by simpa using Φ.value_add t a a a
    simp only [h0, h1, haa, ofAdd_zero] at key
    exact congrArg (fun e => Multiplicative.toAdd e.value) key

/-- **Every colouring represents a class.** -/
theorem exists_represents [T2Space M] : ∃ φ, Φ.Represents φ := by
  obtain ⟨ψ, hψ⟩ := exists_cocycleColouring_eq_self Φ
  refine ⟨ψ.toClass, ?_⟩
  rw [← hψ]
  exact cocycleColouring_represents H rfl

end Existence

section Uniqueness

variable {G : Type*} [AddCommGroup G] (hT : T.IsQuasiRegular)

/-- The straight path between two points of the standard tetrahedron. -/
def simplexSegment (x y : stdSimplex ℝ (Fin 4)) : Path x y where
  toFun s := ⟨(1 - (s : ℝ)) • (x : Fin 4 → ℝ) + (s : ℝ) • (y : Fin 4 → ℝ),
    convex_stdSimplex ℝ (Fin 4) x.2 y.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (funext fun i => by
    change (1 - (0 : ℝ)) * (x : Fin 4 → ℝ) i + 0 * (y : Fin 4 → ℝ) i = (x : Fin 4 → ℝ) i
    ring)
  target' := Subtype.ext (funext fun i => by
    change (1 - (1 : ℝ)) * (x : Fin 4 → ℝ) i + 1 * (y : Fin 4 → ℝ) i = (y : Fin 4 → ℝ) i
    ring)

/-- The straight path between two points of a tetrahedron of a triangulation. -/
def tetSegment (t : T.Tet) (x y : stdSimplex ℝ (Fin 4)) :
    Path (tetMap hT t x) (tetMap hT t y) :=
  (simplexSegment x y).map (continuous_tetMap hT t)

/-- The sides of a triangle in a tetrahedron have homotopic sums. -/
theorem tetSegment_trans (ψ : PathCocycle M G) (t : T.Tet) (x y z : stdSimplex ℝ (Fin 4)) :
    ψ.toFun (tetSegment hT t x z) =
      ψ.toFun (tetSegment hT t x y) + ψ.toFun (tetSegment hT t y z) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h := (SimplyConnectedSpace.paths_homotopic (simplexSegment x z)
    ((simplexSegment x y).trans (simplexSegment y z))).map ⟨_, continuous_tetMap hT t⟩
  simp only [ContinuousMap.coe_mk, Path.map_trans] at h
  exact (ψ.homotopic h).trans (ψ.trans _ _)

/-- The value of a cocycle from the chosen vertex to a point. -/
def anchorPotential (ψ : PathCocycle M G) (q : M) : G :=
  descend hT (fun t x => ∑ a, open Classical in
    if cornerPoint hT t a = anchor hT (tetMap hT t x)
    then ψ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩ x) else 0) q

/-- The potential in any tetrahedron at the point. -/
theorem anchorPotential_eq (ψ : PathCocycle M G) {t : T.Tet} {x : stdSimplex ℝ (Fin 4)}
    {a : Fin 4} (h : cornerPoint hT t a = anchor hT (tetMap hT t x)) :
    anchorPotential hT ψ (tetMap hT t x) =
      ψ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩ x) := by
  classical
  rw [anchorPotential, descend_tetMap hT (fun f x y hx hy => ?_)]
  · rw [Finset.sum_eq_single a, if_pos h]
    · exact fun b _ hb => if_neg fun e => hb (cornerPoint_injective hT t (e.trans h.symm))
    · simp
  refine Fintype.sum_equiv (T.perm f) _ _ fun b => ?_
  obtain ⟨d, hd, hu⟩ := exists_corner_anchor hT _ x
  have hd' : d ≠ (T.side (f, false)).2 := fun e => hd (e ▸ hx)
  have hu' := ((cornerPoint_perm hT f hd').trans hu).trans
    (congrArg (anchor hT) (tetMap_perm hT f hx hy).symm)
  by_cases hbd : b = d
  · subst b
    rw [if_pos hu, if_pos hu']
    refine ψ.apply_congr _ _ fun s => (tetMap_perm hT f ?_ ?_).symm
    · change (1 - (s : ℝ)) * (Pi.single d 1 : Fin 4 → ℝ) _ + (s : ℝ) * (x : Fin 4 → ℝ) _ = 0
      rw [Pi.single_eq_of_ne hd'.symm, hx, mul_zero, mul_zero, add_zero]
    · funext c
      change (1 - (s : ℝ)) * (Pi.single (T.perm f d) 1 : Fin 4 → ℝ) c + (s : ℝ) * (y : Fin 4 → ℝ) c =
        (1 - (s : ℝ)) * (Pi.single d 1 : Fin 4 → ℝ) ((T.perm f).symm c) +
          (s : ℝ) * (x : Fin 4 → ℝ) ((T.perm f).symm c)
      simp [hy, Pi.single_apply, Equiv.symm_apply_eq]
  · rw [if_neg fun e => hbd (cornerPoint_injective hT _ (e.trans hu.symm)),
      if_neg fun e => hbd ((T.perm f).injective (cornerPoint_injective hT _ (e.trans hu'.symm)))]

/-- In a tetrahedron a cocycle that vanishes on the edges is the change of the potential. -/
theorem apply_tetSegment {ψ : PathCocycle M G}
    (h : ∀ t a b, ψ.toFun (edgePath T hT.1 t a b) = 0) (t : T.Tet) (x y : stdSimplex ℝ (Fin 4)) :
    ψ.toFun (tetSegment hT t x y) =
      anchorPotential hT ψ (tetMap hT t y) - anchorPotential hT ψ (tetMap hT t x) := by
  obtain ⟨a, -, hu⟩ := exists_corner_anchor hT t x
  obtain ⟨b, -, hv⟩ := exists_corner_anchor hT t y
  have he : ψ.toFun (tetSegment hT t ⟨_, single_mem_stdSimplex ℝ a⟩
      ⟨_, single_mem_stdSimplex ℝ b⟩) = 0 :=
    (ψ.apply_congr _ _ fun s => rfl).trans (h t a b)
  have h1 := tetSegment_trans hT ψ t ⟨_, single_mem_stdSimplex ℝ a⟩ x y
  have h2 := tetSegment_trans hT ψ t ⟨_, single_mem_stdSimplex ℝ a⟩
    ⟨_, single_mem_stdSimplex ℝ b⟩ y
  rw [he, zero_add] at h2
  rw [anchorPotential_eq hT ψ hu, anchorPotential_eq hT ψ hv, ← h2, h1]
  abel

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Near a point of a manifold paths with the same ends are homotopic. -/
theorem exists_isOpen_paths_homotopic (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∀ {x y : M} (γ γ' : Path x y), range γ ⊆ U → range γ' ⊆ U → γ.Homotopic γ' := by
  let e := chartAt (EuclideanSpace ℝ (Fin 3)) p
  have hp : p ∈ e.source := mem_chart_source _ p
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 e.open_target (e p) (e.map_source hp)
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) r,
    e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hp, Metric.mem_ball_self hr⟩, ?_⟩
  intro x y γ γ' hγ hγ'
  let B := Metric.ball (e p) r
  have : ContractibleSpace B :=
    (convex_ball (e p) r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
  let lift (δ : Path x y) (hδ : range δ ⊆ e.source ∩ e ⁻¹' B) :
      Path (⟨e x, by simpa using (hδ ⟨0, rfl⟩).2⟩ : B) ⟨e y, by simpa using (hδ ⟨1, rfl⟩).2⟩ :=
    { toFun := fun s => ⟨e (δ s), (hδ ⟨s, rfl⟩).2⟩
      continuous_toFun := (e.continuousOn.comp_continuous δ.continuous fun s =>
        (hδ ⟨s, rfl⟩).1).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hc : Continuous fun b : B => e.symm b :=
    e.continuousOn_symm.comp_continuous continuous_subtype_val fun b => hsub b.2
  have h := (SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift γ' hγ')).map ⟨_, hc⟩
  have hx : x = e.symm (e x) := (e.left_inv (by simpa using (hγ ⟨0, rfl⟩).1)).symm
  have hy : y = e.symm (e y) := (e.left_inv (by simpa using (hγ ⟨1, rfl⟩).1)).symm
  have h' := h.pathCast hx hy
  convert h' using 1 <;> ext s
  · exact (e.left_inv (hγ ⟨s, rfl⟩).1).symm
  · exact (e.left_inv (hγ' ⟨s, rfl⟩).1).symm

/-- A cocycle that vanishes on the edges of a triangulated manifold is the change of the
potential along every path. -/
theorem apply_eq_sub_of_edges [T2Space M] {ψ : PathCocycle M G}
    (h : ∀ t a b, ψ.toFun (edgePath T hT.1 t a b) = 0) {x y : M} (γ : Path x y) :
    ψ.toFun γ = anchorPotential hT ψ y - anchorPotential hT ψ x := by
  let g : I → G := fun s => ψ.toFun (γ.subpath 0 s) -
    (anchorPotential hT ψ (γ s) - anchorPotential hT ψ (γ 0))
  have hg : IsLocallyConstant g := IsLocallyConstant.iff_eventually_eq _ |>.2 fun r => by
    obtain ⟨U, hU, hr, hom⟩ := exists_isOpen_paths_homotopic (γ r)
    have hO : ∀ t : T.Tet, IsOpen {z : stdSimplex ℝ (Fin 4) | ∃ w, tetMap hT t w = γ r ∧
        ∀ u, tetMap hT t (simplexSegment w z u) ∈ U} := fun t => by
      simp only [ofPred_exists]
      refine isOpen_iUnion fun w => ?_
      by_cases hw : tetMap hT t w = γ r
      · simp only [hw, true_and]
        refine isOpen_iff_mem_nhds.2 fun z hz => ?_
        have hc : Continuous fun q : stdSimplex ℝ (Fin 4) × I =>
            tetMap hT t (simplexSegment w q.1 q.2) :=
          (continuous_tetMap hT t).comp (Continuous.subtype_mk (by fun_prop) _)
        filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
          (x₀ := z) (P := fun z u => tetMap hT t (simplexSegment w z u) ∈ U)
          fun u _ => hc.continuousAt (hU.mem_nhds (hz u))] with z' hz' u
        exact hz' u (mem_univ u)
      · simp [hw]
    have h1 : ∀ᶠ q in 𝓝 (γ r), ∀ t z, tetMap hT t z = q → ∃ w, tetMap hT t w = γ r ∧
        ∀ u, tetMap hT t (simplexSegment w z u) ∈ U :=
      eventually_all.2 fun t => eventually_coords_mem hT t (hO t) fun z hz => ⟨z, hz, fun u => by
        have : simplexSegment z z u = z := Subtype.ext (by
          change (1 - (u : ℝ)) • (z : Fin 4 → ℝ) + (u : ℝ) • (z : Fin 4 → ℝ) = z
          rw [← add_smul, sub_add_cancel, one_smul])
        rwa [this, hz]⟩
    have h2 : ∀ᶠ s in 𝓝 r, range (γ.subpath r s) ⊆ U := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage γ.continuous) r hr
      filter_upwards [Metric.ball_mem_nhds r hε] with s hs
      rw [Path.range_subpath]
      rintro _ ⟨u, hu, rfl⟩
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs ⊢
      exact (abs_sub_left_of_mem_uIcc (show (u : ℝ) ∈ uIcc (r : ℝ) s by
        rcases le_total r s with hrs | hrs
        · rw [uIcc_of_le hrs] at hu; rw [uIcc_of_le (Subtype.coe_le_coe.2 hrs)]; exact hu
        · rw [uIcc_of_ge hrs] at hu; rw [uIcc_of_ge (Subtype.coe_le_coe.2 hrs)]; exact hu)).trans_lt
        hs
    filter_upwards [γ.continuous.continuousAt.eventually h1, h2] with s hs hsub
    obtain ⟨t, z, hz⟩ := exists_tetMap_eq hT (γ s)
    obtain ⟨w, hw, hin⟩ := hs t z hz
    have hseg : ψ.toFun (γ.subpath r s) = anchorPotential hT ψ (γ s) -
        anchorPotential hT ψ (γ r) := by
      rw [ψ.homotopic (hom (γ.subpath r s) ((tetSegment hT t w z).cast hw.symm hz.symm) hsub
        (range_subset_iff.2 hin)),
        ψ.apply_congr ((tetSegment hT t w z).cast hw.symm hz.symm) (tetSegment hT t w z)
          fun _ => rfl, apply_tetSegment hT h, hw, hz]
    have hadd : ψ.toFun (γ.subpath 0 s) = ψ.toFun (γ.subpath 0 r) + ψ.toFun (γ.subpath r s) :=
      (ψ.homotopic ⟨(Path.Homotopy.subpathTransSubpath γ 0 r s).symm⟩).trans (ψ.trans _ _)
    simp only [g, hadd, hseg]
    abel
  have h01 := hg.apply_eq_of_preconnectedSpace 1 0
  simp only [g, Path.subpath_self, ψ.apply_refl, sub_self] at h01
  rw [ψ.apply_congr γ (γ.subpath 0 1) (fun s => by simp [Path.subpath_zero_one]),
    sub_eq_zero.1 h01, γ.source, γ.target]

/-- **A colouring of an H-triangulation of a manifold represents only one class.** -/
theorem eq_of_represents [T2Space M] {L : Set M} {H : HTriangulation M L} {Φ : H.Colouring G}
    {φ φ' : FirstCohomologyClass M G} (h : Φ.Represents φ) (h' : Φ.Represents φ') : φ = φ' := by
  obtain ⟨ψ, rfl, hψ⟩ := exists_cocycleColouring_eq h
  obtain ⟨ψ', rfl, rfl⟩ := exists_cocycleColouring_eq h'
  let δ : PathCocycle M G :=
    ⟨fun γ => ψ.toFun γ - ψ'.toFun γ, fun hγ => by rw [ψ.homotopic hγ, ψ'.homotopic hγ],
      fun γ γ' => by rw [ψ.trans, ψ'.trans]; abel⟩
  have hδ : ∀ t a b, δ.toFun (edgePath H.tri H.quasiRegular.1 t a b) = 0 := fun t a b =>
    sub_eq_zero.2 (congrArg (fun Φ : H.Colouring G => Φ.value t a b) hψ)
  refine firstCohomologyClass_ext fun γ => sub_eq_zero.1 ?_
  simpa [δ] using apply_eq_sub_of_edges H.quasiRegular hδ γ

end Uniqueness

end SpineCalculus

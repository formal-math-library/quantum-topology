/-
The double covers of the boundary of a triangulation that face cocycles define.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.FaceCocycle
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.SegmentClass
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra

/-!
# Shifts of sheets along paths in the boundary

The faces without partner of listed tetrahedra of a triangulation span a subcomplex of its
realization, and each face cocycle gives a double cover of that. A class of paths between two
vertices shifts the sheets by an amount for every cocycle; along a segment in a face it is the
value of the cocycle.

## Main definitions

* `lakeComplex`: the subcomplex.
* `sheetMap`: the double cover of a cocycle.
* `Shifts`: a class shifts the sheets by given amounts.
-/

open Set Topology Canon

namespace NormalSurfaces.Knottedness

open Stage

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M) {n : ℕ}
  (v : Fin n → Fin 4 → Fin T.numVertices)

/-- The subcomplex of the realization on the faces without partner. -/
def lakeComplex : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ) where
  faces := {s | s ∈ T.geometricComplex.faces ∧
    ∃ p, partner v p = none ∧ s ⊆ (faceSet v p).map unitVertex}
  isRelLowerSet_faces := fun _ ⟨hs, p, hp, hsp⟩ =>
    ⟨(T.geometricComplex.isRelLowerSet_faces hs).1, fun _ hts hne =>
      ⟨T.geometricComplex.down_closed hs hts hne, p, hp, hts.trans hsp⟩⟩
  indep hs := T.geometricComplex.indep hs.1
  inter_subset_convexHull hs ht := T.geometricComplex.inter_subset_convexHull hs.1 ht.1

variable {v}

/-- The vertices of the subcomplex are unit vectors. -/
theorem subset_of_mem_lakeComplex {s : Finset (Fin T.numVertices → ℝ)}
    (hs : s ∈ (lakeComplex T v).faces) : s ⊆ Finset.univ.map unitVertex :=
  let ⟨_, _, _, hsp⟩ := hs
  hsp.trans (Finset.map_subset_map.2 (Finset.subset_univ _))

/-- A value for pairs of vertices as one for pairs of points. -/
noncomputable def pointValue (w : Fin T.numVertices → Fin T.numVertices → ZMod 2)
    (x y : Fin T.numVertices → ℝ) : ZMod 2 :=
  Function.extend (Prod.map unitVertex unitVertex) (Function.uncurry w) 0 (x, y)

/-- The value at two vertices. -/
@[simp]
theorem pointValue_unitVertex (w : Fin T.numVertices → Fin T.numVertices → ZMod 2)
    (a b : Fin T.numVertices) : pointValue T w (unitVertex a) (unitVertex b) = w a b :=
  (unitVertex.injective.prodMap unitVertex.injective).extend_apply (Function.uncurry w) 0 (a, b)

variable {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}

/-- A face cocycle is a cocycle on the subcomplex. -/
theorem isEdgeCocycle_pointValue (hw : IsFaceCocycle v w) :
    IsEdgeCocycle (lakeComplex T v) (pointValue T w) := by
  rintro s ⟨-, p, hp, hsp⟩ x hx y hy z hz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (hsp hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (hsp hy)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 (hsp hz)
  simpa using hw p hp a ha b hb c hc

/-- The double cover of a face cocycle. -/
noncomputable abbrev sheetMap (hw : IsFaceCocycle v w) :=
  (DoubleCover.mapsTo_fst (V := Finset.univ.map unitVertex) (isEdgeCocycle_pointValue T hw)
    fun _ => subset_of_mem_lakeComplex T).restrict Prod.fst _ _

/-- It is a covering. -/
theorem isCoveringMap_sheetMap (hw : IsFaceCocycle v w) : IsCoveringMap (sheetMap T hw) :=
  DoubleCover.isCoveringMap_restrict (isEdgeCocycle_pointValue T hw)
    (fun _ => subset_of_mem_lakeComplex T)
    (T.finite_faces_geometricComplex.subset fun _ h => h.1)

/-- The vertex in a sheet over a vertex. -/
noncomputable abbrev sheetVertex (a : Fin T.numVertices) (i : ZMod 2) :=
  DoubleCover.liftVertex (Finset.univ.map unitVertex) (unitVertex a) i

/-- The sheet of a lifted vertex is determined. -/
theorem sheetVertex_inj {a : Fin T.numVertices} {i j : ZMod 2}
    (h : sheetVertex T a i = sheetVertex T a j) : i = j :=
  (DoubleCover.liftVertex_inj (Finset.mem_map_of_mem _ (Finset.mem_univ a)) h).2

/-- Along the class the sheets over the one vertex go to those over the other shifted by the
amounts given for the cocycles. -/
def Shifts {x y : (lakeComplex T v).space} (a b : Fin T.numVertices)
    (q : Path.Homotopic.Quotient x y)
    (σ : (Fin T.numVertices → Fin T.numVertices → ZMod 2) → ZMod 2) : Prop :=
  ∀ w (hw : IsFaceCocycle v w) (j : ZMod 2) (e : sheetMap T hw ⁻¹' {x}),
    (e.1 : _ × _) = sheetVertex T a j →
      (((isCoveringMap_sheetMap T hw).monodromy q e).1 : _ × _) = sheetVertex T b (j + σ w)

variable {T} {x y z : (lakeComplex T v).space} {a b c : Fin T.numVertices}
  {q : Path.Homotopic.Quotient x y}
  {σ σ' : (Fin T.numVertices → Fin T.numVertices → ZMod 2) → ZMod 2}

/-- The constant class shifts nothing. -/
theorem Shifts.refl : Shifts T a a (Path.Homotopic.Quotient.refl x) 0 := fun w hw j e he => by
  rw [(isCoveringMap_sheetMap T hw).monodromy_refl, Pi.zero_apply, add_zero]
  exact he

/-- Shifts of classes in a row add. -/
theorem Shifts.trans {q' : Path.Homotopic.Quotient y z} (h : Shifts T a b q σ)
    (h' : Shifts T b c q' σ') : Shifts T a c (q.trans q') (σ + σ') := fun w hw j e he => by
  rw [(isCoveringMap_sheetMap T hw).monodromy_trans_apply, Pi.add_apply, ← add_assoc]
  exact h' w hw _ _ (h w hw j e he)

variable (hbd : ∀ p, partner v p = none → faceSet v p ∈ T.complex.faces)
include hbd

/-- A face without partner is a face of the subcomplex. -/
theorem map_faceSet_mem {p : Fin n × Fin 4} (hp : partner v p = none) :
    (faceSet v p).map unitVertex ∈ (lakeComplex T v).faces :=
  ⟨T.map_mem_faces_geometricComplex.2 (hbd p hp), p, hp, Finset.Subset.refl _⟩

/-- Its segments lie in the subcomplex. -/
theorem segment_subset_lakeComplex {p : Fin n × Fin 4} (hp : partner v p = none)
    (ha : a ∈ faceSet v p) (hb : b ∈ faceSet v p) :
    segment ℝ (unitVertex a) (unitVertex b) ⊆ (lakeComplex T v).space :=
  ((convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ ha)))
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem _ hb)))).trans
    ((lakeComplex T v).convexHull_subset_space (map_faceSet_mem hbd hp))

/-- Lifts of the points of a segment in a face lie in the cover. -/
theorem lineMap_sheetVertex_mem (hw : IsFaceCocycle v w) {p : Fin n × Fin 4}
    (hp : partner v p = none) (ha : a ∈ faceSet v p) (hb : b ∈ faceSet v p) (j : ZMod 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (sheetVertex T a j) (sheetVertex T b (j + w a b)) t ∈
      (DoubleCover.complex (Finset.univ.map unitVertex) (isEdgeCocycle_pointValue T hw)
        fun _ => subset_of_mem_lakeComplex T).space := by
  classical
  have hs := map_faceSet_mem hbd hp
  have hma := Finset.mem_map_of_mem unitVertex ha
  have hmb := Finset.mem_map_of_mem unitVertex hb
  have h := DoubleCover.sum_mem_space (V := Finset.univ.map unitVertex)
    (isEdgeCocycle_pointValue T hw) (fun _ => subset_of_mem_lakeComplex T) hs hma j
    (w := fun u => (if u = unitVertex a then 1 - t else 0) + if u = unitVertex b then t else 0)
    (fun u _ => add_nonneg (by split_ifs <;> linarith [ht.2]) (by split_ifs <;> linarith [ht.1]))
    (by simp [Finset.sum_add_distrib, ha, hb])
  simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', hma, hmb,
    if_true, pointValue_unitVertex, hw.apply_self hp ha, add_zero] at h
  rw [AffineMap.lineMap_apply_module]
  exact h

/-- A segment in a face shifts by the value of the cocycle. -/
theorem shifts_segmentClass {p : Fin n × Fin 4} (hp : partner v p = none) (ha : a ∈ faceSet v p)
    (hb : b ∈ faceSet v p) :
    Shifts T a b (segmentClass (segment_subset_lakeComplex hbd hp ha hb)) fun w => w a b := by
  intro w hw j e he
  let Γ : C(unitInterval, _) :=
    ⟨fun t => (⟨_, lineMap_sheetVertex_mem hbd hw hp ha hb j t.2⟩ :
      ↥(DoubleCover.complex (Finset.univ.map unitVertex) (isEdgeCocycle_pointValue T hw)
        fun _ => subset_of_mem_lakeComplex T).space), by
      refine Continuous.subtype_mk ?_ _
      simp only [AffineMap.lineMap_apply_module]
      fun_prop⟩
  let g := segmentPath (segment_subset_lakeComplex hbd hp ha hb)
  have hΓ : Γ = (isCoveringMap_sheetMap T hw).liftPath g e.1 (g.source.trans e.2.symm) :=
    ((isCoveringMap_sheetMap T hw).eq_liftPath_iff' _).2 ⟨funext fun t => Subtype.ext (by
        simp [Γ, g, segmentPath, MapsTo.restrict, Subtype.map, AffineMap.lineMap_apply_module,
          DoubleCover.liftVertex]),
      Subtype.ext (by simpa [Γ] using he.symm)⟩
  calc (((isCoveringMap_sheetMap T hw).monodromy _ e).1 : _ × _)
      = ((isCoveringMap_sheetMap T hw).liftPath g e.1 (g.source.trans e.2.symm) 1).1 := rfl
    _ = _ := by rw [← hΓ]; simp [Γ]

/-- The lifts of a vertex of a face are in the cover. -/
theorem sheetVertex_mem (hw : IsFaceCocycle v w) (ha : ∃ p, partner v p = none ∧ a ∈ faceSet v p)
    (j : ZMod 2) :
    sheetVertex T a j ∈ (DoubleCover.complex (Finset.univ.map unitVertex)
      (isEdgeCocycle_pointValue T hw) fun _ => subset_of_mem_lakeComplex T).space := by
  obtain ⟨p, hp, ha⟩ := ha
  simpa using lineMap_sheetVertex_mem hbd hw hp ha ha j (t := 0) ⟨le_rfl, zero_le_one⟩

variable (ha : ∃ p, partner v p = none ∧ a ∈ faceSet v p) (hx : (x : Fin T.numVertices → ℝ) = unitVertex a)
include ha hx

/-- A point over a vertex is in one of its sheets. -/
theorem exists_eq_sheetVertex (hw : IsFaceCocycle v w) (e : sheetMap T hw ⁻¹' {x}) :
    ∃ j, (e.1 : _ × _) = sheetVertex T a j := by
  have he : e.1.1.1 = (x : Fin T.numVertices → ℝ) := congrArg Subtype.val e.2
  rcases DoubleCover.eq_or_eq_deck _ _ (sheetVertex_mem hbd hw ha 0) e.1.2
    (he.trans hx).symm with h | h
  · exact ⟨0, h⟩
  · exact ⟨_, h.trans (DoubleCover.deck_liftVertex _ _ _)⟩

/-- The reverse class shifts alike. -/
theorem Shifts.symm (h : Shifts T a b q σ) : Shifts T b a q.symm σ := fun w hw j e he => by
  obtain ⟨i, hi⟩ := exists_eq_sheetVertex hbd ha hx hw
    ((isCoveringMap_sheetMap T hw).monodromy q.symm e)
  have h' := h w hw i _ hi
  rw [← (isCoveringMap_sheetMap T hw).monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans,
    (isCoveringMap_sheetMap T hw).monodromy_refl, id, he] at h'
  rw [hi, sheetVertex_inj T h', add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- A loop fixes the sheets exactly when it shifts by nothing. -/
theorem Shifts.monodromy_eq_id_iff {l : Path.Homotopic.Quotient x x} (h : Shifts T a a l σ)
    (hw : IsFaceCocycle v w) :
    (isCoveringMap_sheetMap T hw).monodromy l = id ↔ σ w = 0 := by
  constructor
  · intro hl
    have h' := h w hw 0 ⟨⟨_, sheetVertex_mem hbd hw ha 0⟩, Subtype.ext hx.symm⟩ rfl
    rw [hl, id, zero_add] at h'
    exact (sheetVertex_inj T h').symm
  · intro hσ
    funext e
    obtain ⟨j, hj⟩ := exists_eq_sheetVertex hbd ha hx hw e
    refine Subtype.ext (Subtype.ext ?_)
    rw [h w hw j e hj, hσ, add_zero, id, hj]

/-- The fibre over a vertex is the two sheets. -/
theorem nonempty_sheetEquiv (hw : IsFaceCocycle v w) :
    Nonempty ((sheetMap T hw ⁻¹' {x} : Set _) ≃ ZMod 2) := by
  refine ⟨(Equiv.ofBijective (fun j => (⟨⟨_, sheetVertex_mem hbd hw ha j⟩,
    Subtype.ext hx.symm⟩ : sheetMap T hw ⁻¹' {x})) ⟨fun i j hij => ?_, fun e => ?_⟩).symm⟩
  · exact sheetVertex_inj T (congrArg (fun e : sheetMap T hw ⁻¹' {x} => e.1.1) hij)
  · obtain ⟨j, hj⟩ := exists_eq_sheetVertex hbd ha hx hw e
    exact ⟨j, Subtype.ext (Subtype.ext hj.symm)⟩

omit ha hx

/-- Two cocycles that agree on the shifts of all loops differ by the change of values at the
vertices: along a path from a chosen vertex of each component they give those values. -/
theorem exists_add_eq_of_forall_shifts (w w' : Fin T.numVertices → Fin T.numVertices → ZMod 2)
    (hloop : ∀ (a : Fin T.numVertices), (∃ p, partner v p = none ∧ a ∈ faceSet v p) →
      ∀ (x : (lakeComplex T v).space), (x : Fin T.numVertices → ℝ) = unitVertex a →
        ∀ (l : Path.Homotopic.Quotient x x) σ, Shifts T a a l σ → σ w = σ w') :
    ∃ f : Fin T.numVertices → ZMod 2, ∀ p, partner v p = none → ∀ a ∈ faceSet v p,
      ∀ b ∈ faceSet v p, w a b + w' a b = f a + f b := by
  classical
  let IsLake : Fin T.numVertices → Prop := fun a => ∃ p, partner v p = none ∧ a ∈ faceSet v p
  have hpt : ∀ a : Subtype IsLake, unitVertex a.1 ∈ (lakeComplex T v).space := fun a =>
    let ⟨_, hp, ha⟩ := a.2
    segment_subset_lakeComplex hbd hp ha ha (left_mem_segment ℝ _ _)
  let pt : Subtype IsLake → (lakeComplex T v).space := fun a => ⟨_, hpt a⟩
  let s : Setoid (Subtype IsLake) := Relation.EqvGen.setoid fun a b =>
    ∃ p, partner v p = none ∧ a.1 ∈ faceSet v p ∧ b.1 ∈ faceSet v p
  have hwalk : ∀ {r a}, s r a → ∃ σ, ∃ q : Path.Homotopic.Quotient (pt r) (pt a),
      Shifts T r.1 a.1 q σ := by
    intro r a hra
    induction hra with
    | rel r a hadj =>
      obtain ⟨p, hp, hr, ha⟩ := hadj
      exact ⟨_, _, shifts_segmentClass hbd hp hr ha⟩
    | refl a => exact ⟨_, _, Shifts.refl⟩
    | symm r a _ ih =>
      obtain ⟨σ, q, hq⟩ := ih
      exact ⟨_, _, hq.symm hbd r.2 rfl⟩
    | trans r a b _ _ ih ih' =>
      obtain ⟨σ, q, hq⟩ := ih
      obtain ⟨σ', q', hq'⟩ := ih'
      exact ⟨_, _, hq.trans hq'⟩
  choose σ q hq using fun a => hwalk (Quotient.mk_out (s := s) a)
  refine ⟨fun a => if ha : IsLake a then σ ⟨a, ha⟩ w + σ ⟨a, ha⟩ w' else 0,
    fun p hp a ha b hb => ?_⟩
  let a' : Subtype IsLake := ⟨a, p, hp, ha⟩
  let b' : Subtype IsLake := ⟨b, p, hp, hb⟩
  simp only
  rw [dif_pos a'.2, dif_pos b'.2]
  have loop : ∀ {r r' : Subtype IsLake}, r = r' →
      ∀ (qa : Path.Homotopic.Quotient (pt r) (pt a')) σa, Shifts T r.1 a qa σa →
      ∀ (qb : Path.Homotopic.Quotient (pt r') (pt b')) σb, Shifts T r'.1 b qb σb →
        w a b + w' a b = σa w + σa w' + (σb w + σb w') := by
    rintro r _ rfl qa σa hqa qb σb hqb
    have hl := (hqa.trans (shifts_segmentClass hbd hp ha hb)).trans (hqb.symm hbd r.2 rfl)
    have := hloop r.1 r.2 _ rfl _ _ hl
    simp only [Pi.add_apply] at this
    revert this
    exact (by decide : ∀ p q x y z u : ZMod 2, x + p + z = y + q + u → p + q = x + y + (z + u))
      _ _ _ _ _ _
  exact loop (congrArg Quotient.out (Quotient.sound (s := s) (Relation.EqvGen.rel a' b'
    ⟨p, hp, ha, hb⟩))) _ _ (hq a') _ _ (hq b')

end NormalSurfaces.Knottedness

/-
The two ends inside a triangulated collapsed cobordism.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CollapsedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation

/-!
# The two ends inside a triangulated collapsed cobordism

Let maps of vertices carry the triangulations of the two surfaces into a triangulation of the
collapsed cobordism in barycentric coordinates. Then the two images are the simplices in the
boundary, and they share exactly the simplices on the circles.

## Main results

* `ShortProofs.TuraevViroExtended.toHomeomorph_mem_boundary_iff_of_points`
* `ShortProofs.TuraevViroExtended.onCircles_of_image_eq`
* `ShortProofs.TuraevViroExtended.exists_image_eq_of_onCircles`
* `ShortProofs.TuraevViroExtended.apply_marked_eq`
-/

open Set Function Topology BordismB TuraevViro Manifold
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The point in the middle of a set of vertices. -/
theorem exists_point_carrier_eq {n : ℕ} {a : Finset (Fin n)} (h : a.Nonempty) :
    ∃ x : stdSimplex ℝ (Fin n), carrier x = a := by
  classical
  have hc : (0 : ℝ) < a.card := Nat.cast_pos.2 (Finset.card_pos.2 h)
  refine ⟨⟨fun i => if i ∈ a then (a.card : ℝ)⁻¹ else 0, fun i => by dsimp only; positivity, by
    simp [Finset.sum_ite_mem, hc.ne']⟩, Finset.ext fun i => ?_⟩
  rw [mem_carrier]
  show (if i ∈ a then (a.card : ℝ)⁻¹ else 0) ≠ 0 ↔ _
  simp [hc.ne']

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} (W : BordismB.TwoBordism S S')
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  {U : TriangulationB W.Collapsed} {src : Fin T.triangulation.numVertices → Fin U.numVertices}
  {tgt : Fin T'.triangulation.numVertices → Fin U.numVertices}
  (hsrc : StrictMono src) (htgt : StrictMono tgt)
  (himg : ∀ a ∈ T.triangulation.faces, a.image src ∈ U.faces)
  (himg' : ∀ a ∈ T'.triangulation.faces, a.image tgt ∈ U.faces)
  (hsp : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map src x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
    U.toHomeomorph ⟨_, hy⟩ =
      Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)))
  (htp : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
    (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map tgt x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
    U.toHomeomorph ⟨_, hy⟩ =
      Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩)))

include hsrc htgt himg himg' hsp htp

/-- **The simplices in the boundary are those of the two ends.** -/
theorem toHomeomorph_mem_boundary_iff_of_points (s : Finset (Fin U.numVertices))
    (z : U.complex.stdRealization) (hz : ∀ v, 0 < (z : Fin U.numVertices → ℝ) v ↔ v ∈ s) :
    U.toHomeomorph z ∈ TopManifold.boundary 3 W.Collapsed ↔
      (∃ a ∈ T.triangulation.faces, a.image src = s) ∨
        ∃ a ∈ T'.triangulation.faces, a.image tgt = s := by
  classical
  have h0 : (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) = halfLineMk 0 := zero_eq_halfLineMk
  obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 z.2
  set zs : stdSimplex ℝ (Fin U.numVertices) := ⟨z.1, hzr.1⟩
  have hzs : carrier zs = s := Finset.ext fun v => by
    rw [mem_carrier, ← hz v]
    exact ⟨fun h => (hzr.1.1 v).lt_of_ne' h, fun h => h.ne'⟩
  rw [boundary_collapsed_of_isEmpty W]
  -- an end, read in `U`
  have key : ∀ {k : ℕ} {A : AbstractSimplicialComplex (Fin k)} {X : Type} [TopologicalSpace X]
      (e : A.stdRealization ≃ₜ X) (F : X → W.Collapsed) {f : Fin k → Fin U.numVertices},
      Injective f → (∀ a ∈ A.faces, a.image f ∈ U.faces) →
      (∀ (x : stdSimplex ℝ (Fin k)) (hx : (x : Fin k → ℝ) ∈ A.stdRealization)
        (hy : (stdSimplex.map f x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
        U.toHomeomorph ⟨_, hy⟩ = F (e ⟨_, hx⟩)) →
      (U.toHomeomorph z ∈ range F ↔ ∃ a ∈ A.faces, a.image f = s) := by
    intro k A X _ e F f hf hA hF
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨⟨x, hx⟩, rfl⟩ := e.surjective q
      obtain ⟨a, -, hxa⟩ := mem_iUnion₂.1 hx
      set xs : stdSimplex ℝ (Fin k) := ⟨x, hxa.1⟩
      have hy := map_mem_stdRealization (L := U.complex) hf hA (x := xs) hx
      have he : (⟨_, hy⟩ : U.complex.stdRealization) = z :=
        U.toHomeomorph.injective ((hF xs hx hy).trans hq)
      refine ⟨carrier xs, (mem_stdRealization_iff A xs).1 hx, ?_⟩
      rw [← carrier_map hf, ← hzs]
      exact congrArg carrier (Subtype.ext (congrArg Subtype.val he :))
    · rintro ⟨a, ha, rfl⟩
      have hsupp : ∀ v, (z : Fin U.numVertices → ℝ) v ≠ 0 → v ∈ range f := fun v hv => by
        obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (hzs.le (mem_carrier.2 hv))
        exact ⟨w, hw⟩
      have hx : (fun i => (z : Fin U.numVertices → ℝ) (f i)) ∈ stdSimplex ℝ (Fin k) :=
        ⟨fun i => hzr.1.1 _, (Fintype.sum_of_injective f hf _ _
          (fun v hv => by_contra fun h => hv (hsupp v h)) fun i => rfl).trans hzr.1.2⟩
      have hmap : stdSimplex.map f ⟨_, hx⟩ = zs := by
        refine Subtype.ext (funext fun v => ?_)
        by_cases hv : v ∈ range f
        · obtain ⟨i, rfl⟩ := hv
          exact map_apply_injective hf ⟨_, hx⟩ i
        · refine Eq.trans ?_ (by_contra fun h => hv (hsupp v (Ne.symm h)) :
            (0 : ℝ) = (z : Fin U.numVertices → ℝ) v)
          exact by_contra fun h => hv ((exists_of_map_ne_zero h).imp fun i hi => hi.1)
      have hxA : (fun i => (z : Fin U.numVertices → ℝ) (f i)) ∈ A.stdRealization := by
        refine (mem_stdRealization_iff A ⟨_, hx⟩).2 ?_
        have e' : (carrier (⟨_, hx⟩ : stdSimplex ℝ (Fin k))).image f = a.image f := by
          rw [← carrier_map hf, hmap, hzs]
        rw [Finset.image_injective hf e']
        exact ha
      have hy := map_mem_stdRealization (L := U.complex) hf hA (x := ⟨_, hx⟩) hxA
      refine ⟨e ⟨_, hxA⟩, ?_⟩
      exact (hF ⟨_, hx⟩ hxA hy).symm.trans
        (congrArg U.toHomeomorph (Subtype.ext (congrArg DFunLike.coe hmap)))
  refine or_congr (key (A := T.triangulation.complex) T.triangulation.toHomeomorph _
    hsrc.injective himg fun x hx hy => ?_) (key (A := T'.triangulation.complex)
      T'.triangulation.toHomeomorph _ htgt.injective himg' fun x hx hy => ?_)
  · rw [hsp x hx hy, h0]
  · rw [htp x hx hy, h0]

/-- A point of the circles has one pair of coordinates. -/
theorem map_eq_map_of_isCirclePoint {x : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    {x' : stdSimplex ℝ (Fin T'.triangulation.numVertices)} {y : N.carrier}
    (h : T.IsCirclePoint x y) (h' : T'.IsCirclePoint x' y) :
    stdSimplex.map src x = stdSimplex.map tgt x' := by
  classical
  obtain ⟨hx, he⟩ := h
  obtain ⟨hx', he'⟩ := h'
  have hy := map_mem_stdRealization (L := U.complex) hsrc.injective himg (x := x) hx
  have hy' := map_mem_stdRealization (L := U.complex) htgt.injective himg' (x := x') hx'
  have key : U.toHomeomorph ⟨_, hy⟩ = U.toHomeomorph ⟨_, hy'⟩ := by
    rw [hsp x hx hy, htp x' hx' hy', he, he', zero_eq_halfLineMk,
      mk_sourceCollar_eq_mk_targetCollar_iff]
    exact ⟨y, rfl, rfl⟩
  exact Subtype.ext (congrArg Subtype.val (U.toHomeomorph.injective key) :)

/-- **A simplex of both ends lies on the circles.** -/
theorem onCircles_of_image_eq {a : Finset (Fin T.triangulation.numVertices)}
    (ha : a ∈ T.triangulation.faces) {a' : Finset (Fin T'.triangulation.numVertices)}
    (ha' : a' ∈ T'.triangulation.faces) (he : a.image src = a'.image tgt) : T.OnCircles a := by
  classical
  obtain ⟨x, hx⟩ := exists_point_carrier_eq (T.triangulation.nonempty_of_mem a ha)
  have hxT : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization :=
    (mem_stdRealization_iff T.triangulation.complex x).2 (hx ▸ ha)
  have hy := map_mem_stdRealization (L := U.complex) hsrc.injective himg (x := x) hxT
  set z : U.complex.stdRealization := ⟨_, hy⟩
  -- the point is one of the target too
  have hsupp : ∀ v, (stdSimplex.map src x) v ≠ 0 → v ∈ range tgt := fun v hv => by
    have hm := mem_carrier.2 hv
    rw [carrier_map hsrc.injective, hx, he] at hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨i, rfl⟩
  have hs : (fun i => stdSimplex.map src x (tgt i)) ∈
      stdSimplex ℝ (Fin T'.triangulation.numVertices) :=
    ⟨fun i => (stdSimplex.map src x).2.1 _, (Fintype.sum_of_injective tgt htgt.injective _ _
      (fun v hv => by_contra fun h => hv (hsupp v h)) fun i => rfl).trans
        (stdSimplex.map src x).2.2⟩
  have hmap : stdSimplex.map tgt ⟨_, hs⟩ = stdSimplex.map src x := by
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ range tgt
    · obtain ⟨i, rfl⟩ := hv
      exact map_apply_injective htgt.injective ⟨_, hs⟩ i
    · refine Eq.trans ?_ (by_contra fun h => hv (hsupp v (Ne.symm h)) :
        (0 : ℝ) = stdSimplex.map src x v)
      exact by_contra fun h => hv ((exists_of_map_ne_zero h).imp fun i hi => hi.1)
  have hxT' : (fun i => stdSimplex.map src x (tgt i)) ∈
      T'.triangulation.complex.stdRealization := by
    refine (mem_stdRealization_iff T'.triangulation.complex ⟨_, hs⟩).2 ?_
    have e' : (carrier (⟨_, hs⟩ : stdSimplex ℝ (Fin T'.triangulation.numVertices))).image tgt =
        a'.image tgt := by
      rw [← carrier_map htgt.injective, hmap, carrier_map hsrc.injective, hx, he]
    rw [Finset.image_injective htgt.injective e']
    exact ha'
  have hy' := map_mem_stdRealization (L := U.complex) htgt.injective himg' (x := ⟨_, hs⟩) hxT'
  have key := (hsp x hxT hy).symm.trans ((congrArg U.toHomeomorph
    (Subtype.ext (congrArg DFunLike.coe hmap.symm))).trans (htp ⟨_, hs⟩ hxT' hy'))
  rw [zero_eq_halfLineMk, mk_sourceCollar_eq_mk_targetCollar_iff] at key
  obtain ⟨y, hq, -⟩ := key
  refine ⟨x, y, ⟨hxT, hq.trans (by rw [zero_eq_halfLineMk])⟩, fun v hv => ?_⟩
  exact (x.2.1 v).lt_of_ne' (mem_carrier.1 (hx.symm ▸ hv))

/-- **A simplex on the circles is one of both ends.** -/
theorem exists_image_eq_of_onCircles {a : Finset (Fin T.triangulation.numVertices)}
    (ha : a.Nonempty) (h : T.OnCircles a) :
    ∃ a' ∈ T'.triangulation.faces, a'.image tgt = a.image src := by
  classical
  obtain ⟨x, hx⟩ := exists_point_carrier_eq ha
  obtain ⟨y, hy⟩ := exists_isCirclePoint_of_onCircles h x fun v hv => by
    by_contra h'
    exact hv (hx ▸ mem_carrier.2 h')
  obtain ⟨x', hx'⟩ := T'.exists_isCirclePoint y
  refine ⟨carrier x', (mem_stdRealization_iff T'.triangulation.complex x').1 hx'.1, ?_⟩
  rw [← carrier_map htgt.injective, ← hx, ← carrier_map hsrc.injective,
    map_eq_map_of_isCirclePoint W hsrc htgt himg himg' hsp htp hy hx']

omit W hsrc htgt himg himg' hsp htp in
/-- The marked vertex is the marked point of the circles. -/
theorem exists_isCirclePoint_marked (T : SurfaceTriangulation reversed S p) (j : ι) :
    ∃ x, carrier x = {T.marked j} ∧ T.IsCirclePoint x (p j) := by
  obtain ⟨x, hx⟩ := exists_point_carrier_eq (Finset.singleton_nonempty (T.marked j))
  have hm : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization :=
    (mem_stdRealization_iff T.triangulation.complex x).2 (hx ▸ T.triangulation.singleton_mem _)
  have hmem : T.triangulation.toHomeomorph ⟨_, hm⟩ ∈ T.triangulation.simplex {T.marked j} :=
    mem_image_of_mem _ ⟨x.2, fun v hv => by_contra fun h => hv (hx ▸ mem_carrier.2 h)⟩
  rw [T.simplex_marked] at hmem
  exact ⟨x, hx, hm, hmem⟩

/-- **The marked vertices of the two ends coincide.** -/
theorem apply_marked_eq (j : ι) : tgt (T'.marked j) = src (T.marked j) := by
  classical
  obtain ⟨x, hx, hxy⟩ := exists_isCirclePoint_marked T j
  obtain ⟨x', hx', hxy'⟩ := exists_isCirclePoint_marked T' j
  have e := congrArg carrier (map_eq_map_of_isCirclePoint W hsrc htgt himg himg' hsp htp hxy hxy')
  rw [carrier_map hsrc.injective, carrier_map htgt.injective, hx, hx', Finset.image_singleton,
    Finset.image_singleton] at e
  exact (Finset.singleton_injective e).symm

end ShortProofs.TuraevViroExtended

/-
The ends of a triangulated cobordism agree on the circles and share no chord.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.CollapsedGluing

/-!
# The two ends of a triangulated cobordism

A triangulation of a collapsed cobordism restricts to its two surfaces, which meet exactly in
their circles.  So the two triangulations cut the circles alike, and a simplex of both surfaces
lies on the circles.

## Main results

* `TuraevViro.CobordismTriangulation.exists_circlePoint_of_map_eq`: a common point of the two ends
  is a point of the circles.
* `TuraevViro.CobordismTriangulation.agreeOnCircles`: the two ends agree on the circles.
* `TuraevViro.CobordismTriangulation.haveNoCommonChord`: they have no common chord.
-/

noncomputable section

namespace TuraevViro.CobordismTriangulation

open BordismB ShortProofs.TuraevViroExtended SurfaceTriangulation

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}
  (K : CobordismTriangulation W T T')

/-- An increasing map of vertices that carries simplices to simplices carries the realisation
into the realisation. -/
theorem map_mem_stdRealization {n m : ℕ} {A : AbstractSimplicialComplex (Fin n)}
    {L : AbstractSimplicialComplex (Fin m)} (f : Fin n → Fin m)
    (hA : ∀ s ∈ A.faces, s.image f ∈ L.faces) (x : stdSimplex ℝ (Fin n))
    (hx : (x : Fin n → ℝ) ∈ A.stdRealization) :
    (stdSimplex.map f x : Fin m → ℝ) ∈ L.stdRealization := by
  classical
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
  refine Set.mem_iUnion₂.2 ⟨_, hA s hs, (stdSimplex.map f x).2, fun w hw => ?_⟩
  refine le_antisymm (le_of_not_gt fun hpos => hw ?_) ((stdSimplex.map f x).2.1 w)
  obtain ⟨v, rfl, hv⟩ := exists_pos_of_map_pos f x hpos
  exact Finset.mem_image_of_mem f (by_contra fun hvs => hv.ne' (hxs.2 v hvs))

/-- A point of the source in the collapsed cobordism. -/
theorem source_apply (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization) :
    K.triangulation.toHomeomorph
        ⟨_, map_mem_stdRealization K.relative.source
          (fun s hs => K.relative.image_source_mem s hs) x hx⟩ =
      Quot.mk _ (W.sourceCollar
        (Manifold.halfLineMk 0, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  rw [← zero_eq_halfLineMk]
  exact K.source_point x hx _

/-- A point of the target in the collapsed cobordism. -/
theorem target_apply (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
    (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization) :
    K.triangulation.toHomeomorph
        ⟨_, map_mem_stdRealization K.relative.target
          (fun s hs => K.relative.image_target_mem s hs) x hx⟩ =
      Quot.mk _ (W.targetCollar
        (Manifold.halfLineMk 0, T'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  rw [← zero_eq_halfLineMk]
  exact K.target_point x hx _

/-- A point of the circles has one pair of coordinates in the collapsed cobordism. -/
theorem map_eq_of_isCirclePoint {x : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    {x' : stdSimplex ℝ (Fin T'.triangulation.numVertices)} {y : N.carrier}
    (h : T.IsCirclePoint x y) (h' : T'.IsCirclePoint x' y) :
    stdSimplex.map K.relative.source x = stdSimplex.map K.relative.target x' := by
  obtain ⟨hx, he⟩ := h
  obtain ⟨hx', he'⟩ := h'
  have key := (K.source_apply x hx).trans ((?_ : _ = _).trans (K.target_apply x' hx').symm)
  · have h₂ := congrArg Subtype.val (K.triangulation.toHomeomorph.injective key)
    exact Subtype.ext h₂
  · rw [he, he', zero_eq_halfLineMk, sourceCollar_corner, targetCollar_corner]
    exact mk_sidePoint W 0 1 y

/-- A point of both ends is a point of the circles. -/
theorem exists_circlePoint_of_map_eq {x : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    {x' : stdSimplex ℝ (Fin T'.triangulation.numVertices)}
    (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
    (hx' : (x' : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
    (he : stdSimplex.map K.relative.source x = stdSimplex.map K.relative.target x') :
    ∃ y, T.IsCirclePoint x y ∧ T'.IsCirclePoint x' y := by
  have key := (K.source_apply x hx).symm.trans
    ((congrArg K.triangulation.toHomeomorph (Subtype.ext (congrArg DFunLike.coe he))).trans
      (K.target_apply x' hx'))
  rcases (collapsed_mk_eq_iff W).1 key with h | ⟨y, u, u', hu, hu'⟩
  · exact absurd h (W.disjoint_range_sourceCollar_targetCollar.ne_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
  · exact ⟨y, ⟨hx, (exists_of_sourceCollar_eq_sidePoint W hu).1.trans
        (by rw [zero_eq_halfLineMk])⟩,
      ⟨hx', (exists_of_targetCollar_eq_sidePoint W hu').1.trans (by rw [zero_eq_halfLineMk])⟩⟩

include K in
/-- The vertices of the two ends on the circles correspond by a circle map. -/
theorem exists_isCircleMap [Nonempty (Fin T'.triangulation.numVertices)] :
    ∃ φ, IsCircleMap T T' φ ∧
      ∀ v, T.OnCircles {v} → K.relative.target (φ v) = K.relative.source v := by
  classical
  let φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices :=
    fun v => Function.invFun K.relative.target (K.relative.source v)
  have hφ : ∀ v, T.OnCircles {v} → K.relative.target (φ v) = K.relative.source v := by
    rintro v ⟨x, y, hxy, hpos⟩
    obtain ⟨x', hx'⟩ := T'.exists_isCirclePoint y
    have hv := map_pos K.relative.source x (hpos v (Finset.mem_singleton_self v))
    rw [K.map_eq_of_isCirclePoint hxy hx'] at hv
    obtain ⟨w, hw, -⟩ := exists_pos_of_map_pos _ x' hv
    exact Function.invFun_eq ⟨w, hw⟩
  refine ⟨φ, ⟨fun v hv w hw hvw => K.relative.target_strictMono.lt_iff_lt.1 ?_,
    fun x y hxy => ?_⟩, hφ⟩
  · rw [hφ v hv, hφ w hw]
    exact K.relative.source_strictMono hvw
  · obtain ⟨x', hx'⟩ := T'.exists_isCirclePoint y
    suffices stdSimplex.map φ x = x' by rwa [this]
    have e : stdSimplex.map (K.relative.target ∘ φ) x = stdSimplex.map K.relative.source x :=
      map_congr x fun v hv => hφ v (hxy.onCircles_singleton hv)
    have e' : stdSimplex.map (Function.invFun K.relative.target ∘ K.relative.target) x' = x' := by
      rw [Function.invFun_comp K.relative.target_strictMono.injective, stdSimplex.map_id_apply]
    rw [← e', ← stdSimplex.map_comp_apply, ← K.map_eq_of_isCirclePoint hxy hx', ← e,
      stdSimplex.map_comp_apply, ← Function.comp_assoc,
      Function.invFun_comp K.relative.target_strictMono.injective, Function.id_comp]

include K in
/-- **The two ends of a triangulated cobordism agree on the circles.** -/
theorem agreeOnCircles : T.AgreeOnCircles T' := fun ⟨y⟩ => by
  have := T'.nonempty_vertices y
  exact K.exists_isCircleMap.imp fun _ h => h.1

include K in
/-- **The two ends of a triangulated cobordism have no common chord.** -/
theorem haveNoCommonChord : T.HaveNoCommonChord T' := by
  classical
  intro φ hφ a ha hv himg
  have hne := T.triangulation.nonempty_of_mem a ha
  -- the barycentre of the simplex
  let x : stdSimplex ℝ (Fin T.triangulation.numVertices) :=
    ⟨fun v => if v ∈ a then (a.card : ℝ)⁻¹ else 0, fun v => by
      dsimp only; split_ifs <;> positivity, by
      simp [Finset.sum_ite_mem, Finset.card_ne_zero.2 hne]⟩
  have hpos : ∀ v, 0 < (x : Fin T.triangulation.numVertices → ℝ) v ↔ v ∈ a := fun v => by
    show 0 < (if v ∈ a then (a.card : ℝ)⁻¹ else 0) ↔ _
    split_ifs with h <;> simp [h, Finset.card_pos.2 hne]
  have hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization :=
    Set.mem_iUnion₂.2 ⟨a, ha, x.2, fun v hv => if_neg hv⟩
  have hx' : (stdSimplex.map φ x : Fin T'.triangulation.numVertices → ℝ) ∈
      T'.triangulation.complex.stdRealization := by
    refine Set.mem_iUnion₂.2 ⟨_, himg, (stdSimplex.map φ x).2, fun w hw => ?_⟩
    refine le_antisymm (le_of_not_gt fun h => hw ?_) ((stdSimplex.map φ x).2.1 w)
    obtain ⟨v, rfl, hv⟩ := exists_pos_of_map_pos φ x h
    exact Finset.mem_image_of_mem φ ((hpos v).1 hv)
  have he : stdSimplex.map K.relative.source x =
      stdSimplex.map K.relative.target (stdSimplex.map φ x) := by
    rw [stdSimplex.map_comp_apply]
    refine map_congr x fun v h => ?_
    have : Nonempty (Fin T'.triangulation.numVertices) := ⟨φ v⟩
    obtain ⟨ψ, hψ, hψv⟩ := K.exists_isCircleMap
    have hvc := hv v ((hpos v).1 h)
    rw [Function.comp_apply, hφ.eqOn hψ hvc, hψv v hvc]
  obtain ⟨y, hy, -⟩ := K.exists_circlePoint_of_map_eq hx hx' he
  exact ⟨x, y, hy, fun v hv => (hpos v).2 hv⟩

end TuraevViro.CobordismTriangulation

end

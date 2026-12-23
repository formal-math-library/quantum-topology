/-
A vertex of valency two is drawn on one of the two surfaces of a combinatorial cobordism.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Basic
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Manifold

/-!
# Drawing a vertex on an end of a cobordism

When a vertex of valency two is drawn on an edge of one of the two surfaces of a combinatorial
cobordism, the edge of the 3-manifold below it is cut in two. The 3-cells stay the same.

## Main definitions

* `TuraevViro.BoundaryPiece.subdivide`: the finer surface as a part of the boundary.
* `TuraevViro.CombinatorialCobordism.subdivideTarget`, `subdivideSource`: the cobordism with the
  new vertex on the second or the first surface.
-/

namespace TuraevViro

open Equiv CombinatorialMapB Function

namespace CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold) (e : M.toCellGluing.MEdge)

/-- The manifold with a new vertex on an edge is a subdivision. -/
theorem subdivide_isSubdivision :
    (M.subdivide e).IsSubdivision M (Equiv.refl _) fun _ => Sum.inl where
  sphere p := (M.sphere p).subdivide_isSubdivision _
  isInterior_iff x := M.isInterior_subdivideDarts_inl e x
  glue_flip x hx := by
    refine (congrArg (M.subdivideGluing e).glue
      (M.flip_subdivideDarts e (Sum.inl (M.toCellGluing.flip x)))).trans
        ((M.glue_subdivideDarts e _).trans
          (congrArg (M.subdivideDarts e) (?_ : _ = Sum.inl (M.glue x))))
    by_cases he : M.toCellGluing.edgeOf x = e
    · refine (congrArg (M.glueAlong e) (flipAlong_inl_of_eq (DartAlong.flip ⟨x, he⟩))).trans ?_
      have hx' : M.toCellGluing.IsInterior (DartAlong.flip ⟨x, he⟩).flip.1 := by
        rwa [DartAlong.flip_flip]
      exact (glueAlong_inr hx').trans (congrArg (fun d => Sum.inl (M.glue d)) (M.flip_flip' x))
    · rw [flipAlong_inl_of_ne (by rwa [M.edgeOf_flip]), M.flip_flip', glueAlong_inl_of_ne he]

/-- The edges of the spheres that are cut are those along the edge. -/
theorem flip_subdivide_mem_range_iff (x : Σ p, M.Dart p) :
    (M.subdivide e).toCellGluing.flip (M.subdivideDarts e (Sum.inl x)) ∈
        Set.range (fun x => M.subdivideDarts e (Sum.inl x)) ↔ M.toCellGluing.edgeOf x ≠ e := by
  have h := M.flip_subdivideDarts e (Sum.inl x)
  refine (iff_of_eq (congrArg (· ∈ Set.range fun x => M.subdivideDarts e (Sum.inl x)) h)).trans ?_
  constructor
  · rintro ⟨y, hy⟩ he
    exact Sum.inl_ne_inr (((M.subdivideDarts e).injective (a₁ := Sum.inl y) hy).trans
      (flipAlong_inl_of_eq ⟨x, he⟩))
  · intro he
    rw [flipAlong_inl_of_ne he]
    exact ⟨M.toCellGluing.flip x, rfl⟩

end CombinatorialThreeManifold

namespace BoundaryPiece

open CombinatorialThreeManifold

variable {M : CombinatorialThreeManifold} {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {N : CombinatorialMapB D V E F} {N' : CombinatorialMapB D' V' E' F'} {ι : D → D'}
  (P : BoundaryPiece M N) (e : E)

/-- Sides along one edge of the manifold are along one edge of the surface. -/
theorem edge_eq_of_edgeOf_eq {x y : D}
    (h : M.toCellGluing.edgeOf (P.side x).1 = M.toCellGluing.edgeOf (P.side y).1) :
    N.edge x = N.edge y := by
  rcases M.eqvGen_or_of_edgeOf_eq h with h | h
  · rw [P.injective (M.freeDart_eq_of_eqvGen h)]
  · rw [P.injective (M.freeDart_eq_of_eqvGen (h.trans _ _ _ (.symm _ _ (P.flip_class y)))),
      N.edge_flip_eq]

/-- A side along an edge of the surface, as a dart along the edge of the manifold below it. -/
noncomputable def dartAlong (x : {x // N.edge x = e}) : M.DartAlong (P.edge e).1 :=
  ⟨(P.side x.1).1, congrArg Subtype.val ((P.edge_apply x.1).symm.trans (congrArg P.edge x.2))⟩

/-- The free side of the manifold with the new vertex, for old and new darts of the surface with the
new vertex. -/
noncomputable def subdivideSide : D ⊕ {x // N.edge x ∈ ({e} : Set E)} →
    (M.subdivide (P.edge e).1).FreeDart
  | Sum.inl x => ⟨M.subdivideDarts _ (Sum.inl (P.side x).1),
      mt (M.isInterior_subdivideDarts_inl _ _).1 (P.side x).2⟩
  | Sum.inr x => ⟨M.subdivideDarts _ (Sum.inr
      (P.dartAlong e ⟨N.flip x.1, (N.edge_flip_eq x.1).trans x.2⟩).flip),
      mt (M.isInterior_subdivideDarts_inr _ _).1 (by
        rw [DartAlong.flip_flip]
        exact (P.side _).2)⟩

/-- The sides of the surface with the new vertex are different. -/
theorem subdivideSide_injective : Injective (P.subdivideSide e) := by
  rintro (x | x) (y | y) h
  · exact congrArg Sum.inl (P.injective (Subtype.ext (Sum.inl_injective
      ((M.subdivideDarts _).injective (congrArg Subtype.val h)))))
  · exact absurd ((M.subdivideDarts _).injective (congrArg Subtype.val h)) Sum.inl_ne_inr
  · exact absurd ((M.subdivideDarts _).injective (congrArg Subtype.val h)) Sum.inr_ne_inl
  · have h₁ := Sum.inr_injective ((M.subdivideDarts _).injective (congrArg Subtype.val h))
    have h₂ := congrArg DartAlong.flip h₁
    rw [DartAlong.flip_flip, DartAlong.flip_flip] at h₂
    exact congrArg Sum.inr (Subtype.ext (N.flip.injective (P.injective (Subtype.ext
      (congrArg (fun a : M.DartAlong _ => a.1) h₂)))))

/-- A side of the surface is along the edge of the manifold below an edge of the surface exactly
when it is along this edge. -/
theorem edgeOf_side_eq_iff (x : D) :
    M.toCellGluing.edgeOf (P.side x).1 = (P.edge e).1 ↔ N.edge x = e := by
  obtain ⟨y, rfl⟩ := N.edge_surjective e
  refine ⟨fun h => P.edge_eq_of_edgeOf_eq (h.trans (congrArg Subtype.val (P.edge_apply y))),
    fun h => ?_⟩
  exact congrArg Subtype.val ((P.edge_apply x).symm.trans (congrArg P.edge h))

/-- Steps along the surface with the new vertex. -/
theorem step_subdivideSide (z : D ⊕ {x // N.edge x ∈ ({e} : Set E)}) :
    (P.subdivideSide e (((N.subdivide {e}).rot⁻¹ * (N.subdivide {e}).flip) z)).1 =
      (M.subdivide (P.edge e).1).toCellGluing.step (P.subdivideSide e z).1 := by
  rcases z with x | x
  · refine Eq.trans ?_ (M.step_subdivideDarts _ _).symm
    by_cases hx : N.edge x ∈ ({e} : Set E)
    · refine (congrArg (fun z => (P.subdivideSide e z).1) (subdivideStep_inl_of_mem hx)).trans ?_
      refine Eq.trans ?_ (congrArg _ (stepAlong_inl_of_eq (P.dartAlong e ⟨x, hx⟩)).symm)
      refine congrArg (fun a : M.DartAlong _ => M.subdivideDarts _ (Sum.inr a.flip)) ?_
      exact Subtype.ext (congrArg (fun y => (P.side y).1) (N.flip_flip x))
    · refine (congrArg (fun z => (P.subdivideSide e z).1) (subdivideStep_inl_of_notMem hx)).trans ?_
      rw [stepAlong_inl_of_ne (mt (P.edgeOf_side_eq_iff e x).1 hx), ← P.step]
      rfl
  · refine Eq.trans ?_ (M.step_subdivideDarts _ _).symm
    refine (congrArg (fun z => (P.subdivideSide e z).1) (subdivideStep_inr x)).trans ?_
    refine congrArg (fun a => M.subdivideDarts _ (Sum.inl a)) ?_
    rw [DartAlong.flip_flip]
    exact P.step _

/-- The two darts of an edge of the surface with the new vertex run along one edge. -/
theorem flip_class_subdivideSide (z : D ⊕ {x // N.edge x ∈ ({e} : Set E)}) :
    Relation.EqvGen (M.subdivide (P.edge e).1).toCellGluing.SameDirection
      (P.subdivideSide e ((N.subdivide {e}).flip z)).1
      ((M.subdivide (P.edge e).1).toCellGluing.flip (P.subdivideSide e z).1) := by
  refine Quot.eqvGen_exact ?_
  have hold {a b : Σ p, M.Dart p} (h : Relation.EqvGen M.toCellGluing.SameDirection a b) :
      Quot.mk (M.subdivideGluing (P.edge e).1).SameDirection (M.subdivideDarts _ (Sum.inl a)) =
        Quot.mk _ (M.subdivideDarts _ (Sum.inl b)) :=
    congrArg (M.cutOrientedEdgeMap (P.edge e).1) (Quot.eqvGen_sound h)
  rcases z with x | x
  · refine Eq.trans ?_ (congrArg (Quot.mk _) (M.flip_subdivideDarts _ _).symm)
    by_cases hx : N.edge x ∈ ({e} : Set E)
    · refine (congrArg (fun z => Quot.mk _ (P.subdivideSide e z).1)
        (subdivideFlip_inl_of_mem hx)).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => Quot.mk _ (M.subdivideDarts _ z))
        (flipAlong_inl_of_eq (P.dartAlong e ⟨x, hx⟩)).symm)
      refine (M.mk_subdivideDarts_inr_iff _ _ _).2 ?_
      rw [DartAlong.flip_flip]
      exact Quot.eqvGen_sound (P.flip_class x)
    · refine (congrArg (fun z => Quot.mk _ (P.subdivideSide e z).1)
        (subdivideFlip_inl_of_notMem hx)).trans ?_
      rw [flipAlong_inl_of_ne (mt (P.edgeOf_side_eq_iff e x).1 hx)]
      exact hold (P.flip_class x)
  · refine Eq.trans ?_ (congrArg (Quot.mk _) (M.flip_subdivideDarts _ _).symm)
    refine hold ?_
    have h := P.flip_class (N.flip x.1)
    rw [N.flip_flip] at h
    exact h

variable {e} (h : N'.IsSubdivision N ι) (he : ∀ x, N.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι)

/-- The darts of a surface with one new vertex. -/
noncomputable def subdivideDartEquiv : D ⊕ {x // N.edge x ∈ ({e} : Set E)} ≃ D' :=
  Equiv.ofBijective _ (h.isRenaming_subdivide he).bijective

/-- The free side on which a dart of the finer surface lies. -/
noncomputable def finerSide (y : D') : (M.subdivide (P.edge e).1).FreeDart :=
  P.subdivideSide e ((subdivideDartEquiv h he).symm y)

/-- The side of a dart of the finer surface, for old and new darts. -/
theorem finerSide_apply (z : D ⊕ {x // N.edge x ∈ ({e} : Set E)}) :
    P.finerSide h he (subdivideDartEquiv h he z) = P.subdivideSide e z :=
  congrArg (P.subdivideSide e) ((subdivideDartEquiv h he).symm_apply_apply z)

/-- The surface with the new vertex as a part of the boundary of the manifold with the new
vertex. -/
noncomputable def subdivide : BoundaryPiece (M.subdivide (P.edge e).1) N' :=
  ⟨P.finerSide h he, (P.subdivideSide_injective e).comp (subdivideDartEquiv h he).symm.injective,
    fun y => by
    obtain ⟨z, rfl⟩ := (subdivideDartEquiv h he).surjective y
    have hz : (N'.rot⁻¹ * N'.flip) (subdivideDartEquiv h he z) =
        subdivideDartEquiv h he (((N.subdivide {e}).rot⁻¹ * (N.subdivide {e}).flip) z) :=
      ((h.isRenaming_subdivide he).faceStep_apply z).symm
    rw [hz, finerSide_apply, finerSide_apply]
    exact P.step_subdivideSide e z, fun y => by
    obtain ⟨z, rfl⟩ := (subdivideDartEquiv h he).surjective y
    have hz : N'.flip (subdivideDartEquiv h he z) =
        subdivideDartEquiv h he ((N.subdivide {e}).flip z) :=
      ((h.isRenaming_subdivide he).flip_apply z).symm
    rw [hz, finerSide_apply, finerSide_apply]
    exact P.flip_class_subdivideSide e z⟩

/-- The side of an old dart of the surface. -/
theorem subdivide_side (x : D) : ((P.subdivide h he).side (ι x)).1 =
    M.subdivideDarts _ (Sum.inl (P.side x).1) :=
  congrArg Subtype.val (P.finerSide_apply h he (Sum.inl x))

/-- Another part of the boundary stays the same. -/
noncomputable def keepSubdivide {D₂ V₂ E₂ F₂ : Type} [Finite D₂]
    {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂} (Q : BoundaryPiece M N₂)
    (hQ : ∀ x, M.toCellGluing.edgeOf (Q.side x).1 ≠ (P.edge e).1) :
    BoundaryPiece (M.subdivide (P.edge e).1) N₂ :=
  ⟨fun x => ⟨M.subdivideDarts _ (Sum.inl (Q.side x).1),
      mt (M.isInterior_subdivideDarts_inl _ _).1 (Q.side x).2⟩, fun x y hxy => Q.injective
      (Subtype.ext (Sum.inl_injective ((M.subdivideDarts _).injective (congrArg Subtype.val hxy)))),
    fun x => by
    refine Eq.trans ?_ (M.step_subdivideDarts _ _).symm
    rw [stepAlong_inl_of_ne (hQ x), ← Q.step], fun x => by
    refine Quot.eqvGen_exact (Eq.trans ?_ (congrArg (Quot.mk _) (M.flip_subdivideDarts _ _).symm))
    rw [flipAlong_inl_of_ne (hQ x)]
    exact congrArg (M.cutOrientedEdgeMap (P.edge e).1) (Quot.eqvGen_sound (Q.flip_class x))⟩

variable {D₂ V₂ E₂ F₂ : Type} [Finite D₂] {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (Q : BoundaryPiece M N₂) (hQ : ∀ x, M.toCellGluing.edgeOf (Q.side x).1 ≠ (P.edge e).1)

/-- The sides of the other part of the boundary are not sides of the finer surface. -/
theorem keepSubdivide_side_ne (hPQ : ∀ x y, Q.side x ≠ P.side y) (x : D₂) (y : D') :
    (P.keepSubdivide Q hQ).side x ≠ (P.subdivide h he).side y := by
  obtain ⟨y | y, rfl⟩ := (subdivideDartEquiv h he).surjective y
  · intro hxy
    exact hPQ x y (Subtype.ext (Sum.inl_injective ((M.subdivideDarts _).injective
      (congrArg Subtype.val (hxy.trans (P.finerSide_apply h he (Sum.inl y)))))))
  · intro hxy
    exact Sum.inl_ne_inr ((M.subdivideDarts _).injective (congrArg Subtype.val
      (hxy.trans (P.finerSide_apply h he (Sum.inr y)))))

/-- When two parts are the whole boundary, they still are with the new vertex. -/
theorem exists_side_eq (hPQ : ∀ d, (∃ x, Q.side x = d) ∨ ∃ y, P.side y = d)
    (d : (M.subdivide (P.edge e).1).FreeDart) :
    (∃ x, (P.keepSubdivide Q hQ).side x = d) ∨ ∃ y, (P.subdivide h he).side y = d := by
  obtain ⟨d, hd⟩ := d
  obtain ⟨a | a, rfl⟩ := (M.subdivideDarts _).surjective d
  · obtain ⟨x, hx⟩ | ⟨y, hy⟩ := hPQ ⟨a, mt (M.isInterior_subdivideDarts_inl _ a).2 hd⟩
    · exact Or.inl ⟨x, Subtype.ext (congrArg
        (fun a : M.FreeDart => M.subdivideDarts (P.edge e).1 (Sum.inl a.1)) hx)⟩
    · exact Or.inr ⟨ι y, Subtype.ext ((P.subdivide_side h he y).trans
        (congrArg (fun a : M.FreeDart => M.subdivideDarts (P.edge e).1 (Sum.inl a.1)) hy))⟩
  · obtain ⟨x, hx⟩ | ⟨y, hy⟩ := hPQ ⟨a.flip.1, mt (M.isInterior_subdivideDarts_inr _ a).2 hd⟩
    · exact absurd ((congrArg (fun a : M.FreeDart => M.toCellGluing.edgeOf a.1) hx).trans a.flip.2)
        (hQ x)
    · have hy' : N.edge y = e := (P.edgeOf_side_eq_iff e y).1
        ((congrArg (fun a : M.FreeDart => M.toCellGluing.edgeOf a.1) hy).trans a.flip.2)
      refine Or.inr ⟨subdivideDartEquiv h he (Sum.inr ⟨N.flip y, (N.edge_flip_eq y).trans hy'⟩),
        (P.finerSide_apply h he _).trans (Subtype.ext ?_)⟩
      refine congrArg (fun a : M.DartAlong _ => M.subdivideDarts _ (Sum.inr a))
        (Eq.trans (congrArg DartAlong.flip (Subtype.ext ?_)) a.flip_flip)
      exact (congrArg (fun z => (P.side z).1) (N.flip_flip y)).trans (congrArg Subtype.val hy)

end BoundaryPiece

namespace CombinatorialCobordism

open CombinatorialThreeManifold

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} (M : CombinatorialCobordism N₁ N₂)

/-- No side of the first surface is along an edge of the second one. -/
theorem edgeOf_source_ne (e : E₂) (x : D₁) :
    M.manifold.toCellGluing.edgeOf (M.source.side x).1 ≠ (M.target.edge e).1 := fun h =>
  Sum.inl_ne_inr (M.bijective_edge.1 (a₁ := Sum.inl (N₁.edge x)) (a₂ := Sum.inr e)
    ((M.source.edge_apply x).trans (Subtype.ext h)))

/-- No side of the second surface is along an edge of the first one. -/
theorem edgeOf_target_ne (e : E₁) (x : D₂) :
    M.manifold.toCellGluing.edgeOf (M.target.side x).1 ≠ (M.source.edge e).1 := fun h =>
  Sum.inr_ne_inl (M.bijective_edge.1 (a₁ := Sum.inr (N₂.edge x)) (a₂ := Sum.inl e)
    ((M.target.edge_apply x).trans (Subtype.ext h)))

/-- The free sides of the cobordism with a new vertex on the second surface. -/
theorem bijective_subdivideTarget {ι : D₂ → D'} {e : E₂} (h : N'.IsSubdivision N₂ ι)
    (he : ∀ x, N₂.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) :
    Bijective (Sum.elim (M.target.keepSubdivide M.source (M.edgeOf_source_ne e)).side
      (M.target.subdivide h he).side) := by
  constructor
  · rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl ((M.target.keepSubdivide M.source _).injective hxy)
    · exact absurd hxy (M.target.keepSubdivide_side_ne h he M.source _
        (fun a b => (M.target_side_ne b a).symm) x y)
    · exact absurd hxy.symm (M.target.keepSubdivide_side_ne h he M.source _
        (fun a b => (M.target_side_ne b a).symm) y x)
    · exact congrArg Sum.inr ((M.target.subdivide h he).injective hxy)
  · intro d
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ := M.target.exists_side_eq h he M.source (M.edgeOf_source_ne e)
      (fun d => by
        obtain ⟨x | y, rfl⟩ := M.side.surjective d
        · exact Or.inl ⟨x, rfl⟩
        · exact Or.inr ⟨y, rfl⟩) d
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr y, hy⟩

/-- The cobordism with a new vertex on the second surface. -/
noncomputable def subdivideTarget {ι : D₂ → D'} {e : E₂} (h : N'.IsSubdivision N₂ ι)
    (he : ∀ x, N₂.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) : CombinatorialCobordism N₁ N' where
  manifold := M.manifold.subdivide (M.target.edge e).1
  side := Equiv.ofBijective _ (M.bijective_subdivideTarget h he)
  step_inl := (M.target.keepSubdivide M.source (M.edgeOf_source_ne e)).step
  step_inr := (M.target.subdivide h he).step
  flip_class := by
    rintro (x | x)
    · exact (M.target.keepSubdivide M.source (M.edgeOf_source_ne e)).flip_class x
    · exact (M.target.subdivide h he).flip_class x

/-- The sides of the second surface with a new vertex. -/
theorem subdivideTarget_target_side {ι : D₂ → D'} {e : E₂} (h : N'.IsSubdivision N₂ ι)
    (he : ∀ x, N₂.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) (x : D₂) :
    ((M.subdivideTarget h he).target.side (ι x)).1 =
      M.manifold.subdivideDarts _ (Sum.inl (M.target.side x).1) :=
  BoundaryPiece.subdivide_side M.target h he x

/-- The sides of the first surface when the second one has a new vertex. -/
theorem subdivideTarget_source_side {ι : D₂ → D'} {e : E₂} (h : N'.IsSubdivision N₂ ι)
    (he : ∀ x, N₂.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) (x : D₁) :
    ((M.subdivideTarget h he).source.side x).1 =
      M.manifold.subdivideDarts _ (Sum.inl (M.source.side x).1) :=
  rfl

/-- The free sides of the cobordism with a new vertex on the first surface. -/
theorem bijective_subdivideSource {ι : D₁ → D'} {e : E₁} (h : N'.IsSubdivision N₁ ι)
    (he : ∀ x, N₁.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) :
    Bijective (Sum.elim (M.source.subdivide h.mirror he).side
      (M.source.keepSubdivide M.target (M.edgeOf_target_ne e)).side) := by
  constructor
  · rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl ((M.source.subdivide h.mirror he).injective hxy)
    · exact absurd hxy.symm (M.source.keepSubdivide_side_ne h.mirror he M.target _
        M.target_side_ne y x)
    · exact absurd hxy (M.source.keepSubdivide_side_ne h.mirror he M.target _
        M.target_side_ne x y)
    · exact congrArg Sum.inr ((M.source.keepSubdivide M.target _).injective hxy)
  · intro d
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ := M.source.exists_side_eq h.mirror he M.target (M.edgeOf_target_ne e)
      (fun d => by
        obtain ⟨x | y, rfl⟩ := M.side.surjective d
        · exact Or.inr ⟨x, rfl⟩
        · exact Or.inl ⟨y, rfl⟩) d
    · exact ⟨Sum.inr x, hx⟩
    · exact ⟨Sum.inl y, hy⟩

/-- The cobordism with a new vertex on the first surface. -/
noncomputable def subdivideSource {ι : D₁ → D'} {e : E₁} (h : N'.IsSubdivision N₁ ι)
    (he : ∀ x, N₁.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) : CombinatorialCobordism N' N₂ where
  manifold := M.manifold.subdivide (M.source.edge e).1
  side := Equiv.ofBijective _ (M.bijective_subdivideSource h he)
  step_inl := (M.source.subdivide h.mirror he).step
  step_inr := (M.source.keepSubdivide M.target (M.edgeOf_target_ne e)).step
  flip_class := by
    rintro (x | x)
    · exact (M.source.subdivide h.mirror he).flip_class x
    · exact (M.source.keepSubdivide M.target (M.edgeOf_target_ne e)).flip_class x

/-- The sides of the first surface with a new vertex. -/
theorem subdivideSource_source_side {ι : D₁ → D'} {e : E₁} (h : N'.IsSubdivision N₁ ι)
    (he : ∀ x, N₁.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) (x : D₁) :
    ((M.subdivideSource h he).source.side (ι x)).1 =
      M.manifold.subdivideDarts _ (Sum.inl (M.source.side x).1) :=
  BoundaryPiece.subdivide_side M.source h.mirror he x

/-- The sides of the second surface when the first one has a new vertex. -/
theorem subdivideSource_target_side {ι : D₁ → D'} {e : E₁} (h : N'.IsSubdivision N₁ ι)
    (he : ∀ x, N₁.edge x = e ↔ N'.flip (ι x) ∉ Set.range ι) (x : D₂) :
    ((M.subdivideSource h he).target.side x).1 =
      M.manifold.subdivideDarts _ (Sum.inl (M.target.side x).1) :=
  rfl

end CombinatorialCobordism

end TuraevViro

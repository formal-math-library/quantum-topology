/-
The arc systems of a disjoint union of triangles span its skein module as soon as the arc
systems of every single triangle do.
-/
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.QuantumTrace.Unique.ArcIsotopy
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel
import Canon.Lemmas.QuantumTrace.Unique.Assembly
import Canon.Lemmas.QuantumTrace.Unique.MissSide
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.TangleUnstack

/-!
# Arc systems span: from one triangle to a disjoint union of triangles

Let `lam` be a smooth ideal triangulation of a surface no two sides of which carry the same
label, so that the surface is the disjoint union of its faces.  This file shows that the classes
of the stated tangles of arc systems (`Skein.IsArcSystem`) span the skein module
`Skein.CoarseStatedSkein` of the surface, provided they do so on every smooth triangulated
surface with one face.

A stated tangle splits along the faces, which are both open and closed: it is the union of its
part over one face and of its part over the others, and its class is the product of their
classes.  The part over a face is the image of a stated tangle of that face, taken as a surface
of its own, and arc systems of the face are arc systems of the surface.  Finally the product of
the classes of two arc systems in disjoint sets of faces is the class of the arc system formed
by both.

## Main results

* `Skein.StatedTangle.exists_restrict_of_isClopen`: the part of a stated boundary tangle over a
  set of the surface that is both open and closed.
* `Skein.StatedTangle.stack_isotopic_union_of_isClopen`: the stack of a tangle over such a set
  and a tangle over its complement is isotopic to their union.
* `Surface.IdealTriangulation.IsSmooth.isSummand_partInclusion`: a face of a disjoint union of
  triangles is a summand of the surface.
* `Skein.IsQuantumTrace.span_arcSystemTangle_of_forall_subsingleton`: the reduction of the
  spanning statement to surfaces with one face.
-/

open scoped Manifold ContDiff
open Set Function

universe u v t

noncomputable section

namespace Skein

section Clopen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-- The points of a stated boundary tangle that lie over a set of the surface which is both open
and closed form a stated boundary tangle: each band lies over the set or over its complement. -/
theorem StatedTangle.exists_restrict_of_isClopen (T : StatedTangle I X L) {C : Set S}
    (hC : IsClopen C) :
    ∃ T' : StatedTangle I X L, T'.1.1 = T.1.1 ∩ Prod.fst ⁻¹' C ∧
      ∀ l, T'.1.2 l = T.1.2 l ∩ Prod.fst ⁻¹' C := by
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
  obtain ⟨k, k', e, e', hinj, hinj', hmem, hmem', hsurj, hsurj'⟩ :=
    hc.1.exists_enumerations (hC.preimage continuous_fst)
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  refine ⟨StatedTangle.ofParam (IsTangleParam.reindex hc hinj hinj') fun l => σ (e' l), ?_,
    fun l => ?_⟩
  · change bandSystemSet _ _ = _
    rw [hB]
    ext p
    constructor
    · rintro (⟨i, s, t, ht, rfl⟩ | hp)
      · exact ⟨Or.inl ⟨e i, s, t, ht, rfl⟩, hmem i _⟩
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact ⟨Or.inr (mem_iUnion.2 ⟨e' i, q, hq, rfl⟩), hmem' i q hq⟩
    · rintro ⟨⟨i, s, t, ht, rfl⟩ | hp, hpC⟩
      · obtain ⟨l, rfl⟩ := hsurj i _ hpC
        exact Or.inl ⟨l, s, t, ht, rfl⟩
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨l, rfl⟩ := hsurj' i q hq hpC
        exact Or.inr (mem_iUnion.2 ⟨l, q, hq, rfl⟩)
  · change bandEnds _ _ l = _
    rw [he]
    ext p
    constructor
    · rintro ⟨j, s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
      · exact ⟨⟨e' j, s, hs, Or.inl ⟨hl, rfl⟩⟩, hmem' j _ (h0 s hs)⟩
      · exact ⟨⟨e' j, s, hs, Or.inr ⟨hl, rfl⟩⟩, hmem' j _ (h1 s hs)⟩
    · rintro ⟨⟨j, s, hs, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩, hpC⟩
      · obtain ⟨i, rfl⟩ := hsurj' j _ (h0 s hs) hpC
        exact ⟨i, s, hs, Or.inl ⟨hl, rfl⟩⟩
      · obtain ⟨i, rfl⟩ := hsurj' j _ (h1 s hs) hpC
        exact ⟨i, s, hs, Or.inr ⟨hl, rfl⟩⟩

/-- The stack of a stated boundary tangle over a set of the surface that is both open and closed
above a tangle over the complement of the set is isotopic to their union. -/
theorem StatedTangle.stack_isotopic_union_of_isClopen {T₁ T₂ U : StatedTangle I X L} {C : Set S}
    (hC : IsClopen C) (h₁ : ∀ p ∈ T₁.1.1, p.1 ∈ C) (h₂ : ∀ p ∈ T₂.1.1, p.1 ∉ C)
    (hU : U.1 = (T₁.1.1 ∪ T₂.1.1, fun l => T₁.1.2 l ∪ T₂.1.2 l)) :
    (T₁.stack T₂).IsotopicB U := by
  refine StatedTangle.stack_isotopic_union
    (fun p hp q hq hpq => absurd (hpq ▸ h₁ p hp) (h₂ q hq))
    (fun p hp q hq hpb hqb hcomp => ?_) hU
  have hpX : p.1 ∈ X := T₁.fst_mem_of_mem_boundary hp hpb
  have hqX : q.1 ∈ X := T₂.fst_mem_of_mem_boundary hq hqb
  have hsub : connectedComponentIn X p.1 ⊆ C :=
    isPreconnected_connectedComponentIn.subset_isClopen hC
      ⟨p.1, mem_connectedComponentIn hpX, h₁ p hp⟩
  exact absurd (hsub (hcomp ▸ mem_connectedComponentIn hqX)) (h₂ q hq)

end Clopen

end Skein

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t}
  (lam : IdealTriangulation S F E)

/-- The curve of the surface along a curve of barycentric coordinates in the face `f` stays in
the face `f`. -/
theorem arcCurve_mem_faceSet (f : F) (x : ℝ → Fin 3 → ℝ) (τ : ℝ) :
    lam.arcCurve f x τ ∈ lam.faceSet f := by
  simp only [arcCurve, IdealRealization.faceCurve, IdealRealization.mkOfPlane]
  split_ifs with hx
  · exact ⟨⟨x τ, hx⟩, rfl⟩
  · exact ⟨IdealRealization.centre, rfl⟩

variable [Small.{u} F]

/-- The inclusion in a triangulated surface of its part spanned by the faces with the property
`P`: a point of a face goes to the point of the same face with the same barycentric
coordinates. -/
def partInclusion (P : F → Prop) (z : IdealRealization (lam.partSide P)) : S :=
  lam.toHomeomorph (IdealRealization.map (side₁ := lam.partSide P) (side := lam.side)
    (fun i => ((equivShrink {f : F // P f}).symm i).1)
    (Subtype.val_injective.comp (equivShrink {f : F // P f}).symm.injective)
    Subtype.val (fun i k => show lam.side _ k = (lam.partSide P i k).1 from rfl) z)

/-- The inclusion of a part carries every face onto the face with the same name. -/
theorem partInclusion_faceMap (P : F → Prop) (f : {f : F // P f}) (x : idealTriangle) :
    lam.partInclusion P ((lam.part P).faceMap f x) = lam.faceMap f.1 x := by
  rw [part_faceMap, partInclusion, IdealRealization.map_mk, Equiv.symm_apply_apply]
  rfl

/-- The inclusion of a part carries the curve along a curve of barycentric coordinates in a face
to the curve along the same curve in the face with the same name. -/
theorem partInclusion_arcCurve (P : F → Prop) (f : {f : F // P f}) (x : ℝ → Fin 3 → ℝ) (τ : ℝ) :
    lam.partInclusion P ((lam.part P).arcCurve f x τ) = lam.arcCurve f.1 x τ := by
  simp only [arcCurve, IdealRealization.faceCurve, IdealRealization.mkOfPlane]
  split_ifs with hx
  · exact lam.partInclusion_faceMap P f ⟨x τ, hx⟩
  · exact lam.partInclusion_faceMap P f IdealRealization.centre

variable {lam} [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **A face of a disjoint union of triangles is a summand.**  In a smooth triangulated surface
no two sides of which carry the same label, the inclusion of the face `f`, taken as a surface of
its own, is the inclusion of a summand; the retraction folds every face onto `f`. -/
theorem IsSmooth.isSummand_partInclusion (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F) :
    Skein.IsSummand (IdealRealization.orientation (side := lam.partSide (· = f))) o
      (lam.partInclusion (· = f)) (foldMap hside f) where
  contMDiff := (lam.isSmooth_part _).contMDiff_of_forall_faceMap h
    (part_side_injective _ hside) Subtype.val (lam.partInclusion_faceMap _)
  contMDiff_retraction := h.contMDiff_foldMap hside f
  leftInverse z := by
    obtain ⟨g, a, rfl⟩ := (lam.part (· = f)).exists_faceMap_eq z
    rw [partInclusion_faceMap, foldMap_faceMap]
    exact congrArg (fun g' => (lam.part (· = f)).faceMap g' a) (Subtype.ext g.2.symm)
  isClopen_range := by
    have hr : range (lam.partInclusion (· = f)) = lam.faceSet f := by
      ext s
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨g, a, rfl⟩ := (lam.part (· = f)).exists_faceMap_eq z
        exact ⟨a, by rw [partInclusion_faceMap, g.2]⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, lam.partInclusion_faceMap (· = f) ⟨f, rfl⟩ a⟩
    rw [hr]
    exact ⟨isClosed_faceSet_of_injective hside f, isOpen_faceSet_of_injective hside f⟩
  preserves := (lam.isSmooth_part _).preserves_of_forall_faceMap h
    (part_side_injective _ hside) Subtype.val (lam.partInclusion_faceMap _)
  boundary z hz := by
    obtain ⟨g, a, rfl⟩ := (lam.part (· = f)).exists_faceMap_eq z
    obtain ⟨l, hl⟩ := exists_side_of_faceMap_mem_boundary hz
    rw [partInclusion_faceMap]
    exact edgeSet_subset_boundary (isBoundaryEdge_of_injective hside _)
      (lam.faceMap_mem_edgeSet hl)

end IdealTriangulation

end Surface

namespace Skein

open Surface Surface.IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E}

/-! ### Arc systems of a part of a triangulation -/

section Part

variable [Small.{u} F] {P : F → Prop} {m : ℕ} {f : Fin m → {g : F // P g}}
  {x : Fin m → ℝ → Fin 3 → ℝ} {η : Fin m → ℝ → ℝ} {r : ℝ}
  {o' : Manifold.Orientation (𝓡∂ 2) (IdealRealization (lam.partSide P))}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- An arc system of a part of a triangulation no two sides of which carry the same label is an
arc system of the triangulation. -/
theorem IsArcSystem.of_part (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hx : IsArcSystem (lam.part P) f x) : IsArcSystem lam (fun j => (f j).1) x where
  isFaceArc j := ⟨(hx.isFaceArc j).contDiff, (hx.isFaceArc j).sum_eq, (hx.isFaceArc j).mem,
    (hx.isFaceArc j).deriv_ne, (hx.isFaceArc j).injOn, (hx.isFaceArc j).eq_zero_iff,
    fun _ _ _ hp => hside hp, fun _ _ _ hp => hside hp⟩
  disjoint j j' hjj' := hx.disjoint j j' (Subtype.ext hjj')
  collar := hx.collar

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The inclusion of a part carries the vertical bands over the arcs of an arc system of the part
to the vertical bands over the same arcs of the surface. -/
theorem comp_arcBands_part (f : Fin m → {g : F // P g}) (x : Fin m → ℝ → Fin 3 → ℝ)
    (η : Fin m → ℝ → ℝ) (r : ℝ) :
    (fun j => Prod.map (lam.partInclusion P) (id : ℝ → ℝ) ∘ arcBands (lam.part P) f x η r j) =
      arcBands lam (fun j => (f j).1) x η r :=
  funext fun j => funext fun p => Prod.ext (lam.partInclusion_arcCurve P (f j) (x j) p.1) rfl

/-- Heights that are admissible for an arc system of a part of a triangulation are admissible
for it in the surface, when the inclusion of the part is an embedding of surfaces with
boundary. -/
theorem IsArcParam.of_part
    (hemb : IsMarkedEmbedding o' o ((𝓡∂ 2).boundary (IdealRealization (lam.partSide P)))
      ((𝓡∂ 2).boundary S) (lam.partInclusion P))
    (hη : IsArcParam (lam.part P) f x η r) : IsArcParam lam (fun j => (f j).1) x η r := by
  refine ⟨hη.1, hη.2.1, ?_⟩
  have h := hemb.isTangleParam hη.2.2
  have e₀ : (fun i : Fin 0 => Prod.map (lam.partInclusion P) (id : ℝ → ℝ) ∘
      (i.elim0 : ℝ × ℝ → IdealRealization (lam.partSide P) × ℝ)) = fun i : Fin 0 => i.elim0 :=
    funext fun i => i.elim0
  rw [e₀, comp_arcBands_part] at h
  exact h

/-- The image in the surface of the stated tangle of an arc system of a part of a triangulation
is the stated tangle of the same arc system of the surface. -/
theorem mapEmbedding_arcSystemTangle_part
    (hemb : IsMarkedEmbedding o' o ((𝓡∂ 2).boundary (IdealRealization (lam.partSide P)))
      ((𝓡∂ 2).boundary S) (lam.partInclusion P))
    (hη : IsArcParam (lam.part P) f x η r) (σ : Fin m → Bool → ℤˣ) :
    (arcSystemTangle hη σ).mapEmbedding hemb = arcSystemTangle (hη.of_part hemb) σ := by
  refine Subtype.ext
    ((StatedTangle.mapEmbedding_eq_of_eq hemb (StatedTangle.ofParam_val _ _)).trans ?_)
  have e₀ : (fun i : Fin 0 => Prod.map (lam.partInclusion P) (id : ℝ → ℝ) ∘
      (i.elim0 : ℝ × ℝ → IdealRealization (lam.partSide P) × ℝ)) = fun i : Fin 0 => i.elim0 :=
    funext fun i => i.elim0
  rw [e₀, comp_arcBands_part]
  rfl

end Part

/-- The points of the stated tangle of an arc system lie over the faces of its arcs. -/
theorem exists_fst_mem_faceSet_of_mem_arcSystemTangle {m : ℕ} {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} {η : Fin m → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r)
    (σ : Fin m → Bool → ℤˣ) {p : S × ℝ} (hp : p ∈ (arcSystemTangle hη σ).1.1) :
    ∃ j, p.1 ∈ lam.faceSet (f j) := by
  rcases hp with ⟨i, -⟩ | hp
  · exact i.elim0
  · obtain ⟨j, q, -, rfl⟩ := mem_iUnion.1 hp
    exact ⟨j, lam.arcCurve_mem_faceSet _ _ _⟩

namespace IsQuantumTrace

variable {R : Type*} [CommRing R]

/-- **Tangles over one face.**  In a smooth triangulated surface no two sides of which carry the
same label, let the classes of the arc systems of the face `f`, taken as a surface of its own,
span its skein module.  Then the class of every stated tangle of the surface which lies over the
face `f` is a combination of classes of arc systems in the face `f`. -/
theorem mk_mem_span_arcSystemTangle_of_faceSet [Small.{u} F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ) (f : F)
    (hone : Submodule.span R {y : CoarseStatedSkein
        (IdealRealization.orientation (side := lam.partSide (· = f))) R A |
        ∃ (m : ℕ) (f' : Fin m → {g : F // g = f}) (x : Fin m → ℝ → Fin 3 → ℝ)
          (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem (lam.part (· = f)) f' x)
          (hη : IsArcParam (lam.part (· = f)) f' x η r) (σ : Fin m → Bool → ℤˣ),
          y = CoarseStatedSkein.mk _ R A (arcSystemTangle hη σ)} = ⊤)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) (hK : ∀ p ∈ K.1.1, p.1 ∈ lam.faceSet f) :
    CoarseStatedSkein.mk o R A K ∈ Submodule.span R {y : CoarseStatedSkein o R A |
      ∃ (m : ℕ) (f' : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ)
        (_ : IsArcSystem lam f' x) (hη : IsArcParam lam f' x η r) (σ : Fin m → Bool → ℤˣ),
        (∀ j, f' j = f) ∧ y = CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)} := by
  have hsum := h.isSummand_partInclusion hside f
  -- the tangle is the image of its part in the face
  obtain ⟨hemb, K₁, hK₁⟩ : ∃ (hemb : IsMarkedEmbedding
      (IdealRealization.orientation (side := lam.partSide (· = f))) o
      ((𝓡∂ 2).boundary (IdealRealization (lam.partSide (· = f)))) ((𝓡∂ 2).boundary S)
      (lam.partInclusion (· = f)))
      (K₁ : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization (lam.partSide (· = f)))),
      K₁.mapEmbedding hemb = K := by
    have key : ∀ Q : Set (IdealRealization (lam.partSide (· = f))),
        lam.partInclusion (· = f) ⁻¹' (𝓡∂ 2).boundary S = Q →
        ∃ (hemb : IsMarkedEmbedding
          (IdealRealization.orientation (side := lam.partSide (· = f))) o Q
          ((𝓡∂ 2).boundary S) (lam.partInclusion (· = f))) (K₁ : StatedTangle (𝓡∂ 2) Q ℤˣ),
          K₁.mapEmbedding hemb = K := by
      rintro Q rfl
      have hsub : ∀ B ⊆ K.1.1, Prod.map (lam.partInclusion (· = f)) (id : ℝ → ℝ) ''
          (Prod.map (lam.partInclusion (· = f)) (id : ℝ → ℝ) ⁻¹' B) = B := by
        intro B hB
        rw [image_preimage_eq_inter_range]
        refine inter_eq_left.2 fun p hp => ?_
        obtain ⟨a, ha⟩ := hK p (hB hp)
        exact ⟨((lam.part (· = f)).faceMap ⟨f, rfl⟩ a, p.2),
          Prod.ext ((lam.partInclusion_faceMap (· = f) ⟨f, rfl⟩ a).trans ha) rfl⟩
      exact ⟨hsum.isMarkedEmbedding _, K.part hsum, Subtype.ext (Prod.ext (hsub _ subset_rfl)
        (funext fun l => hsub _ fun p hp => (K.ends_subset_inter_boundary l hp).1))⟩
    exact key _ (Set.ext fun z => (hsum.isMarkedEmbedding univ).mem_boundary_iff)
  obtain ⟨Φ, hΦ⟩ := TangleSkein.exists_algHom_mapEmbedding hemb ℤˣ R A
  have e : CoarseStatedSkein.mk o R A (K₁.mapEmbedding hemb) =
      Φ (CoarseStatedSkein.mk _ R A K₁) := (hΦ K₁).symm
  have hmem : CoarseStatedSkein.mk IdealRealization.orientation R A K₁ ∈
      (⊤ : Submodule R (CoarseStatedSkein
        (IdealRealization.orientation (side := lam.partSide (· = f))) R A)) := Submodule.mem_top
  rw [← hone] at hmem
  rw [← hK₁, e]
  generalize CoarseStatedSkein.mk IdealRealization.orientation R A K₁ = y at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, f', x, η, r, hx, hη, σ, rfl⟩ := hy
    exact Submodule.subset_span
      ⟨m, _, x, η, r, hx.of_part hside, hη.of_part hemb, σ, fun j => (f' j).2,
        (hΦ _).trans (congrArg _ (mapEmbedding_arcSystemTangle_part hemb hη σ))⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul c y _ hy =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hy

/-- **The product of two arc systems in different faces.**  In a smooth triangulated surface no
two sides of which carry the same label, the product of the classes of two arc systems, no arc
of the first lying in a face of an arc of the second, is the class of the arc system formed by
the arcs of both, with the same heights and the smaller of the two half-widths. -/
theorem exists_mk_arcSystemTangle_mul (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ) {m₁ m₂ : ℕ}
    {f₁ : Fin m₁ → F} {f₂ : Fin m₂ → F} {x₁ : Fin m₁ → ℝ → Fin 3 → ℝ}
    {x₂ : Fin m₂ → ℝ → Fin 3 → ℝ} {η₁ : Fin m₁ → ℝ → ℝ} {η₂ : Fin m₂ → ℝ → ℝ} {r₁ r₂ : ℝ}
    (hx₁ : IsArcSystem lam f₁ x₁) (hx₂ : IsArcSystem lam f₂ x₂)
    (hη₁ : IsArcParam lam f₁ x₁ η₁ r₁) (hη₂ : IsArcParam lam f₂ x₂ η₂ r₂)
    (hf : ∀ i j, f₁ i ≠ f₂ j) (σ₁ : Fin m₁ → Bool → ℤˣ) (σ₂ : Fin m₂ → Bool → ℤˣ) :
    ∃ (r : ℝ) (_ : IsArcSystem lam (Fin.append f₁ f₂) (Fin.append x₁ x₂))
      (hη : IsArcParam lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) (Fin.append η₁ η₂) r),
      CoarseStatedSkein.mk o R A (arcSystemTangle hη₁ σ₁) *
          CoarseStatedSkein.mk o R A (arcSystemTangle hη₂ σ₂) =
        CoarseStatedSkein.mk o R A (arcSystemTangle hη (Fin.append σ₁ σ₂)) := by
  have hr₁ : min r₁ r₂ ≤ r₁ := min_le_left r₁ r₂
  have hr₂ : min r₁ r₂ ≤ r₂ := min_le_right r₁ r₂
  have hr : 0 < min r₁ r₂ := lt_min hη₁.2.1 hη₂.2.1
  -- the arc system formed by the arcs of both
  have hx : IsArcSystem lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) := by
    refine ⟨fun j => ?_, fun j j' hjj' τ hτ τ' hτ' hxx => ?_, fun j b => ?_⟩
    · induction j using Fin.addCases with
      | left j => simpa only [Fin.append_left] using hx₁.isFaceArc j
      | right j => simpa only [Fin.append_right] using hx₂.isFaceArc j
    · induction j using Fin.addCases with
      | left j =>
        induction j' using Fin.addCases with
        | left j' =>
          simp only [Fin.append_left] at hjj' hxx
          rw [hx₁.disjoint j j' hjj' τ hτ τ' hτ' hxx]
        | right j' =>
          simp only [Fin.append_left, Fin.append_right] at hjj'
          exact absurd hjj' (hf j j')
      | right j =>
        induction j' using Fin.addCases with
        | left j' =>
          simp only [Fin.append_left, Fin.append_right] at hjj'
          exact absurd hjj'.symm (hf j' j)
        | right j' =>
          simp only [Fin.append_right] at hjj' hxx
          rw [hx₂.disjoint j j' hjj' τ hτ τ' hτ' hxx]
    · induction j using Fin.addCases with
      | left j => simpa only [Fin.append_left] using hx₁.collar j b
      | right j => simpa only [Fin.append_right] using hx₂.collar j b
  -- its ends and their heights
  have hend₁ : ∀ (j : Fin m₁) (b : Bool) (e : E),
      EndOn lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) (Fin.castAdd m₂ j, b) e ↔
        EndOn lam f₁ x₁ (j, b) e := fun j b e => by
    simp only [EndOn, Fin.append_left]
  have hend₂ : ∀ (j : Fin m₂) (b : Bool) (e : E),
      EndOn lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) (Fin.natAdd m₁ j, b) e ↔
        EndOn lam f₂ x₂ (j, b) e := fun j b e => by
    simp only [EndOn, Fin.append_right]
  have hne : ∀ (j : Fin m₁) (b : Bool) (j' : Fin m₂) (b' : Bool) (e : E),
      EndOn lam f₁ x₁ (j, b) e → ¬ EndOn lam f₂ x₂ (j', b') e := by
    rintro j b j' b' e ⟨k, -, hk⟩ ⟨k', -, hk'⟩
    exact hf j j' (congrArg Prod.fst
      (hside (a₁ := (f₁ j, k)) (a₂ := (f₂ j', k')) (hk.trans hk'.symm)))
  have hsep : ∀ (p q : Fin (m₁ + m₂) × Bool) (e : E), p ≠ q →
      EndOn lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) p e →
      EndOn lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) q e →
      2 * min r₁ r₂ < |arcEndHeight (Fin.append η₁ η₂) p - arcEndHeight (Fin.append η₁ η₂) q| := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ e hpq hp hq
    induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [hend₁] at hp hq
        have h2 := hη₁.two_mul_lt_abs_arcEndHeight_sub hside hx₁ (p := (j, b)) (q := (j', b'))
          (fun hh => hpq (by rw [(Prod.mk.inj hh).1, (Prod.mk.inj hh).2])) hp hq
        simp only [arcEndHeight, Fin.append_left] at h2 ⊢
        linarith
      | right j' =>
        rw [hend₁] at hp
        rw [hend₂] at hq
        exact absurd hq (hne j b j' b' e hp)
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        rw [hend₂] at hp
        rw [hend₁] at hq
        exact absurd hp (hne j' b' j b e hq)
      | right j' =>
        rw [hend₂] at hp hq
        have h2 := hη₂.two_mul_lt_abs_arcEndHeight_sub hside hx₂ (p := (j, b)) (q := (j', b'))
          (fun hh => hpq (by rw [(Prod.mk.inj hh).1, (Prod.mk.inj hh).2])) hp hq
        simp only [arcEndHeight, Fin.append_right] at h2 ⊢
        linarith
  have hsm : ∀ j, ContDiff ℝ ∞ (Fin.append η₁ η₂ j) := fun j => by
    induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hη₁.1 j
    | right j => simpa only [Fin.append_right] using hη₂.1 j
  have hη : IsArcParam lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) (Fin.append η₁ η₂)
      (min r₁ r₂) := hx.isArcParam h hside hsm hr hsep
  -- the two arc systems with the common half-width
  have hη₁' : IsArcParam lam f₁ x₁ η₁ (min r₁ r₂) :=
    hx₁.isArcParam h hside hη₁.1 hr fun p q e hpq hp hq =>
      lt_of_le_of_lt (by linarith) (hη₁.two_mul_lt_abs_arcEndHeight_sub hside hx₁ hpq hp hq)
  have hη₂' : IsArcParam lam f₂ x₂ η₂ (min r₁ r₂) :=
    hx₂.isArcParam h hside hη₂.1 hr fun p q e hpq hp hq =>
      lt_of_le_of_lt (by linarith) (hη₂.two_mul_lt_abs_arcEndHeight_sub hside hx₂ hpq hp hq)
  have hb : arcBands lam (Fin.append f₁ f₂) (Fin.append x₁ x₂) (Fin.append η₁ η₂) (min r₁ r₂) =
      Fin.append (arcBands lam f₁ x₁ η₁ (min r₁ r₂)) (arcBands lam f₂ x₂ η₂ (min r₁ r₂)) := by
    funext j
    induction j using Fin.addCases with
    | left j => simp only [arcBands, Fin.append_left]
    | right j => simp only [arcBands, Fin.append_right]
  have e₁ : CoarseStatedSkein.mk o R A (arcSystemTangle hη₁ σ₁) =
      CoarseStatedSkein.mk o R A (arcSystemTangle hη₁' σ₁) :=
    TangleSkein.mk_eq_of_isotopicB o _ _ R A
      (isotopicB_arcSystemTangle h hside hx₁ hη₁ hη₁' (fun _ _ _ _ _ => Iff.rfl) σ₁)
  have e₂ : CoarseStatedSkein.mk o R A (arcSystemTangle hη₂ σ₂) =
      CoarseStatedSkein.mk o R A (arcSystemTangle hη₂' σ₂) :=
    TangleSkein.mk_eq_of_isotopicB o _ _ R A
      (isotopicB_arcSystemTangle h hside hx₂ hη₂ hη₂' (fun _ _ _ _ _ => Iff.rfl) σ₂)
  refine ⟨min r₁ r₂, hx, hη, ?_⟩
  rw [e₁, e₂, TangleSkein.mk_mul_mk]
  refine TangleSkein.mk_eq_of_isotopicB o _ _ R A
    (StatedTangle.stack_isotopic_union_of_isClopen (C := ⋃ i, lam.faceSet (f₁ i))
      (isClopen_iUnion_of_finite fun i =>
        ⟨isClosed_faceSet_of_injective hside _, isOpen_faceSet_of_injective hside _⟩)
      (fun p hp => ?_) (fun p hp hpC => ?_) (Prod.ext ?_ (funext fun l => ?_)))
  · obtain ⟨i, hi⟩ := exists_fst_mem_faceSet_of_mem_arcSystemTangle hη₁' σ₁ hp
    exact mem_iUnion.2 ⟨i, hi⟩
  · obtain ⟨j, a, ha⟩ := exists_fst_mem_faceSet_of_mem_arcSystemTangle hη₂' σ₂ hp
    obtain ⟨i, a', ha'⟩ := mem_iUnion.1 hpC
    exact hf i j ((faceMap_eq_faceMap_iff_of_injective hside).1 (ha'.trans ha.symm)).1
  · change bandSystemSet _ _ = bandSystemSet _ _ ∪ bandSystemSet _ _
    rw [bandSystemSet_elim0, bandSystemSet_elim0, bandSystemSet_elim0, hb,
      TangleStack.arcBandSet_append]
  · change bandEnds _ _ l = bandEnds _ _ l ∪ bandEnds _ _ l
    rw [hb, TangleStack.bandEnds_append]

/-- **Tangles over finitely many faces.**  In a smooth triangulated surface no two sides of
which carry the same label, let the classes of the arc systems of every face, taken as a surface
of its own, span its skein module.  Then the class of a stated tangle which lies over the faces
of a finite set `P` is a combination of classes of arc systems in the faces of `P`. -/
theorem mk_mem_span_arcSystemTangle_of_finite [Small.{u} F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ)
    (hone : ∀ f : F, Submodule.span R {y : CoarseStatedSkein
        (IdealRealization.orientation (side := lam.partSide (· = f))) R A |
        ∃ (m : ℕ) (f' : Fin m → {g : F // g = f}) (x : Fin m → ℝ → Fin 3 → ℝ)
          (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem (lam.part (· = f)) f' x)
          (hη : IsArcParam (lam.part (· = f)) f' x η r) (σ : Fin m → Bool → ℤˣ),
          y = CoarseStatedSkein.mk _ R A (arcSystemTangle hη σ)} = ⊤)
    {P : Set F} (hP : P.Finite) (K : StatedSurfaceTangle (𝓡∂ 2) S)
    (hK : ∀ p ∈ K.1.1, ∃ f ∈ P, p.1 ∈ lam.faceSet f) :
    CoarseStatedSkein.mk o R A K ∈ Submodule.span R {y : CoarseStatedSkein o R A |
      ∃ (m : ℕ) (f' : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ)
        (_ : IsArcSystem lam f' x) (hη : IsArcParam lam f' x η r) (σ : Fin m → Bool → ℤˣ),
        (∀ j, f' j ∈ P) ∧ y = CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)} := by
  induction P, hP using Set.Finite.induction_on generalizing K with
  | empty =>
    -- the empty tangle is the arc system without arcs
    have hK0 : K = StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ :=
      StatedTangle.eq_empty_of_fst_eq_empty (eq_empty_iff_forall_notMem.2 fun p hp => by
        obtain ⟨f, hf, -⟩ := hK p hp
        exact hf)
    have hx : IsArcSystem lam (fun j : Fin 0 => j.elim0) fun j : Fin 0 => j.elim0 :=
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    have hη : IsArcParam lam (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0)
        (fun j : Fin 0 => j.elim0) 1 :=
      hx.isArcParam h hside (fun j => j.elim0) one_pos fun p => p.1.elim0
    refine Submodule.subset_span
      ⟨0, _, _, _, 1, hx, hη, fun j => j.elim0, fun j => j.elim0, ?_⟩
    rw [mk_arcSystemTangle_of_zero R A hη, hK0]
    rfl
  | @insert f P hfP hP ih =>
    have hC : IsClopen (lam.faceSet f) :=
      ⟨isClosed_faceSet_of_injective hside f, isOpen_faceSet_of_injective hside f⟩
    -- the part of the tangle over the face `f` and its part over the other faces
    obtain ⟨K₁, hK₁, hK₁'⟩ := K.exists_restrict_of_isClopen hC
    obtain ⟨K₂, hK₂, hK₂'⟩ := K.exists_restrict_of_isClopen hC.compl
    have hmul : CoarseStatedSkein.mk o R A K =
        CoarseStatedSkein.mk o R A K₁ * CoarseStatedSkein.mk o R A K₂ := by
      rw [TangleSkein.mk_mul_mk]
      refine (TangleSkein.mk_eq_of_isotopicB o _ _ R A
        (StatedTangle.stack_isotopic_union_of_isClopen hC (fun p hp => ?_) (fun p hp => ?_)
          (Prod.ext ?_ (funext fun l => ?_)))).symm
      · rw [hK₁] at hp
        exact hp.2
      · rw [hK₂] at hp
        exact hp.2
      · change K.1.1 = K₁.1.1 ∪ K₂.1.1
        rw [hK₁, hK₂, ← inter_union_distrib_left, ← preimage_union, union_compl_self,
          preimage_univ, inter_univ]
      · change K.1.2 l = K₁.1.2 l ∪ K₂.1.2 l
        rw [hK₁', hK₂', ← inter_union_distrib_left, ← preimage_union, union_compl_self,
          preimage_univ, inter_univ]
    have h₁ := mk_mem_span_arcSystemTangle_of_faceSet h hside A f (hone f) K₁ fun p hp => by
      rw [hK₁] at hp
      exact hp.2
    have h₂ := ih K₂ fun p hp => by
      rw [hK₂] at hp
      obtain ⟨g, hg, hpg⟩ := hK p hp.1
      rcases hg with rfl | hg
      · exact absurd hpg hp.2
      · exact ⟨g, hg, hpg⟩
    have h₁₂ := Submodule.mul_mem_mul h₁ h₂
    rw [Submodule.span_mul_span] at h₁₂
    rw [hmul]
    refine Submodule.span_le.2 ?_ h₁₂
    rintro _ ⟨_, ⟨m₁, f₁, x₁, η₁, r₁, hx₁, hη₁, σ₁, hf₁, rfl⟩, _,
      ⟨m₂, f₂, x₂, η₂, r₂, hx₂, hη₂, σ₂, hf₂, rfl⟩, rfl⟩
    obtain ⟨r, hx, hη, hprod⟩ := exists_mk_arcSystemTangle_mul h hside A hx₁ hx₂ hη₁ hη₂
      (fun i j hij => hfP (hf₁ i ▸ hij ▸ hf₂ j)) σ₁ σ₂
    refine Submodule.subset_span ⟨m₁ + m₂, _, _, _, r, hx, hη, _, fun j => ?_, hprod⟩
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, hf₁ j]
      exact mem_insert f P
    | right j =>
      rw [Fin.append_right]
      exact mem_insert_of_mem f (hf₂ j)

/-- **Arc systems span, if they do on every triangle.**  Suppose that on every smooth
triangulated surface with one face, the three sides of which lie on three different edges, the
classes of the stated tangles of the arc systems span the skein module.  Then they do so on
every smooth triangulated surface no two sides of which carry the same label, that is on every
disjoint union of such triangles. -/
theorem span_arcSystemTangle_of_forall_subsingleton (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (A : Rˣ)
    (hone : ∀ (S₀ : Type u) [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (F₀ : Type v) (E₀ : Type t)
      [Fintype F₀] [Subsingleton F₀] (lam₀ : Surface.IdealTriangulation S₀ F₀ E₀),
      lam₀.IsSmooth (𝓡∂ 2) o₀ → (Function.Injective fun p : F₀ × Fin 3 => lam₀.side p.1 p.2) →
      Submodule.span R {y : CoarseStatedSkein o₀ R A | ∃ (m : ℕ) (f : Fin m → F₀)
        (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem lam₀ f x)
        (hη : IsArcParam lam₀ f x η r) (σ : Fin m → Bool → ℤˣ),
        y = CoarseStatedSkein.mk o₀ R A (arcSystemTangle hη σ)} = ⊤) :
    Submodule.span R {y : CoarseStatedSkein o R A | ∃ (m : ℕ) (f : Fin m → F)
        (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) (_ : IsArcSystem lam f x)
        (hη : IsArcParam lam f x η r) (σ : Fin m → Bool → ℤˣ),
        y = CoarseStatedSkein.mk o R A (arcSystemTangle hη σ)} = ⊤ := by
  have := lam.finite_faces
  have : Small.{u} F := Countable.toSmall F
  refine eq_top_iff.2 (le_trans (TangleSkein.span_range_mk o _ ℤˣ R A).ge
    (Submodule.span_le.2 ?_))
  rintro _ ⟨K, rfl⟩
  refine Submodule.span_mono ?_ (mk_mem_span_arcSystemTangle_of_finite h hside A (fun f => ?_)
    (Set.finite_univ (α := F)) K fun p _ => ?_)
  · rintro _ ⟨m, f, x, η, r, hx, hη, σ, -, rfl⟩
    exact ⟨m, f, x, η, r, hx, hη, σ, rfl⟩
  · have : Subsingleton {g : F // g = f} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    exact hone _ _ _ _ (lam.part (· = f)) (lam.isSmooth_part _) (part_side_injective _ hside)
  · obtain ⟨f, a, ha⟩ := lam.exists_faceMap_eq p.1
    exact ⟨f, mem_univ f, a, ha⟩

end IsQuantumTrace

end Skein

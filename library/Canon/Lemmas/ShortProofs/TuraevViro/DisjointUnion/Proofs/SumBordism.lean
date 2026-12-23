/-
The triangulation of a disjoint union of cobordisms with corners.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Proofs.SumRelative
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface

/-!
# Disjoint unions of triangulated cobordisms with corners

Triangulations of two collapsed cobordisms with corners make one of any cobordism identified
with their disjoint union, between the triangulations of the unions of the surfaces, and its
relative complex is the disjoint union of theirs.

## Main definitions

* `ShortProofs.TuraevViro.IsSumBordism`: the conditions on the identification.
* `ShortProofs.TuraevViro.IsSumBordism.collapsedHomeomorph`: the collapsed union.

## Main results

* `ShortProofs.TuraevViro.exists_sum_bordism`: the triangulation of the union.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Set Function BordismB
open _root_.TuraevViro

variable {N N₁ N₂ : ClosedOrientedManifold 1}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (ClosedOrientedManifold.empty 1) N₁}
  {S₂ S₂' : BordismB (ClosedOrientedManifold.empty 1) N₂}
  {W : TwoBordism S S'} {W₁ : TwoBordism S₁ S₁'} {W₂ : TwoBordism S₂ S₂'}

/-- The diffeomorphism `q` identifies the cobordism `W` with the disjoint union of `W₁` and `W₂`,
the identifications `qS`, `qS'` of the surfaces and `ν₁`, `ν₂` of the circles included: it
preserves orientation and agrees with them on the two faces and on the sides over the circles. -/
structure IsSumBordism (W : TwoBordism S S') (W₁ : TwoBordism S₁ S₁') (W₂ : TwoBordism S₂ S₂')
    (qS : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier)
    (qS' : (S₁'.carrier ⊕ S₂'.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier)
    (q : (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W.carrier)
    (ν₁ : N₁.carrier → N.carrier) (ν₂ : N₂.carrier → N.carrier) : Prop where
  preserves : (W₁.orientation.sum W₂.orientation).Preserves W.orientation q
  surjective : Surjective (Sum.elim ν₁ ν₂)
  source_left : ∀ x, q (Sum.inl (W₁.sourceCollar (⟨0, le_rfl⟩, x))) =
    W.sourceCollar (⟨0, le_rfl⟩, qS (Sum.inl x))
  source_right : ∀ x, q (Sum.inr (W₂.sourceCollar (⟨0, le_rfl⟩, x))) =
    W.sourceCollar (⟨0, le_rfl⟩, qS (Sum.inr x))
  target_left : ∀ x, q (Sum.inl (W₁.targetCollar (⟨0, le_rfl⟩, x))) =
    W.targetCollar (⟨0, le_rfl⟩, qS' (Sum.inl x))
  target_right : ∀ x, q (Sum.inr (W₂.targetCollar (⟨0, le_rfl⟩, x))) =
    W.targetCollar (⟨0, le_rfl⟩, qS' (Sum.inr x))
  side_left : ∀ (u : Set.Icc (0 : ℝ) 1) (y : N₁.carrier),
    q (Sum.inl (W₁.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N₁).symm (u, y)))) =
      W.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N).symm (u, ν₁ y))
  side_right : ∀ (u : Set.Icc (0 : ℝ) 1) (y : N₂.carrier),
    q (Sum.inr (W₂.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N₂).symm (u, y)))) =
      W.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N).symm (u, ν₂ y))

namespace IsSumBordism

variable {qS : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {qS' : (S₁'.carrier ⊕ S₂'.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier}
  {q : (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W.carrier}
  {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}

/-- The collapsed union is the union of the collapsed cobordisms. -/
def collapsedHomeomorph (h : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂) :
    (W₁.Collapsed ⊕ W₂.Collapsed) ≃ₜ W.Collapsed where
  toFun := Sum.elim
    (Quot.lift (fun p => Quot.mk W.SameSegment (q (Sum.inl p))) (by
      rintro p p' ⟨u, u', y, rfl, rfl⟩
      exact Quot.sound ⟨u, u', ν₁ y, h.side_left u y, h.side_left u' y⟩))
    (Quot.lift (fun p => Quot.mk W.SameSegment (q (Sum.inr p))) (by
      rintro p p' ⟨u, u', y, rfl, rfl⟩
      exact Quot.sound ⟨u, u', ν₂ y, h.side_right u y, h.side_right u' y⟩))
  invFun := Quot.lift (fun z => Sum.map (Quot.mk W₁.SameSegment) (Quot.mk W₂.SameSegment)
      (q.symm z)) (by
    rintro p p' ⟨u, u', y, rfl, rfl⟩
    obtain ⟨z | z, rfl⟩ := h.surjective y
    · simp only [Sum.elim_inl, ← h.side_left, q.symm_apply_apply, Sum.map_inl]
      exact congrArg Sum.inl (Quot.sound ⟨u, u', z, rfl, rfl⟩)
    · simp only [Sum.elim_inr, ← h.side_right, q.symm_apply_apply, Sum.map_inr]
      exact congrArg Sum.inr (Quot.sound ⟨u, u', z, rfl, rfl⟩))
  left_inv := by
    rintro (p | p) <;> induction p using Quot.ind <;> simp
  right_inv := fun z => by
    induction z using Quot.ind with
    | _ z =>
      obtain ⟨p | p, rfl⟩ := q.surjective z <;> simp
  continuous_toFun := Continuous.sumElim
    (continuous_quot_lift _ (continuous_quot_mk.comp (q.continuous.comp continuous_inl)))
    (continuous_quot_lift _ (continuous_quot_mk.comp (q.continuous.comp continuous_inr)))
  continuous_invFun := continuous_quot_lift _
    ((continuous_quot_mk.sumMap continuous_quot_mk).comp q.symm.continuous)

/-- A point of the first cobordism in the collapsed union. -/
theorem collapsedHomeomorph_inl (h : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂) (p : W₁.carrier) :
    h.collapsedHomeomorph (Sum.inl (Quot.mk _ p)) = Quot.mk _ (q (Sum.inl p)) :=
  rfl

/-- A point of the second cobordism in the collapsed union. -/
theorem collapsedHomeomorph_inr (h : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂) (p : W₂.carrier) :
    h.collapsedHomeomorph (Sum.inr (Quot.mk _ p)) = Quot.mk _ (q (Sum.inr p)) :=
  rfl

end IsSumBordism

/-- A point of the realisation of a union comes from the realisation of a part. -/
theorem IsSumTriangulation.exists_preimage {X X₁ X₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {T : TriangulationB X} {T₁ : TriangulationB X₁}
    {T₂ : TriangulationB X₂} {e : X₁ ⊕ X₂ ≃ₜ X} {f : Fin T₁.numVertices → Fin T.numVertices}
    {g : Fin T₂.numVertices → Fin T.numVertices} (h : IsSumTriangulation T T₁ T₂ e f g)
    (x : stdSimplex ℝ (Fin T.numVertices))
    (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization) :
    (∃ y : stdSimplex ℝ (Fin T₁.numVertices),
      (y : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization ∧ stdSimplex.map f y = x) ∨
    ∃ y : stdSimplex ℝ (Fin T₂.numVertices),
      (y : Fin T₂.numVertices → ℝ) ∈ T₂.complex.stdRealization ∧ stdSimplex.map g y = x := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  rcases (h.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨y, hyt, hy⟩ := exists_map_eq_of_vanishes h.strictMono_left.injective hxs
    exact Or.inl ⟨y, mem_iUnion₂.2 ⟨t, ht, hyt⟩, Subtype.ext hy⟩
  · obtain ⟨y, hyt, hy⟩ := exists_map_eq_of_vanishes h.strictMono_right.injective hxs
    exact Or.inr ⟨y, mem_iUnion₂.2 ⟨t, ht, hyt⟩, Subtype.ext hy⟩

/-- A point of the first part lies in the realisation of the union. -/
theorem IsSumTriangulation.map_left_mem {X X₁ X₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {T : TriangulationB X} {T₁ : TriangulationB X₁}
    {T₂ : TriangulationB X₂} {e : X₁ ⊕ X₂ ≃ₜ X} {f : Fin T₁.numVertices → Fin T.numVertices}
    {g : Fin T₂.numVertices → Fin T.numVertices} (h : IsSumTriangulation T T₁ T₂ e f g)
    {y : stdSimplex ℝ (Fin T₁.numVertices)}
    (hy : (y : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization) :
    (stdSimplex.map f y : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization := by
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨_, (h.faces_iff _).2 (Or.inl ⟨t, ht, rfl⟩),
    map_mem_closedFace h.strictMono_left.injective hyt⟩

/-- A point of the second part lies in the realisation of the union. -/
theorem IsSumTriangulation.map_right_mem {X X₁ X₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {T : TriangulationB X} {T₁ : TriangulationB X₁}
    {T₂ : TriangulationB X₂} {e : X₁ ⊕ X₂ ≃ₜ X} {f : Fin T₁.numVertices → Fin T.numVertices}
    {g : Fin T₂.numVertices → Fin T.numVertices} (h : IsSumTriangulation T T₁ T₂ e f g)
    {y : stdSimplex ℝ (Fin T₂.numVertices)}
    (hy : (y : Fin T₂.numVertices → ℝ) ∈ T₂.complex.stdRealization) :
    (stdSimplex.map g y : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization := by
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨_, (h.faces_iff _).2 (Or.inr ⟨t, ht, rfl⟩),
    map_mem_closedFace h.strictMono_right.injective hyt⟩

/-- A face of a union of two triangulations is read off along maps of an end. -/
theorem IsSumTriangulation.point_of_comp {X X₁ X₂ Z Z₁ Z₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Z] [TopologicalSpace Z₁]
    [TopologicalSpace Z₂] {T : TriangulationB X} {T₁ : TriangulationB X₁}
    {T₂ : TriangulationB X₂} {e : X₁ ⊕ X₂ ≃ₜ X} {f : Fin T₁.numVertices → Fin T.numVertices}
    {g : Fin T₂.numVertices → Fin T.numVertices} (h : IsSumTriangulation T T₁ T₂ e f g)
    {R : TriangulationB Z} {R₁ : TriangulationB Z₁} {R₂ : TriangulationB Z₂}
    {ε : Z₁ ⊕ Z₂ ≃ₜ Z} {a : Fin R₁.numVertices → Fin R.numVertices}
    {b : Fin R₂.numVertices → Fin R.numVertices} (hR : IsSumTriangulation R R₁ R₂ ε a b)
    {src : Fin T.numVertices → Fin R.numVertices} {s₁ : Fin T₁.numVertices → Fin R₁.numVertices}
    {s₂ : Fin T₂.numVertices → Fin R₂.numVertices} (hl : ∀ x, src (f x) = a (s₁ x))
    (hr : ∀ x, src (g x) = b (s₂ x)) {φ : X → Z} {φ₁ : X₁ → Z₁} {φ₂ : X₂ → Z₂}
    (hφ₁ : ∀ p, ε (Sum.inl (φ₁ p)) = φ (e (Sum.inl p)))
    (hφ₂ : ∀ p, ε (Sum.inr (φ₂ p)) = φ (e (Sum.inr p)))
    (hm₁ : ∀ (y : stdSimplex ℝ (Fin T₁.numVertices))
      (hy : (y : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization),
      ∃ hy' : (stdSimplex.map s₁ y : Fin R₁.numVertices → ℝ) ∈ R₁.complex.stdRealization,
        R₁.toHomeomorph ⟨_, hy'⟩ = φ₁ (T₁.toHomeomorph ⟨_, hy⟩))
    (hm₂ : ∀ (y : stdSimplex ℝ (Fin T₂.numVertices))
      (hy : (y : Fin T₂.numVertices → ℝ) ∈ T₂.complex.stdRealization),
      ∃ hy' : (stdSimplex.map s₂ y : Fin R₂.numVertices → ℝ) ∈ R₂.complex.stdRealization,
        R₂.toHomeomorph ⟨_, hy'⟩ = φ₂ (T₂.toHomeomorph ⟨_, hy⟩))
    (x : stdSimplex ℝ (Fin T.numVertices))
    (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
    (hy : (stdSimplex.map src x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization) :
    R.toHomeomorph ⟨_, hy⟩ = φ (T.toHomeomorph ⟨_, hx⟩) := by
  rcases h.exists_preimage x hx with ⟨y, hy₁, rfl⟩ | ⟨y, hy₁, rfl⟩
  · obtain ⟨hy', he⟩ := hm₁ y hy₁
    have hsa : stdSimplex.map src (stdSimplex.map f y) =
        stdSimplex.map a (stdSimplex.map s₁ y) := by
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
        show src ∘ f = a ∘ s₁ from funext hl]
    refine (congrArg R.toHomeomorph (Subtype.ext
      (congrArg (fun z : stdSimplex ℝ (Fin R.numVertices) => (z : Fin R.numVertices → ℝ))
        hsa))).trans
      ((hR.point_left _ hy' (hR.map_left_mem hy')).trans ?_)
    rw [he, hφ₁, h.point_left y hy₁ hx]
  · obtain ⟨hy', he⟩ := hm₂ y hy₁
    have hsa : stdSimplex.map src (stdSimplex.map g y) =
        stdSimplex.map b (stdSimplex.map s₂ y) := by
      rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply,
        show src ∘ g = b ∘ s₂ from funext hr]
    refine (congrArg R.toHomeomorph (Subtype.ext
      (congrArg (fun z : stdSimplex ℝ (Fin R.numVertices) => (z : Fin R.numVertices → ℝ))
        hsa))).trans
      ((hR.point_right _ hy' (hR.map_right_mem hy')).trans ?_)
    rw [he, hφ₂, h.point_right y hy₁ hx]

/-- An end of a cobordism maps into its triangulation. -/
theorem exists_end_point {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {T : TriangulationB X} {R : TriangulationB Z} {s : Fin T.numVertices → Fin R.numVertices}
    (hs : Injective s) (hmem : ∀ t ∈ T.faces, t.image s ∈ R.faces) {φ : X → Z}
    (hpoint : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hy : (stdSimplex.map s x : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization),
      R.toHomeomorph ⟨_, hy⟩ = φ (T.toHomeomorph ⟨_, hx⟩))
    (y : stdSimplex ℝ (Fin T.numVertices))
    (hy : (y : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization) :
    ∃ hy' : (stdSimplex.map s y : Fin R.numVertices → ℝ) ∈ R.complex.stdRealization,
      R.toHomeomorph ⟨_, hy'⟩ = φ (T.toHomeomorph ⟨_, hy⟩) := by
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  exact ⟨mem_iUnion₂.2 ⟨_, hmem t ht, map_mem_closedFace hs hyt⟩, hpoint y hy _⟩

variable {reversed : Bool} {ι ι₁ ι₂ : Type} {p : ι → N.carrier} {p₁ : ι₁ → N₁.carrier}
  {p₂ : ι₂ → N₂.carrier} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} {T₁ : SurfaceTriangulation reversed S₁ p₁}
  {T₁' : SurfaceTriangulation reversed S₁' p₁} {T₂ : SurfaceTriangulation reversed S₂ p₂}
  {T₂' : SurfaceTriangulation reversed S₂' p₂}

/-- **Two triangulated cobordisms with corners make one of their disjoint union**, with the
relative complex the disjoint union of theirs, when keys on their vertices merge the vertices of
both ends as in the unions of the surfaces. -/
theorem exists_sum_bordism {qS : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
    {qS' : (S₁'.carrier ⊕ S₂'.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier}
    {q : (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W.carrier}
    {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}
    (h : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂)
    {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
    {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
    {i₁' : Fin T₁'.triangulation.numVertices → Fin T'.triangulation.numVertices}
    {i₂' : Fin T₂'.triangulation.numVertices → Fin T'.triangulation.numVertices}
    {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} (hT : IsSumSurface T T₁ T₂ qS i₁ i₂ j₁ j₂)
    (hT' : IsSumSurface T' T₁' T₂' qS' i₁' i₂' j₁ j₂) (K₁ : CobordismTriangulation W₁ T₁ T₁')
    (K₂ : CobordismTriangulation W₂ T₂ T₂')
    {μ₁ : Fin K₁.triangulation.numVertices → ℕ} {μ₂ : Fin K₂.triangulation.numVertices → ℕ}
    (hμ₁ : Monotone μ₁) (hμ₂ : Monotone μ₂)
    (hord : ∀ x y, i₁ x < i₂ y ↔ μ₁ (K₁.relative.source x) ≤ μ₂ (K₂.relative.source y))
    (hord' : ∀ x y, i₁' x < i₂' y ↔ μ₁ (K₁.relative.target x) ≤ μ₂ (K₂.relative.target y)) :
    ∃ (K : CobordismTriangulation W T T')
      (f₁ : Fin K₁.triangulation.numVertices → Fin K.triangulation.numVertices)
      (f₂ : Fin K₂.triangulation.numVertices → Fin K.triangulation.numVertices),
      IsSumTriangulation K.triangulation K₁.triangulation K₂.triangulation
          h.collapsedHomeomorph f₁ f₂ ∧
        IsDisjointUnionComplex K.relative K₁.relative K₂.relative i₁ i₂ i₁' i₂' f₁ f₂ := by
  obtain ⟨R, f₁, f₂, hR, hRord⟩ :=
    exists_isSumTriangulation K₁.triangulation K₂.triangulation h.collapsedHomeomorph hμ₁ hμ₂
  have hq := preserves_orientBy_sum reversed h.preserves
  obtain ⟨C, hC⟩ := exists_unionRelativeComplex
    (L := R.complex.toPreAbstractSimplicialComplex)
    (Q := {s | R.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) s})
    hT.closure hT'.closure K₁.relative K₂.relative hR.strictMono_left hR.strictMono_right hR.ne
    (fun x y => (hord x y).trans (hRord _ _).symm) (fun x y => (hord' x y).trans (hRord _ _).symm)
    hR.cover hR.faces_iff
    (fun u hu => ⟨hu.1, hu.2.1⟩)
    (fun u => hR.isPositiveOrderingOver_left (π := Quot.mk _) (π₁ := Quot.mk _) (π₂ := Quot.mk _)
      hq (fun _ => rfl) (fun _ => rfl) u)
    (fun u => hR.isPositiveOrderingOver_right (π := Quot.mk _) (π₁ := Quot.mk _) (π₂ := Quot.mk _)
      hq (fun _ => rfl) (fun _ => rfl) u)
  refine ⟨{ triangulation := R, relative := C, source_point := ?_, target_point := ?_ },
    f₁, f₂, hR, hC⟩
  · exact hT.triangulation.point_of_comp hR hC.source_left hC.source_right
      (φ := fun z => Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, z)))
      (φ₁ := fun z => Quot.mk _ (W₁.sourceCollar (⟨0, le_rfl⟩, z)))
      (φ₂ := fun z => Quot.mk _ (W₂.sourceCollar (⟨0, le_rfl⟩, z)))
      (fun z => congrArg (Quot.mk _) (h.source_left z))
      (fun z => congrArg (Quot.mk _) (h.source_right z))
      (exists_end_point (φ := fun z => Quot.mk _ (W₁.sourceCollar (⟨0, le_rfl⟩, z)))
        K₁.relative.source_strictMono.injective K₁.relative.image_source_mem K₁.source_point)
      (exists_end_point (φ := fun z => Quot.mk _ (W₂.sourceCollar (⟨0, le_rfl⟩, z)))
        K₂.relative.source_strictMono.injective K₂.relative.image_source_mem K₂.source_point)
  · exact hT'.triangulation.point_of_comp hR hC.target_left hC.target_right
      (φ := fun z => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, z)))
      (φ₁ := fun z => Quot.mk _ (W₁.targetCollar (⟨0, le_rfl⟩, z)))
      (φ₂ := fun z => Quot.mk _ (W₂.targetCollar (⟨0, le_rfl⟩, z)))
      (fun z => congrArg (Quot.mk _) (h.target_left z))
      (fun z => congrArg (Quot.mk _) (h.target_right z))
      (exists_end_point (φ := fun z => Quot.mk _ (W₁.targetCollar (⟨0, le_rfl⟩, z)))
        K₁.relative.target_strictMono.injective K₁.relative.image_target_mem K₁.target_point)
      (exists_end_point (φ := fun z => Quot.mk _ (W₂.targetCollar (⟨0, le_rfl⟩, z)))
        K₂.relative.target_strictMono.injective K₂.relative.image_target_mem K₂.target_point)

end ShortProofs.TuraevViro

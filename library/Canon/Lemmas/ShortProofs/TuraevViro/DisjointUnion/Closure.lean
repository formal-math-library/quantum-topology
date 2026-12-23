/-
A triangulated surface closed by discs as a disjoint union of two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Operator
import Canon.Lemmas.TuraevViro.Extended.Composition.Embedding

/-!
# A triangulated surface with discs as a disjoint union

A triangulated surface closed by discs is a disjoint union of two when increasing maps of
vertices carry two triangulated surfaces onto subcomplexes without a common vertex that cover
it, orientations, rotations and marked sides included.  Its state space is then the tensor
product of theirs, its projector that of their projectors, and so are the maps induced by
morphisms of colours.

## Main definitions

* `ShortProofs.TuraevViro.IsPart`: one surface is a union of components of another.
* `ShortProofs.TuraevViro.IsDisjointUnion`: two surfaces make up a third.
* `ShortProofs.TuraevViro.IsDisjointUnion.spaceUnion`: two vectors as one of the union.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnion.bijective_spaceUnion`: the state space of the union.
* `ShortProofs.TuraevViro.IsDisjointUnion.projector_union`: its projector.
* `ShortProofs.TuraevViro.IsDisjointUnion.range_projector`: the image of its projector.
* `ShortProofs.TuraevViro.IsDisjointUnion.colourMap_union`: the maps induced by colours.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro
open scoped TensorProduct

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}

/-- The surface `S₁` is a union of components of `S`: the increasing map `i` of vertices carries
it to a subcomplex, orientation, rotation and marked sides of the discs included, and `j` numbers
its discs among those of `S`. -/
structure IsPart (S : DiscClosure K P v) (S₁ : DiscClosure K₁ P₁ v₁) (i : Fin n₁ → Fin n)
    (j : ι₁ → ι) : Prop where
  strictMono : StrictMono i
  image_mem : ∀ s ∈ K₁.faces, s.image i ∈ K.faces
  orientation : ∀ t : K₁.OrdTriangle,
    ![i t.1.1, i t.1.2.1, i t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁
  rot : ∀ (d : K₁.Dart) (d' : K.Dart), d'.1 = (i d.1.1, i d.1.2) →
    (S.rot d').1 = (i (S₁.rot d).1.1, i (S₁.rot d).1.2)
  discBase : ∀ a : ι₁, (S.discBase (j a)).1 = (i (S₁.discBase a).1.1, i (S₁.discBase a).1.2)

variable {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

namespace IsPart

variable (h : IsPart S S₁ i₁ j₁)

/-- An edge of a part in the whole. -/
abbrev mapEdge : K₁.OrdEdge → K.OrdEdge :=
  RelativeComplex.mapEdge i₁ h.strictMono h.image_mem

/-- A triangle of a part in the whole. -/
abbrev mapTriangle : K₁.OrdTriangle → K.OrdTriangle :=
  RelativeComplex.mapTriangle i₁ h.strictMono h.image_mem

/-- A dart of a part in the whole. -/
def mapDart (d : K₁.Dart) : K.Dart :=
  ⟨(i₁ d.1.1, i₁ d.1.2), fun e => d.2.1 (h.strictMono.injective e),
    by simpa using h.image_mem _ d.2.2⟩

/-- A triangle of a part has the images of its sides as sides. -/
theorem mapDart_side (t : K₁.OrdTriangle) (b : Bool) (a : Fin 3) :
    h.mapDart (t.side b a) = (h.mapTriangle t).side b a := by
  cases b <;> fin_cases a <;> rfl

/-- The cell decomposition of a part inside that of the whole. -/
def embedding : CellEmbedding S₁.toMap S₁.orientation S₁.base.1 S.toMap S.orientation S.base.1 where
  dart := h.mapDart
  vert := i₁
  edge := h.mapEdge
  face := Sum.map h.mapTriangle j₁
  dart_injective d d' e := Subtype.ext (Prod.ext
    (h.strictMono.injective (congrArg (fun x : K.Dart => x.1.1) e))
    (h.strictMono.injective (congrArg (fun x : K.Dart => x.1.2) e)))
  map_rot d := Subtype.ext (h.rot d (h.mapDart d) rfl).symm
  map_flip _ := rfl
  map_vert _ := rfl
  map_edge d := by
    show h.mapEdge d.edge = (h.mapDart d).edge
    by_cases hd : d.1.1 < d.1.2
    · simp [Dart.edge, mapDart, hd, h.strictMono.lt_iff_lt]; rfl
    · simp [Dart.edge, Dart.swap, mapDart, hd, h.strictMono.lt_iff_lt]; rfl
  map_base f := by
    classical
    rcases f with t | a
    · show h.mapDart (t.side _ 0) = (h.mapTriangle t).side _ 0
      rw [h.mapDart_side]
      exact congrArg (fun b => (h.mapTriangle t).side b 0)
        (decide_eq_decide.2 (h.orientation t).symm)
    · exact Subtype.ext (h.discBase a).symm
  map_orientation d := decide_eq_decide.2 h.strictMono.lt_iff_lt.symm

/-- The colours of the 2-cells of a part are those of the whole. -/
theorem colours_eq {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y : ι → Center C)
    (f : K₁.OrdTriangle ⊕ ι₁) :
    S₁.colours (Y ∘ j₁) f = S.colours Y (h.embedding.face f) := by
  rcases f with t | a <;> rfl

end IsPart

open Classical in
/-- The map of morphisms of colours on the summand of a labelling. -/
theorem colourMap_incl (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (S : DiscClosure K P v) {Y Y' : ι → Center C} (g : ∀ a, Y a ⟶ Y' a)
    (l : K.OrdEdge → SimpleClass C)
    (x : ⨂[k] f, (𝟙_ C ⟶ discWord (S.colours Y f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))) :
    S.colourMap k g (discLabelIncl k S.toMap S.orientation S.base (S.colours Y) l x) =
      discLabelIncl k S.toMap S.orientation S.base (S.colours Y') l
        (discWordMapTensor k S.toMap S.orientation S.base.1 (Y := S.colours Y)
          (Y' := S.colours Y') (fun f => match f with | .inl _ => PUnit.unit | .inr a => g a)
          (fun e => (l e).out) x) :=
  DirectSum.toModule_lof k (M := fun l : K.OrdEdge → SimpleClass C =>
    ⨂[k] f, (𝟙_ C ⟶ discWord (S.colours Y f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) f))) l x

/-- The surface `S` is the disjoint union of `S₁` and `S₂`. -/
structure IsDisjointUnion (S : DiscClosure K P v) (S₁ : DiscClosure K₁ P₁ v₁)
    (S₂ : DiscClosure K₂ P₂ v₂) (i₁ : Fin n₁ → Fin n) (i₂ : Fin n₂ → Fin n) (j₁ : ι₁ → ι)
    (j₂ : ι₂ → ι) : Prop where
  left : IsPart S S₁ i₁ j₁
  right : IsPart S S₂ i₂ j₂
  disjoint : ∀ x y, i₁ x ≠ i₂ y
  cover : ∀ s ∈ K.faces, (∃ a ∈ K₁.faces, a.image i₁ = s) ∨ ∃ b ∈ K₂.faces, b.image i₂ = s
  discs : Function.Bijective (Sum.elim j₁ j₂)

namespace IsDisjointUnion

variable (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂)

include h in
/-- The vertices of the union are those of the two parts. -/
theorem bijective_vert : Function.Bijective (Sum.elim i₁ i₂) := by
  refine ⟨h.left.strictMono.injective.sumElim h.right.strictMono.injective h.disjoint, fun x => ?_⟩
  obtain ⟨d, rfl⟩ := S.vert_surjective x
  rcases h.cover _ d.2.2 with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (ha ▸ by simp : d.1.1 ∈ a.image i₁)
    exact ⟨Sum.inl y, hy⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hb ▸ by simp : d.1.1 ∈ b.image i₂)
    exact ⟨Sum.inr y, hy⟩

/-- The edges of the union are those of the two parts. -/
theorem bijective_edge : Function.Bijective (Sum.elim h.left.mapEdge h.right.mapEdge) := by
  refine ⟨(RelativeComplex.mapEdge_injective _ _ _).sumElim
    (RelativeComplex.mapEdge_injective _ _ _)
    fun a b e => h.disjoint _ _ (congrArg (fun x : K.OrdEdge => x.1.1) e), fun e => ?_⟩
  rcases h.cover _ e.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · obtain ⟨x, hx⟩ := RelativeComplex.exists_mapEdge_eq i₁ h.left.strictMono h.left.image_mem e
      ha he
    exact ⟨Sum.inl x, hx⟩
  · obtain ⟨x, hx⟩ := RelativeComplex.exists_mapEdge_eq i₂ h.right.strictMono h.right.image_mem e
      hb he
    exact ⟨Sum.inr x, hx⟩

/-- The triangles of the union are those of the two parts. -/
theorem bijective_triangle :
    Function.Bijective (Sum.elim h.left.mapTriangle h.right.mapTriangle) := by
  refine ⟨(RelativeComplex.mapTriangle_injective _ _ _).sumElim
    (RelativeComplex.mapTriangle_injective _ _ _)
    fun a b e => h.disjoint _ _ (congrArg (fun x : K.OrdTriangle => x.1.1) e), fun e => ?_⟩
  rcases h.cover _ e.2.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · obtain ⟨x, hx⟩ := RelativeComplex.exists_mapTriangle_eq i₁ h.left.strictMono h.left.image_mem
      e ha he
    exact ⟨Sum.inl x, hx⟩
  · obtain ⟨x, hx⟩ := RelativeComplex.exists_mapTriangle_eq i₂ h.right.strictMono
      h.right.image_mem e hb he
    exact ⟨Sum.inr x, hx⟩

/-- The cell decompositions of the two parts make up that of the union. -/
theorem isUnion_embedding : CellEmbedding.IsUnion h.left.embedding h.right.embedding where
  vert := h.bijective_vert
  edge := h.bijective_edge
  face := by
    have he : Sum.elim (Sum.map h.left.mapTriangle j₁) (Sum.map h.right.mapTriangle j₂) =
        Sum.map (Sum.elim h.left.mapTriangle h.right.mapTriangle) (Sum.elim j₁ j₂) ∘
          Equiv.sumSumSumComm K₁.OrdTriangle ι₁ K₂.OrdTriangle ι₂ := by
      funext z
      rcases z with (z | z) | (z | z) <;> rfl
    show Function.Bijective (Sum.elim (Sum.map h.left.mapTriangle j₁)
      (Sum.map h.right.mapTriangle j₂))
    rw [he]
    exact (Sum.map_bijective.2 ⟨h.bijective_triangle, h.discs⟩).comp (Equiv.bijective _)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (Y : ι → Center C)

/-- Vectors of the state spaces of the two surfaces as one vector of their union. -/
def spaceUnion : S₁.space k (Y ∘ j₁) ⊗[k] S₂.space k (Y ∘ j₂) →ₗ[k] S.space k Y :=
  CellEmbedding.spaceUnion h.isUnion_embedding k (h.left.colours_eq Y) (h.right.colours_eq Y)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- **The state space of a disjoint union is the tensor product of the state spaces.** -/
theorem bijective_spaceUnion : Function.Bijective (h.spaceUnion k Y) :=
  CellEmbedding.bijective_spaceUnion _ k _ _

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **The projector of a disjoint union is the tensor product of the projectors.** -/
theorem projector_union :
    S.projector k Y r ∘ₗ h.spaceUnion k Y =
      h.spaceUnion k Y ∘ₗ
        TensorProduct.map (S₁.projector k (Y ∘ j₁) r) (S₂.projector k (Y ∘ j₂) r) :=
  CellEmbedding.cylinderOperator_union _ k _ _ r

/-- The image of the projector of a disjoint union consists of the unions of the images. -/
theorem range_projector :
    LinearMap.range (S.projector k Y r) =
      (LinearMap.range (TensorProduct.map (S₁.projector k (Y ∘ j₁) r)
        (S₂.projector k (Y ∘ j₂) r))).map (h.spaceUnion k Y) := by
  rw [← LinearMap.range_comp, ← h.projector_union k Y r,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (h.bijective_spaceUnion k Y).2)]

/-- **A family of morphisms of colours acts on a disjoint union surface by surface.** -/
theorem colourMap_union {Y' : ι → Center C} (g : ∀ a, Y a ⟶ Y' a) :
    S.colourMap k g ∘ₗ h.spaceUnion k Y =
      h.spaceUnion k Y' ∘ₗ TensorProduct.map (S₁.colourMap k fun a => g (j₁ a))
        (S₂.colourMap k fun a => g (j₂ a)) := by
  classical
  refine CellEmbedding.spaceUnion_hom_ext k fun l₁ x₁ l₂ x₂ => ?_
  let hU := h.isUnion_embedding
  let l := (CellEmbedding.splitEdges hU (SimpleClass C)).symm (l₁, l₂)
  have h₁ : ∀ e, l₁ e = l (h.left.embedding.edge e) := fun e =>
    (CellEmbedding.splitEdges_symm_fst hU (l₁, l₂) e).symm
  have h₂ : ∀ e, l₂ e = l (h.right.embedding.edge e) := fun e =>
    (CellEmbedding.splitEdges_symm_snd hU (l₁, l₂) e).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul]
  refine Eq.trans ?_ (congrArg (h.spaceUnion k Y') (congrArg₂ (· ⊗ₜ[k] ·)
    (colourMap_incl k S₁ (Y := Y ∘ j₁) (Y' := Y' ∘ j₁) (fun a => g (j₁ a)) l₁ x₁)
    (colourMap_incl k S₂ (Y := Y ∘ j₂) (Y' := Y' ∘ j₂) (fun a => g (j₂ a)) l₂ x₂))).symm
  refine (congrArg (S.colourMap k g) (CellEmbedding.spaceUnion_incl hU k (h.left.colours_eq Y)
    (h.right.colours_eq Y) h₁ h₂ x₁ x₂)).trans ((colourMap_incl k S g l _).trans ?_)
  refine Eq.trans (congrArg _ ?_) (CellEmbedding.spaceUnion_incl hU k (h.left.colours_eq Y')
    (h.right.colours_eq Y') h₁ h₂ _ _).symm
  have key : ∀ {W₀ W : C} (hW : W₀ = W) {y y' : Center C} (φ : y ⟶ y'),
      φ.f ▷ W₀ ≫ eqToHom (congrArg (fun X : C => y'.1 ⊗ X) hW) =
        eqToHom (congrArg (fun X : C => y.1 ⊗ X) hW) ≫ φ.f ▷ W := by
    rintro W₀ W rfl y y' φ
    simp
  refine map_tensorUnion hU.face _ _ _ _ _ _ _ (fun f ψ => ?_) (fun f ψ => ?_) x₁ x₂
  all_goals
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rcases f with t | a
    · exact congrArg (ψ ≫ ·) ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact congrArg (ψ ≫ ·) (key (h.left.embedding.boundaryWord_eq
      (fun e => congrArg (fun i : SimpleClass C => i.out) (h₁ e)) (Sum.inr a)) (g (j₁ a))).symm
  · exact congrArg (ψ ≫ ·) (key (h.right.embedding.boundaryWord_eq
      (fun e => congrArg (fun i : SimpleClass C => i.out) (h₂ e)) (Sum.inr a)) (g (j₂ a))).symm

end IsDisjointUnion

end ShortProofs.TuraevViro

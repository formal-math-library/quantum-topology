/-
The state sum map of a disjoint union of relative complexes.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.States

/-!
# The state sum map of a disjoint union

A relative complex between two disjoint unions of surfaces is the disjoint union of two relative
complexes when increasing maps of vertices carry these to subcomplexes without a common vertex
that cover it, ends and orientations included.  Its state sum map is then the tensor product of
their maps.

## Main definitions

* `ShortProofs.TuraevViro.IsDisjointUnionComplex`: two relative complexes make up a third.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnionComplex.map_union`: the map of the union.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro
open _root_.TuraevViro.RelativeComplex (LabelledState)
open scoped TensorProduct

variable {n n₁ n₂ n' n₁' n₂' m m₁ m₂ : ℕ} {ι ι₁ ι₂ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {P₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : ι₁ → Fin n₁'}
  {K₂' : PreAbstractSimplicialComplex (Fin n₂')} {P₂' : Set (Fin 3 → Fin n₂')}
  {v₂' : ι₂ → Fin n₂'}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {S' : DiscClosure K' P' v'} {S₁' : DiscClosure K₁' P₁' v₁'} {S₂' : DiscClosure K₂' P₂' v₂'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L₁ : PreAbstractSimplicialComplex (Fin m₁)} {Q₁ : Set (Fin 4 → Fin m₁)}
  {L₂ : PreAbstractSimplicialComplex (Fin m₂)} {Q₂ : Set (Fin 4 → Fin m₂)}
  {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {i₁' : Fin n₁' → Fin n'} {i₂' : Fin n₂' → Fin n'}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}

/-- The relative complex `W` is the disjoint union of `W₁` and `W₂` by the increasing maps `f₁`
and `f₂` of vertices; `i₁`, `i₂`, `i₁'` and `i₂'` are the maps of vertices of the ends. -/
structure IsDisjointUnionComplex (W : RelativeComplex S S' L Q)
    (W₁ : RelativeComplex S₁ S₁' L₁ Q₁) (W₂ : RelativeComplex S₂ S₂' L₂ Q₂)
    (i₁ : Fin n₁ → Fin n) (i₂ : Fin n₂ → Fin n) (i₁' : Fin n₁' → Fin n') (i₂' : Fin n₂' → Fin n')
    (f₁ : Fin m₁ → Fin m) (f₂ : Fin m₂ → Fin m) : Prop where
  strictMono_left : StrictMono f₁
  strictMono_right : StrictMono f₂
  disjoint : ∀ x y, f₁ x ≠ f₂ y
  faces_iff : ∀ s, s ∈ L.faces ↔
    (∃ a ∈ L₁.faces, a.image f₁ = s) ∨ ∃ b ∈ L₂.faces, b.image f₂ = s
  source_left : ∀ x, W.source (i₁ x) = f₁ (W₁.source x)
  source_right : ∀ x, W.source (i₂ x) = f₂ (W₂.source x)
  target_left : ∀ x, W.target (i₁' x) = f₁ (W₁.target x)
  target_right : ∀ x, W.target (i₂' x) = f₂ (W₂.target x)
  orientation_left : ∀ σ : L₁.OrdTetrahedron, f₁ ∘ σ.toFun ∈ Q ↔ σ.toFun ∈ Q₁
  orientation_right : ∀ σ : L₂.OrdTetrahedron, f₂ ∘ σ.toFun ∈ Q ↔ σ.toFun ∈ Q₂

/-- A cell of one side of a union is in an end exactly when it is in that side's end. -/
theorem mem_range_iff_of_union {α β γ δ ε ζ : Type*} {f : δ → ε} (hf : Function.Injective f)
    {g : ζ → ε} (hfg : ∀ x y, f x ≠ g y) {a : α → γ} {b : β → γ}
    (hab : Function.Surjective (Sum.elim a b)) {e : γ → ε} {e₁ : α → δ} {e₂ : β → ζ}
    (h₁ : ∀ x, e (a x) = f (e₁ x)) (h₂ : ∀ y, e (b y) = g (e₂ y)) (x : δ) :
    f x ∈ Set.range e ↔ x ∈ Set.range e₁ := by
  refine ⟨?_, fun ⟨y, hy⟩ => ⟨a y, (h₁ y).trans (congrArg f hy)⟩⟩
  rintro ⟨z, hz⟩
  obtain ⟨z | z, rfl⟩ := hab z
  · exact ⟨z, hf ((h₁ z).symm.trans hz)⟩
  · exact (hfg x (e₂ z) (hz.symm.trans (h₂ z))).elim

namespace IsDisjointUnionComplex

variable {W : RelativeComplex S S' L Q} {W₁ : RelativeComplex S₁ S₁' L₁ Q₁}
  {W₂ : RelativeComplex S₂ S₂' L₂ Q₂} {f₁ : Fin m₁ → Fin m} {f₂ : Fin m₂ → Fin m}
  (hS : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (hS' : IsDisjointUnion S' S₁' S₂' i₁' i₂' j₁ j₂)
  (h : IsDisjointUnionComplex W W₁ W₂ i₁ i₂ i₁' i₂' f₁ f₂)

include h in
theorem image_left_mem : ∀ s ∈ L₁.faces, s.image f₁ ∈ L.faces :=
  fun s hs => (h.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)

include h in
theorem image_right_mem : ∀ s ∈ L₂.faces, s.image f₂ ∈ L.faces :=
  fun s hs => (h.faces_iff _).2 (Or.inr ⟨s, hs, rfl⟩)

/-- An edge of the first complex in the union. -/
abbrev leftEdge : L₁.OrdEdge → L.OrdEdge :=
  RelativeComplex.mapEdge f₁ h.strictMono_left h.image_left_mem

/-- An edge of the second complex in the union. -/
abbrev rightEdge : L₂.OrdEdge → L.OrdEdge :=
  RelativeComplex.mapEdge f₂ h.strictMono_right h.image_right_mem

/-- A triangle of the first complex in the union. -/
abbrev leftTriangle : L₁.OrdTriangle → L.OrdTriangle :=
  RelativeComplex.mapTriangle f₁ h.strictMono_left h.image_left_mem

/-- A triangle of the second complex in the union. -/
abbrev rightTriangle : L₂.OrdTriangle → L.OrdTriangle :=
  RelativeComplex.mapTriangle f₂ h.strictMono_right h.image_right_mem

include h in
/-- The vertices of the union are those of the two complexes. -/
theorem bijective_vert : Function.Bijective (Sum.elim f₁ f₂) := by
  refine ⟨h.strictMono_left.injective.sumElim h.strictMono_right.injective h.disjoint, fun x => ?_⟩
  rcases (h.faces_iff {x}).1 (W.singleton_mem x) with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (ha ▸ Finset.mem_singleton_self x : x ∈ a.image f₁)
    exact ⟨Sum.inl y, hy⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hb ▸ Finset.mem_singleton_self x : x ∈ b.image f₂)
    exact ⟨Sum.inr y, hy⟩

/-- The edges of the union are those of the two complexes. -/
theorem bijective_edge : Function.Bijective (Sum.elim h.leftEdge h.rightEdge) := by
  refine ⟨(RelativeComplex.mapEdge_injective _ _ _).sumElim
    (RelativeComplex.mapEdge_injective _ _ _)
    fun a b e => h.disjoint _ _ (congrArg (fun x : L.OrdEdge => x.1.1) e), fun e => ?_⟩
  rcases (h.faces_iff _).1 e.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · obtain ⟨x, hx⟩ :=
      RelativeComplex.exists_mapEdge_eq f₁ h.strictMono_left h.image_left_mem e ha he
    exact ⟨Sum.inl x, hx⟩
  · obtain ⟨x, hx⟩ :=
      RelativeComplex.exists_mapEdge_eq f₂ h.strictMono_right h.image_right_mem e hb he
    exact ⟨Sum.inr x, hx⟩

/-- The triangles of the union are those of the two complexes. -/
theorem bijective_triangle : Function.Bijective (Sum.elim h.leftTriangle h.rightTriangle) := by
  refine ⟨(RelativeComplex.mapTriangle_injective _ _ _).sumElim
    (RelativeComplex.mapTriangle_injective _ _ _)
    fun a b e => h.disjoint _ _ (congrArg (fun x : L.OrdTriangle => x.1.1) e), fun e => ?_⟩
  rcases (h.faces_iff _).1 e.2.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · obtain ⟨x, hx⟩ :=
      RelativeComplex.exists_mapTriangle_eq f₁ h.strictMono_left h.image_left_mem e ha he
    exact ⟨Sum.inl x, hx⟩
  · obtain ⟨x, hx⟩ :=
      RelativeComplex.exists_mapTriangle_eq f₂ h.strictMono_right h.image_right_mem e hb he
    exact ⟨Sum.inr x, hx⟩

/-- The tetrahedra of the union are those of the two complexes. -/
theorem bijective_tetrahedron :
    Function.Bijective (Sum.elim
      (RelativeComplex.mapTetrahedron f₁ h.strictMono_left h.image_left_mem)
      (RelativeComplex.mapTetrahedron f₂ h.strictMono_right h.image_right_mem)) := by
  refine ⟨(RelativeComplex.mapTetrahedron_injective _ _ _).sumElim
    (RelativeComplex.mapTetrahedron_injective _ _ _)
    fun a b e => h.disjoint _ _ (congrArg (fun x : L.OrdTetrahedron => x.1.1) e), fun e => ?_⟩
  rcases (h.faces_iff _).1 e.2.2.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · obtain ⟨x, hx⟩ :=
      RelativeComplex.exists_mapTetrahedron_eq f₁ h.strictMono_left h.image_left_mem e ha he
    exact ⟨Sum.inl x, hx⟩
  · obtain ⟨x, hx⟩ :=
      RelativeComplex.exists_mapTetrahedron_eq f₂ h.strictMono_right h.image_right_mem e hb he
    exact ⟨Sum.inr x, hx⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A labelled state of each complex come from one of the union, and from only one. -/
theorem bijective_restrict :
    Function.Bijective fun z : LabelledState k C L =>
      ((z.restrict f₁ h.strictMono_left h.image_left_mem k,
        z.restrict f₂ h.strictMono_right h.image_right_mem k) :
          LabelledState k C L₁ × LabelledState k C L₂) := by
  constructor
  · intro z z' he
    obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
    refine RelativeComplex.LabelledState.ext' k (funext fun e => ?_) fun t => ?_
    · obtain ⟨a | b, rfl⟩ := h.bijective_edge.2 e
      exacts [congrArg (fun x : LabelledState k C L₁ => x.1 a) he₁,
        congrArg (fun x : LabelledState k C L₂ => x.1 b) he₂]
    · obtain ⟨a | b, rfl⟩ := h.bijective_triangle.2 t
      exacts [congrArg (fun x : LabelledState k C L₁ => (x.2 a).val) he₁,
        congrArg (fun x : LabelledState k C L₂ => (x.2 b).val) he₂]
  · rintro ⟨x, y⟩
    obtain ⟨ℓ, hℓ₁, hℓ₂⟩ := exists_eq_of_bijective_elim h.bijective_edge
      (N := fun _ => SimpleClass C) x.1 y.1
    have hx : ℓ ∘ h.leftEdge = x.1 := funext hℓ₁
    have hy : ℓ ∘ h.rightEdge = y.1 := funext hℓ₂
    obtain ⟨σ, hσ₁, hσ₂⟩ := exists_eq_of_bijective_elim h.bijective_triangle
      (N := fun t => DiscClosure.State k ℓ t)
      (fun t => (Fin.cast (by rw [← hx]) (x.2 t) :
        DiscClosure.State k (ℓ ∘ h.leftEdge) t))
      (fun t => (Fin.cast (by rw [← hy]) (y.2 t) :
        DiscClosure.State k (ℓ ∘ h.rightEdge) t))
    refine ⟨⟨ℓ, σ⟩, Prod.ext (RelativeComplex.LabelledState.ext' k hx fun t => ?_)
      (RelativeComplex.LabelledState.ext' k hy fun t => ?_)⟩
    exacts [congrArg Fin.val (hσ₁ t), congrArg Fin.val (hσ₂ t)]

include hS hS' h in
/-- **The weight of a labelled state of the union is the product of the two weights.** -/
theorem stateWeight_union [Fintype ι] [Fintype ι₁] [Fintype ι₂]
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (z : LabelledState k C L) :
    W.stateWeight k r D z =
      W₁.stateWeight k r D (z.restrict f₁ h.strictMono_left h.image_left_mem k) *
        W₂.stateWeight k r D (z.restrict f₂ h.strictMono_right h.image_right_mem k) := by
  classical
  let _ : Fintype L.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L₁.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L₂.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L₁.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L₂.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  have s₁ := hS.bijective_vert.2
  have s₂ : Function.Surjective (Sum.elim i₂ i₁) := fun x => by
    obtain ⟨y | y, hy⟩ := s₁ x
    exacts [⟨Sum.inr y, hy⟩, ⟨Sum.inl y, hy⟩]
  have t₁ := hS'.bijective_vert.2
  have t₂ : Function.Surjective (Sum.elim i₂' i₁') := fun x => by
    obtain ⟨y | y, hy⟩ := t₁ x
    exacts [⟨Sum.inr y, hy⟩, ⟨Sum.inl y, hy⟩]
  have e₁ := hS.bijective_edge.2
  have e₂ : Function.Surjective (Sum.elim hS.right.mapEdge hS.left.mapEdge) := fun x => by
    obtain ⟨y | y, hy⟩ := e₁ x
    exacts [⟨Sum.inr y, hy⟩, ⟨Sum.inl y, hy⟩]
  have e₁' := hS'.bijective_edge.2
  have e₂' : Function.Surjective (Sum.elim hS'.right.mapEdge hS'.left.mapEdge) := fun x => by
    obtain ⟨y | y, hy⟩ := e₁' x
    exacts [⟨Sum.inr y, hy⟩, ⟨Sum.inl y, hy⟩]
  have hne : ∀ a b, h.leftEdge a ≠ h.rightEdge b := fun a b e =>
    h.disjoint _ _ (congrArg (fun x : L.OrdEdge => x.1.1) e)
  have i1 := RelativeComplex.mapEdge_injective f₁ h.strictMono_left h.image_left_mem
  have i2 := RelativeComplex.mapEdge_injective f₂ h.strictMono_right h.image_right_mem
  simp only [RelativeComplex.stateWeight, RelativeComplex.cellWeight,
    finprod_eq_prod_of_fintype]
  rw [← (Equiv.ofBijective _ h.bijective_vert).prod_comp,
    ← (Equiv.ofBijective _ h.bijective_edge).prod_comp,
    ← (Equiv.ofBijective _ h.bijective_tetrahedron).prod_comp,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr,
    RelativeComplex.tetrahedronWeight_mapTetrahedron f₁ _ _ k z _ (h.orientation_left _),
    RelativeComplex.tetrahedronWeight_mapTetrahedron f₂ _ _ k z _ (h.orientation_right _),
    mem_range_iff_of_union h.strictMono_left.injective h.disjoint s₁ h.source_left h.source_right,
    mem_range_iff_of_union h.strictMono_right.injective (fun x y => (h.disjoint y x).symm) s₂
      h.source_right h.source_left,
    mem_range_iff_of_union h.strictMono_left.injective h.disjoint t₁ h.target_left h.target_right,
    mem_range_iff_of_union h.strictMono_right.injective (fun x y => (h.disjoint y x).symm) t₂
      h.target_right h.target_left,
    mem_range_iff_of_union i1 hne e₁ (e := W.sourceEdge) (e₁ := W₁.sourceEdge)
      (e₂ := W₂.sourceEdge)
      (fun a => Subtype.ext (Prod.ext (h.source_left _) (h.source_left _)))
      (fun a => Subtype.ext (Prod.ext (h.source_right _) (h.source_right _))),
    mem_range_iff_of_union i2 (fun a b => (hne b a).symm) e₂ (e := W.sourceEdge)
      (e₁ := W₂.sourceEdge) (e₂ := W₁.sourceEdge)
      (fun a => Subtype.ext (Prod.ext (h.source_right _) (h.source_right _)))
      (fun a => Subtype.ext (Prod.ext (h.source_left _) (h.source_left _))),
    mem_range_iff_of_union i1 hne e₁' (e := W.targetEdge) (e₁ := W₁.targetEdge)
      (e₂ := W₂.targetEdge)
      (fun a => Subtype.ext (Prod.ext (h.target_left _) (h.target_left _)))
      (fun a => Subtype.ext (Prod.ext (h.target_right _) (h.target_right _))),
    mem_range_iff_of_union i2 (fun a b => (hne b a).symm) e₂' (e := W.targetEdge)
      (e₁ := W₂.targetEdge) (e₂ := W₁.targetEdge)
      (fun a => Subtype.ext (Prod.ext (h.target_right _) (h.target_right _)))
      (fun a => Subtype.ext (Prod.ext (h.target_left _) (h.target_left _)))]
  simp only [RelativeComplex.LabelledState.restrict, Function.comp_apply]
  ring

include h in
/-- **The summand of a labelled state of the union is the product of the two summands.** -/
theorem stateTerm_union (Y : ι → Center C) (z : LabelledState k C L) :
    W.stateTerm k Y z ∘ₗ hS.spaceUnion k Y =
      hS'.spaceUnion k Y ∘ₗ TensorProduct.map
        (W₁.stateTerm k (Y ∘ j₁) (z.restrict f₁ h.strictMono_left h.image_left_mem k))
        (W₂.stateTerm k (Y ∘ j₂) (z.restrict f₂ h.strictMono_right h.image_right_mem k)) := by
  set z₁ := z.restrict f₁ h.strictMono_left h.image_left_mem k with hz₁
  set z₂ := z.restrict f₂ h.strictMono_right h.image_right_mem k with hz₂
  have a₁ : ∀ e, (z₁.1 ∘ W₁.sourceEdge) e = (z.1 ∘ W.sourceEdge) (hS.left.mapEdge e) := fun e =>
    congrArg z.1 (Subtype.ext (Prod.ext (h.source_left _).symm (h.source_left _).symm))
  have a₂ : ∀ e, (z₂.1 ∘ W₂.sourceEdge) e = (z.1 ∘ W.sourceEdge) (hS.right.mapEdge e) := fun e =>
    congrArg z.1 (Subtype.ext (Prod.ext (h.source_right _).symm (h.source_right _).symm))
  have b₁ : ∀ e, (z₁.1 ∘ W₁.targetEdge) e = (z.1 ∘ W.targetEdge) (hS'.left.mapEdge e) := fun e =>
    congrArg z.1 (Subtype.ext (Prod.ext (h.target_left _).symm (h.target_left _).symm))
  have b₂ : ∀ e, (z₂.1 ∘ W₂.targetEdge) e = (z.1 ∘ W.targetEdge) (hS'.right.mapEdge e) := fun e =>
    congrArg z.1 (Subtype.ext (Prod.ext (h.target_right _).symm (h.target_right _).symm))
  have p₁ : ∀ t, (W₁.sourceState k z₁ t).val = (W.sourceState k z (hS.left.mapTriangle t)).val :=
    fun t => congrArg (fun u => (z.2 u).val) (Subtype.ext (Prod.ext (h.source_left _).symm
      (Prod.ext (h.source_left _).symm (h.source_left _).symm)))
  have p₂ : ∀ t, (W₂.sourceState k z₂ t).val = (W.sourceState k z (hS.right.mapTriangle t)).val :=
    fun t => congrArg (fun u => (z.2 u).val) (Subtype.ext (Prod.ext (h.source_right _).symm
      (Prod.ext (h.source_right _).symm (h.source_right _).symm)))
  have q₁ : ∀ t, (W₁.targetState k z₁ t).val = (W.targetState k z (hS'.left.mapTriangle t)).val :=
    fun t => congrArg (fun u => (z.2 u).val) (Subtype.ext (Prod.ext (h.target_left _).symm
      (Prod.ext (h.target_left _).symm (h.target_left _).symm)))
  have q₂ : ∀ t, (W₂.targetState k z₂ t).val = (W.targetState k z (hS'.right.mapTriangle t)).val :=
    fun t => congrArg (fun u => (z.2 u).val) (Subtype.ext (Prod.ext (h.target_right _).symm
      (Prod.ext (h.target_right _).symm (h.target_right _).symm)))
  refine TensorProduct.ext' fun x₁ x₂ => ?_
  refine (congrArg (fun u => S'.stateInsert k Y _ (W.targetState k z) (discTransport k _ u))
    (LinearMap.congr_fun (hS.stateExtract_union k Y a₁ a₂ p₁ p₂) (x₁ ⊗ₜ x₂))).trans ?_
  refine Eq.trans ?_ (hS'.stateInsert_union k Y b₁ b₂ q₁ q₂ _ _).symm
  refine congrArg (S'.stateInsert k Y _ _) ?_
  refine map_tensorUnion hS.discs _ _ _ _ _ _ _ (fun a g => ?_) (fun a g => ?_) _ _
  all_goals
    exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) ((eqToHom_trans _ _).trans
      (eqToHom_trans _ _).symm)).trans (Category.assoc _ _ _).symm)

include h in
/-- **The state sum map of a disjoint union is the tensor product of the two maps.** -/
theorem map_union [Fintype ι] [Fintype ι₁] [Fintype ι₂] (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W.map k Y r D ∘ₗ hS.spaceUnion k Y =
      hS'.spaceUnion k Y ∘ₗ
        TensorProduct.map (W₁.map k (Y ∘ j₁) r D) (W₂.map k (Y ∘ j₂) r D) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L₁.OrdEdge := Subtype.finite
  have : Finite L₂.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  have : Finite L₁.OrdTriangle := Subtype.finite
  have : Finite L₂.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C L) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C L₁) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C L₂) := Fintype.ofFinite _
  refine TensorProduct.ext' fun x₁ x₂ => ?_
  rw [W.map_eq_sum k Y r D, W₁.map_eq_sum k (Y ∘ j₁) r D, W₂.map_eq_sum k (Y ∘ j₂) r D]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.sum_apply,
    LinearMap.smul_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective _ ((Equiv.prodComm _ _).bijective.comp (h.bijective_restrict k))
    _ _ fun z => ?_
  rw [h.stateWeight_union hS hS' k ⟨r.1, r.2.1⟩ D z]
  refine (congrArg (HSMul.hSMul _)
    (LinearMap.congr_fun (h.stateTerm_union hS hS' k Y z) (x₁ ⊗ₜ x₂))).trans ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, smul_smul]
  rfl

end IsDisjointUnionComplex

end ShortProofs.TuraevViro

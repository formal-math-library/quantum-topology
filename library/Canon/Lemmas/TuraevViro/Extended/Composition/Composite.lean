/-
The state sum map of two relative complexes glued along their common end.
-/
import Canon.Lemmas.TuraevViro.Extended.Composition.CommonCells
import Canon.Lemmas.TuraevViro.Extended.Composition.Embedding

/-!
# Gluing relative complexes composes their maps

A relative complex from `S` to `S''` is a composite of one from `S` to `S'` and one from `S'` to
`S''` when increasing maps of vertices carry the two to subcomplexes that cover it, meet in the
simplices of `S'` only and agree on it.  Its state sum map is then the composite of the two maps:
a labelled state of it is a pair of labelled states that agree on `S'`, and the factors of the
cells of `S'` multiply, `D⁻¹ D⁻¹` to `(dim C)⁻¹` and `r r` to the dimension outside the circles,
`1` to `1` on them.

## Main definitions

* `TuraevViro.RelativeComplex.IsComposite`: one relative complex is glued from two.

## Main results

* `TuraevViro.RelativeComplex.map_comp_map`: the map of the composite is the composite.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex

variable {n n' n'' m m' m'' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K'' : PreAbstractSimplicialComplex (Fin n'')}
  {P'' : Set (Fin 3 → Fin n'')} {v'' : ι → Fin n''}
  {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S'' : DiscClosure K'' P'' v''}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L' : PreAbstractSimplicialComplex (Fin m')} {Q' : Set (Fin 4 → Fin m')}
  {L'' : PreAbstractSimplicialComplex (Fin m'')} {Q'' : Set (Fin 4 → Fin m'')}

/-- The composite of two sums of weighted linear maps, as a sum over pairs. -/
theorem sum_smul_comp_sum_smul {R A B E : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E] {α β : Type*} [Fintype α]
    [Fintype β] (c : β → R) (T' : β → B →ₗ[R] E) (d : α → R) (T : α → A →ₗ[R] B) :
    (∑ y, c y • T' y) ∘ₗ (∑ x, d x • T x) =
      ∑ p : β × α, (c p.1 * d p.2) • (T' p.1 ∘ₗ T p.2) := by
  refine LinearMap.ext fun a => ?_
  simp [Fintype.sum_prod_type, Finset.smul_sum, smul_smul]

namespace RelativeComplex

/-- The relative complex `W''` is `W` and `W'` glued along their common end, by the increasing
maps `f` and `f'` of vertices. -/
structure IsComposite (W'' : RelativeComplex S S'' L'' Q'') (W : RelativeComplex S S' L Q)
    (W' : RelativeComplex S' S'' L' Q') (f : Fin m → Fin m'') (f' : Fin m' → Fin m'') : Prop where
  strictMono_left : StrictMono f
  strictMono_right : StrictMono f'
  comp_target : ∀ x, f (W.target x) = f' (W'.source x)
  source_eq : ∀ x, W''.source x = f (W.source x)
  target_eq : ∀ x, W''.target x = f' (W'.target x)
  faces_iff : ∀ s, s ∈ L''.faces ↔
    (∃ a ∈ L.faces, a.image f = s) ∨ ∃ b ∈ L'.faces, b.image f' = s
  common : ∀ a ∈ L.faces, ∀ b ∈ L'.faces, a.image f = b.image f' →
    ∃ c ∈ K'.faces, c.image W.target = a
  orientation_left : ∀ σ : L.OrdTetrahedron, f ∘ σ.toFun ∈ Q'' ↔ σ.toFun ∈ Q
  orientation_right : ∀ σ : L'.OrdTetrahedron, f' ∘ σ.toFun ∈ Q'' ↔ σ.toFun ∈ Q'

namespace IsComposite

variable {W'' : RelativeComplex S S'' L'' Q''} {W : RelativeComplex S S' L Q}
  {W' : RelativeComplex S' S'' L' Q'} {f : Fin m → Fin m''} {f' : Fin m' → Fin m''}
  (h : IsComposite W'' W W' f f')

include h in
theorem image_left_mem : ∀ s ∈ L.faces, s.image f ∈ L''.faces :=
  fun s hs => (h.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)

include h in
theorem image_right_mem : ∀ s ∈ L'.faces, s.image f' ∈ L''.faces :=
  fun s hs => (h.faces_iff _).2 (Or.inr ⟨s, hs, rfl⟩)

/-- An edge of the first piece in the composite. -/
abbrev leftEdge : L.OrdEdge → L''.OrdEdge :=
  mapEdge f h.strictMono_left h.image_left_mem

/-- An edge of the second piece in the composite. -/
abbrev rightEdge : L'.OrdEdge → L''.OrdEdge :=
  mapEdge f' h.strictMono_right h.image_right_mem

/-- A triangle of the first piece in the composite. -/
abbrev leftTriangle : L.OrdTriangle → L''.OrdTriangle :=
  mapTriangle f h.strictMono_left h.image_left_mem

/-- A triangle of the second piece in the composite. -/
abbrev rightTriangle : L'.OrdTriangle → L''.OrdTriangle :=
  mapTriangle f' h.strictMono_right h.image_right_mem

theorem leftEdge_targetEdge (c : K'.OrdEdge) :
    h.leftEdge (W.targetEdge c) = h.rightEdge (W'.sourceEdge c) :=
  Subtype.ext (Prod.ext (h.comp_target _) (h.comp_target _))

theorem leftTriangle_target (c : K'.OrdTriangle) :
    h.leftTriangle (mapTriangle W.target W.target_strictMono W.image_target_mem c) =
      h.rightTriangle (mapTriangle W'.source W'.source_strictMono W'.image_source_mem c) :=
  Subtype.ext (Prod.ext (h.comp_target _) (Prod.ext (h.comp_target _) (h.comp_target _)))

theorem sourceEdge_eq (e : K.OrdEdge) : W''.sourceEdge e = h.leftEdge (W.sourceEdge e) :=
  Subtype.ext (Prod.ext (h.source_eq _) (h.source_eq _))

theorem targetEdge_eq (e : K''.OrdEdge) : W''.targetEdge e = h.rightEdge (W'.targetEdge e) :=
  Subtype.ext (Prod.ext (h.target_eq _) (h.target_eq _))

include h in
theorem exists_eq_of_vertex {a : Fin m} {b : Fin m'} (he : f a = f' b) :
    ∃ c, W.target c = a ∧ W'.source c = b := by
  obtain ⟨c, hc, hca⟩ := h.common {a} (W.singleton_mem a) {b} (W'.singleton_mem b) (by simp [he])
  obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 (hca ▸ Finset.mem_singleton_self a :
    a ∈ c.image W.target)
  exact ⟨x, hxa, h.strictMono_right.injective
    ((h.comp_target x).symm.trans ((congrArg f hxa).trans he))⟩

theorem exists_eq_of_edge {a : L.OrdEdge} {b : L'.OrdEdge}
    (he : h.leftEdge a = h.rightEdge b) :
    ∃ c, W.targetEdge c = a ∧ W'.sourceEdge c = b := by
  have hs : ({a.1.1, a.1.2} : Finset (Fin m)).image f =
      ({b.1.1, b.1.2} : Finset (Fin m')).image f' := by
    simpa [mapEdge] using congrArg (fun e : L''.OrdEdge => ({e.1.1, e.1.2} : Finset (Fin m''))) he
  obtain ⟨s, hs', hsa⟩ := h.common _ a.2.2 _ b.2.2 hs
  obtain ⟨c, hc⟩ :=
    exists_mapEdge_eq W.target W.target_strictMono W.image_target_mem a hs' hsa
  exact ⟨c, hc, mapEdge_injective _ h.strictMono_right h.image_right_mem
    ((h.leftEdge_targetEdge c).symm.trans ((congrArg h.leftEdge hc).trans he))⟩

theorem exists_eq_of_triangle {a : L.OrdTriangle} {b : L'.OrdTriangle}
    (he : h.leftTriangle a = h.rightTriangle b) :
    ∃ c, mapTriangle W.target W.target_strictMono W.image_target_mem c = a ∧
      mapTriangle W'.source W'.source_strictMono W'.image_source_mem c = b := by
  have hs : ({a.1.1, a.1.2.1, a.1.2.2} : Finset (Fin m)).image f =
      ({b.1.1, b.1.2.1, b.1.2.2} : Finset (Fin m')).image f' := by
    simpa [mapTriangle] using
      congrArg (fun e : L''.OrdTriangle => ({e.1.1, e.1.2.1, e.1.2.2} : Finset (Fin m''))) he
  obtain ⟨s, hs', hsa⟩ := h.common _ a.2.2.2 _ b.2.2.2 hs
  obtain ⟨c, hc⟩ :=
    exists_mapTriangle_eq W.target W.target_strictMono W.image_target_mem a hs' hsa
  exact ⟨c, hc, mapTriangle_injective _ h.strictMono_right h.image_right_mem
    ((h.leftTriangle_target c).symm.trans ((congrArg h.leftTriangle hc).trans he))⟩

include h in
theorem mem_range_vertex (x : Fin m'') : x ∈ Set.range f ∨ x ∈ Set.range f' := by
  rcases (h.faces_iff {x}).1 (W''.singleton_mem x) with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (ha ▸ Finset.mem_singleton_self x : x ∈ a.image f)
    exact Or.inl ⟨y, hy⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hb ▸ Finset.mem_singleton_self x : x ∈ b.image f')
    exact Or.inr ⟨y, hy⟩

theorem mem_range_edge (e : L''.OrdEdge) :
    e ∈ Set.range h.leftEdge ∨ e ∈ Set.range h.rightEdge := by
  rcases (h.faces_iff _).1 e.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · exact Or.inl (exists_mapEdge_eq f h.strictMono_left h.image_left_mem e ha he)
  · exact Or.inr (exists_mapEdge_eq f' h.strictMono_right h.image_right_mem e hb he)

theorem mem_range_triangle (e : L''.OrdTriangle) :
    e ∈ Set.range h.leftTriangle ∨ e ∈ Set.range h.rightTriangle := by
  rcases (h.faces_iff _).1 e.2.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
  · exact Or.inl (exists_mapTriangle_eq f h.strictMono_left h.image_left_mem e ha he)
  · exact Or.inr (exists_mapTriangle_eq f' h.strictMono_right h.image_right_mem e hb he)

variable (W W') in
/-- On the middle surface the cells of the first end are those of the second. -/
theorem exists_source_iff_exists_target {c : Finset (Fin n')} (hc : c ∈ K'.faces) :
    (∃ a ∈ K.faces, a.image W.source = c.image W.target) ↔
      ∃ a ∈ K''.faces, a.image W'.target = c.image W'.source :=
  (W.exists_source_iff_subset_side hc).trans (W'.exists_target_iff_subset_side hc).symm

variable (W W') in
theorem mem_range_source_iff_mem_range_target (c : Fin n') :
    W.target c ∈ Set.range W.source ↔ W'.source c ∈ Set.range W'.target := by
  have hc := exists_source_iff_exists_target W W' (S'.singleton_mem_faces c)
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, -, hb⟩ := hc.1 ⟨{a}, S.singleton_mem_faces a, by simp [ha]⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hb.symm ▸ by simp : W'.source c ∈ b.image W'.target)
    exact ⟨y, hy⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, -, hb⟩ := hc.2 ⟨{a}, S''.singleton_mem_faces a, by simp [ha]⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (hb.symm ▸ by simp : W.target c ∈ b.image W.source)
    exact ⟨y, hy⟩

variable (W W') in
theorem mem_range_sourceEdge_iff_mem_range_targetEdge (c : K'.OrdEdge) :
    W.targetEdge c ∈ Set.range W.sourceEdge ↔ W'.sourceEdge c ∈ Set.range W'.targetEdge := by
  have hc := exists_source_iff_exists_target W W' c.2.2
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, hb'⟩ := hc.1 ⟨{a.1.1, a.1.2}, a.2.2, by
      simpa [mapEdge] using congrArg (fun e : L.OrdEdge => ({e.1.1, e.1.2} : Finset (Fin m))) ha⟩
    exact exists_mapEdge_eq W'.target W'.target_strictMono W'.image_target_mem _ hb
      (hb'.trans (by simp [mapEdge]))
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, hb'⟩ := hc.2 ⟨{a.1.1, a.1.2}, a.2.2, by
      simpa [mapEdge] using congrArg (fun e : L'.OrdEdge => ({e.1.1, e.1.2} : Finset (Fin m'))) ha⟩
    exact exists_mapEdge_eq W.source W.source_strictMono W.image_source_mem _ hb
      (hb'.trans (by simp [mapEdge]))

section Weights

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The square of a square root of the dimension is the scalar of the dimension. -/
theorem mul_self_eq_scalarDim
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (i : SimpleClass C) : r.1 i * r.1 i = PivotalCategoryB.scalarDim k i.out := by
  rw [PivotalCategoryB.scalarDim, ← r.2 i,
    endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k))), sq]

variable [Fintype ι]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

include h in
open Classical in
omit [Fintype ι] [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The factors of the vertices multiply. -/
theorem prod_vertex_factor :
    (∏ x : Fin m'', cellFactor k (x ∈ Set.range W''.source) (x ∈ Set.range W''.target)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) =
      (∏ x : Fin m, cellFactor k (x ∈ Set.range W.source) (x ∈ Set.range W.target)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹) *
      ∏ x : Fin m', cellFactor k (x ∈ Set.range W'.source) (x ∈ Set.range W'.target)
        (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ D.1⁻¹ := by
  have hsrc : ∀ a, f a ∈ Set.range W''.source ↔ a ∈ Set.range W.source := fun a =>
    ⟨fun ⟨y, hy⟩ => ⟨y, h.strictMono_left.injective ((h.source_eq y).symm.trans hy)⟩,
      fun ⟨y, hy⟩ => ⟨y, (h.source_eq y).trans (congrArg f hy)⟩⟩
  have htgt : ∀ b, f' b ∈ Set.range W''.target ↔ b ∈ Set.range W'.target := fun b =>
    ⟨fun ⟨y, hy⟩ => ⟨y, h.strictMono_right.injective ((h.target_eq y).symm.trans hy)⟩,
      fun ⟨y, hy⟩ => ⟨y, (h.target_eq y).trans (congrArg f' hy)⟩⟩
  refine prod_eq_mul_of_cover h.strictMono_left.injective h.strictMono_right.injective
    h.mem_range_vertex _ _ _ (fun a b he => ?_) (fun a ha => ?_) fun b hb => ?_
  · obtain ⟨c, rfl, rfl⟩ := h.exists_eq_of_vertex he
    have h₁ := hsrc (W.target c)
    have h₂ : f (W.target c) ∈ Set.range W''.target ↔ W.target c ∈ Set.range W.source := by
      rw [he, htgt, mem_range_source_iff_mem_range_target W W' c]
    by_cases hp : W.target c ∈ Set.range W.source
    · have hp' := (mem_range_source_iff_mem_range_target W W' c).1 hp
      simp [cellFactor, h₁.2 hp, h₂.2 hp, hp, hp']
    · have hp' : ¬W'.source c ∈ Set.range W'.target :=
        fun q => hp ((mem_range_source_iff_mem_range_target W W' c).2 q)
      simp only [cellFactor, h₁, h₂, hp, hp', Set.mem_range_self, if_true, if_false, and_false,
        false_and, or_true, true_or, or_self]
      rw [← mul_inv, ← sq, D.2]
      rfl
  · have h₁ : ¬f a ∈ Set.range W''.target := fun ⟨y, hy⟩ =>
      ha ⟨W'.target y, (h.target_eq y).symm.trans hy⟩
    have h₂ : ¬a ∈ Set.range W.target := fun ⟨y, hy⟩ =>
      ha ⟨W'.source y, (h.comp_target y).symm.trans (congrArg f hy)⟩
    simp only [cellFactor, hsrc a, h₁, h₂]
  · have h₁ : ¬f' b ∈ Set.range W''.source := fun ⟨y, hy⟩ =>
      hb ⟨W.source y, (h.source_eq y).symm.trans hy⟩
    have h₂ : ¬b ∈ Set.range W'.source := fun ⟨y, hy⟩ =>
      hb ⟨W.target y, (h.comp_target y).trans (congrArg f' hy)⟩
    simp only [cellFactor, htgt b, h₁, h₂]

include h in
open Classical in
omit [Fintype ι] [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The factors of the edges multiply. -/
theorem prod_edge_factor [Fintype L.OrdEdge] [Fintype L'.OrdEdge] [Fintype L''.OrdEdge]
    (ℓ : L''.OrdEdge → SimpleClass C) :
    (∏ e : L''.OrdEdge, cellFactor k (e ∈ Set.range W''.sourceEdge)
        (e ∈ Set.range W''.targetEdge) (PivotalCategoryB.scalarDim k (ℓ e).out) (r.1 (ℓ e))) =
      (∏ e : L.OrdEdge, cellFactor k (e ∈ Set.range W.sourceEdge) (e ∈ Set.range W.targetEdge)
        (PivotalCategoryB.scalarDim k (ℓ (h.leftEdge e)).out) (r.1 (ℓ (h.leftEdge e)))) *
      ∏ e : L'.OrdEdge, cellFactor k (e ∈ Set.range W'.sourceEdge) (e ∈ Set.range W'.targetEdge)
        (PivotalCategoryB.scalarDim k (ℓ (h.rightEdge e)).out) (r.1 (ℓ (h.rightEdge e))) := by
  have hinj := mapEdge_injective f h.strictMono_left h.image_left_mem
  have hinj' := mapEdge_injective f' h.strictMono_right h.image_right_mem
  have hsrc : ∀ a, h.leftEdge a ∈ Set.range W''.sourceEdge ↔ a ∈ Set.range W.sourceEdge :=
    fun a => ⟨fun ⟨y, hy⟩ => ⟨y, hinj ((h.sourceEdge_eq y).symm.trans hy)⟩,
      fun ⟨y, hy⟩ => ⟨y, (h.sourceEdge_eq y).trans (congrArg h.leftEdge hy)⟩⟩
  have htgt : ∀ b, h.rightEdge b ∈ Set.range W''.targetEdge ↔ b ∈ Set.range W'.targetEdge :=
    fun b => ⟨fun ⟨y, hy⟩ => ⟨y, hinj' ((h.targetEdge_eq y).symm.trans hy)⟩,
      fun ⟨y, hy⟩ => ⟨y, (h.targetEdge_eq y).trans (congrArg h.rightEdge hy)⟩⟩
  refine prod_eq_mul_of_cover hinj hinj' h.mem_range_edge _ _ _ (fun a b he => ?_)
    (fun a ha => ?_) fun b hb => ?_
  · obtain ⟨c, rfl, rfl⟩ := h.exists_eq_of_edge he
    have h₁ := hsrc (W.targetEdge c)
    have h₂ : h.leftEdge (W.targetEdge c) ∈ Set.range W''.targetEdge ↔
        W.targetEdge c ∈ Set.range W.sourceEdge := by
      rw [show h.leftEdge (W.targetEdge c) = h.rightEdge (W'.sourceEdge c) from he]
      exact (htgt _).trans (mem_range_sourceEdge_iff_mem_range_targetEdge W W' c).symm
    rw [show h.rightEdge (W'.sourceEdge c) = h.leftEdge (W.targetEdge c) from he.symm]
    by_cases hp : W.targetEdge c ∈ Set.range W.sourceEdge
    · have hp' := (mem_range_sourceEdge_iff_mem_range_targetEdge W W' c).1 hp
      simp [cellFactor, h₁.2 hp, h₂.2 hp, hp, hp']
    · have hp' : ¬W'.sourceEdge c ∈ Set.range W'.targetEdge :=
        fun q => hp ((mem_range_sourceEdge_iff_mem_range_targetEdge W W' c).2 q)
      simp only [cellFactor, h₁, h₂, hp, hp', Set.mem_range_self, if_true, if_false, and_false,
        false_and, or_true, true_or, or_self]
      exact (mul_self_eq_scalarDim k r _).symm
  · have h₁ : ¬h.leftEdge a ∈ Set.range W''.targetEdge := fun ⟨y, hy⟩ =>
      ha ⟨W'.targetEdge y, (h.targetEdge_eq y).symm.trans hy⟩
    have h₂ : ¬a ∈ Set.range W.targetEdge := fun ⟨y, hy⟩ =>
      ha ⟨W'.sourceEdge y, (h.leftEdge_targetEdge y).symm.trans (congrArg h.leftEdge hy)⟩
    simp only [cellFactor, hsrc a, h₁, h₂]
  · have h₁ : ¬h.rightEdge b ∈ Set.range W''.sourceEdge := fun ⟨y, hy⟩ =>
      hb ⟨W.sourceEdge y, (h.sourceEdge_eq y).symm.trans hy⟩
    have h₂ : ¬b ∈ Set.range W'.sourceEdge := fun ⟨y, hy⟩ =>
      hb ⟨W.targetEdge y, (h.leftEdge_targetEdge y).trans (congrArg h.rightEdge hy)⟩
    simp only [cellFactor, htgt b, h₁, h₂]

include h in
omit [Fintype ι] in
/-- **The weight of a labelled state of the composite is the product of the two weights.** -/
theorem stateWeight_eq (z : LabelledState k C L'') :
    W''.stateWeight k r D z =
      W.stateWeight k r D (z.restrict f h.strictMono_left h.image_left_mem k) *
        W'.stateWeight k r D (z.restrict f' h.strictMono_right h.image_right_mem k) := by
  classical
  let _ : Fintype L.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L'.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L''.OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L'.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype L''.OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  have htet : ∀ (a : L.OrdTetrahedron) (b : L'.OrdTetrahedron),
      mapTetrahedron f h.strictMono_left h.image_left_mem a ≠
        mapTetrahedron f' h.strictMono_right h.image_right_mem b := fun a b he => by
    obtain ⟨s, hs, hsa⟩ := h.common _ a.2.2.2.2 _ b.2.2.2.2 (by
      simpa [mapTetrahedron] using congrArg (fun e : L''.OrdTetrahedron =>
        ({e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2} : Finset (Fin m''))) he)
    have h4 := S'.card_le_three s hs
    rw [← Finset.card_image_of_injective s W.target_strictMono.injective, hsa] at h4
    have h01 : a.1.1 < a.1.2.1 := a.2.1
    have h12 : a.1.2.1 < a.1.2.2.1 := a.2.2.1
    have h23 : a.1.2.2.1 < a.1.2.2.2 := a.2.2.2.1
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23.ne] at h4
    · omega
    · simp [h12.ne, (h12.trans h23).ne]
    · simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]
  have hcover : ∀ e : L''.OrdTetrahedron,
      e ∈ Set.range (mapTetrahedron f h.strictMono_left h.image_left_mem) ∨
        e ∈ Set.range (mapTetrahedron f' h.strictMono_right h.image_right_mem) := fun e => by
    rcases (h.faces_iff _).1 e.2.2.2.2 with ⟨a, ha, he⟩ | ⟨b, hb, he⟩
    · exact Or.inl (exists_mapTetrahedron_eq f h.strictMono_left h.image_left_mem e ha he)
    · exact Or.inr (exists_mapTetrahedron_eq f' h.strictMono_right h.image_right_mem e hb he)
  simp only [stateWeight, cellWeight, finprod_eq_prod_of_fintype]
  rw [prod_eq_mul_of_cover (mapTetrahedron_injective f h.strictMono_left h.image_left_mem)
      (mapTetrahedron_injective f' h.strictMono_right h.image_right_mem) hcover
      (fun σ => _) (fun σ => _) _ (fun a b he => absurd he (htet a b))
      (fun a _ => tetrahedronWeight_mapTetrahedron f _ _ k z a (h.orientation_left a))
      (fun b _ => tetrahedronWeight_mapTetrahedron f' _ _ k z b (h.orientation_right b)),
    h.prod_vertex_factor k D, h.prod_edge_factor k r z.1]
  simp only [LabelledState.restrict, Function.comp_apply]
  ring

end Weights

end IsComposite

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {W'' : RelativeComplex S S'' L'' Q''} {W : RelativeComplex S S' L Q}
  {W' : RelativeComplex S' S'' L' Q'} {f : Fin m → Fin m''} {f' : Fin m' → Fin m''}

/-- Two labelled states that agree on the middle surface are restrictions of one of the
composite. -/
theorem IsComposite.exists_restrict_eq (h : IsComposite W'' W W' f f')
    (x : LabelledState k C L) (y : LabelledState k C L')
    (hm : x.1 ∘ W.targetEdge = y.1 ∘ W'.sourceEdge)
    (hm' : ∀ t, (W.targetState k x t).val = (W'.sourceState k y t).val) :
    ∃ z : LabelledState k C L'', z.restrict f h.strictMono_left h.image_left_mem k = x ∧
      z.restrict f' h.strictMono_right h.image_right_mem k = y := by
  classical
  let ℓ : L''.OrdEdge → SimpleClass C := fun e =>
    if he : e ∈ Set.range h.leftEdge then x.1 he.choose
    else y.1 ((h.mem_range_edge e).resolve_left he).choose
  have hℓ : ℓ ∘ h.leftEdge = x.1 := funext fun a => by
    have he : h.leftEdge a ∈ Set.range h.leftEdge := ⟨a, rfl⟩
    simp only [ℓ, Function.comp_apply, dif_pos he]
    exact congrArg x.1 (mapEdge_injective _ _ _ he.choose_spec)
  have hℓ' : ℓ ∘ h.rightEdge = y.1 := funext fun b => by
    by_cases he : h.rightEdge b ∈ Set.range h.leftEdge
    · simp only [ℓ, Function.comp_apply, dif_pos he]
      obtain ⟨c, hc, hc'⟩ := h.exists_eq_of_edge he.choose_spec
      rw [← hc, ← hc']
      exact congrFun hm c
    · simp only [ℓ, Function.comp_apply, dif_neg he]
      exact congrArg y.1 (mapEdge_injective _ _ _
        ((h.mem_range_edge (h.rightEdge b)).resolve_left he).choose_spec)
  let s : L''.OrdTriangle → ℕ := fun t =>
    if ht : t ∈ Set.range h.leftTriangle then (x.2 ht.choose).val
    else (y.2 ((h.mem_range_triangle t).resolve_left ht).choose).val
  have hs : ∀ a, s (h.leftTriangle a) = (x.2 a).val := fun a => by
    have he : h.leftTriangle a ∈ Set.range h.leftTriangle := ⟨a, rfl⟩
    simp only [s, dif_pos he]
    exact congrArg (fun t => (x.2 t).val) (mapTriangle_injective _ _ _ he.choose_spec)
  have hs' : ∀ b, s (h.rightTriangle b) = (y.2 b).val := fun b => by
    by_cases he : h.rightTriangle b ∈ Set.range h.leftTriangle
    · simp only [s, dif_pos he]
      obtain ⟨c, hc, hc'⟩ := h.exists_eq_of_triangle he.choose_spec
      exact (congrArg (fun t => (x.2 t).val) hc).symm.trans
        ((hm' c).trans (congrArg (fun t => (y.2 t).val) hc'))
    · simp only [s, dif_neg he]
      exact congrArg (fun t => (y.2 t).val) (mapTriangle_injective _ _ _
        ((h.mem_range_triangle (h.rightTriangle b)).resolve_left he).choose_spec)
  have hlt : ∀ t, s t < Module.finrank k ((StateSum.categoryModel k C).H (label k (ℓ t.edge0))
      (label k (ℓ t.edge1)) (label k (ℓ t.edge2))) := fun t => by
    rcases h.mem_range_triangle t with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [hs]
      show _ < Module.finrank k ((StateSum.categoryModel k C).H
        (label k ((ℓ ∘ h.leftEdge) a.edge0)) (label k ((ℓ ∘ h.leftEdge) a.edge1))
        (label k ((ℓ ∘ h.leftEdge) a.edge2)))
      rw [hℓ]
      exact (x.2 a).isLt
    · rw [hs']
      show _ < Module.finrank k ((StateSum.categoryModel k C).H
        (label k ((ℓ ∘ h.rightEdge) b.edge0)) (label k ((ℓ ∘ h.rightEdge) b.edge1))
        (label k ((ℓ ∘ h.rightEdge) b.edge2)))
      rw [hℓ']
      exact (y.2 b).isLt
  exact ⟨⟨ℓ, fun t => ⟨s t, hlt t⟩⟩, LabelledState.ext' k hℓ fun t => hs t,
    LabelledState.ext' k hℓ' fun t => hs' t⟩

/-- **Gluing relative complexes composes their state sum maps.** -/
theorem map_comp_map (h : IsComposite W'' W W' f f') (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    W'.map k Y r D ∘ₗ W.map k Y r D = W''.map k Y r D := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L'.OrdEdge := Subtype.finite
  have : Finite L''.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  have : Finite L'.OrdTriangle := Subtype.finite
  have : Finite L''.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C L) := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C L') := Fintype.ofFinite _
  let _ : Fintype (LabelledState k C L'') := Fintype.ofFinite _
  rw [W.map_eq_sum k Y r D, W'.map_eq_sum k Y r D, W''.map_eq_sum k Y r D]
  rw [sum_smul_comp_sum_smul]
  symm
  refine Fintype.sum_of_injective
    (fun z => (z.restrict f' h.strictMono_right h.image_right_mem k,
      z.restrict f h.strictMono_left h.image_left_mem k)) ?_ _ _ ?_ fun z => ?_
  · intro z z' he
    obtain ⟨he', he⟩ := Prod.ext_iff.1 he
    refine LabelledState.ext' k (funext fun e => ?_) fun t => ?_
    · rcases h.mem_range_edge e with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [congrArg (fun x : LabelledState k C L => x.1 a) he,
        congrArg (fun x : LabelledState k C L' => x.1 b) he']
    · rcases h.mem_range_triangle t with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [congrArg (fun x : LabelledState k C L => (x.2 a).val) he,
        congrArg (fun x : LabelledState k C L' => (x.2 b).val) he']
  · rintro ⟨y, x⟩ hxy
    rw [stateTerm_comp_eq_zero k Y fun hm => hxy ?_, smul_zero]
    obtain ⟨z, rfl, rfl⟩ := h.exists_restrict_eq k x y hm.1 hm.2
    exact ⟨z, rfl⟩
  · rw [h.stateWeight_eq k ⟨r.1, r.2.1⟩ D z, stateTerm_comp (W'' := W'') (z := z) k Y]
    · rw [mul_comm]
    · exact funext fun c => congrArg z.1 (h.leftEdge_targetEdge c)
    · exact fun c => congrArg (fun t => (z.2 t).val) (h.leftTriangle_target c)
    · exact funext fun e => congrArg z.1 (h.sourceEdge_eq e)
    · exact fun c => congrArg (fun t => (z.2 t).val)
        (Subtype.ext (Prod.ext (h.source_eq _) (Prod.ext (h.source_eq _) (h.source_eq _))))
    · exact funext fun e => congrArg z.1 (h.targetEdge_eq e).symm
    · exact fun c => congrArg (fun t => (z.2 t).val)
        (Subtype.ext (Prod.ext (h.target_eq _).symm
          (Prod.ext (h.target_eq _).symm (h.target_eq _).symm)))

end RelativeComplex

end TuraevViro

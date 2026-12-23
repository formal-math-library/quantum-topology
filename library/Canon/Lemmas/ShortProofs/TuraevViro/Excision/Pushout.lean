/-
Labelled states of a union of two complexes along a common subcomplex.
-/
import Canon.Lemmas.TuraevViro.Extended.Composition.Embedding

/-!
# Labelled states of a union of two complexes

Increasing maps of vertices carry two complexes `A` and `B` to subcomplexes that cover a complex
`D` and meet in the image of a complex `J` alone.  A labelled state of `D` is then a pair of
labelled states of `A` and `B` that agree on `J`.

## Main definitions

* `TuraevViro.Excision.IsPushout`: `D` is the union of `A` and `B` along `J`.

## Main results

* `TuraevViro.Excision.IsPushout.exists_restrict_eq`,
  `TuraevViro.Excision.IsPushout.restrict_ext`: the labelled states of the union.
* `TuraevViro.Excision.IsPushout.paste`: two unions in succession.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex RelativeComplex

variable {a b c d : ℕ}

/-- The complex `D` is the union of `A` and `B`, embedded by the increasing maps `f` and `g`,
along `J`, embedded in the two by `i` and `j`. -/
structure IsPushout (J : PreAbstractSimplicialComplex (Fin c))
    (A : PreAbstractSimplicialComplex (Fin a)) (B : PreAbstractSimplicialComplex (Fin b))
    (D : PreAbstractSimplicialComplex (Fin d)) (i : Fin c → Fin a) (j : Fin c → Fin b)
    (f : Fin a → Fin d) (g : Fin b → Fin d) : Prop where
  strictMono_left : StrictMono i
  strictMono_right : StrictMono j
  strictMono_inl : StrictMono f
  strictMono_inr : StrictMono g
  image_left_mem : ∀ s ∈ J.faces, s.image i ∈ A.faces
  image_right_mem : ∀ s ∈ J.faces, s.image j ∈ B.faces
  comp_eq : ∀ x, f (i x) = g (j x)
  faces_iff : ∀ s, s ∈ D.faces ↔ (∃ t ∈ A.faces, t.image f = s) ∨ ∃ t ∈ B.faces, t.image g = s
  common : ∀ t ∈ A.faces, ∀ t' ∈ B.faces, t.image f = t'.image g → ∃ s ∈ J.faces, s.image i = t
  singleton_mem_left : ∀ x : Fin a, {x} ∈ A.faces
  singleton_mem_right : ∀ x : Fin b, {x} ∈ B.faces
  singleton_mem : ∀ x : Fin d, {x} ∈ D.faces

namespace IsPushout

variable {J : PreAbstractSimplicialComplex (Fin c)} {A : PreAbstractSimplicialComplex (Fin a)}
  {B : PreAbstractSimplicialComplex (Fin b)} {D : PreAbstractSimplicialComplex (Fin d)}
  {i : Fin c → Fin a} {j : Fin c → Fin b} {f : Fin a → Fin d} {g : Fin b → Fin d}
  (h : IsPushout J A B D i j f g)

include h in
/-- The first part maps simplices to simplices of the union. -/
theorem image_inl_mem : ∀ s ∈ A.faces, s.image f ∈ D.faces :=
  fun s hs => (h.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)

include h in
/-- The second part maps simplices to simplices of the union. -/
theorem image_inr_mem : ∀ s ∈ B.faces, s.image g ∈ D.faces :=
  fun s hs => (h.faces_iff _).2 (Or.inr ⟨s, hs, rfl⟩)

/-- An edge of the first part in the union. -/
abbrev inlEdge : A.OrdEdge → D.OrdEdge :=
  mapEdge f h.strictMono_inl h.image_inl_mem

/-- An edge of the second part in the union. -/
abbrev inrEdge : B.OrdEdge → D.OrdEdge :=
  mapEdge g h.strictMono_inr h.image_inr_mem

/-- A triangle of the first part in the union. -/
abbrev inlTriangle : A.OrdTriangle → D.OrdTriangle :=
  mapTriangle f h.strictMono_inl h.image_inl_mem

/-- A triangle of the second part in the union. -/
abbrev inrTriangle : B.OrdTriangle → D.OrdTriangle :=
  mapTriangle g h.strictMono_inr h.image_inr_mem

include h in
/-- A vertex of both parts is one of the common complex. -/
theorem exists_eq_of_vertex {x : Fin a} {y : Fin b} (he : f x = g y) :
    ∃ z, i z = x ∧ j z = y := by
  obtain ⟨s, -, hs⟩ := h.common {x} (h.singleton_mem_left x) {y} (h.singleton_mem_right y)
    (by simp [he])
  obtain ⟨z, -, hz⟩ := Finset.mem_image.1
    (hs.symm ▸ Finset.mem_singleton_self x : x ∈ s.image i)
  exact ⟨z, hz, h.strictMono_inr.injective ((h.comp_eq z).symm.trans ((congrArg f hz).trans he))⟩

/-- An edge of both parts is one of the common complex. -/
theorem exists_eq_of_edge {x : A.OrdEdge} {y : B.OrdEdge}
    (he : h.inlEdge x = h.inrEdge y) :
    ∃ z, mapEdge i h.strictMono_left h.image_left_mem z = x ∧
      mapEdge j h.strictMono_right h.image_right_mem z = y := by
  obtain ⟨s, hs, hsi⟩ := h.common _ x.2.2 _ y.2.2 (by
    simpa [mapEdge] using congrArg (fun e : D.OrdEdge => ({e.1.1, e.1.2} : Finset (Fin d))) he)
  obtain ⟨z, rfl⟩ := exists_mapEdge_eq i h.strictMono_left h.image_left_mem x hs hsi
  exact ⟨z, rfl, mapEdge_injective g h.strictMono_inr h.image_inr_mem (Eq.trans
    (b := h.inlEdge (mapEdge i h.strictMono_left h.image_left_mem z))
    (Subtype.ext (Prod.ext (h.comp_eq _).symm (h.comp_eq _).symm)) he)⟩

/-- A triangle of both parts is one of the common complex. -/
theorem exists_eq_of_triangle {x : A.OrdTriangle} {y : B.OrdTriangle}
    (he : h.inlTriangle x = h.inrTriangle y) :
    ∃ z, mapTriangle i h.strictMono_left h.image_left_mem z = x ∧
      mapTriangle j h.strictMono_right h.image_right_mem z = y := by
  obtain ⟨s, hs, hsi⟩ := h.common _ x.2.2.2 _ y.2.2.2 (by
    simpa [mapTriangle] using congrArg
      (fun e : D.OrdTriangle => ({e.1.1, e.1.2.1, e.1.2.2} : Finset (Fin d))) he)
  obtain ⟨z, rfl⟩ := exists_mapTriangle_eq i h.strictMono_left h.image_left_mem x hs hsi
  exact ⟨z, rfl, mapTriangle_injective g h.strictMono_inr h.image_inr_mem (Eq.trans
    (b := h.inlTriangle (mapTriangle i h.strictMono_left h.image_left_mem z))
    (Subtype.ext (Prod.ext (h.comp_eq _).symm
      (Prod.ext (h.comp_eq _).symm (h.comp_eq _).symm))) he)⟩

include h in
/-- Every vertex of the union lies in one of the parts. -/
theorem mem_range_vertex (x : Fin d) : x ∈ Set.range f ∨ x ∈ Set.range g := by
  rcases (h.faces_iff {x}).1 (h.singleton_mem x) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1
      (ht.symm ▸ Finset.mem_singleton_self x : x ∈ t.image f)
    exact Or.inl ⟨y, hy⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_image.1
      (ht.symm ▸ Finset.mem_singleton_self x : x ∈ t.image g)
    exact Or.inr ⟨y, hy⟩

/-- Every edge of the union lies in one of the parts. -/
theorem mem_range_edge (e : D.OrdEdge) :
    e ∈ Set.range h.inlEdge ∨ e ∈ Set.range h.inrEdge := by
  rcases (h.faces_iff _).1 e.2.2 with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · exact Or.inl (exists_mapEdge_eq f h.strictMono_inl h.image_inl_mem e ht he)
  · exact Or.inr (exists_mapEdge_eq g h.strictMono_inr h.image_inr_mem e ht he)

/-- Every triangle of the union lies in one of the parts. -/
theorem mem_range_triangle (e : D.OrdTriangle) :
    e ∈ Set.range h.inlTriangle ∨ e ∈ Set.range h.inrTriangle := by
  rcases (h.faces_iff _).1 e.2.2.2 with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · exact Or.inl (exists_mapTriangle_eq f h.strictMono_inl h.image_inl_mem e ht he)
  · exact Or.inr (exists_mapTriangle_eq g h.strictMono_inr h.image_inr_mem e ht he)

/-- Every tetrahedron of the union lies in one of the parts. -/
theorem mem_range_tetrahedron (e : D.OrdTetrahedron) :
    e ∈ Set.range (mapTetrahedron f h.strictMono_inl h.image_inl_mem) ∨
      e ∈ Set.range (mapTetrahedron g h.strictMono_inr h.image_inr_mem) := by
  rcases (h.faces_iff _).1 e.2.2.2.2 with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · exact Or.inl (exists_mapTetrahedron_eq f h.strictMono_inl h.image_inl_mem e ht he)
  · exact Or.inr (exists_mapTetrahedron_eq g h.strictMono_inr h.image_inr_mem e ht he)

include h in
/-- The two parts have no tetrahedron in common when the common complex has none. -/
theorem mapTetrahedron_ne (hJ : ∀ s ∈ J.faces, s.card ≤ 3) (x : A.OrdTetrahedron)
    (y : B.OrdTetrahedron) :
    mapTetrahedron f h.strictMono_inl h.image_inl_mem x ≠
      mapTetrahedron g h.strictMono_inr h.image_inr_mem y := fun he => by
  obtain ⟨s, hs, hsi⟩ := h.common _ x.2.2.2.2 _ y.2.2.2.2 (by
    simpa [mapTetrahedron] using congrArg (fun e : D.OrdTetrahedron =>
      ({e.1.1, e.1.2.1, e.1.2.2.1, e.1.2.2.2} : Finset (Fin d))) he)
  have h4 := hJ s hs
  rw [← Finset.card_image_of_injective s h.strictMono_left.injective, hsi] at h4
  have h01 : x.1.1 < x.1.2.1 := x.2.1
  have h12 : x.1.2.1 < x.1.2.2.1 := x.2.2.1
  have h23 : x.1.2.2.1 < x.1.2.2.2 := x.2.2.2.1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23.ne] at h4
  · omega
  · simp [h12.ne, (h12.trans h23).ne]
  · simp [h01.ne, (h01.trans h12).ne, (h01.trans (h12.trans h23)).ne]

section States

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The restrictions of a labelled state of the union to the common complex agree. -/
theorem restrict_restrict_eq (z : LabelledState k C D) :
    (z.restrict f h.strictMono_inl h.image_inl_mem k).restrict i h.strictMono_left
        h.image_left_mem k =
      (z.restrict g h.strictMono_inr h.image_inr_mem k).restrict j h.strictMono_right
        h.image_right_mem k :=
  LabelledState.ext' k
    (funext fun _ => congrArg z.1 (Subtype.ext (Prod.ext (h.comp_eq _) (h.comp_eq _))))
    fun _ => congrArg (fun t => (z.2 t).val)
      (Subtype.ext (Prod.ext (h.comp_eq _) (Prod.ext (h.comp_eq _) (h.comp_eq _))))

/-- A labelled state of the union is determined by its restrictions to the parts. -/
theorem restrict_ext {z z' : LabelledState k C D}
    (hf : z.restrict f h.strictMono_inl h.image_inl_mem k =
      z'.restrict f h.strictMono_inl h.image_inl_mem k)
    (hg : z.restrict g h.strictMono_inr h.image_inr_mem k =
      z'.restrict g h.strictMono_inr h.image_inr_mem k) : z = z' := by
  refine LabelledState.ext' k (funext fun e => ?_) fun t => ?_
  · rcases h.mem_range_edge e with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [congrArg (fun s : LabelledState k C A => s.1 x) hf,
      congrArg (fun s : LabelledState k C B => s.1 y) hg]
  · rcases h.mem_range_triangle t with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [congrArg (fun s : LabelledState k C A => (s.2 x).val) hf,
      congrArg (fun s : LabelledState k C B => (s.2 y).val) hg]

/-- **Labelled states of the parts that agree on the common complex come from the union.** -/
theorem exists_restrict_eq (x : LabelledState k C A) (y : LabelledState k C B)
    (hxy : x.restrict i h.strictMono_left h.image_left_mem k =
      y.restrict j h.strictMono_right h.image_right_mem k) :
    ∃ z : LabelledState k C D, z.restrict f h.strictMono_inl h.image_inl_mem k = x ∧
      z.restrict g h.strictMono_inr h.image_inr_mem k = y := by
  classical
  let ℓ : D.OrdEdge → SimpleClass C := fun e =>
    if he : e ∈ Set.range h.inlEdge then x.1 he.choose
    else y.1 ((h.mem_range_edge e).resolve_left he).choose
  have hℓ : ℓ ∘ h.inlEdge = x.1 := funext fun s => by
    have he : h.inlEdge s ∈ Set.range h.inlEdge := ⟨s, rfl⟩
    simp only [ℓ, Function.comp_apply, dif_pos he]
    exact congrArg x.1 (mapEdge_injective _ _ _ he.choose_spec)
  have hℓ' : ℓ ∘ h.inrEdge = y.1 := funext fun s => by
    by_cases he : h.inrEdge s ∈ Set.range h.inlEdge
    · simp only [ℓ, Function.comp_apply, dif_pos he]
      obtain ⟨z, hz, hz'⟩ := h.exists_eq_of_edge he.choose_spec
      rw [← hz, ← hz']
      exact congrArg (fun q : LabelledState k C J => q.1 z) hxy
    · simp only [ℓ, Function.comp_apply, dif_neg he]
      exact congrArg y.1 (mapEdge_injective _ _ _
        ((h.mem_range_edge (h.inrEdge s)).resolve_left he).choose_spec)
  let σ : D.OrdTriangle → ℕ := fun t =>
    if ht : t ∈ Set.range h.inlTriangle then (x.2 ht.choose).val
    else (y.2 ((h.mem_range_triangle t).resolve_left ht).choose).val
  have hσ : ∀ s, σ (h.inlTriangle s) = (x.2 s).val := fun s => by
    have he : h.inlTriangle s ∈ Set.range h.inlTriangle := ⟨s, rfl⟩
    simp only [σ, dif_pos he]
    exact congrArg (fun t => (x.2 t).val) (mapTriangle_injective _ _ _ he.choose_spec)
  have hσ' : ∀ s, σ (h.inrTriangle s) = (y.2 s).val := fun s => by
    by_cases he : h.inrTriangle s ∈ Set.range h.inlTriangle
    · simp only [σ, dif_pos he]
      obtain ⟨z, hz, hz'⟩ := h.exists_eq_of_triangle he.choose_spec
      exact (congrArg (fun t => (x.2 t).val) hz).symm.trans
        ((congrArg (fun q : LabelledState k C J => (q.2 z).val) hxy).trans
          (congrArg (fun t => (y.2 t).val) hz'))
    · simp only [σ, dif_neg he]
      exact congrArg (fun t => (y.2 t).val) (mapTriangle_injective _ _ _
        ((h.mem_range_triangle (h.inrTriangle s)).resolve_left he).choose_spec)
  have hlt : ∀ t, σ t < Module.finrank k ((StateSum.categoryModel k C).H (label k (ℓ t.edge0))
      (label k (ℓ t.edge1)) (label k (ℓ t.edge2))) := fun t => by
    rcases h.mem_range_triangle t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [hσ]
      show _ < Module.finrank k ((StateSum.categoryModel k C).H
        (label k ((ℓ ∘ h.inlEdge) s.edge0)) (label k ((ℓ ∘ h.inlEdge) s.edge1))
        (label k ((ℓ ∘ h.inlEdge) s.edge2)))
      rw [hℓ]
      exact (x.2 s).isLt
    · rw [hσ']
      show _ < Module.finrank k ((StateSum.categoryModel k C).H
        (label k ((ℓ ∘ h.inrEdge) s.edge0)) (label k ((ℓ ∘ h.inrEdge) s.edge1))
        (label k ((ℓ ∘ h.inrEdge) s.edge2)))
      rw [hℓ']
      exact (y.2 s).isLt
  exact ⟨⟨ℓ, fun t => ⟨σ t, hlt t⟩⟩, LabelledState.ext' k hℓ fun t => hσ t,
    LabelledState.ext' k hℓ' fun t => hσ' t⟩

end States

section Paste

variable {b' c' : ℕ} {J' : PreAbstractSimplicialComplex (Fin c')}
  {B' : PreAbstractSimplicialComplex (Fin b')}
  {i' : Fin c' → Fin c} {j' : Fin c' → Fin b'} {g' : Fin b' → Fin b}

include h in
/-- When the second part is itself a union of the common complex with a third one, the union is
the union of the first part with the third. -/
theorem paste (h' : IsPushout J' J B' B i' j' j g') :
    IsPushout J' A B' D (i ∘ i') j' f (g ∘ g') where
  strictMono_left := h.strictMono_left.comp h'.strictMono_left
  strictMono_right := h'.strictMono_right
  strictMono_inl := h.strictMono_inl
  strictMono_inr := h.strictMono_inr.comp h'.strictMono_inr
  image_left_mem s hs := by
    rw [← Finset.image_image]
    exact h.image_left_mem _ (h'.image_left_mem s hs)
  image_right_mem := h'.image_right_mem
  comp_eq x := (h.comp_eq (i' x)).trans (congrArg g (h'.comp_eq x))
  singleton_mem_left := h.singleton_mem_left
  singleton_mem_right := h'.singleton_mem_right
  singleton_mem := h.singleton_mem
  faces_iff s := by
    rw [h.faces_iff]
    constructor
    · rintro (h₁ | ⟨t, ht, rfl⟩)
      · exact Or.inl h₁
      · rcases (h'.faces_iff t).1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · refine Or.inl ⟨u.image i, h.image_left_mem u hu, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact Finset.image_congr fun x _ => h.comp_eq x
        · exact Or.inr ⟨u, hu, by rw [Finset.image_image]⟩
    · rintro (h₁ | ⟨t, ht, rfl⟩)
      · exact Or.inl h₁
      · exact Or.inr ⟨t.image g', (h'.image_inr_mem t ht), by rw [Finset.image_image]⟩
  common t ht t' ht' he := by
    rw [← Finset.image_image] at he
    obtain ⟨s, hs, rfl⟩ := h.common t ht _ (h'.image_inr_mem t' ht') he
    have hsj : s.image j = t'.image g' := by
      refine Finset.image_injective h.strictMono_inr.injective ?_
      rw [← he, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => (h.comp_eq x).symm
    obtain ⟨u, hu, rfl⟩ := h'.common s hs t' ht' hsj
    exact ⟨u, hu, by rw [Finset.image_image]⟩

end Paste

end IsPushout

end TuraevViro.Excision

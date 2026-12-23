import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.StableMappingClass.PositiveBoundary.Reaches
import Mathlib.CategoryTheory.Widesubcategory

/-!
# The positive boundary subcategory of the cobordism category

A family of bordisms has positive boundary when, for every parameter, each component of the
bordism meets its outgoing end.  Identities and these families form a wide simplicial subcategory
of the cobordism category, with the same objects.

## Main definitions

* `StableMappingClass.PositiveBoundary.slice G s`: the points under a graph at a parameter.
* `StableMappingClass.PositiveBoundary.IsPositive`: positive boundary, for morphisms.
* `StableMappingClass.PositiveBoundary.positiveCategory F E d`, with
  `StableMappingClass.PositiveBoundary.positiveInclusion F E d`.
-/

open CategoryTheory Bundle HigherBord CobordismProgram

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {X : Type} {F : Type} {E : X → Type} {d l m : ℕ}

/-- The points of `ℝ^∞ × ℝ` under a subset of the graph space at the parameter `s`. -/
def slice (G : Set (GraphInf F E 1 l)) (s : ExtSimplex l) : Set ((ℕ → ℝ) × ℝ) :=
  {p | ((p.1, (fun _ => p.2), s) : TotalInf 1 l) ∈ GraphInf.support F E G}

/-- A point is in a slice when a triple of the graph lies over it. -/
theorem mem_slice_iff {G : Set (GraphInf F E 1 l)} {s : ExtSimplex l} {p : (ℕ → ℝ) × ℝ} :
    p ∈ slice G s ↔ ∃ z ∈ G, z.1.1.1 = p.1 ∧ graphTime z = p.2 ∧ graphParam z = s := by
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, congrArg Prod.fst h, congrFun (congrArg (fun q => q.2.1) h) 0,
      congrArg (fun q => q.2.2) h⟩
  · rintro ⟨z, hz, h₁, h₂, h₃⟩
    refine ⟨z, hz, Prod.ext h₁ (Prod.ext (funext fun i => ?_) h₃)⟩
    rw [Subsingleton.elim i 0]
    exact h₂

/-- The slices of a union are unions. -/
theorem slice_union (G G' : Set (GraphInf F E 1 l)) (s : ExtSimplex l) :
    slice (G ∪ G') s = slice G s ∪ slice G' s := by
  ext p
  simp only [mem_slice_iff, Set.mem_union, or_and_right, exists_or]

/-- The slices of a pullback along a map of parameters are slices. -/
theorem slice_preimage_reparam (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) (G : Set (GraphInf F E 1 l)) (s : ExtSimplex m) :
    slice (reparamGraph P hP ⁻¹' G) s = slice G (ExtSimplex.reparam P hP s) := by
  ext p
  simp only [mem_slice_iff]
  constructor
  · rintro ⟨z, hz, h₁, h₂, h₃⟩
    exact ⟨reparamGraph P hP z, hz, h₁, h₂, congrArg (ExtSimplex.reparam P hP) h₃⟩
  · rintro ⟨w, hw, h₁, h₂, h₃⟩
    refine ⟨((((w.1.1.1, w.1.1.2.1, s) : TotalInf 1 m), w.1.2), w.2), ?_, h₁, h₂, rfl⟩
    have e : reparamGraph P hP
        ((((w.1.1.1, w.1.1.2.1, s) : TotalInf 1 m), w.1.2), w.2) = w :=
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl h₃.symm)) rfl) rfl
    exact (congrArg (· ∈ G) e).mpr hw

/-- The slices of a pullback are slices. -/
theorem slice_preimage_map (f : Fin (m + 1) → Fin (l + 1)) (G : Set (GraphInf F E 1 l))
    (s : ExtSimplex m) : slice (GraphInf.map f ⁻¹' G) s = slice G (ExtSimplex.map f s) :=
  slice_preimage_reparam (ExtSimplex.pushforward f) (ExtSimplex.sum_pushforward f) G s

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A family of bordisms has positive boundary: at each parameter every component meets the
outgoing end. -/
def IsPositiveBordism {A B : CobObj F E d l} (W : Bordism A B) : Prop :=
  ∀ s, Reaches (slice W.graph s) Prod.snd (A.time s) (B.time s)

/-- A morphism of the cobordism category has positive boundary: an identity, or a family of
bordisms with positive boundary. -/
def IsPositive : MorphismProperty (CobObj F E d l) := fun _ _ f =>
  match f with
  | .id _ => True
  | .bordism W => IsPositiveBordism W

/-- Bordisms with positive boundary compose. -/
theorem IsPositiveBordism.comp {A B C : CobObj F E d l} {W : Bordism A B} {W' : Bordism B C}
    (hW : IsPositiveBordism W) (hW' : IsPositiveBordism W') : IsPositiveBordism (W.comp W') := by
  intro s y hy hay
  rw [show (W.comp W').graph = W.graph ∪ W'.graph from rfl, slice_union] at hy ⊢
  have hmono' : slice W'.graph s ∩ {x : (ℕ → ℝ) × ℝ | B.time s ≤ x.2} ⊆
      (slice W.graph s ∪ slice W'.graph s) ∩ {x | A.time s ≤ x.2} :=
    fun x hx => ⟨Or.inr hx.1, (W.time_lt s).le.trans hx.2⟩
  have key : ∀ z ∈ slice W'.graph s, ∃ w ∈ connectedComponentIn
      ((slice W.graph s ∪ slice W'.graph s) ∩ {x | A.time s ≤ x.2}) z, C.time s ≤ w.2 := by
    intro z hz
    have hbz : B.time s ≤ z.2 := by
      obtain ⟨q, hq, -, h₂, h₃⟩ := mem_slice_iff.1 hz
      exact h₂ ▸ h₃ ▸ W'.time_le_graphTime q hq
    exact (hW' s z hz hbz).imp fun w hw => ⟨connectedComponentIn_mono z hmono' hw.1, hw.2⟩
  rcases hy with hy | hy
  · obtain ⟨z, hz, hbz⟩ := hW s y hy hay
    have hzW := connectedComponentIn_subset _ _ hz
    have hz' : z ∈ slice W'.graph s := by
      obtain ⟨q, hq, h₁, h₂, h₃⟩ := mem_slice_iff.1 hzW.1
      obtain rfl := h₃
      have hqb : graphTime q = B.time (graphParam q) :=
        le_antisymm (W.graphTime_le_time q hq) (h₂ ▸ hbz)
      obtain ⟨ε, -, hε, h⟩ := W.collar_right
      obtain ⟨ε', -, hε', h'⟩ := W'.collar_left
      have hcyl : q ∈ B.cylinder :=
        (h q hqb.le (by linarith [hε (graphParam q)])).1 hq
      exact mem_slice_iff.2 ⟨q, (h' q hqb.ge (by linarith [hε' (graphParam q)])).2 hcyl,
        h₁, h₂, rfl⟩
    obtain ⟨w, hw, hcw⟩ := key z hz'
    refine ⟨w, ?_, hcw⟩
    rw [connectedComponentIn_eq (connectedComponentIn_mono y
      (Set.inter_subset_inter_left _ Set.subset_union_left) hz)]
    exact hw
  · exact key y hy

instance : (IsPositive (F := F) (E := E) (d := d) (l := l)).IsMultiplicative where
  id_mem _ := trivial
  comp_mem {A B C} f g hf hg := by
    cases f with
    | id => exact hg
    | bordism W =>
      cases g with
      | id => exact hf
      | bordism W' => exact IsPositiveBordism.comp (W := W) (W' := W') hf hg

/-- Positive boundary is kept by pullback. -/
theorem isPositive_pullback (f : Fin (m + 1) → Fin (l + 1)) {A B : CobObj F E d l}
    {g : A ⟶ B} (hg : IsPositive g) : IsPositive ((pullbackFunctor f).map g) := by
  cases g with
  | id => trivial
  | bordism W =>
    intro s
    rw [show (W.pullback f).graph = GraphInf.map f ⁻¹' W.graph from rfl, slice_preimage_map]
    exact hg (ExtSimplex.map f s)

/-- Two functors into a wide subcategory that agree after the inclusion are equal. -/
theorem functor_ext_wide {C D : Type*} [Category C] [Category D] {P : MorphismProperty D}
    [P.IsMultiplicative] {G G' : C ⥤ WideSubcategory P}
    (h : G ⋙ wideSubcategoryInclusion P = G' ⋙ wideSubcategoryInclusion P) : G = G' := by
  have hobj : ∀ A, G.obj A = G'.obj A := fun A => WideSubcategory.ext (Functor.congr_obj h A)
  refine CategoryTheory.Functor.ext hobj fun A B g => (wideSubcategoryInclusion P).map_injective ?_
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom h g

/-- Pullback along a map of extended simplices, on morphisms with positive boundary. -/
def positivePullback (f : Fin (m + 1) → Fin (l + 1)) :
    WideSubcategory (IsPositive (F := F) (E := E) (d := d) (l := l)) ⥤
      WideSubcategory (IsPositive (F := F) (E := E) (d := d) (l := m)) where
  obj A := ⟨A.obj.pullback f⟩
  map g := ⟨(pullbackFunctor f).map g.hom, isPositive_pullback f g.property⟩
  map_id A := WideSubcategory.hom_ext _ ((pullbackFunctor f).map_id A.obj)
  map_comp g h := WideSubcategory.hom_ext _ ((pullbackFunctor f).map_comp g.hom h.hom)

variable (F E)

/-- The **positive boundary subcategory** of the cobordism category: all objects, and the
identities and families of bordisms whose components all meet the outgoing end. -/
def positiveCategory (d : ℕ) : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} where
  obj L := Cat.of (WideSubcategory (IsPositive (F := F) (E := E) (d := d) (l := L.unop.len)))
  map f := (positivePullback f.unop.toOrderHom).toCatHom
  map_id L := Cat.Hom.ext (functor_ext_wide (congrArg
    (fun G => wideSubcategoryInclusion (IsPositive (F := F) (E := E) (d := d)) ⋙ G)
    (congrArg Cat.Hom.toFunctor ((cobordismCategory F E d).map_id L))))
  map_comp f g := Cat.Hom.ext (functor_ext_wide (congrArg
    (fun G => wideSubcategoryInclusion (IsPositive (F := F) (E := E) (d := d)) ⋙ G)
    (congrArg Cat.Hom.toFunctor ((cobordismCategory F E d).map_comp f g))))

/-- The inclusion of the positive boundary subcategory. -/
def positiveInclusion (d : ℕ) : positiveCategory F E d ⟶ cobordismCategory F E d where
  app L := (wideSubcategoryInclusion
    (IsPositive (F := F) (E := E) (d := d) (l := L.unop.len))).toCatHom
  naturality _ _ _ := rfl

/-- The nerve of the positive boundary subcategory, as a simplicial space. -/
abbrev positiveNerve (d : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (positiveCategory F E d ⋙ nerveFunctor).flip

/-- The classifying space of the positive boundary subcategory: the realisation of its nerve. -/
def positiveClassifyingSpace (d : ℕ) : SSet.{0} :=
  (realisation 1).obj ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ positiveNerve F E d)

/-- The map of classifying spaces of the inclusion. -/
def positiveClassifyingMap (d : ℕ) :
    positiveClassifyingSpace F E d ⟶ cobordismClassifyingSpace F E d :=
  (realisation 1).map (Functor.whiskerLeft _
    ((CategoryTheory.flipFunctor _ _ _).map
      (Functor.whiskerRight (positiveInclusion F E d) nerveFunctor)))

end StableMappingClass.PositiveBoundary

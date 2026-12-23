import Canon.Lemmas.SimplicialPresheaf.SegalLocal
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-! # Levelwise discrete presheaves on the base of a product, and a supply of sheaves

A presheaf of sets on a category `S`, pulled back to `S × Γ × Δ^ι` and made levelwise discrete,
is the test object for maps of simplicial presheaves placed in the coordinate `S`. A map from a
simplicial set to a discrete one is a function on vertices that takes the same value at the two
ends of every edge. On the partial order of the subsets of a type, with the families of subsets
that cover a subset as coverings, the functions on a subset form a sheaf and the constant
functions do not. -/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.DiscretePresheaf

section Vertices

/-- A function on the vertices of a simplicial set that takes the same value at the two ends of
every edge, as a map to the discrete simplicial set: a simplex goes to the value at its first
vertex. -/
def homOfVertices {Y : SSet.{0}} {T : Type} (v : Y _⦋0⦌ → T)
    (hv : ∀ e : Y _⦋1⦌, v (Y.δ 0 e) = v (Y.δ 1 e)) : Y ⟶ disc T where
  app n := ↾fun y => v (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)
  naturality n n' θ := by
    ext y
    have key : ∀ a : Fin (n.unop.len + 1),
        v (Y.map (SimplexCategory.const ⦋0⦌ n.unop a).op y) =
          v (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y) := by
      intro a
      have h := hv (Y.map (SimplexCategory.mkOfLe (n := n.unop.len) 0 a (Fin.zero_le a)).op y)
      have e0 : Y.δ 0 (Y.map (SimplexCategory.mkOfLe (n := n.unop.len) 0 a (Fin.zero_le a)).op y) =
          Y.map (SimplexCategory.const ⦋0⦌ n.unop a).op y := by
        change Y.map (SimplexCategory.δ 0).op (Y.map _ y) = _
        rw [← Functor.map_comp_apply, ← op_comp,
          SimplexCategory.eq_const_of_zero (SimplexCategory.δ 0 ≫ _)]
        rfl
      have e1 : Y.δ 1 (Y.map (SimplexCategory.mkOfLe (n := n.unop.len) 0 a (Fin.zero_le a)).op y) =
          Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y := by
        change Y.map (SimplexCategory.δ 1).op (Y.map _ y) = _
        rw [← Functor.map_comp_apply, ← op_comp,
          SimplexCategory.eq_const_of_zero (SimplexCategory.δ 1 ≫ _)]
        rfl
      rw [← e0, ← e1]
      exact h
    have e : Y.map (SimplexCategory.const ⦋0⦌ n'.unop 0).op (Y.map θ y) =
        Y.map (SimplexCategory.const ⦋0⦌ n.unop (θ.unop.toOrderHom 0)).op y := by
      rw [← Functor.map_comp_apply, ← SimplexCategory.const_comp ⦋0⦌ θ.unop 0]
      rfl
    exact (congrArg v e).trans (key _)

/-- On vertices, `homOfVertices v` is `v`. -/
theorem homOfVertices_app_zero {Y : SSet.{0}} {T : Type} (v : Y _⦋0⦌ → T)
    (hv : ∀ e : Y _⦋1⦌, v (Y.δ 0 e) = v (Y.δ 1 e)) (y : Y _⦋0⦌) :
    (homOfVertices v hv).app (op ⦋0⦌) y = v y := by
  change v (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = v y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
    (SimplexCategory.eq_const_of_zero (𝟙 ⦋0⦌)).symm]
  simp

end Vertices

section Base

/-- A presheaf of sets `F` on `S` as a simplicial presheaf on `S × Γ × Δ^ι`: pulled back along
the projection to `S`, so constant in the other coordinates, and levelwise discrete. -/
abbrev ofPresheaf {S : Type} [SmallCategory S] (ι : Type) (F : Sᵒᵖ ⥤ Type) :
    (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  ((Prod.fst _ _ ⋙ Prod.fst _ _ : (Sᵒᵖ × FinPointed) × (ι → SimplexCategory)ᵒᵖ ⥤ Sᵒᵖ) ⋙ F) ⋙
    Functor.const SimplexCategoryᵒᵖ

variable (C D E : Type*) [Category* C] [Category* D] [Category* E]

/-- Splitting off the first coordinate of `(C × D) × E`, to `(D × E) × C`, is full. -/
theorem full_splitFirst :
    (((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)).prod' (Prod.fst _ _ ⋙ Prod.fst _ _) :
      (C × D) × E ⥤ (D × E) × C).Full :=
  ⟨fun {_ _} f => ⟨((f.2, f.1.1), f.1.2), rfl⟩⟩

/-- Splitting off the first coordinate of `(C × D) × E`, to `(D × E) × C`, is essentially
surjective. -/
theorem essSurj_splitFirst :
    (((Prod.fst _ _ ⋙ Prod.snd _ _).prod' (Prod.snd _ _)).prod' (Prod.fst _ _ ⋙ Prod.fst _ _) :
      (C × D) × E ⥤ (D × E) × C).EssSurj :=
  ⟨fun y => ⟨((y.2, y.1.1), y.1.2), ⟨Iso.refl _⟩⟩⟩

end Base

section Subsets

variable (X : Type)

/-- The families of subsets that cover a subset, as a notion of cover on the partial order of
the subsets of `X`: a presieve on `V` is a covering when every point of `V` lies in a member. -/
def subsetCover : Precoverage (Set X) where
  coverings V := {R | ∀ v ∈ V, ∃ (U : Set X) (f : U ⟶ V), R f ∧ v ∈ U}

/-- The presheaf of functions with values in `T` on the subsets of `X`: a subset `U` goes to the
functions on `U`, and an inclusion to the restriction of functions. -/
def functionsPresheaf (T : Type) : (Set X)ᵒᵖ ⥤ Type where
  obj U := ↥U.unop → T
  map f := ↾fun g u => g ⟨u.1, leOfHom f.unop u.2⟩

variable {X}

/-- The functions on a subset are glued from compatible functions on the members of a family of
subsets that covers it: the presheaf of functions satisfies the sheaf condition for every
covering of `subsetCover X`. -/
theorem isSheafFor_functionsPresheaf (T : Type) {V : Set X} {R : Presieve V}
    (hR : R ∈ (subsetCover X).coverings V) : Presieve.IsSheafFor (functionsPresheaf X T) R := by
  intro x hx
  choose U f hf hU using hR
  have key : ∀ (v : X) (hv : v ∈ V) {Y : Set X} (g : Y ⟶ V) (hg : R g) (hy : v ∈ Y),
      x (f v hv) (hf v hv) ⟨v, hU v hv⟩ = x g hg ⟨v, hy⟩ := by
    intro v hv Y g hg hy
    have h := hx (homOfLE (Set.singleton_subset_iff.2 (hU v hv)) : ({v} : Set X) ⟶ U v hv)
      (homOfLE (Set.singleton_subset_iff.2 hy) : ({v} : Set X) ⟶ Y) (hf v hv) hg
      (Subsingleton.elim _ _)
    exact congrFun h ⟨v, rfl⟩
  refine ⟨fun v => x (f v.1 v.2) (hf v.1 v.2) ⟨v.1, hU v.1 v.2⟩, fun Y g hg => ?_, fun t ht => ?_⟩
  · funext y
    exact key y.1 (leOfHom g y.2) g hg y.2
  · funext v
    exact congrFun (ht (f v.1 v.2) (hf v.1 v.2)) ⟨v.1, hU v.1 v.2⟩

/-- The empty family covers the empty subset. -/
theorem bot_mem_subsetCover : (⊥ : Presieve (∅ : Set X)) ∈ (subsetCover X).coverings ∅ :=
  fun _ hv => hv.elim

/-- The presheaf of constant functions with values in `T` on the subsets of `X`: a subset `U`
goes to the functions on `U` that take a single value, and an inclusion to the restriction. -/
def constantFunctionsPresheaf (X T : Type) : (Set X)ᵒᵖ ⥤ Type where
  obj U := {g : ↥U.unop → T // ∀ u u', g u = g u'}
  map f := ↾fun g => ⟨fun u => g.1 ⟨u.1, leOfHom f.unop u.2⟩, fun _ _ => g.2 _ _⟩

/-- The proper subsets of the two-point type, a covering of the whole type. -/
def properSubsets : Presieve (Set.univ : Set Bool) := fun U _ => U ≠ Set.univ

/-- The proper subsets of the two-point type form a covering of the whole type for the notion of
cover `subsetCover Bool`. -/
theorem properSubsets_mem_subsetCover :
    properSubsets ∈ (subsetCover Bool).coverings Set.univ := fun v _ =>
  ⟨{v}, homOfLE (Set.subset_univ _), fun h => by
    have h' : (!v) ∈ ({v} : Set Bool) := h ▸ Set.mem_univ _
    cases v <;> simp at h', rfl⟩

/-- Constant functions are not glued: the presheaf of constant functions on the subsets of the
two-point type does not satisfy the sheaf condition for the covering by the proper subsets. The
identity is constant on each proper subset and is not constant. -/
theorem not_isSheafFor_constantFunctionsPresheaf :
    ¬ Presieve.IsSheafFor (constantFunctionsPresheaf Bool Bool) properSubsets := by
  intro h
  have hc : ∀ (U : Set Bool), U ≠ Set.univ → ∀ u u' : ↥U, u.1 = u'.1 := by
    intro U hU u u'
    by_contra hne
    refine hU (Set.eq_univ_of_forall fun b => ?_)
    rcases u with ⟨_ | _, hu⟩ <;> rcases u' with ⟨_ | _, hu'⟩ <;> cases b <;>
      first | exact hu | exact hu' | exact (hne rfl).elim
  obtain ⟨t, ht, -⟩ := h (fun U _ hU => ⟨fun u => u.1, hc U hU⟩)
    fun _ _ _ _ _ _ _ _ _ _ => rfl
  have hf := congrArg (fun g : (constantFunctionsPresheaf Bool Bool).obj (op {false}) =>
      g.1 ⟨false, rfl⟩)
    (ht (homOfLE (Set.subset_univ _) : ({false} : Set Bool) ⟶ Set.univ) (by
      intro h
      have h' : true ∈ ({false} : Set Bool) := h ▸ Set.mem_univ _
      simp at h'))
  have hT := congrArg (fun g : (constantFunctionsPresheaf Bool Bool).obj (op {true}) =>
      g.1 ⟨true, rfl⟩)
    (ht (homOfLE (Set.subset_univ _) : ({true} : Set Bool) ⟶ Set.univ) (by
      intro h
      have h' : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ _
      simp at h'))
  exact Bool.false_ne_true (hf.symm.trans ((t.2 _ _).trans hT))

end Subsets

end CategoryTheory.DiscretePresheaf

end

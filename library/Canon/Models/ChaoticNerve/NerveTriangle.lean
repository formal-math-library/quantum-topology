import Mathlib.AlgebraicTopology.SimplicialNerve

universe v u

noncomputable section

namespace SSet.ChaoticNerve.NerveTriangle

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory
  EnrichedCategory EnrichedOrdinaryCategory CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of `Hom(a, b)` named by a morphism `f : a ⟶ b`. -/
def homVertex {a b : C} (f : a ⟶ b) : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋0⦌ :=
  (eHomEquiv SSet f).app _ PUnit.unit

/-- A map out of the unit simplicial set takes, in each degree, the value of the degeneracy of
its vertex. -/
theorem app_unit {K : SSet.{v}} (φ : 𝟙_ SSet.{v} ⟶ K) (n : SimplexCategoryᵒᵖ) :
    φ.app n PUnit.unit = K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (φ.app _ PUnit.unit) :=
  (congr_arg (fun ψ => ψ.app n PUnit.unit) ((SSet.unitHomEquiv K).symm_apply_apply φ)).symm

/-- In each degree, the map named by `f` takes the value of the degeneracy of `homVertex f`. -/
theorem eHomEquiv_app {a b : C} (f : a ⟶ b) (n : SimplexCategoryᵒᵖ) :
    (eHomEquiv SSet f).app n PUnit.unit =
      (EnrichedCategory.Hom (V := SSet.{v}) a b).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (homVertex f) :=
  app_unit _ n

/-- Composing on the left with the identity vertex leaves a simplex of `Hom(a, b)` fixed. -/
theorem eComp_eId_app (a b : C) (n : SimplexCategoryᵒᵖ)
    (z : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj n) :
    (eComp SSet a a b).app n ((eId SSet a).app n PUnit.unit, z) = z :=
  congr_arg (fun φ => φ.app n z) (e_id_comp (V := SSet.{v}) a b)

/-- Composing on the right with the identity vertex leaves a simplex of `Hom(a, b)` fixed. -/
theorem eComp_eId_app' (a b : C) (n : SimplexCategoryᵒᵖ)
    (z : (EnrichedCategory.Hom (V := SSet.{v}) a b).obj n) :
    (eComp SSet a b b).app n (z, (eId SSet b).app n PUnit.unit) = z :=
  congr_arg (fun φ => φ.app n z) (e_comp_id (V := SSet.{v}) a b)

/-- The hom-map of the simplicial functor of a strict functor `F : J ⥤ C`: every path from `i`
to `j` goes to the vertex `F (i ≤ j)`. -/
def strictHomMap {J : Type v} [LinearOrder J] (F : J ⥤ C) (i j : SimplicialThickening J) :
    (i ⟶[SSet.{v}] j) ⟶ (F.obj i.as ⟶[SSet] F.obj j.as) :=
  if h : i.as ≤ j.as then toUnit _ ≫ eHomEquiv SSet (F.map (homOfLE h)) else
    { app n := ↾fun x => (h (SimplicialThickening.Path.le (x.obj 0))).elim
      naturality _ _ _ := by ext x; exact (h (SimplicialThickening.Path.le (x.obj 0))).elim }

/-- On `i ≤ j` the hom-map of a strict functor is the vertex `F (i ≤ j)`. -/
theorem strictHomMap_of_le {J : Type v} [LinearOrder J] (F : J ⥤ C)
    (i j : SimplicialThickening J) (h : i.as ≤ j.as) :
    strictHomMap F i j = toUnit _ ≫ eHomEquiv SSet (F.map (homOfLE h)) :=
  dif_pos h

/-- The simplicial functor out of the thickening of `J` of a strict functor `F : J ⥤ C`: all
higher homotopies are identities. -/
def strictFunctor {J : Type v} [LinearOrder J] (F : J ⥤ C) :
    EnrichedFunctor SSet (SimplicialThickening J) C where
  obj i := F.obj i.as
  map i j := strictHomMap F i j
  map_id i := by
    rw [strictHomMap_of_le F i i le_rfl, ← Category.assoc, toUnit_unique (_ ≫ _) (𝟙 _),
      Category.id_comp, show homOfLE (le_refl i.as) = 𝟙 i.as from Subsingleton.elim _ _,
      F.map_id, eHomEquiv_id]
  map_comp i j k := by
    by_cases hij : i.as ≤ j.as
    · by_cases hjk : j.as ≤ k.as
      · rw [strictHomMap_of_le F i j hij, strictHomMap_of_le F j k hjk,
          strictHomMap_of_le F i k (hij.trans hjk), ← Category.assoc,
          toUnit_unique (_ ≫ _) (toUnit _),
          show homOfLE (hij.trans hjk) = homOfLE hij ≫ homOfLE hjk from Subsingleton.elim _ _,
          F.map_comp, eHomEquiv_comp, ← tensorHom_comp_tensorHom, Category.assoc]
        have e : toUnit ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] k)) ≫ (λ_ (𝟙_ SSet)).inv =
            toUnit _ ⊗ₘ toUnit _ := by
          apply CartesianMonoidalCategory.hom_ext <;> exact toUnit_unique _ _
        rw [reassoc_of% e]
      · ext n ⟨x, y⟩
        exact (hjk (SimplicialThickening.Path.le (y.obj 0))).elim
    · ext n ⟨x, y⟩
      exact (hij (SimplicialThickening.Path.le (x.obj 0))).elim

/-- A map into a hom-space of a thickening followed by a strict hom-map on `i ≤ j` is the vertex
`F (i ≤ j)`. -/
theorem comp_strictHomMap {J : Type v} [LinearOrder J] (F : J ⥤ C)
    {i j : SimplicialThickening J} (h : i.as ≤ j.as) {X : SSet.{v}} (ψ : X ⟶ (i ⟶[SSet] j)) :
    ψ ≫ strictHomMap F i j = toUnit X ≫ eHomEquiv SSet (F.map (homOfLE h)) := by
  rw [strictHomMap_of_le F i j h, ← Category.assoc, toUnit_unique (ψ ≫ toUnit _) (toUnit X)]

/-- The functor `[1] ⥤ C` named by a morphism `f : a ⟶ b`. -/
def edgeFunctor {a b : C} (f : a ⟶ b) : ULift.{v} (Fin 2) ⥤ C :=
  Monotone.functor (f := ULift.down) (fun _ _ h => h) ⋙ ComposableArrows.mk₁ f

/-- The 1-simplex of the homotopy coherent nerve named by a morphism: the strict simplicial
functor of `f`. -/
def nerveEdge {a b : C} (f : a ⟶ b) : (SimplicialNerve C) _⦋1⦌ :=
  strictFunctor (edgeFunctor f)

/-- The strict hom-map from an object to itself is the identity vertex. -/
theorem strictHomMap_self {J : Type v} [LinearOrder J] (F : J ⥤ C)
    (i : SimplicialThickening J) :
    strictHomMap F i i = toUnit _ ≫ eId SSet (F.obj i.as) := by
  rw [strictHomMap_of_le F i i le_rfl,
    show homOfLE (le_refl i.as) = 𝟙 i.as from Subsingleton.elim _ _, F.map_id, eHomEquiv_id]

/-- The vertex `k` of the thickening of `[2]`. -/
abbrev tv (k : Fin 3) : SimplicialThickening (ULift.{v} (Fin 3)) := ⟨⟨k⟩⟩

open Classical in
/-- The index map of a chain of paths from `0` to `2` in `[2]`: the step `k` goes to `1` when
its path passes through `1`, to `0` otherwise. -/
def passMap {n : ℕ} (z : ComposableArrows (tv.{v} 0 ⟶ tv 2) n) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun k => if (⟨1⟩ : ULift.{v} (Fin 3)) ∈ (z.obj k).I then 1 else 0, by
    intro k l hkl
    have hsub : (z.obj k).I ⊆ (z.obj l).I := leOfHom (z.map (homOfLE hkl)).hom
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsub h1) h2
    · exact Fin.zero_le _
    · exact le_rfl⟩

open Classical in
/-- Two chains that pass through `1` at the same steps have the same index map. -/
theorem passMap_congr {n : ℕ} (z w : ComposableArrows (tv.{v} 0 ⟶ tv 2) n)
    (h : ∀ k, (⟨1⟩ : ULift.{v} (Fin 3)) ∈ (z.obj k).I ↔ (⟨1⟩ : ULift.{v} (Fin 3)) ∈ (w.obj k).I) :
    passMap z = passMap w := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  exact if_congr (h k) rfl rfl

/-- A chain that passes through `1` at every step has the constant index map at `1`. -/
theorem passMap_of_mem {n : ℕ} (z : ComposableArrows (tv.{v} 0 ⟶ tv 2) n)
    (h : ∀ k, (⟨1⟩ : ULift.{v} (Fin 3)) ∈ (z.obj k).I) :
    passMap z = SimplexCategory.const _ _ 1 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  exact if_pos (h k)

/-- A chain that never passes through `1` has the constant index map at `0`. -/
theorem passMap_of_not_mem {n : ℕ} (z : ComposableArrows (tv.{v} 0 ⟶ tv 2) n)
    (h : ∀ k, (⟨1⟩ : ULift.{v} (Fin 3)) ∉ (z.obj k).I) :
    passMap z = SimplexCategory.const _ _ 0 := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  exact if_neg (h k)

/-- The hom-map from `0` to `2` named by an edge `σ` of `Hom(a, b)`: a chain of paths goes to the
face of `σ` along its index map. -/
def passHom {a b : C} (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌) :
    (tv.{v} 0 ⟶[SSet.{v}] tv 2) ⟶ (EnrichedCategory.Hom (V := SSet.{v}) a b) where
  app n := ↾fun z => (EnrichedCategory.Hom (V := SSet.{v}) a b).map (passMap z).op σ
  naturality n m g := by
    ext z
    dsimp
    rw [← Functor.map_comp_apply]
    rfl

/-- On a chain through `1` at every step, `passHom σ` takes the value of the end `1` of `σ`. -/
theorem passHom_app_of_mem {a b : C} (f : a ⟶ b)
    (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌)
    (h₀ : (EnrichedCategory.Hom (V := SSet.{v}) a b).δ 0 σ = homVertex f)
    (n : SimplexCategoryᵒᵖ) (z : ComposableArrows (tv.{v} 0 ⟶ tv 2) n.unop.len)
    (h : ∀ k, (⟨1⟩ : ULift.{v} (Fin 3)) ∈ (z.obj k).I) :
    (passHom σ).app n z = (eHomEquiv SSet f).app n PUnit.unit := by
  rw [eHomEquiv_app, ← h₀]
  change (EnrichedCategory.Hom (V := SSet.{v}) a b).map (passMap z).op σ = _
  rw [passMap_of_mem z h]
  exact Functor.map_comp_apply (EnrichedCategory.Hom (V := SSet.{v}) a b)
    (SimplexCategory.δ 0).op (SimplexCategory.const n.unop ⦋0⦌ 0).op σ

/-- On a chain that never passes through `1`, `passHom σ` takes the value of the end `0` of
`σ`. -/
theorem passHom_app_of_not_mem {a b : C} (g : a ⟶ b)
    (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌)
    (h₁ : (EnrichedCategory.Hom (V := SSet.{v}) a b).δ 1 σ = homVertex g)
    (n : SimplexCategoryᵒᵖ) (z : ComposableArrows (tv.{v} 0 ⟶ tv 2) n.unop.len)
    (h : ∀ k, (⟨1⟩ : ULift.{v} (Fin 3)) ∉ (z.obj k).I) :
    (passHom σ).app n z = (eHomEquiv SSet g).app n PUnit.unit := by
  rw [eHomEquiv_app, ← h₁]
  change (EnrichedCategory.Hom (V := SSet.{v}) a b).map (passMap z).op σ = _
  rw [passMap_of_not_mem z h]
  exact Functor.map_comp_apply (EnrichedCategory.Hom (V := SSet.{v}) a b)
    (SimplexCategory.δ 1).op (SimplexCategory.const n.unop ⦋0⦌ 0).op σ

/-- The functor `[2] ⥤ C` with arrows `f` and `𝟙 b`. -/
def triFunctor {a b : C} (f : a ⟶ b) : ULift.{v} (Fin 3) ⥤ C :=
  Monotone.functor (f := ULift.down) (fun _ _ h => h) ⋙ ComposableArrows.mk₂ f (𝟙 b)

/-- The hom-maps of the triangle: `passHom σ` from `0` to `2`, the strict ones elsewhere. -/
def triHom {a b : C} (f : a ⟶ b) (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌) :
    (i j : SimplicialThickening (ULift.{v} (Fin 3))) →
      ((i ⟶[SSet.{v}] j) ⟶ ((triFunctor f).obj i.as ⟶[SSet] (triFunctor f).obj j.as))
  | ⟨⟨⟨0, _⟩⟩⟩, ⟨⟨⟨2, _⟩⟩⟩ => passHom σ
  | i, j => strictHomMap (triFunctor f) i j

/-- The simplicial functor out of the thickening of `[2]` named by an edge `σ` of `Hom(a, b)`
from `g` to `f`. -/
def triangleFunctor {a b : C} (f : a ⟶ b)
    (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌)
    (h₀ : (EnrichedCategory.Hom (V := SSet.{v}) a b).δ 0 σ = homVertex f) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin 3))) C where
  obj i := (triFunctor f).obj i.as
  map := triHom f σ
  map_id i := by
    obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> exact (strictFunctor (triFunctor f)).map_id _
  map_comp i j k := by
    obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    obtain ⟨⟨k⟩⟩ := k
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first
      | exact (strictFunctor (triFunctor f)).map_comp _ _ _
      | (ext n ⟨x, y⟩; exact absurd (SimplicialThickening.Path.le (x.obj 0)) (by decide))
      | (ext n ⟨x, y⟩; exact absurd (SimplicialThickening.Path.le (y.obj 0)) (by decide))
      | skip
    ·
      ext n ⟨x, y⟩
      change (EnrichedCategory.Hom (V := SSet.{v}) a b).map
          (passMap ((eComp SSet (tv 0) (tv 0) (tv 2)).app n (x, y))).op σ =
        (eComp SSet a a b).app n
          ((strictHomMap (triFunctor f) (tv 0) (tv 0)).app n x, (passHom σ).app n y)
      rw [strictHomMap_self]
      refine (congr_arg
        (fun θ => (EnrichedCategory.Hom (V := SSet.{v}) a b).map (Quiver.Hom.op θ) σ)
        (passMap_congr ((eComp SSet (tv 0) (tv 0) (tv 2)).app n (x, y)) y
          fun k => ⟨fun hk => Or.resolve_left hk fun hx =>
          absurd ((x.obj k).le_right _ hx) (by decide), Or.inr⟩)).trans
        (eComp_eId_app a b n _).symm
    ·
      refine Eq.trans ?_ ((strictFunctor (triFunctor f)).map_comp _ _ _)
      refine Eq.trans ?_ (comp_strictHomMap (triFunctor f) (i := tv 0) (j := tv 2) (by decide)
        (eComp SSet (tv 0) (tv 1) (tv 2))).symm
      ext n ⟨x, y⟩
      exact (passHom_app_of_mem f σ h₀ n ((eComp SSet (tv 0) (tv 1) (tv 2)).app n (x, y))
        fun k => Or.inl (x.obj k).right).trans (congr_arg (fun φ => (eHomEquiv SSet φ).app n
          PUnit.unit) (Category.comp_id f).symm)
    ·
      ext n ⟨x, y⟩
      change (EnrichedCategory.Hom (V := SSet.{v}) a b).map
          (passMap ((eComp SSet (tv 0) (tv 2) (tv 2)).app n (x, y))).op σ =
        (eComp SSet a b b).app n
          ((passHom σ).app n x, (strictHomMap (triFunctor f) (tv 2) (tv 2)).app n y)
      rw [strictHomMap_self]
      refine (congr_arg
        (fun θ => (EnrichedCategory.Hom (V := SSet.{v}) a b).map (Quiver.Hom.op θ) σ)
        (passMap_congr ((eComp SSet (tv 0) (tv 2) (tv 2)).app n (x, y)) x
          fun k => ⟨fun hk => Or.resolve_right hk fun hy =>
          absurd ((y.obj k).left_le _ hy) (by decide), Or.inl⟩)).trans
        (eComp_eId_app' a b n _).symm

/-- The 2-simplex of the homotopy coherent nerve with boundary `(f, 𝟙, g)` named by an edge of
`Hom(a, b)` from `g` to `f`. -/
def nerveTriangle {a b : C} (f g : a ⟶ b)
    (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌)
    (h₁ : (EnrichedCategory.Hom (V := SSet.{v}) a b).δ 1 σ = homVertex g)
    (h₀ : (EnrichedCategory.Hom (V := SSet.{v}) a b).δ 0 σ = homVertex f) :
    (SimplicialNerve C) _⦋2⦌ :=
  triangleFunctor f σ h₀

/-- The face `{0, 1}` of `nerveTriangle f g σ` is `f`. -/
theorem nerveTriangle_δ_two {a b : C} (f g : a ⟶ b)
    (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌) (h₁ h₀) :
    (SimplicialNerve C).δ 2 (nerveTriangle f g σ h₁ h₀) = nerveEdge f := by
  refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j
    all_goals first
      | (ext n x; exact absurd (SimplicialThickening.Path.le (x.obj 0)) (by decide))
      | (erw [eqToHom_refl, Category.comp_id]
         refine (comp_strictHomMap (triFunctor f) ?_ _).trans
          (strictHomMap_of_le (edgeFunctor f) _ _ ?_).symm <;> decide)

/-- The face `{1, 2}` of `nerveTriangle f g σ` is `𝟙 b`. -/
theorem nerveTriangle_δ_zero {a b : C} (f g : a ⟶ b)
    (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌) (h₁ h₀) :
    (SimplicialNerve C).δ 0 (nerveTriangle f g σ h₁ h₀) = nerveEdge (𝟙 b) := by
  refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j
    all_goals first
      | (ext n x; exact absurd (SimplicialThickening.Path.le (x.obj 0)) (by decide))
      | (erw [eqToHom_refl, Category.comp_id]
         refine (comp_strictHomMap (triFunctor f) ?_ _).trans
          (strictHomMap_of_le (edgeFunctor (𝟙 b)) _ _ ?_).symm <;> decide)

/-- The face `{0, 2}` of `nerveTriangle f g σ` is `g`. -/
theorem nerveTriangle_δ_one {a b : C} (f g : a ⟶ b)
    (σ : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋1⦌) (h₁ h₀) :
    (SimplicialNerve C).δ 1 (nerveTriangle f g σ h₁ h₀) = nerveEdge g := by
  refine EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_
  · obtain ⟨⟨i⟩⟩ := i
    fin_cases i <;> rfl
  · obtain ⟨⟨i⟩⟩ := i
    obtain ⟨⟨j⟩⟩ := j
    fin_cases i <;> fin_cases j
    all_goals first
      | (ext n x; exact absurd (SimplicialThickening.Path.le (x.obj 0)) (by decide))
      | (erw [eqToHom_refl, Category.comp_id]
         refine (comp_strictHomMap (triFunctor f) ?_ _).trans
          (strictHomMap_of_le (edgeFunctor g) _ _ ?_).symm <;> decide)
      | skip
    erw [eqToHom_refl, Category.comp_id]
    refine Eq.trans ?_ (strictHomMap_of_le (edgeFunctor g) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide)).symm
    ext n x
    refine passHom_app_of_not_mem g σ h₁ n _ fun k hk => ?_
    obtain ⟨⟨t⟩, -, ht⟩ := hk
    fin_cases t <;> revert ht <;> decide

/-- The path `{0, 1}` of the thickening of `[1]`. -/
def edgePath : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 2))) ⟶ ⟨⟨1⟩⟩ where
  I := Set.univ
  left := trivial
  right := trivial
  left_le k _ := Fin.zero_le k.down
  le_right k _ := Fin.le_last k.down

/-- `nerveEdge` is injective: distinct morphisms give distinct edges. -/
theorem nerveEdge_injective {a b : C} : Function.Injective (nerveEdge (a := a) (b := b)) := by
  intro f g h
  have e : (nerveEdge f).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = (nerveEdge g).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
    eq_of_heq (congr_arg_heq (fun F : (SimplicialNerve C) _⦋1⦌ => F.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) h)
  have e' := congr_arg (fun φ => eHomEquiv SSet (edgePath.{v}) ≫ φ) e
  simp only [nerveEdge, strictFunctor] at e'
  have e'' : toUnit _ ≫ eHomEquiv SSet f = toUnit _ ≫ eHomEquiv SSet g :=
    (comp_strictHomMap (edgeFunctor f) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩) (Fin.zero_le _)
      (eHomEquiv SSet edgePath)).symm.trans (e'.trans (comp_strictHomMap (edgeFunctor g)
        (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩) (Fin.zero_le _) (eHomEquiv SSet edgePath)))
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp, Category.id_comp] at e''
  exact (eHomEquiv SSet).injective e''

end SSet.ChaoticNerve.NerveTriangle

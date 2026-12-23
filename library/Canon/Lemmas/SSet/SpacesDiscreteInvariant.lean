import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.CategoryTheory.InfinityTwo.Basic

/-!
# Maps to discrete spaces as an invariant of the homotopy category of spaces

For a set `T`, sending a Kan complex `X` to the set of maps from `X` to the constant simplicial
set at `T` is a functor on the homotopy category of the coherent nerve of Kan complexes, so the
number of such maps tells non-equivalent vertices apart.
-/

universe u v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory Opposite

noncomputable section

namespace SSet

/-- A homotopy followed by a map into a constant simplicial set is constant: for an edge `φ` of
the mapping space `Map(X, Y)` and a map `h : Y ⟶ T` to the constant simplicial set at `T`, the
two ends of `φ` agree after `h`. -/
theorem comp_eq_of_sHom_edge {X Y : SSet.{u}} {T : Type u} (φ : (sHom X Y) _⦋1⦌)
    (h : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) :
    (homEquiv' X Y).symm ((sHom X Y).δ 1 φ) ≫ h =
      (homEquiv' X Y).symm ((sHom X Y).δ 0 φ) ≫ h := by
  have hz : ∀ {k : SimplexCategory} (f g : k ⟶ ⦋0⦌), f = g := fun f g => by
    ext i
    have h1 : ((f.toOrderHom i : Fin 1) : ℕ) < 1 := (f.toOrderHom i).isLt
    have h2 : ((g.toOrderHom i : Fin 1) : ℕ) < 1 := (g.toOrderHom i).isLt
    omega
  have key : ∀ {c d : SimplexCategoryᵒᵖ} (f : c ⟶ d) (a : op ⦋1⦌ ⟶ c) (x : X.obj c),
      h.app d (φ.app d (a ≫ f) (X.map f x)) = h.app c (φ.app c a x) := by
    intro c d f a x
    have e1 := ConcreteCategory.congr_hom (φ.naturality f a) x
    have e2 := NatTrans.naturality_apply h f (φ.app c a x)
    exact (congrArg (h.app d) e1).trans e2
  have val : ∀ (i : Fin 2) (m : SimplexCategoryᵒᵖ) (x : X.obj m),
      h.app m (φ.app m ((SimplexCategory.δ i).op ≫ (SimplexCategory.const m.unop ⦋0⦌ 0).op) x) =
        h.app (op ⦋1⦌) (φ.app (op ⦋1⦌) (𝟙 _)
          (X.map (SimplexCategory.σ 0).op
            (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x))) := by
    intro i m x
    let v : m ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ m.unop 0).op
    have k1 := key v ((SimplexCategory.δ i).op ≫ (SimplexCategory.const m.unop ⦋0⦌ 0).op) x
    have k2 := key (SimplexCategory.δ i).op (𝟙 _)
      (X.map (SimplexCategory.σ 0).op (X.map v x))
    rw [← k1, ← k2]
    have hc : (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ v = 𝟙 _ := by
      show (v.unop ≫ SimplexCategory.const m.unop ⦋0⦌ 0).op = (𝟙 ⦋0⦌).op
      rw [hz (v.unop ≫ _) (𝟙 _)]
    have ha : ((SimplexCategory.δ i).op ≫ (SimplexCategory.const m.unop ⦋0⦌ 0).op) ≫ v =
        𝟙 (op ⦋1⦌) ≫ (SimplexCategory.δ i).op := by
      rw [Category.assoc, hc, Category.comp_id, Category.id_comp]
    have hx : X.map (SimplexCategory.δ i).op (X.map (SimplexCategory.σ 0).op (X.map v x)) =
        X.map v x := by
      rw [← Functor.map_comp_apply, ← op_comp, hz (SimplexCategory.δ i ≫ _) (𝟙 _),
        op_id, Functor.map_id_apply]
    rw [ha, hx]
  ext m x
  exact (val 1 m x).trans (val 0 m x).symm

/-- For a simplicial functor `σ` from a simplicial thickening to `Kan` and paths `p ⊆ q` from `i`
to `j`, the maps `σ(p)`, `σ(q)` agree after any map into a constant simplicial set: the
inclusion `p ⊆ q` is an edge of the mapping space of the thickening, sent by `σ` to a homotopy. -/
theorem thickeningMap_comp_eq_of_le {J : Type} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} J))
      (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})))
    {i j : SimplicialThickening (ULift.{u} J)} {p q : i ⟶ j} (r : p ⟶ q) {T : Type u}
    (h : (σ.obj j).obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) :
    ((homEquiv' _ _).symm ((σ.map i j).app _ (homEquiv' i j p))).hom ≫ h =
      ((homEquiv' _ _).symm ((σ.map i j).app _ (homEquiv' i j q))).hom ≫ h := by
  let e : (nerve (i ⟶ j)) _⦋1⦌ := ComposableArrows.mk₁ r
  have h1 : (sHom (σ.obj i).obj (σ.obj j).obj).δ 1 ((σ.map i j).app _ e) =
      (σ.map i j).app _ (homEquiv' i j p) := by
    rw [SimplicialObject.δ, ← NatTrans.naturality_apply]
    congr 1
    exact ComposableArrows.ext₀ rfl
  have h0 : (sHom (σ.obj i).obj (σ.obj j).obj).δ 0 ((σ.map i j).app _ e) =
      (σ.map i j).app _ (homEquiv' i j q) := by
    rw [SimplicialObject.δ, ← NatTrans.naturality_apply]
    congr 1
    exact ComposableArrows.ext₀ rfl
  have := comp_eq_of_sHom_edge ((σ.map i j).app _ e) h
  rw [h1, h0] at this
  exact this

/-- A simplicial functor `σ` from a simplicial thickening to `Kan` sends the composite path
`p ≫ q` to the composite of the maps `σ(p)` and `σ(q)`. -/
theorem thickeningMap_comp {J : Type} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} J))
      (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})))
    {i j k : SimplicialThickening (ULift.{u} J)} (p : i ⟶ j) (q : j ⟶ k) :
    (homEquiv' _ _).symm ((σ.map i k).app _ (homEquiv' i k (p ≫ q))) =
      (homEquiv' _ _).symm ((σ.map i j).app _ (homEquiv' i j p)) ≫
        (homEquiv' _ _).symm ((σ.map j k).app _ (homEquiv' j k q)) := by
  have hc := congrArg (fun g => g.app (op ⦋0⦌) (homEquiv' i j p, homEquiv' j k q))
    (σ.map_comp i j k)
  have he : (eComp SSet.{u} i j k).app (op ⦋0⦌) (homEquiv' i j p, homEquiv' j k q) =
      homEquiv' i k (p ≫ q) := ComposableArrows.ext₀ rfl
  simp only [NatTrans.comp_app] at hc
  change (σ.map i k).app _ ((eComp SSet.{u} i j k).app _ _) = _ at hc
  rw [he] at hc
  rw [hc]
  ext m x
  rfl

/-- The edges of a `2`-simplex `σ` of `S` compose up to homotopy: after any map into a constant
simplicial set, the composite of the maps of the edges `0 → 1` and `1 → 2` is the map of the
edge `0 → 2`. -/
theorem kanComplexNerve.edgeMap_comp_eq_of_discrete (σ : infinityCategoryOfSpaces.{u} _⦋2⦌)
    {T : Type u}
    (h : (σ.obj ⟨⟨2⟩⟩).obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) :
    kanComplexNerve.edgeMap (infinityCategoryOfSpaces.{u}.δ 2 σ) ≫
        kanComplexNerve.edgeMap (infinityCategoryOfSpaces.{u}.δ 0 σ) ≫ h =
      kanComplexNerve.edgeMap (infinityCategoryOfSpaces.{u}.δ 1 σ) ≫ h := by
  let P : ∀ (k : Fin 3), (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩ :=
    fun _ =>
    { I := Set.univ
      left := trivial
      right := trivial
      left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
      le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }
  let Q : ∀ (k : Fin 3), _ := fun k => (SimplicialThickening.functorMap
    (SimplexCategory.δ k).toOrderHom.uliftMap ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj (P k)
  have r : Q 1 ⟶ Q 2 ≫ Q 0 := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro _ ⟨a, -, rfl⟩
    rcases a with ⟨a⟩
    fin_cases a
    · exact Or.inl ⟨⟨0⟩, trivial, rfl⟩
    · exact Or.inr ⟨⟨1⟩, trivial, rfl⟩
  have hle := thickeningMap_comp_eq_of_le σ r h
  have hc := congrArg (fun g => g.hom ≫ h) (thickeningMap_comp σ (Q 2) (Q 0))
  exact (Category.assoc _ _ _).symm.trans (hc.symm.trans hle.symm)

/-- The map of Kan complexes of a degenerate edge of `S` is the identity. -/
theorem kanComplexNerve.edgeMap_σ_zero (x : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    kanComplexNerve.edgeMap (infinityCategoryOfSpaces.{u}.σ 0 x) = 𝟙 (x.obj ⟨⟨0⟩⟩).obj := by
  let U : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩ :=
    { I := Set.univ
      left := trivial
      right := trivial
      left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
      le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }
  have hp : (SimplicialThickening.functorMap (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj U = 𝟙 _ := by
    ext t
    constructor
    · rintro ⟨a, -, rfl⟩
      exact Subsingleton.elim (α := ULift (Fin 1)) _ _
    · intro _
      exact ⟨⟨0⟩, trivial, Subsingleton.elim (α := ULift (Fin 1)) _ _⟩
  have h1 : homEquiv' (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩ (𝟙 _) =
      (eId SSet.{u} _).app (op ⦋0⦌) PUnit.unit := ComposableArrows.ext₀ rfl
  have hid := congrArg (fun g => g.app (op ⦋0⦌) PUnit.unit) (x.map_id ⟨⟨0⟩⟩)
  have h2 : (eId SSet.{u} (x.obj ⟨⟨0⟩⟩)).app (op ⦋0⦌) PUnit.unit =
      homEquiv' _ _ (𝟙 (x.obj ⟨⟨0⟩⟩)) := by
    rw [homEquiv', Equiv.trans_apply, eHomEquiv_id]
    rfl
  show ((homEquiv' _ _).symm ((x.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app _ (homEquiv' _ _
      ((SimplicialThickening.functorMap (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj U)))).hom = 𝟙 (x.obj ⟨⟨0⟩⟩).obj
  rw [hp]
  refine (congrArg (fun v => ((homEquiv' (x.obj ⟨⟨0⟩⟩) (x.obj ⟨⟨0⟩⟩)).symm
    ((x.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app _ v)).hom) h1).trans ?_
  refine (congrArg (fun v => ((homEquiv' (x.obj ⟨⟨0⟩⟩) (x.obj ⟨⟨0⟩⟩)).symm v).hom) hid).trans ?_
  rw [h2, Equiv.symm_apply_apply]
  rfl

/-- The map of Kan complexes `X ⟶ Y` of an edge `e` from `x` to `y` of the `2`-truncation of `S`,
`X`, `Y` the Kan complexes of `x`, `y`: `kanComplexNerve.edgeMap` of the underlying `1`-simplex,
between the Kan complexes of its ends. -/
def kanComplexNerve.truncEdgeMap {x y : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (e : Truncated.Edge (X := (truncation 2).obj infinityCategoryOfSpaces.{u}) x y) :
    (x.obj ⟨⟨0⟩⟩).obj ⟶ (y.obj ⟨⟨0⟩⟩).obj :=
  eqToHom (congrArg (fun v : infinityCategoryOfSpaces.{u} _⦋0⦌ => (v.obj ⟨⟨0⟩⟩).obj)
      e.src_eq.symm) ≫
    kanComplexNerve.edgeMap e.edge ≫
    eqToHom (congrArg (fun v : infinityCategoryOfSpaces.{u} _⦋0⦌ => (v.obj ⟨⟨0⟩⟩).obj) e.tgt_eq)

/-- The identity edge of a vertex of `S` has the identity map. -/
theorem kanComplexNerve.truncEdgeMap_id (x : infinityCategoryOfSpaces.{u} _⦋0⦌) :
    kanComplexNerve.truncEdgeMap
        (Truncated.Edge.id (X := (truncation 2).obj infinityCategoryOfSpaces.{u}) x) =
      𝟙 _ := by
  unfold kanComplexNerve.truncEdgeMap
  rw [eqToHom_comp_iff]
  exact (kanComplexNerve.edgeMap_σ_zero x).trans rfl

/-- For edges `e₀₁`, `e₁₂`, `e₀₂` of `S` that bound a `2`-simplex, the composite of the maps of
`e₀₁` and `e₁₂` agrees with the map of `e₀₂` after any map into a constant simplicial set. -/
theorem kanComplexNerve.truncEdgeMap_comp {x₀ x₁ x₂ : infinityCategoryOfSpaces.{u} _⦋0⦌}
    {e₀₁ : Truncated.Edge (X := (truncation 2).obj infinityCategoryOfSpaces.{u}) x₀ x₁}
    {e₁₂ : Truncated.Edge (X := (truncation 2).obj infinityCategoryOfSpaces.{u}) x₁ x₂}
    {e₀₂ : Truncated.Edge (X := (truncation 2).obj infinityCategoryOfSpaces.{u}) x₀ x₂}
    (h : Truncated.Edge.CompStruct e₀₁ e₁₂ e₀₂) {T : Type u}
    (g : (x₂.obj ⟨⟨0⟩⟩).obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) :
    kanComplexNerve.truncEdgeMap e₀₁ ≫ kanComplexNerve.truncEdgeMap e₁₂ ≫ g =
      kanComplexNerve.truncEdgeMap e₀₂ ≫ g := by
  obtain ⟨σ, d₂, d₀, d₁⟩ := h
  obtain ⟨s₀₁, h₀₁s, h₀₁t⟩ := e₀₁
  obtain ⟨s₁₂, h₁₂s, h₁₂t⟩ := e₁₂
  obtain ⟨s₀₂, h₀₂s, h₀₂t⟩ := e₀₂
  subst d₂ d₀ d₁ h₀₁s h₀₁t h₁₂t
  have key := kanComplexNerve.edgeMap_comp_eq_of_discrete σ g
  unfold kanComplexNerve.truncEdgeMap
  simp only [Category.assoc]
  exact key

/-- Maps into the constant simplicial set at `T` as a functor on the homotopy category of `S`:
a vertex (a Kan complex `X`) goes to `Hom(X, T)`, an edge `X ⟶ Y` to precomposition
`Hom(Y, T) ⟶ Hom(X, T)`. -/
def kanComplexNerve.homToDiscrete (T : Type u) :
    ((truncation 2).obj infinityCategoryOfSpaces.{u}).HomotopyCategory ⥤ (Type u)ᵒᵖ :=
  Truncated.HomotopyCategory.lift
    (fun x => op ((x.obj ⟨⟨0⟩⟩).obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T))
    (fun e => (TypeCat.ofHom fun g => kanComplexNerve.truncEdgeMap e ≫ g).op)
    (fun x => by
      apply Quiver.Hom.unop_inj
      ext g : 3
      exact (congrArg (· ≫ g) (kanComplexNerve.truncEdgeMap_id x)).trans (Category.id_comp g))
    (fun h => by
      apply Quiver.Hom.unop_inj
      ext g : 3
      exact kanComplexNerve.truncEdgeMap_comp h g)

/-- On the class of an edge `e`, `kanComplexNerve.homToDiscrete T` is precomposition with the map
of Kan complexes of `e`. -/
theorem kanComplexNerve.homToDiscrete_map_homMk (T : Type u)
    {x y : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (e : Truncated.Edge (X := (truncation 2).obj infinityCategoryOfSpaces.{u}) x y) :
    (kanComplexNerve.homToDiscrete T).map (Truncated.HomotopyCategory.homMk e) =
      (TypeCat.ofHom fun g => kanComplexNerve.truncEdgeMap e ≫ g).op :=
  Category.id_comp _

/-- Isomorphic vertices of the homotopy category of `S` have equivalent sets of maps into the
constant simplicial set at `T`. -/
theorem kanComplexNerve.nonempty_equiv_of_vertexIso {v w : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (hvw : VertexIso infinityCategoryOfSpaces.{u} v w) (T : Type u) :
    Nonempty (((w.obj ⟨⟨0⟩⟩).obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) ≃
      ((v.obj ⟨⟨0⟩⟩).obj ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)) :=
  hvw.elim fun i => ⟨((kanComplexNerve.homToDiscrete T).mapIso i).unop.toEquiv⟩

end SSet

/-
The Segal condition for the nerve of a bicategory.
-/
import Canon.Lemmas.StatementNotions.Tricategory.NerveImage
import Canon.Lemmas.StatementNotions.Trifunctor.Segal
import Mathlib.CategoryTheory.Bicategory.Coherence

/-!
# The Segal condition for the nerve of a bicategory

A simplex of the nerve of a bicategory is determined by its successive edges, which are any
composable 1-morphisms, and a morphism of simplices by its values on these edges.

* `StatementNotions.NerveSimplex.isSegalDiagram_bicategoryNerve`: the nerve of a bicategory satisfies
  the Segal condition.
-/

universe w v u

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie

namespace StatementNotions.NerveSimplex

variable {A : Type u} [Bicategory.{w, v} A] {n : ℕ} {v : Fin (n + 1) → A} {x y : NerveSimplex v}

/-- Morphisms of simplices are equal if they are so on the successive edges. -/
theorem hom_ext_succ {f g : x ⟶ y} (h : ∀ t : Fin n,
    f.app (Fin.castSucc_le_succ t) = g.app (Fin.castSucc_le_succ t)) : f = g := by
  refine Hom.ext ?_
  funext i j ij
  induction j using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 ij
    exact (app_self f 0).trans (app_self g 0).symm
  | succ t ih =>
    rcases ij.eq_or_lt with rfl | h'
    · exact (app_self f _).trans (app_self g _).symm
    · have h' : i ≤ t.castSucc := Fin.le_castSucc_iff.2 h'
      refine (cancel_epi (x.mapComp h' (Fin.castSucc_le_succ t)).hom).1 ?_
      rw [f.mapComp, g.mapComp, ih, h]

/-- Comparisons of composites are natural in the composites of three 1-morphisms. -/
theorem comparison_step {a b c d : A} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    {fg fg' : a ⟶ c} {gh gh' : b ⟶ d} {k k' : a ⟶ d} {X₁ : f ≫ g ≅ fg} {X₂ : fg ≫ h ≅ k}
    {X₃ : g ≫ h ≅ gh} {X₄ : f ≫ gh ≅ k} {Y₁ : f' ≫ g' ≅ fg'} {Y₂ : fg' ≫ h' ≅ k'}
    {Y₃ : g' ≫ h' ≅ gh'} {Y₄ : f' ≫ gh' ≅ k'}
    (hx : (α_ f g h).hom ≫ f ◁ X₃.hom ≫ X₄.hom = X₁.hom ▷ h ≫ X₂.hom)
    (hy : (α_ f' g' h').hom ≫ f' ◁ Y₃.hom ≫ Y₄.hom = Y₁.hom ▷ h' ≫ Y₂.hom)
    {α : f ⟶ f'} {β : g ⟶ g'} {γ : h ⟶ h'} {αβ : fg ⟶ fg'} {βγ : gh ⟶ gh'} {δ : k ⟶ k'}
    (h₁ : X₁.hom ≫ αβ = (α ▷ g ≫ f' ◁ β) ≫ Y₁.hom) (h₂ : X₂.hom ≫ δ = (αβ ▷ h ≫ fg' ◁ γ) ≫ Y₂.hom)
    (h₃ : X₃.hom ≫ βγ = (β ▷ h ≫ g' ◁ γ) ≫ Y₃.hom) :
    X₄.hom ≫ δ = (α ▷ gh ≫ f' ◁ βγ) ≫ Y₄.hom := by
  rw [← cancel_epi (f ◁ X₃.hom), ← cancel_epi (α_ f g h).hom]
  have e₁ : (α_ f g h).hom ≫ f ◁ X₃.hom ≫ X₄.hom ≫ δ =
      ((α ▷ g ≫ f' ◁ β) ≫ Y₁.hom) ▷ h ≫ fg' ◁ γ ≫ Y₂.hom := by
    rw [← h₁, reassoc_of% hx, h₂]
    simp
  have e₂ : f' ◁ Y₃.hom ≫ Y₄.hom = (α_ f' g' h').inv ≫ Y₁.hom ▷ h' ≫ Y₂.hom := by
    rw [← hy, Iso.inv_hom_id_assoc]
  have e₃ : (α_ f g h).hom ≫ f ◁ X₃.hom ≫ (α ▷ gh ≫ f' ◁ βγ) ≫ Y₄.hom =
      (α_ f g h).hom ≫ α ▷ (g ≫ h) ≫ f' ◁ ((β ▷ h ≫ g' ◁ γ) ≫ Y₃.hom) ≫ Y₄.hom := by
    rw [← h₃]
    simp [whisker_exchange_assoc]
  have e₄ : Y₁.hom ▷ h ≫ fg' ◁ γ =
      (α_ f' g' h).hom ≫ f' ◁ g' ◁ γ ≫ (α_ f' g' h').inv ≫ Y₁.hom ▷ h' := by
    rw [← whisker_exchange]
    simp
  rw [e₁, e₃]
  simp [e₂, reassoc_of% e₄]

section Full

variable (φ : ∀ t : Fin n, x.map (Fin.castSucc_le_succ t) ⟶ y.map (Fin.castSucc_le_succ t))

/-- The 2-morphism on an edge with equal ends. -/
def onEqual {i j : Fin (n + 1)} (ij : i ≤ j) (h : i = j) : x.map ij ⟶ y.map ij := by
  subst h
  exact (x.mapId i).hom ≫ (y.mapId i).inv

/-- The 2-morphism on an edge that belongs to given ones on the successive edges. -/
def onEdge (j : Fin (n + 1)) : ∀ {i : Fin (n + 1)} (ij : i ≤ j), x.map ij ⟶ y.map ij :=
  Fin.induction (motive := fun j => ∀ {i : Fin (n + 1)} (ij : i ≤ j), x.map ij ⟶ y.map ij)
    (fun ij => onEqual ij (Fin.le_zero_iff.1 ij))
    (fun t ih i ij => if h : i ≤ t.castSucc then
        (x.mapComp h (Fin.castSucc_le_succ t)).inv ≫
          (ih h ▷ x.map (Fin.castSucc_le_succ t) ≫ y.map h ◁ φ t) ≫
            (y.mapComp h (Fin.castSucc_le_succ t)).hom
      else onEqual ij (le_antisymm ij (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h)))) j

theorem onEdge_self (i : Fin (n + 1)) :
    onEdge φ i (le_refl i) = (x.mapId i).hom ≫ (y.mapId i).inv := by
  induction i using Fin.cases with
  | zero => rfl
  | succ t => exact dif_neg (not_le.2 t.castSucc_lt_succ)

theorem onEdge_succ {i : Fin (n + 1)} (t : Fin n) (h : i ≤ t.castSucc) :
    (x.mapComp h (Fin.castSucc_le_succ t)).hom ≫
        onEdge φ t.succ (h.trans (Fin.castSucc_le_succ t)) =
      (onEdge φ t.castSucc h ▷ x.map (Fin.castSucc_le_succ t) ≫ y.map h ◁ φ t) ≫
        (y.mapComp h (Fin.castSucc_le_succ t)).hom := by
  rw [← Iso.eq_inv_comp]
  exact dif_pos h

theorem onEdge_mapComp (k : Fin (n + 1)) {i j : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (x.mapComp ij jk).hom ≫ onEdge φ k (ij.trans jk) =
      (onEdge φ j ij ▷ x.map jk ≫ y.map ij ◁ onEdge φ k jk) ≫ (y.mapComp ij jk).hom := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 jk
    obtain rfl := Fin.le_zero_iff.1 ij
    rw [onEdge_self]
    exact id_naturality _ _
  | succ t ih =>
    rcases jk.eq_or_lt with rfl | h
    · rw [onEdge_self]
      exact naturality_id _ _
    · have h : j ≤ t.castSucc := Fin.le_castSucc_iff.2 h
      exact comparison_step (x.assoc ij h (Fin.castSucc_le_succ t))
        (y.assoc ij h (Fin.castSucc_le_succ t)) (ih h) (onEdge_succ φ t (ij.trans h))
        (onEdge_succ φ t h)

theorem onEdge_castSucc_succ (t : Fin n) : onEdge φ t.succ (Fin.castSucc_le_succ t) = φ t := by
  refine (cancel_epi (x.mapComp (le_refl t.castSucc) (Fin.castSucc_le_succ t)).hom).1 ?_
  refine (onEdge_succ φ t (le_refl _)).trans ?_
  rw [onEdge_self]
  exact (id_naturality _ _).symm

/-- The morphism of simplices with given values on the successive edges. -/
def ofEdges : x ⟶ y where
  app ij := onEdge φ _ ij
  mapId i := by simp [onEdge_self]
  mapComp ij jk := onEdge_mapComp φ _ ij jk

end Full

variable (v) in
/-- The successive edges of simplices. -/
def edges : NerveSimplex v ⥤ ∀ t : Fin n, (v t.castSucc ⟶ v t.succ) :=
  Functor.pi' fun t => edge v (Fin.castSucc_le_succ t)

/-- The vertices of a simplex, with an arrow from each to the next. -/
def Vertices (n : ℕ) : Type := Fin (n + 1)

instance : Quiver (Vertices n) where
  Hom i j := { t : Fin n // t.castSucc = i ∧ t.succ = j }

theorem le_of_path {i j : Vertices n} (p : Quiver.Path i j) : LE.le (α := Fin (n + 1)) i j := by
  induction p with
  | nil => exact le_refl _
  | cons _ e ih =>
    obtain ⟨t, rfl, rfl⟩ := e
    exact ih.trans (Fin.castSucc_le_succ t)

theorem isEmpty_of_path {i j : Vertices n} (p : Quiver.Path i j) (e : j ⟶ i) : False := by
  obtain ⟨t, rfl, rfl⟩ := e
  exact absurd (le_of_path p) (not_le.2 t.castSucc_lt_succ)

theorem subsingleton_path {i j : Vertices n} : Subsingleton (Quiver.Path i j) where
  allEq p := by
    induction p with
    | nil =>
      intro q
      cases q with
      | nil => rfl
      | cons q e => exact (isEmpty_of_path q e).elim
    | cons p e ih =>
      intro q
      cases q with
      | nil => exact (isEmpty_of_path p e).elim
      | cons q e' =>
        obtain ⟨t, rfl, rfl⟩ := e
        obtain ⟨t', rfl, h⟩ := e'
        obtain rfl := Fin.succ_injective _ h
        rw [ih q]

theorem nonempty_path (j : Fin (n + 1)) {i : Fin (n + 1)} (ij : i ≤ j) :
    Nonempty (Quiver.Path (V := Vertices n) i j) := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 ij
    exact ⟨.nil⟩
  | succ t ih =>
    rcases ij.eq_or_lt with rfl | h
    · exact ⟨.nil⟩
    · obtain ⟨p⟩ := ih (Fin.le_castSucc_iff.2 h)
      exact ⟨p.cons ⟨t, rfl, rfl⟩⟩

instance (i j : LocallyDiscrete (Paths (Vertices n))) : Subsingleton (i ⟶ j) :=
  ⟨fun _ _ => Discrete.ext ((subsingleton_path (n := n)).elim _ _)⟩

/-- The simplex of all vertices, in the category of paths. -/
def ofPaths (n : ℕ) :
    NerveSimplex fun i : Fin (n + 1) => (⟨i⟩ : LocallyDiscrete (Paths (Vertices n))) where
  map ij := ⟨(nonempty_path _ ij).some⟩
  mapId _ := eqToIso (Subsingleton.elim _ _)
  mapComp _ _ := eqToIso (Subsingleton.elim _ _)
  assoc _ _ _ := Subsingleton.elim _ _
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _

/-- Any composable 1-morphisms are the successive edges of a simplex. -/
theorem exists_edges_iso (f : ∀ t : Fin n, v t.castSucc ⟶ v t.succ) :
    ∃ x : NerveSimplex v, Nonempty ((edges v).obj x ≅ f) := by
  let F : Vertices n ⥤q A :=
    { obj := v
      map := fun {i j} e => by
        obtain ⟨t, rfl, rfl⟩ := e
        exact f t }
  let Φ := (FreeBicategory.inclusion (Vertices n)).comp (FreeBicategory.lift F)
  refine ⟨(ofPaths n).image Φ, ⟨Pi.isoMk fun t => ?_⟩⟩
  have h : (ofPaths n).map (Fin.castSucc_le_succ t) = ⟨Quiver.Path.nil.cons ⟨t, rfl, rfl⟩⟩ :=
    Subsingleton.elim _ _
  exact eqToIso (congrArg Φ.map h) ≪≫ λ_ (f t)

instance : (edges v).IsEquivalence where
  faithful := ⟨fun h => hom_ext_succ (congrFun h)⟩
  full := ⟨fun φ => ⟨ofEdges φ, funext fun t => onEdge_castSucc_succ φ t⟩⟩
  essSurj := ⟨exists_edges_iso⟩

theorem restrict_comp_edge {m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {v' : Fin (m + 1) → A}
    (h : v ∘ θ = v') {i j : Fin (m + 1)} (ij : i ≤ j) :
    restrict θ h ⋙ edge v' ij ≍ edge v (θ.monotone ij) := by
  subst h
  rfl

/-- The nerve of a bicategory satisfies the Segal condition. -/
theorem isSegalDiagram_bicategoryNerve : IsSegalDiagram (bicategoryNerve A) := by
  intro s
  let G (t : Fin s.len) : NerveSimplex ![s.vert t.castSucc, s.vert t.succ] ⥤
      (s.vert t.castSucc ⟶ s.vert t.succ) :=
    edge ![s.vert t.castSucc, s.vert t.succ] (i := 0) (j := 1) (Fin.zero_le 1)
  have (t : Fin s.len) : (G t).IsEquivalence :=
    inferInstanceAs (edge ![s.vert t.castSucc, s.vert t.succ] _).IsEquivalence
  have h : spine (bicategoryNerve A) s ⋙ Functor.pi G = edges s.vert :=
    congrArg Functor.pi' (funext fun t => eq_of_heq (restrict_comp_edge
      (s.spineEdge t).1.toOrderHom (funext (s.spineEdge t).2) (i := 0) (j := 1) (Fin.zero_le 1)))
  have h₁ : (edges s.vert).IsEquivalence := inferInstance
  exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (spine (bicategoryNerve A) s)
    (Functor.pi G) (Equivalence.pi fun t => (G t).asEquivalence).isEquivalence_functor (h ▸ h₁)

end StatementNotions.NerveSimplex

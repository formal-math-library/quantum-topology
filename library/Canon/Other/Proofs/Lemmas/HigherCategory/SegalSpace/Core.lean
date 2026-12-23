import Canon.Other.Proofs.HigherCategory.SegalSpace.Core
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClosedComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Collapse
import Mathlib.Order.Interval.Finset.Fin

/-!
# The core of a complete n-uple Segal space

In a multi-simplicial space which is a complete Segal space in every direction, collapsing some
coordinates onto their first vertices is homotopic to the identity on the components which it
fixes. The components which stay fixed after every restriction to a vanishing index, collapsing
the later indices, form a complete n-fold Segal space through which every map from an n-fold
Segal space factors.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra MonoidalCategory
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- Two points of a union of components in one component of the whole are in one component of
the union. -/
theorem injective_mapπ₀_componentsSubcomplex_ι {X : SSet.{u}} (S : Set (SSet.π₀ X)) :
    Function.Injective (SSet.mapπ₀ (componentsSubcomplex X S).ι) := by
  classical
  have hv : ∀ x : X _⦋0⦌, SSet.π₀.mk x ∈ S → ∀ i,
      SSet.π₀.mk (X.map (SimplexCategory.const ⦋0⦌ (op (⦋0⦌ : SimplexCategory)).unop i).op x) ∈ S :=
    fun x hx i ↦ by
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ _ i) (𝟙 ⦋0⦌), op_id, X.map_id]
      exact hx
  let f : X _⦋0⦌ → Option (SSet.π₀ (componentsSubcomplex X S : SSet)) := fun x ↦
    if h : SSet.π₀.mk x ∈ S then some (SSet.π₀.mk ⟨x, hv x h⟩) else none
  let r : SSet.π₀ X → Option (SSet.π₀ (componentsSubcomplex X S : SSet)) :=
    SSet.π₀.lift f fun x₀ x₁ e ↦ by
      have h := SSet.π₀.sound e
      by_cases h₀ : SSet.π₀.mk x₀ ∈ S
      · have h₁ : SSet.π₀.mk x₁ ∈ S := h ▸ h₀
        have he : ∀ i, SSet.π₀.mk
            (X.map (SimplexCategory.const ⦋0⦌ (op (⦋1⦌ : SimplexCategory)).unop i).op e.edge) ∈
              S := fun i ↦ by
          have e₀ := (congrArg SSet.π₀.mk e.src_eq.symm).trans
            (π₀_mk_vertex e.edge (SimplexCategory.δ 1))
          rw [π₀_mk_vertex e.edge (SimplexCategory.const ⦋0⦌ _ i), ← e₀]
          exact h₀
        simp only [f, dif_pos h₀, dif_pos h₁]
        exact congrArg some
          (SSet.π₀.sound (SSet.Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)))
      · simp only [f, dif_neg h₀, dif_neg fun h₁ ↦ h₀ (h.symm ▸ h₁)]
  have hr : ∀ c, r (SSet.mapπ₀ (componentsSubcomplex X S).ι c) = some c := fun c ↦
    c.rec fun x ↦ dif_pos (π₀_mk_mem_of_componentsSubcomplex S x)
  exact fun c d e ↦ Option.some.inj ((hr c).symm.trans ((congrArg r e).trans (hr d)))

namespace MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ}

/-- The coordinates in a finite set sent to their first vertices. -/
def collapseAt (S : Finset (Fin n)) (k : MultiSimplex n) : k ⟶ k := fun j ↦
  if j ∈ S then SimplexCategory.const (k j) (k j) 0 else 𝟙 (k j)

/-- Collapsing no coordinate is the identity. -/
theorem collapseAt_empty (k : MultiSimplex n) : collapseAt ∅ k = 𝟙 k := by
  funext j
  exact if_neg (Finset.notMem_empty j)

/-- Collapsing two sets of coordinates in turn collapses their union. -/
theorem collapseAt_comp (S S' : Finset (Fin n)) (k : MultiSimplex n) :
    collapseAt S k ≫ collapseAt S' k = collapseAt (S ∪ S') k := by
  funext j
  change collapseAt S k j ≫ collapseAt S' k j = _
  by_cases h : j ∈ S <;> by_cases h' : j ∈ S' <;> simp [collapseAt, h, h']

/-- After a collapse a map only depends on its values at collapsed points. -/
theorem collapseAt_comp_comp {k' k : MultiSimplex n} (S : Finset (Fin n)) (θ : k' ⟶ k) :
    collapseAt S k' ≫ θ ≫ collapseAt S k = θ ≫ collapseAt S k := by
  funext j
  change collapseAt S k' j ≫ θ j ≫ collapseAt S k j = θ j ≫ collapseAt S k j
  by_cases h : j ∈ S <;> simp [collapseAt, h]
  rfl

/-- A map which fixes the first vertices of the collapsed coordinates commutes with collapsing. -/
theorem collapseAt_naturality {k' k : MultiSimplex n} (S : Finset (Fin n)) (θ : k' ⟶ k)
    (h : ∀ j ∈ S, SimplexCategory.Hom.toOrderHom (θ j) 0 = 0) :
    collapseAt S k' ≫ θ = θ ≫ collapseAt S k := by
  funext j
  change collapseAt S k' j ≫ θ j = θ j ≫ collapseAt S k j
  by_cases hj : j ∈ S
  · simp [collapseAt, hj, h j hj]
    rfl
  · simp [collapseAt, hj]

/-- Collapsing above an index factors through setting the indices there to zero. -/
theorem collapseAt_Ioi (i : Fin n) (k : MultiSimplex n) :
    collapseAt (Finset.Ioi i) k = toZeroAbove i k ≫ fromZeroAbove i k := by
  funext j
  change _ = toZeroAbove i k j ≫ fromZeroAbove i k j
  rw [toZeroAbove, fromZeroAbove]
  by_cases h : i < j
  · rw [collapseAt, if_pos (Finset.mem_Ioi.2 h), dif_pos h, dif_pos h]
    simp
  · rw [collapseAt, if_neg (mt Finset.mem_Ioi.1 h), dif_neg h, dif_neg h]
    exact (eqToHom_refl _ rfl).symm.trans (eqToHom_trans _ _).symm

/-- In a direction, collapsing that coordinate is the first vertex. -/
theorem collapseAt_singleton_directionFunctor (i : Fin n) (k : MultiSimplex n)
    (a : SimplexCategory) :
    collapseAt {i} ((directionFunctor i k).obj a) =
      (directionFunctor i k).map (SimplexCategory.const a a 0) := by
  have key : ∀ {a b : SimplexCategory} (e : b = a),
      eqToHom e ≫ SimplexCategory.const a a 0 ≫ eqToHom e.symm = SimplexCategory.const b b 0 := by
    rintro a b rfl
    simp
  funext j
  by_cases h : j = i
  · subst h
    rw [collapseAt, if_pos (Finset.mem_singleton_self j), directionFunctor_map_self, key]
  · rw [collapseAt, if_neg (mt Finset.mem_singleton.1 h),
      directionFunctor_map_of_ne h, eqToHom_trans]
    rfl

/-- The maps of a direction fix first vertices in the other coordinates. -/
theorem directionFunctor_map_zero {i j : Fin n} (h : j ≠ i) (k : MultiSimplex n)
    {a b : SimplexCategory} (φ : a ⟶ b) :
    SimplexCategory.Hom.toOrderHom ((directionFunctor i k).map φ j) 0 = 0 := by
  rw [directionFunctor_map_of_ne h, eqToHom_trans]
  have key : ∀ {a b : SimplexCategory} (e : a = b),
      SimplexCategory.Hom.toOrderHom (eqToHom e) 0 = 0 := by
    rintro a b rfl
    rfl
  exact key _

variable (U : MultiSimplicialSpace.{u} n)

/-- The components fixed by collapsing some coordinates. -/
def collapseFixed (S : Finset (Fin n)) (k : MultiSimplex n) : Set (SSet.π₀ (U.obj (op k))) :=
  {c | SSet.mapπ₀ (U.map (collapseAt S k).op) c = c}

/-- Restriction of a restriction of components is restriction along the composite. -/
theorem mapπ₀_map_map {a b c : MultiSimplex n} (θ : a ⟶ b) (η : b ⟶ c)
    (x : SSet.π₀ (U.obj (op c))) :
    SSet.mapπ₀ (U.map θ.op) (SSet.mapπ₀ (U.map η.op) x) = SSet.mapπ₀ (U.map (θ ≫ η).op) x := by
  rw [← SSet.mapπ₀_comp_apply, ← U.map_comp, ← op_comp]

/-- Restriction preserves the components fixed by a collapse. -/
theorem mapπ₀_mem_collapseFixed {S : Finset (Fin n)} {k' k : MultiSimplex n} (θ : k' ⟶ k)
    {c : SSet.π₀ (U.obj (op k))} (hc : c ∈ U.collapseFixed S k) :
    SSet.mapπ₀ (U.map θ.op) c ∈ U.collapseFixed S k' := by
  have hc' : SSet.mapπ₀ (U.map (collapseAt S k).op) c = c := hc
  change SSet.mapπ₀ _ _ = _
  conv_lhs => rw [← hc', mapπ₀_map_map, mapπ₀_map_map, Category.assoc, collapseAt_comp_comp,
    ← mapπ₀_map_map, hc']

/-- A component fixed by a collapse is fixed by collapsing fewer coordinates. -/
theorem collapseFixed_anti {S S' : Finset (Fin n)} (h : S' ⊆ S) (k : MultiSimplex n) :
    U.collapseFixed S k ⊆ U.collapseFixed S' k := fun c (hc : SSet.mapπ₀ _ c = c) ↦ by
  change SSet.mapπ₀ _ c = c
  conv_lhs => rw [← hc, mapπ₀_map_map, collapseAt_comp, Finset.union_eq_right.2 h]
  exact hc

/-- A component fixed by two collapses is fixed by their composite. -/
theorem collapseFixed_union {S S' : Finset (Fin n)} {k : MultiSimplex n}
    {c : SSet.π₀ (U.obj (op k))} (h : c ∈ U.collapseFixed S k) (h' : c ∈ U.collapseFixed S' k) :
    c ∈ U.collapseFixed (S ∪ S') k := by
  change SSet.mapπ₀ _ _ = _ at h h' ⊢
  rw [← collapseAt_comp, ← mapπ₀_map_map, h', h]

variable {U}

section Complete

variable (hC : ∀ i k, (U.direction i k).IsCompleteSegalSpace)

include hC

/-- In a complete direction a collapse is homotopic to the identity on the components it
fixes. -/
theorem isHomotopic_collapse_singleton (i : Fin n) (k : MultiSimplex n) {T : SSet.{u}}
    (u : T ⟶ U.obj (op k)) (hu : ∀ x, SSet.π₀.mk (u.app (op ⦋0⦌) x) ∈ U.collapseFixed {i} k) :
    IsHomotopic u (u ≫ U.map (collapseAt {i} k).op) := by
  let P : MultiSimplex n → Prop := fun b ↦ ∀ {T : SSet.{u}} (u : T ⟶ U.obj (op b)),
    (∀ x, SSet.π₀.mk (u.app (op ⦋0⦌) x) ∈ U.collapseFixed {i} b) →
      IsHomotopic u (u ≫ U.map (collapseAt {i} b).op)
  suffices key : ∀ a, P ((directionFunctor i k).obj a) by
    have e : (directionFunctor i k).obj (k i) = k := funext fun j ↦ by
      by_cases h : j = i
      · subst h
        exact directionFunctor_obj_self _
      · exact directionFunctor_obj_of_ne h _
    exact (e ▸ key (k i) : P k) u hu
  intro a T u hu
  have e : U.map (collapseAt {i} ((directionFunctor i k).obj a)).op =
      (U.direction i k).map (SimplexCategory.const a a 0).op :=
    congrArg (fun φ ↦ U.map (Quiver.Hom.op φ)) (collapseAt_singleton_directionFunctor i k a)
  exact ((hC i k).isHomotopic_map_const_zero a u fun x ↦
    (congrArg (fun φ ↦ SSet.mapπ₀ φ _) e).symm.trans (hu x)).trans
      (IsHomotopic.of_eq (congrArg (u ≫ ·) e.symm))

/-- A collapse is homotopic to the identity on the components it fixes. -/
theorem isHomotopic_collapse (S : Finset (Fin n)) (k : MultiSimplex n) {T : SSet.{u}}
    (u : T ⟶ U.obj (op k)) (hu : ∀ x, SSet.π₀.mk (u.app (op ⦋0⦌) x) ∈ U.collapseFixed S k) :
    IsHomotopic u (u ≫ U.map (collapseAt S k).op) := by
  induction S using Finset.induction generalizing T with
  | empty =>
    rw [collapseAt_empty, op_id, U.map_id]
    exact IsHomotopic.of_eq (Category.comp_id u).symm
  | @insert i S _ ih =>
    have h₁ := isHomotopic_collapse_singleton hC i k u
      fun x ↦ U.collapseFixed_anti (by simp) k (hu x)
    have h₂ := (ih u fun x ↦ U.collapseFixed_anti (Finset.subset_insert i S) k (hu x)).postcomp
      (U.map (collapseAt {i} k).op)
    refine h₁.trans (h₂.trans (IsHomotopic.of_eq ?_))
    rw [Category.assoc, ← U.map_comp, ← op_comp, collapseAt_comp, ← Finset.insert_eq]

variable (hU : IsInjectivelyFibrant U)

include hU

/-- Simplices whose halves are fixed by collapsing coordinates other than the direction are
fixed. -/
theorem mem_collapseFixed_of_halves {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S)
    (k : MultiSimplex n) {m l : ℕ} {T : SSet.{u}} (u : T ⟶ (U.direction i k) _⦋m + l⦌)
    (hf : ∀ x, SSet.π₀.mk ((u ≫ (U.direction i k).map (frontIncl m l).op).app (op ⦋0⦌) x) ∈
      U.collapseFixed S ((directionFunctor i k).obj ⦋m⦌))
    (hb : ∀ x, SSet.π₀.mk ((u ≫ (U.direction i k).map (backIncl m l).op).app (op ⦋0⦌) x) ∈
      U.collapseFixed S ((directionFunctor i k).obj ⦋l⦌)) (x : T _⦋0⦌) :
    SSet.π₀.mk (u.app _ x) ∈ U.collapseFixed S ((directionFunctor i k).obj ⦋m + l⦌) := by
  let E : U.direction i k ⟶ U.direction i k :=
    { app := fun a ↦ U.map (collapseAt S ((directionFunctor i k).obj a.unop)).op
      naturality := fun a b f ↦ by
        exact (U.map_comp ((directionFunctor i k).map f.unop).op _).symm.trans
          ((congrArg (fun φ ↦ U.map (Quiver.Hom.op φ)) (collapseAt_naturality S _ fun j hj ↦
            directionFunctor_map_zero (fun (h : j = i) ↦ hi (h ▸ hj)) k f.unop)).trans
              (U.map_comp (collapseAt S _).op ((directionFunctor i k).map f.unop).op)) }
  have hE : E ≫ E = E := NatTrans.ext (funext fun a ↦ by
    change U.map _ ≫ U.map _ = U.map _
    rw [← U.map_comp, ← op_comp, collapseAt_comp, Finset.union_self])
  exact (isDiscretelyFibrant_direction hU i k).mapπ₀_app_eq_of_halves (hC i k).toIsSegalSpace E hE
    (fun a _ u hu ↦ isHomotopic_collapse hC S _ u hu) u hf hb x

/-- Simplices whose halves are fixed by collapsing the direction are fixed. -/
theorem mem_collapseFixed_singleton_of_halves {i : Fin n} (k : MultiSimplex n) {m l : ℕ}
    {T : SSet.{u}} (u : T ⟶ (U.direction i k) _⦋m + l⦌)
    (hf : ∀ x, SSet.π₀.mk ((u ≫ (U.direction i k).map (frontIncl m l).op).app (op ⦋0⦌) x) ∈
      U.collapseFixed {i} ((directionFunctor i k).obj ⦋m⦌))
    (hb : ∀ x, SSet.π₀.mk ((u ≫ (U.direction i k).map (backIncl m l).op).app (op ⦋0⦌) x) ∈
      U.collapseFixed {i} ((directionFunctor i k).obj ⦋l⦌)) (x : T _⦋0⦌) :
    SSet.π₀.mk (u.app _ x) ∈ U.collapseFixed {i} ((directionFunctor i k).obj ⦋m + l⦌) := by
  have e : ∀ (a : SimplexCategory) (c),
      SSet.mapπ₀ (U.map (collapseAt {i} ((directionFunctor i k).obj a)).op) c =
        SSet.mapπ₀ ((U.direction i k).map (SimplexCategory.const a a 0).op) c := fun a c ↦
    congrArg (fun φ ↦ SSet.mapπ₀ (U.map (Quiver.Hom.op φ)) c)
      (collapseAt_singleton_directionFunctor i k a)
  exact (e _ _).trans ((isDiscretelyFibrant_direction hU i k).mapπ₀_map_const_eq_of_halves
    (hC i k) u (fun x ↦ (e _ _).symm.trans (hf x)) (fun x ↦ (e _ _).symm.trans (hb x)) x)

/-- Simplices whose halves are fixed by a collapse are fixed. -/
theorem mapπ₀_mem_collapseFixed_of_halves (i : Fin n) (S : Finset (Fin n)) (k : MultiSimplex n)
    {m l : ℕ} {T : SSet.{u}} (u : T ⟶ (U.direction i k) _⦋m + l⦌)
    (hf : ∀ x, SSet.π₀.mk ((u ≫ (U.direction i k).map (frontIncl m l).op).app (op ⦋0⦌) x) ∈
      U.collapseFixed S ((directionFunctor i k).obj ⦋m⦌))
    (hb : ∀ x, SSet.π₀.mk ((u ≫ (U.direction i k).map (backIncl m l).op).app (op ⦋0⦌) x) ∈
      U.collapseFixed S ((directionFunctor i k).obj ⦋l⦌)) (x : T _⦋0⦌) :
    SSet.π₀.mk (u.app _ x) ∈ U.collapseFixed S ((directionFunctor i k).obj ⦋m + l⦌) := by
  have sub {S' : Finset (Fin n)} (h : S' ⊆ S) := fun {b} ↦ U.collapseFixed_anti h b
  have h₁ := mem_collapseFixed_of_halves hC hU (Finset.notMem_erase i S) k u
    (fun x ↦ sub (S.erase_subset i) (hf x)) (fun x ↦ sub (S.erase_subset i) (hb x)) x
  by_cases hi : i ∈ S
  · have h₂ := mem_collapseFixed_singleton_of_halves hC hU k u
      (fun x ↦ sub (Finset.singleton_subset_iff.2 hi) (hf x))
      (fun x ↦ sub (Finset.singleton_subset_iff.2 hi) (hb x)) x
    have := U.collapseFixed_union h₂ h₁
    rwa [← Finset.insert_eq, Finset.insert_erase hi] at this
  · rwa [Finset.erase_eq_of_notMem hi] at h₁

end Complete

variable (U)

/-- A component lies in the core exactly when all its restrictions to a vanishing index are fixed
by collapsing the later indices. -/
theorem mem_coreComponents_iff {k : MultiSimplex n} {c : SSet.π₀ (U.obj (op k))} :
    c ∈ U.coreComponents k ↔ ∀ (i : Fin n) (k' : MultiSimplex n) (θ : k' ⟶ k), k' i = ⦋0⦌ →
      SSet.mapπ₀ (U.map θ.op) c ∈ U.collapseFixed (Finset.Ioi i) k' :=
  forall₃_congr fun i k' θ ↦ imp_congr_right fun _ ↦ by
    change _ ↔ SSet.mapπ₀ (U.map (collapseAt (Finset.Ioi i) k').op) (SSet.mapπ₀ (U.map θ.op) c) = _
    rw [collapseAt_Ioi,
      ← mapπ₀_map_map U (toZeroAbove i k') (fromZeroAbove i k') (SSet.mapπ₀ (U.map θ.op) c)]
    refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ ⟨_, h⟩⟩
    rw [← hd, mapπ₀_map_map U (fromZeroAbove i k') (toZeroAbove i k') d, fromZeroAbove_toZeroAbove,
        op_id, U.map_id, SSet.mapπ₀_id_apply]

/-- When every component at an index lies in the core, the core is the whole level there. -/
theorem isIso_coreι_app {k : (MultiSimplex n)ᵒᵖ}
    (h : ∀ c : SSet.π₀ (U.obj (op k.unop)), c ∈ U.coreComponents k.unop) :
    IsIso (U.coreι.app k) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun l ↦ (isIso_iff_bijective _).2
    ⟨fun _ _ e ↦ Subtype.ext e, fun x ↦ ⟨⟨x, fun _ ↦ h _⟩, rfl⟩⟩

/-- The components of the core, closed under restriction. -/
def coreClosedComponents : ClosedComponents U where
  carrier := U.coreComponents
  map_mem {k' k} θ {c} hc := by
    have := U.mapπ₀_mem_coreComponents (𝟙 U) θ hc
    rwa [NatTrans.id_app, Category.comp_id] at this

/-- Degeneracies of components at the zero multi-index lie in the core. -/
theorem mapπ₀_mem_coreComponents_of_zero {k : MultiSimplex n} (f : k ⟶ MultiSimplex.zero n)
    (d : SSet.π₀ (U.obj (op (MultiSimplex.zero n)))) :
    SSet.mapπ₀ (U.map f.op) d ∈ U.coreComponents k := fun i k' θ _ ↦ by
  refine ⟨SSet.mapπ₀ (U.map (fromZeroAbove i k' ≫ θ ≫ f).op) d, ?_⟩
  rw [mapπ₀_map_map, mapπ₀_map_map]
  exact congrArg (fun g : k' ⟶ MultiSimplex.zero n ↦ SSet.mapπ₀ (U.map g.op) d)
    (funext fun j ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _)))

/-- At the zero multi-index the core is everything. -/
theorem isIso_coreι_app_zero : IsIso (U.coreι.app (op (MultiSimplex.zero n))) :=
  U.isIso_coreι_app fun c ↦ by
    have := U.mapπ₀_mem_coreComponents_of_zero (𝟙 (MultiSimplex.zero n)) c
    rwa [op_id, U.map_id, SSet.mapπ₀_id_apply] at this

/-- Up to dimension one every component lies in the core. -/
theorem mem_coreComponents_of_le_one (hn : n ≤ 1) {k : MultiSimplex n}
    (c : SSet.π₀ (U.obj (op k))) : c ∈ U.coreComponents k :=
  U.mem_coreComponents_iff.2 fun i k' θ _ ↦ by
    have : Finset.Ioi i = ∅ := Finset.eq_empty_of_forall_notMem fun j h ↦ by
      have := Fin.lt_def.1 (Finset.mem_Ioi.1 h); omega
    change SSet.mapπ₀ _ _ = _
    rw [this, collapseAt_empty, op_id, U.map_id, SSet.mapπ₀_id_apply]

/-- Every component of an n-fold Segal space lies in its core. -/
theorem IsNFoldSegalSpace.mem_coreComponents {X : MultiSimplicialSpace.{u} n}
    (hX : X.IsNFoldSegalSpace) {k : MultiSimplex n} (c : SSet.π₀ (X.obj (op k))) :
    c ∈ X.coreComponents k :=
  fun i k' _ hk ↦ (hX.essentiallyConstant i k' hk).bijective_mapπ₀.2 _

/-- A map whose points lie in the core factors through it. -/
theorem exists_comp_coreι {B : MultiSimplicialSpace.{u} n} (v : B ⟶ U)
    (h : ∀ k x, SSet.π₀.mk ((v.app k).app (op ⦋0⦌) x) ∈ U.coreComponents k.unop) :
    ∃ w : B ⟶ U.core, w ≫ U.coreι = v :=
  ⟨{ app := fun k ↦ componentsLift _ (v.app k) (h k)
     naturality := fun k k' f ↦ by
      refine (cancel_mono (U.coreι.app k')).1 ?_
      change (B.map f ≫ componentsLift _ (v.app k') (h k')) ≫
          (componentsSubcomplex (U.obj k') (U.coreComponents k'.unop)).ι =
        (componentsLift _ (v.app k) (h k) ≫ U.coreLift (𝟙 U) f) ≫
          (componentsSubcomplex (U.obj k') (U.coreComponents k'.unop)).ι
      simp only [Category.assoc, componentsLift_ι, componentsLift_ι_assoc, coreLift_ι,
        NatTrans.id_app, Category.comp_id]
      exact v.naturality f },
    NatTrans.ext (funext fun k ↦ componentsLift_ι _ (v.app k) (h k))⟩

/-- Maps from an n-fold Segal space are those into the core. -/
theorem exists_comp_coreι_of_nFold {X : MultiSimplicialSpace.{u} n} (hX : X.IsNFoldSegalSpace)
    (v : X ⟶ U) : ∃ w : X ⟶ U.core, w ≫ U.coreι = v :=
  U.exists_comp_coreι v fun k x ↦ by
    have := X.mapπ₀_mem_coreComponents v (𝟙 k.unop) (hX.mem_coreComponents (SSet.π₀.mk x))
    rwa [op_id, X.map_id, Category.id_comp, SSet.mapπ₀_mk] at this

variable {U}

variable (hC : ∀ i k, (U.direction i k).IsCompleteSegalSpace) (hU : IsInjectivelyFibrant U)

include hU

/-- The core of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_core : IsInjectivelyFibrant U.core :=
  U.coreClosedComponents.isInjectivelyFibrant_space hU

omit hU

include hC hU

/-- A family of simplices lies in the core when its two halves do. -/
theorem mem_coreComponents_of_halves (i : Fin n) (k : MultiSimplex n) {m l : ℕ} {T : SSet.{u}}
    (u : T ⟶ U.obj (op ((directionFunctor i k).obj ⦋m + l⦌)))
    (hf : ∀ x, SSet.mapπ₀ (U.map ((directionFunctor i k).map (frontIncl m l)).op)
      (SSet.π₀.mk (u.app (op ⦋0⦌) x)) ∈ U.coreComponents ((directionFunctor i k).obj ⦋m⦌))
    (hb : ∀ x, SSet.mapπ₀ (U.map ((directionFunctor i k).map (backIncl m l)).op)
      (SSet.π₀.mk (u.app (op ⦋0⦌) x)) ∈ U.coreComponents ((directionFunctor i k).obj ⦋l⦌))
    (x : T _⦋0⦌) :
    SSet.π₀.mk (u.app _ x) ∈ U.coreComponents ((directionFunctor i k).obj ⦋m + l⦌) := by
  rw [mem_coreComponents_iff]
  intro i' k' θ hk'
  -- split the map into a map of the direction and one of the other coordinates
  let F := directionFunctor i k
  let F' := directionFunctor i k'
  let ψ : ∀ a, F'.obj a ⟶ F.obj a := fun a j ↦
    if h : j = i then eqToHom (by
      subst h; rw [directionFunctor_obj_self, directionFunctor_obj_self])
    else eqToHom (directionFunctor_obj_of_ne h a) ≫ θ j ≫
      eqToHom ((directionFunctor_obj_of_ne h _).trans (directionFunctor_obj_of_ne h a).symm)
  have hψ : ∀ {a b : SimplexCategory} (φ : a ⟶ b), F'.map φ ≫ ψ b = ψ a ≫ F.map φ :=
    fun {a b} φ ↦ by
      funext j
      change F'.map φ j ≫ ψ b j = ψ a j ≫ F.map φ j
      by_cases h : j = i
      · subst h
        simp only [F, F', ψ, dif_pos, directionFunctor_map_self]
        simp
      · simp only [F, F', ψ, dif_neg h, directionFunctor_map_of_ne h]
        simp
  let φ : k' i ⟶ (⦋m + l⦌ : SimplexCategory) := θ i ≫ eqToHom (directionFunctor_obj_self _)
  have e : k' = F'.obj (k' i) := funext fun j ↦ by
    by_cases h : j = i
    · subst h
      exact (directionFunctor_obj_self _).symm
    · exact (directionFunctor_obj_of_ne h _).symm
  have hθ : θ = eqToHom e ≫ F'.map φ ≫ ψ _ := by
    funext j
    change θ j = eqToHom e j ≫ F'.map φ j ≫ ψ _ j
    by_cases h : j = i
    · subst h
      simp only [F, F', ψ, φ, dif_pos, directionFunctor_map_self]
      simp
    · simp only [F, F', ψ, dif_neg h, directionFunctor_map_of_ne h]
      simp
  by_cases hi : i' = i
  · subst hi
    -- a vertex lies in one of the halves
    obtain ⟨v, hv⟩ : ∃ v : Fin (m + l + 1),
        φ = eqToHom hk' ≫ SimplexCategory.const ⦋0⦌ ⦋m + l⦌ v := by
      refine ⟨SimplexCategory.Hom.toOrderHom (eqToHom hk'.symm ≫ φ) 0, ?_⟩
      rw [← SimplexCategory.eq_const_of_zero (eqToHom hk'.symm ≫ φ), eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    obtain ⟨p, φ₁, φ₂, hφ, hp⟩ : ∃ (p : SimplexCategory) (φ₁ : k' i' ⟶ p) (φ₂ : p ⟶ ⦋m + l⦌),
        φ = φ₁ ≫ φ₂ ∧ SSet.mapπ₀ (U.map (F.map φ₂).op) (SSet.π₀.mk (u.app (op ⦋0⦌) x)) ∈
          U.coreComponents (F.obj p) := by
      by_cases hvm : (v : ℕ) ≤ m
      · refine ⟨⦋m⦌, eqToHom hk' ≫ SimplexCategory.const ⦋0⦌ ⦋m⦌
          (⟨v, Nat.lt_succ_of_le hvm⟩ : Fin (m + 1)), frontIncl m l, ?_, hf x⟩
        rw [hv, Category.assoc, SimplexCategory.const_comp]
        rfl
      · refine ⟨⦋l⦌, eqToHom hk' ≫ SimplexCategory.const ⦋0⦌ ⦋l⦌
          (⟨v - m, by omega⟩ : Fin (l + 1)), backIncl m l, ?_, hb x⟩
        rw [hv, Category.assoc, SimplexCategory.const_comp]
        congr 2
        exact Fin.ext (show (v : ℕ) = m + (v - m) by omega)
    rw [show θ = (eqToHom e ≫ F'.map φ₁ ≫ ψ p) ≫ F.map φ₂ by
      rw [Category.assoc, Category.assoc, ← hψ, ← F'.map_comp_assoc, ← hφ]; exact hθ,
      ← mapπ₀_map_map]
    exact U.mem_coreComponents_iff.1 hp i' k' _ hk'
  · rw [show θ = (eqToHom e ≫ F'.map φ) ≫ ψ ⦋m + l⦌ by rw [Category.assoc]; exact hθ,
      ← mapπ₀_map_map]
    refine U.mapπ₀_mem_collapseFixed _ ?_
    rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply]
    have half : ∀ {a : SimplexCategory} (χ : a ⟶ ⦋m + l⦌),
        (∀ x, SSet.mapπ₀ (U.map (F.map χ).op) (SSet.π₀.mk (u.app (op ⦋0⦌) x)) ∈
          U.coreComponents (F.obj a)) →
        ∀ x, SSet.π₀.mk (((u ≫ U.map (ψ ⦋m + l⦌).op) ≫ U.map (F'.map χ).op).app (op ⦋0⦌) x) ∈
          U.collapseFixed (Finset.Ioi i') (F'.obj a) := fun {a} χ h x ↦ by
      rw [Category.assoc, ← U.map_comp, ← op_comp, hψ, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk,
        ← mapπ₀_map_map]
      exact U.mem_coreComponents_iff.1 (h x) i' (F'.obj a) (ψ a)
          ((directionFunctor_obj_of_ne hi a).trans hk')
    exact mapπ₀_mem_collapseFixed_of_halves hC hU i (Finset.Ioi i') k'
      (u ≫ U.map (ψ ⦋m + l⦌).op) (half _ hf) (half _ hb) x

/-- The core is a complete n-fold Segal space. -/
theorem isCompleteNFoldSegalSpace_core : U.core.IsCompleteNFoldSegalSpace := by
  have hR : IsInjectivelyFibrant U.core := isInjectivelyFibrant_core hU
  have hK : ∀ k, SSet.KanComplex (U.core.obj k) := hR.kanComplex_obj
  have : ∀ k, SSet.KanComplex (U.obj k) := hU.kanComplex_obj
  have hQ : U.coreClosedComponents.IsSegalClosed := fun i k m l c hf hb ↦ by
    obtain ⟨x, rfl⟩ := c.mk_surjective
    let u : (Δ[0] : SSet.{u}) ⟶ U.obj (op ((directionFunctor i k).obj ⦋m + l⦌)) := SSet.const x
    have hu : ∀ y, u.app (op ⦋0⦌) y = x := fun y ↦ by
      change (U.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
    have := mem_coreComponents_of_halves hC hU i k u (fun y ↦ (hu y).symm ▸ hf)
      (fun y ↦ (hu y).symm ▸ hb) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    rwa [hu] at this
  have hS : ∀ i k, (U.core.direction i k).IsSegalSpace := fun i k ↦
    U.coreClosedComponents.isSegalSpace_direction hU hQ i k (hC i k).toIsSegalSpace
  refine { isKan := fun k ↦ hK _, isSegal := hS, essentiallyConstant := ?_, isComplete := ?_ }
  · intro i k hk
    refine IsWeakEquivalence.of_isHomotopic (g := U.core.map (fromZeroAbove i k).op)
      (IsHomotopic.of_eq ?_) (isHomotopic_of_comp_ι ?_)
    · rw [← U.core.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id, U.core.map_id]
    · refine ((IsHomotopic.of_eq ?_).trans
        (isHomotopic_collapse hC (Finset.Ioi i) k
          (componentsSubcomplex (U.obj (op k)) (U.coreComponents k)).ι fun x ↦ ?_).symm).trans
        (IsHomotopic.of_eq (Category.id_comp _).symm)
      · exact ((congrArg (· ≫ U.coreι.app (op k)) (U.core.map_comp _ _).symm).trans
          (U.coreι.naturality _)).trans (congrArg (U.coreι.app (op k) ≫ U.map ·)
            (by rw [← op_comp, collapseAt_Ioi]))
      · have := U.mem_coreComponents_iff.1
          (π₀_mk_mem_of_componentsSubcomplex (U.coreComponents k) x) i k (𝟙 k) hk
        rwa [op_id, U.map_id, SSet.mapπ₀_id_apply] at this
  · intro i k _
    exact U.coreClosedComponents.isCompleteSegalSpace_direction hU hQ i k (hC i k)

omit hC hU

/-- Maps from an n-fold Segal space into a multi-simplicial space are those into its core. -/
theorem isIso_postcomp_coreι {X : MultiSimplicialSpace.{u} n} (hX : X.IsNFoldSegalSpace) :
    IsIso (mapSpace.postcomp X U.coreι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  rw [isIso_iff_bijective]
  refine ⟨fun φ φ' h ↦ (cancel_mono U.coreι).1 h, fun φ ↦ ?_⟩
  refine U.exists_comp_coreι φ fun k p ↦ U.mem_coreComponents_iff.2 fun i k' θ hk' ↦ ?_
  obtain ⟨x, t⟩ := p
  let g : ∀ b, X.obj b ⟶ U.obj b := fun b ↦
    CartesianMonoidalCategory.lift (𝟙 _) (SSet.const t) ≫ φ.app b
  have hg : ∀ {b b' : (MultiSimplex n)ᵒᵖ} (f : b ⟶ b'), X.map f ≫ g b' = g b ≫ U.map f :=
    fun {b b'} f ↦ by
      have := φ.naturality f
      change (X.map f ▷ _) ≫ φ.app b' = φ.app b ≫ U.map f at this
      rw [Category.assoc, ← this, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ φ.app b') ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hgx : (g k).app _ x = (φ.app k).app _ (x, t) := by
    refine congrArg ((φ.app k).app (op ⦋0⦌)) (Prod.ext rfl ?_)
    change (SSet.stdSimplex.obj l.unop).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    simp
  rw [← hgx, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← hg, NatTrans.comp_app_apply,
    ← SSet.mapπ₀_mk (g (op k'))]
  obtain ⟨c, hc⟩ := (hX.essentiallyConstant i k' hk').bijective_mapπ₀.2
    (SSet.π₀.mk ((X.map θ.op).app _ x))
  change SSet.mapπ₀ (U.map _) (SSet.mapπ₀ _ _) = SSet.mapπ₀ _ _
  rw [← hc, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← hg, ← Category.assoc,
    ← X.map_comp, ← op_comp, collapseAt_Ioi, Category.assoc, fromZeroAbove_toZeroAbove,
    Category.comp_id, ← SSet.mapπ₀_comp_apply]

include hC hU

/-- A complete n-uple Segal space which is injectively fibrant has a core: an injectively fibrant
complete n-fold Segal space with the same maps from n-fold Segal spaces. -/
theorem exists_core :
    ∃ (R : MultiSimplicialSpace.{u} n) (ι : R ⟶ U), R.IsCompleteNFoldSegalSpace ∧
      IsInjectivelyFibrant R ∧
      ∀ X : MultiSimplicialSpace.{u} n, X.IsNFoldSegalSpace →
        IsIso (mapSpace.postcomp X ι) :=
  ⟨U.core, U.coreι, isCompleteNFoldSegalSpace_core hC hU, isInjectivelyFibrant_core hU,
    fun _ hX ↦ isIso_postcomp_coreι hX⟩

/-- A map of n-fold Segal spaces inducing weak equivalences of mapping spaces into complete n-fold
Segal spaces does so into complete n-uple ones. -/
theorem isWeakEquivalence_precomp_of_nUple {X X' : MultiSimplicialSpace.{u} n}
    (hX : X.IsNFoldSegalSpace) (hX' : X'.IsNFoldSegalSpace) (f : X ⟶ X')
    (hf : ∀ Z : MultiSimplicialSpace.{u} n, Z.IsCompleteNFoldSegalSpace → IsInjectivelyFibrant Z →
      IsWeakEquivalence (mapSpace.precomp f Z)) :
    IsWeakEquivalence (mapSpace.precomp f U) := by
  have := isIso_postcomp_coreι (U := U) hX
  have := isIso_postcomp_coreι (U := U) hX'
  refine (IsWeakEquivalence.comp_iff_right
    (IsWeakEquivalence.of_isIso (mapSpace.postcomp X' U.coreι))).1 ?_
  have e : mapSpace.postcomp X' U.coreι ≫ mapSpace.precomp f U =
      mapSpace.precomp f U.core ≫ mapSpace.postcomp X U.coreι := by
    ext l φ
    exact (Category.assoc _ _ _).symm
  rw [e]
  exact (hf _ (isCompleteNFoldSegalSpace_core hC hU) (isInjectivelyFibrant_core hU)).comp
    (IsWeakEquivalence.of_isIso _)

end MultiSimplicialSpace

end Canon

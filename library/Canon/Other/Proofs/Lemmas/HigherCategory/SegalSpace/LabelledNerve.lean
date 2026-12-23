import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Discrete examples: nerves of one-object 2-categories with labelled 2-morphisms

A one-object 2-category is given by a monoid `O` of 1-morphisms and, for each two of them, a set
of labels in a commutative monoid `L` for the 2-morphisms between them, both compositions of
2-morphisms multiplying labels. Ordered monoids are the case where `L` is trivial.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ}

lemma π₀_mk_injective_of_const {T : Type} (x y : ((Functor.const SimplexCategoryᵒᵖ).obj T :
    SSet.{0}) _⦋0⦌) (h : SSet.π₀.mk x = SSet.π₀.mk y) : x = y :=
  congrArg (SSet.π₀.lift (X := ((Functor.const SimplexCategoryᵒᵖ).obj T : SSet.{0}))
    (T := T) (fun z ↦ z) fun x₀ x₁ e ↦
      show x₀ = x₁ from (show e.edge = x₀ from e.src_eq).symm.trans e.tgt_eq) h

lemma mem_ofSimplex_vertex_iff {S : SSet.{u}} (x y : S _⦋0⦌) :
    y ∈ (SSet.Subcomplex.ofSimplex x).obj (op ⦋0⦌) ↔ y = x := by
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun h ↦ ⟨𝟙 _, by simp [h]⟩⟩
  rw [← hf, Subsingleton.elim f (𝟙 _)]
  simp

lemma mem_homSubcomplex_vertex_iff {X : MultiSimplicialSpace.{u} (n + 1)} (x y : X.Object)
    (k : MultiSimplex n) (σ : ((X.slice.obj (op ⦋1⦌)).obj (op k)) _⦋0⦌) :
    σ ∈ (homSubcomplex x y k).obj (op ⦋0⦌) ↔
      (X.sourceMap.app (op k)).app _ σ = objectSimplex x k ∧
        (X.targetMap.app (op k)).app _ σ = objectSimplex y k :=
  Iff.and (mem_ofSimplex_vertex_iff _ _) (mem_ofSimplex_vertex_iff _ _)

/-- A morphism given by an element of `X_{1, 0, …, 0}` with the prescribed ends. -/
def Hom.mkObject {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object} (σ : X.Simplices 1)
    (hs : face 1 σ = objectSimplex x _) (ht : face 0 σ = objectSimplex y _) :
    (Hom x y).Object :=
  ⟨σ, (mem_homSubcomplex_vertex_iff x y _ σ).2 ⟨hs, ht⟩⟩

lemma Hom.source_eq {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object}
    (f : (Hom x y).Object) : face 1 f.1 = objectSimplex x _ :=
  ((mem_homSubcomplex_vertex_iff x y _ _).1 f.2).1

lemma Hom.target_eq {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object}
    (f : (Hom x y).Object) : face 0 f.1 = objectSimplex y _ :=
  ((mem_homSubcomplex_vertex_iff x y _ _).1 f.2).2

end MultiSimplicialSpace

/-- A one-object 2-category with labelled 2-morphisms. -/
structure LabelledTwoCategory (O L : Type) [Monoid O] [CommMonoid L] where
  /-- The labels of the 2-morphisms between two 1-morphisms. -/
  cell : O → O → Set L
  id_mem : ∀ o, 1 ∈ cell o o
  comp_mem : ∀ {o₁ o₂ o₃ : O} {l l' : L}, l ∈ cell o₁ o₂ → l' ∈ cell o₂ o₃ → l * l' ∈ cell o₁ o₃
  mul_mem : ∀ {o₁ o₂ p₁ p₂ : O} {l l' : L},
    l ∈ cell o₁ o₂ → l' ∈ cell p₁ p₂ → l * l' ∈ cell (o₁ * p₁) (o₂ * p₂)

namespace LabelledTwoCategory

variable {O L : Type} [Monoid O] [CommMonoid L] (C : LabelledTwoCategory O L)

/-- An `(a, b)`-cell of the nerve: a functor from `[a]` to the 2-category, with values chains of
length `b` of 2-morphisms. -/
@[ext]
structure Grid (a b : SimplexCategory) where
  /-- The 1-morphism on an edge `p ≤ q` of `[a]`, at a vertex `t` of `[b]`. -/
  edge : (p q : Fin (a.len + 1)) → p ≤ q → Fin (b.len + 1) → O
  /-- The label of the 2-morphism on an edge of `[a]` and an edge `t ≤ s` of `[b]`. -/
  label : (p q : Fin (a.len + 1)) → p ≤ q → (t s : Fin (b.len + 1)) → t ≤ s → L
  edge_self : ∀ p t, edge p p le_rfl t = 1
  edge_mul : ∀ p q r (h : p ≤ q) (h' : q ≤ r) t,
    edge p q h t * edge q r h' t = edge p r (h.trans h') t
  label_self : ∀ p t s h, label p p le_rfl t s h = 1
  label_mul : ∀ p q r (h : p ≤ q) (h' : q ≤ r) t s hts,
    label p q h t s hts * label q r h' t s hts = label p r (h.trans h') t s hts
  label_id : ∀ p q h t, label p q h t t le_rfl = 1
  label_comp : ∀ p q h t s u (hts : t ≤ s) (hsu : s ≤ u),
    label p q h t s hts * label p q h s u hsu = label p q h t u (hts.trans hsu)
  label_mem : ∀ p q h t s hts, label p q h t s hts ∈ C.cell (edge p q h t) (edge p q h s)

namespace Grid

variable {C}

/-- Restriction of a cell along maps of simplices. -/
@[simps]
def restrict {a a' b b' : SimplexCategory} (m : C.Grid a b) (θ : a' ⟶ a) (φ : b' ⟶ b) :
    C.Grid a' b' where
  edge p q h t := m.edge _ _ (θ.toOrderHom.monotone h) (φ.toOrderHom t)
  label p q h t s hts := m.label _ _ (θ.toOrderHom.monotone h) _ _ (φ.toOrderHom.monotone hts)
  edge_self _ _ := m.edge_self _ _
  edge_mul _ _ _ _ _ _ := m.edge_mul _ _ _ _ _ _
  label_self _ _ _ _ := m.label_self _ _ _ _
  label_mul _ _ _ _ _ _ _ _ := m.label_mul _ _ _ _ _ _ _ _
  label_id _ _ _ _ := m.label_id _ _ _ _
  label_comp _ _ _ _ _ _ _ _ := m.label_comp _ _ _ _ _ _ _ _
  label_mem _ _ _ _ _ _ := m.label_mem _ _ _ _ _ _

lemma restrict_id {a b : SimplexCategory} (m : C.Grid a b) : m.restrict (𝟙 a) (𝟙 b) = m := by
  ext <;> rfl

lemma restrict_restrict {a a' a'' b b' b'' : SimplexCategory} (m : C.Grid a b) (θ : a' ⟶ a)
    (φ : b' ⟶ b) (θ' : a'' ⟶ a') (φ' : b'' ⟶ b') :
    (m.restrict θ φ).restrict θ' φ' = m.restrict (θ' ≫ θ) (φ' ≫ φ) := by
  ext <;> rfl

end Grid

/-- The nerve, a bisimplicial set. -/
def nerve : (MultiSimplex 2)ᵒᵖ ⥤ Type where
  obj k := C.Grid (k.unop 0) (k.unop 1)
  map g := ↾fun m ↦ m.restrict (g.unop 0) (g.unop 1)
  map_id _ := ConcreteCategory.hom_ext _ _ fun m ↦ m.restrict_id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun m ↦ (m.restrict_restrict _ _ _ _).symm

/-- The nerve as a twofold simplicial space with discrete levels. -/
def space : MultiSimplicialSpace.{0} 2 := discreteMultiSpace C.nerve

variable {C}

/-- The product of the values of `e` at the edges between `p` and `q`. -/
def edgeProd {M : Type} [Monoid M] (e : ℕ → M) (p q : ℕ) : M :=
  ((List.range' p (q - p)).map e).prod

lemma edgeProd_self {M : Type} [Monoid M] (e : ℕ → M) (p : ℕ) : edgeProd e p p = 1 := by
  simp [edgeProd]

lemma edgeProd_succ {M : Type} [Monoid M] (e : ℕ → M) (p : ℕ) : edgeProd e p (p + 1) = e p := by
  simp [edgeProd]

lemma edgeProd_mul {M : Type} [Monoid M] (e : ℕ → M) {p q r : ℕ} (h : p ≤ q) (h' : q ≤ r) :
    edgeProd e p q * edgeProd e q r = edgeProd e p r := by
  rw [edgeProd, edgeProd, edgeProd, ← List.prod_append, ← List.map_append]
  congr 2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le h'
  rw [show p + d + d' - (p + d) = d' by omega, show p + d + d' - p = d + d' by omega,
    Nat.add_sub_cancel_left, List.range'_append_1]

lemma edgeProd_mem {e e' : ℕ → O} {l : ℕ → L} (h : ∀ i, l i ∈ C.cell (e i) (e' i)) (p : ℕ) :
    ∀ d, edgeProd l p (p + d) ∈ C.cell (edgeProd e p (p + d)) (edgeProd e' p (p + d))
  | 0 => by simpa [edgeProd_self] using C.id_mem 1
  | d + 1 => by
    have hp : p ≤ p + d := Nat.le_add_right p d
    have hd : p + d ≤ p + (d + 1) := Nat.le_succ _
    rw [← edgeProd_mul e hp hd, ← edgeProd_mul e' hp hd, ← edgeProd_mul l hp hd]
    exact C.mul_mem (edgeProd_mem h p d) (by simpa [← Nat.add_assoc, edgeProd_succ] using h (p + d))

/-- The cell of the nerve with the given consecutive edges and 2-morphisms. -/
@[simps]
def Grid.ofEdges (a b : SimplexCategory) (e : Fin (b.len + 1) → ℕ → O)
    (l : Fin (b.len + 1) → Fin (b.len + 1) → ℕ → L) (hl₁ : ∀ t i, l t t i = 1)
    (hl : ∀ t s u, t ≤ s → s ≤ u → ∀ i, l t s i * l s u i = l t u i)
    (hmem : ∀ t s, t ≤ s → ∀ i, l t s i ∈ C.cell (e t i) (e s i)) : C.Grid a b where
  edge p q _ t := edgeProd (e t) p q
  label p q _ t s _ := edgeProd (l t s) p q
  edge_self p t := edgeProd_self _ _
  edge_mul p q r h h' t := edgeProd_mul _ h h'
  label_self p t s _ := edgeProd_self _ _
  label_mul p q r h h' t s _ := edgeProd_mul _ h h'
  label_id p q _ t := by
    rw [show l t t = fun _ ↦ 1 from funext (hl₁ t)]
    simp [edgeProd]
  label_comp p q _ t s u hts hsu := by
    simp only [edgeProd]
    rw [← List.prod_map_mul]
    simp only [hl t s u hts hsu]
  label_mem p q h t s hts := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 h)
    rw [hd]
    exact edgeProd_mem (hmem t s hts) _ d

/-- Cells agree if their consecutive edges and labels do. -/
lemma Grid.ext_consecutive {a b : SimplexCategory} (m m' : C.Grid a b)
    (he : ∀ (i : Fin a.len) t,
      m.edge _ _ (Fin.castSucc_le_succ i) t = m'.edge _ _ (Fin.castSucc_le_succ i) t)
    (hl : ∀ (i : Fin a.len) t s h,
      m.label _ _ (Fin.castSucc_le_succ i) t s h = m'.label _ _ (Fin.castSucc_le_succ i) t s h) :
    m = m' := by
  suffices ∀ (d : ℕ) (p q : Fin (a.len + 1)) (h : p ≤ q), q.val = p.val + d →
      (∀ t, m.edge p q h t = m'.edge p q h t) ∧
        ∀ t s hts, m.label p q h t s hts = m'.label p q h t s hts by
    ext p q h t
    · exact (this (q.val - p.val) p q h (by have := Fin.le_def.1 h; omega)).1 t
    · exact (this (q.val - p.val) p q h (by have := Fin.le_def.1 h; omega)).2 t _ _
  intro d
  induction d with
  | zero =>
    intro p q h hd
    obtain rfl : q = p := Fin.ext hd
    exact ⟨fun t ↦ (m.edge_self _ t).trans (m'.edge_self _ t).symm,
      fun t s hts ↦ (m.label_self _ t s hts).trans (m'.label_self _ t s hts).symm⟩
  | succ d ih =>
    intro p q h hd
    have hlt : p.val + d < a.len := by omega
    obtain rfl : q = Fin.succ ⟨p.val + d, hlt⟩ := Fin.ext (by simp; omega)
    have hp : p ≤ Fin.castSucc ⟨p.val + d, hlt⟩ := Fin.le_def.2 (by simp)
    obtain ⟨e₁, l₁⟩ := ih p _ hp rfl
    refine ⟨fun t ↦ ?_, fun t s hts ↦ ?_⟩
    · rw [← m.edge_mul p _ _ hp (Fin.castSucc_le_succ _) t,
        ← m'.edge_mul p _ _ hp (Fin.castSucc_le_succ _) t, e₁, he]
    · rw [← m.label_mul p _ _ hp (Fin.castSucc_le_succ _) t s hts,
        ← m'.label_mul p _ _ hp (Fin.castSucc_le_succ _) t s hts, l₁, hl]

/-- The cell with one column of 1-morphisms and no 2-morphisms. -/
def Grid.ofWord (a : SimplexCategory) (e : ℕ → O) : C.Grid a ⦋0⦌ :=
  Grid.ofEdges a ⦋0⦌ (fun _ ↦ e) (fun _ _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ one_mul 1)
    (fun _ _ _ _ ↦ C.id_mem _)

/-- The cell with one row of 2-morphisms. -/
def Grid.ofCells (a : SimplexCategory) (e e' : ℕ → O) (l : ℕ → L)
    (h : ∀ i, l i ∈ C.cell (e i) (e' i)) : C.Grid a ⦋1⦌ :=
  Grid.ofEdges a ⦋1⦌ (fun t ↦ if t.val = 0 then e else e')
    (fun t s i ↦ if t = s then 1 else l i) (fun _ _ ↦ if_pos rfl)
    (fun (t s u : Fin 2) hts hsu i ↦ by
      fin_cases t <;> fin_cases s <;> fin_cases u <;> simp_all)
    (fun (t s : Fin 2) hts i ↦ by fin_cases t <;> fin_cases s <;> simp_all [C.id_mem])

/-- The only object. -/
def point : C.space.Object :=
  Grid.ofWord ⦋0⦌ fun _ ↦ 1

/-- The 1-morphism given by an element of `O`. -/
def oneMorphism (o : O) : (MultiSimplicialSpace.Hom (point (C := C)) point).Object :=
  MultiSimplicialSpace.Hom.mkObject (Grid.ofWord ⦋1⦌ fun _ ↦ o)
    (Grid.ext_consecutive _ _ (fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Grid.ext_consecutive _ _ (fun i ↦ i.elim0) fun i ↦ i.elim0)

/-- The 1-morphism on the only edge of a cell of width one. -/
def Grid.oneEdge {b : SimplexCategory} (m : C.Grid ⦋1⦌ b) (t : Fin (b.len + 1)) : O :=
  m.edge 0 1 (Fin.zero_le _) t

/-- The label of a 2-morphism between 1-morphisms. -/
def Grid.oneLabel (m : C.Grid ⦋1⦌ ⦋1⦌) : L :=
  m.label 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _)

lemma Grid.eq_of_len_zero {b : SimplexCategory} (m m' : C.Grid ⦋0⦌ b) : m = m' :=
  ext_consecutive m m' (fun i ↦ i.elim0) fun i ↦ i.elim0

/-- A cell of width one and height one is its two 1-morphisms and its label. -/
lemma Grid.ext_one (m m' : C.Grid ⦋1⦌ ⦋1⦌) (h₀ : m.oneEdge 0 = m'.oneEdge 0)
    (h₁ : m.oneEdge 1 = m'.oneEdge 1) (hl : m.oneLabel = m'.oneLabel) : m = m' := by
  refine ext_consecutive m m' (fun (i : Fin 1) t ↦ ?_) (fun (i : Fin 1) t s hts ↦ ?_)
  · obtain rfl := Subsingleton.elim i 0
    have ht : t = (0 : Fin 2) ∨ t = (1 : Fin 2) := by
      revert t; exact fun (t : Fin 2) ↦ by fin_cases t <;> simp
    rcases ht with rfl | rfl
    · exact h₀
    · exact h₁
  · obtain rfl := Subsingleton.elim i 0
    revert t s
    refine fun (t s : Fin 2) (hts : t ≤ s) ↦ ?_
    fin_cases t <;> fin_cases s
    · exact (m.label_id _ _ _ _).trans (m'.label_id _ _ _ _).symm
    · exact hl
    · exact absurd hts (by decide)
    · exact (m.label_id _ _ _ _).trans (m'.label_id _ _ _ _).symm

lemma point_unique (x : C.space.Object) : x = point :=
  Grid.eq_of_len_zero (b := ⦋0⦌) x _

/-- The 1-morphisms are the elements of `O`. -/
def oneMorphismEquiv : O ≃ (MultiSimplicialSpace.Hom (point (C := C)) point).Object where
  toFun := oneMorphism
  invFun f := Grid.oneEdge (C := C) (b := ⦋0⦌) f.1 0
  left_inv o := edgeProd_succ (fun _ ↦ o) 0
  right_inv f := Subtype.ext (Grid.ext_consecutive (a := ⦋1⦌) (b := ⦋0⦌) _ _
    (fun (i : Fin 1) (t : Fin 1) ↦ by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim t 0
      exact edgeProd_succ (fun _ ↦ Grid.oneEdge (C := C) (b := ⦋0⦌) f.1 0) 0)
    (fun (i : Fin 1) (t s : Fin 1) hts ↦ by
      obtain rfl := Subsingleton.elim t s
      exact (Grid.label_id _ _ _ _ _).trans (Grid.label_id _ _ _ _ _).symm))

lemma identity_point :
    MultiSimplicialSpace.identity (point (C := C)) = oneMorphism 1 := by
  refine oneMorphismEquiv.symm.injective ?_
  exact (edgeProd_self (fun _ ↦ (1 : O)) 0).trans (edgeProd_succ (fun _ ↦ (1 : O)) 0).symm

/-- The 2-morphism given by a label. -/
def twoMorphism (o o' : O) (l : L) (h : l ∈ C.cell o o') :
    (MultiSimplicialSpace.Hom (oneMorphism (C := C) o) (oneMorphism o')).Object :=
  MultiSimplicialSpace.Hom.mkObject
    ⟨Grid.ofCells ⦋1⦌ (fun _ ↦ o) (fun _ ↦ o') (fun _ ↦ l) (fun _ ↦ h),
      (MultiSimplicialSpace.mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Grid.eq_of_len_zero (b := ⦋1⦌) _ _, Grid.eq_of_len_zero (b := ⦋1⦌) _ _⟩⟩
    (Subtype.ext (Grid.ext_consecutive (a := ⦋1⦌) (b := ⦋0⦌) _ _
      (fun (i : Fin 1) (t : Fin 1) ↦ by fin_cases i; fin_cases t; rfl)
      (fun (i : Fin 1) (t s : Fin 1) _ ↦ by
        obtain rfl := Subsingleton.elim t s
        exact (Grid.label_id _ _ _ _ _).trans (Grid.label_id _ _ _ _ _).symm)))
    (Subtype.ext (Grid.ext_consecutive (a := ⦋1⦌) (b := ⦋0⦌) _ _
      (fun (i : Fin 1) (t : Fin 1) ↦ by fin_cases i; fin_cases t; rfl)
      (fun (i : Fin 1) (t s : Fin 1) _ ↦ by
        obtain rfl := Subsingleton.elim t s
        exact (Grid.label_id _ _ _ _ _).trans (Grid.label_id _ _ _ _ _).symm)))

/-- The label of a 2-morphism, as an element of the space of morphisms between 1-morphisms. -/
def labelOf {f g : (MultiSimplicialSpace.Hom (point (C := C)) point).Object}
    (w : (MultiSimplicialSpace.Hom f g).Object) : L :=
  Grid.oneLabel (C := C) w.1.1

lemma labelOf_mem {f g : (MultiSimplicialSpace.Hom (point (C := C)) point).Object}
    (w : (MultiSimplicialSpace.Hom f g).Object) :
    labelOf w ∈ C.cell (oneMorphismEquiv.symm f) (oneMorphismEquiv.symm g) := by
  have hs : Grid.oneEdge (C := C) (b := ⦋1⦌) w.1.1 0 = oneMorphismEquiv.symm f :=
    congrArg (fun σ ↦ Grid.oneEdge (C := C) (b := ⦋0⦌) σ.1 0)
      (MultiSimplicialSpace.Hom.source_eq w)
  have ht : Grid.oneEdge (C := C) (b := ⦋1⦌) w.1.1 1 = oneMorphismEquiv.symm g :=
    congrArg (fun σ ↦ Grid.oneEdge (C := C) (b := ⦋0⦌) σ.1 0)
      (MultiSimplicialSpace.Hom.target_eq w)
  rw [← hs, ← ht]
  exact Grid.label_mem _ _ _ _ _ _ _

end LabelledTwoCategory

end Canon

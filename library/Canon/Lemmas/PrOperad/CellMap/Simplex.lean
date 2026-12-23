/-
Simplices of the simplicial set of locally presentable linear categories as diagrams indexed by
finite linear orders.
-/
import Canon.Lemmas.PrOperad.CellMap.Order
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Simplices of `PrOp k` and diagrams indexed by finite linear orders

A simplicial functor from the simplicial thickening of a finite linear order `J` to the families
of locally presentable linear categories is the same as an `OrderData k J`:

* `OrderData.toFunctor`: the composites along paths and the isomorphisms between them;
* `OrderData.ofFunctor`: the values at the paths without intermediate vertex and at the maps from
  these to the paths with one;
* `OrderData.ofFunctor_toFunctor`, `OrderData.toFunctor_ofFunctor`: they are inverse;
* `OrderData.ofFunctor_comp`: reading commutes with monotone maps.
-/

universe w v

open CategoryTheory Simplicial SimplicialCategory Opposite
open scoped MonoidalCategory
open CoherentNerve (edgePath)

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace OrderData

variable {k : Type w} [CommRing k] {J : Type v} [LinearOrder J]

/-- An identity is the identity of an equal object between the transports. -/
theorem id_eq_eqToHom_comp_id_comp {C : Type*} [Category C] {a b : C} (h : a = b) :
    𝟙 a = eqToHom h ≫ 𝟙 b ≫ eqToHom h.symm := by
  subst h
  simp

/-- Composing transports is a transport. -/
theorem hcomp_eqToHom {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k} {f f' : X ⟶ Y}
    {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g') :
    hcomp (eqToHom hf) (eqToHom hg) = eqToHom (congrArg₂ (· ≫ ·) hf hg) := by
  subst hf hg
  exact hcomp_id f g

theorem whiskerRight_comp_eqToHom {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}
    {f f' f'' : X ⟶ Y} (a : f ⟶ f') (hf : f' = f'') (g : Y ⟶ Z) :
    whiskerRight (a ≫ eqToHom hf) g =
      hcomp a (𝟙 g) ≫ eqToHom (congrArg (· ≫ g) hf) := by
  subst hf
  simp [PrOp.Fam.whiskerRight]

theorem whiskerLeft_comp_eqToHom {k : Type w} [CommRing k] {X Y Z : PrOp.Fam.{w} k}
    (f : X ⟶ Y) {g g' g'' : Y ⟶ Z} (b : g ⟶ g') (hg : g' = g'') :
    whiskerLeft f (b ≫ eqToHom hg) = hcomp (𝟙 f) b ≫ eqToHom (congrArg (f ≫ ·) hg) := by
  subst hg
  simp [PrOp.Fam.whiskerLeft]

/-- Transports around a morphism cancel. -/
theorem eqToHom_sandwich {C : Type*} [Category C] {a a₁ a₂ b b₁ b₂ b₃ b₄ : C} (c : a ⟶ b)
    (h₁ : a = a₁) (h₂ : a₁ = a₂) (h₃ : a₂ = a) (h₄ : b = b₁) (h₅ : b₁ = b₂) (h₆ : b₂ = b₃)
    (h₇ : b₃ = b₄) (hb : b₄ = b) :
    eqToHom h₁ ≫ ((eqToHom h₂ ≫ (eqToHom h₃ ≫ c ≫ eqToHom h₄) ≫ eqToHom h₅) ≫ eqToHom h₆) ≫
      eqToHom h₇ = c ≫ eqToHom hb.symm := by
  subst_vars
  simp

/-- The transports between two composable morphisms cancel. -/
theorem comp_eqToHom_comp_eqToHom {C : Type*} [Category C] {a b b' c c' : C} (f : a ⟶ b)
    (g : b ⟶ c) (h : b = b') (h' : c = c') :
    (f ≫ eqToHom h) ≫ eqToHom h.symm ≫ g ≫ eqToHom h' = f ≫ g ≫ eqToHom h' := by
  subst h
  simp

/-- Transports around a transported morphism reduce to one transport. -/
theorem eqToHom_sandwich_eqToHom {C : Type*} [Category C] {a a₁ a₂ a₃ b b₁ b₂ b₃ b₄ : C}
    (c : a ⟶ b) (h₁ : a₃ = a₁) (h₂ : a₁ = a₂) (h₃ : a₂ = a) (h₄ : b = b₁) (h₅ : b₁ = b₂)
    (h₆ : b₂ = b₃) (h₇ : b₃ = b₄) (ha : a₃ = a) (hb : b = b₄) :
    eqToHom h₁ ≫ ((eqToHom h₂ ≫ (eqToHom h₃ ≫ c ≫ eqToHom h₄) ≫ eqToHom h₅) ≫ eqToHom h₆) ≫
      eqToHom h₇ = eqToHom ha ≫ c ≫ eqToHom hb := by
  subst_vars
  simp

/-- The map of paths given by an inclusion. -/
def pathHom {i j : SimplicialThickening J} {p q : i ⟶ j} (h : p.I ⊆ q.I) : p ⟶ q :=
  ⟨⟨⟨h⟩⟩⟩

/-- The map between composites of paths given by maps between the paths. -/
def compHom {i j l : SimplicialThickening J} {p p' : i ⟶ j} {q q' : j ⟶ l} (u : p ⟶ p')
    (v : q ⟶ q') : p ≫ q ⟶ p' ≫ q' :=
  pathHom (Set.union_subset_union u.1.1.1 v.1.1.1)

theorem subsingleton_pathHom {i j : SimplicialThickening J} {p q : i ⟶ j} (u v : p ⟶ q) :
    u = v := by
  apply InducedCategory.hom_ext
  exact Subsingleton.elim _ _

/-- The path without intermediate vertex between the ends of two such paths lies in their
composite. -/
theorem edgePath_subset_comp {i j l : J} (h : i ≤ j) (h' : j ≤ l) :
    (edgePath i l (h.trans h')).I ⊆ (edgePath i j h ≫ edgePath j l h').I := by
  rintro t (rfl | rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The path of the elements of a chain. -/
def chainPath {a b : J} (t : Chain a b) : SimplicialThickening.mk a ⟶ ⟨b⟩ :=
  { I := t.set, left := t.left_mem, right := t.right_mem, left_le := t.left_le,
    le_right := t.le_right }

theorem insert_set_eq {a c b : J} (t : Chain c b) : ({a, c} : Set J) ∪ t.set = insert a t.set := by
  rw [Set.insert_union, Set.singleton_union, Set.insert_eq_of_mem t.left_mem]

theorem coh_congr (D : OrderData k J) {a b : J} {s t : Chain a b} (h : s = t) :
    s.coh D = t.coh D ≫ eqToHom (congrArg (Chain.value D) h).symm := by
  subst h
  simp

/-- Triangles with equal sides and corresponding isomorphisms are equal. -/
theorem tri_mk_eq {X Y Z : PrOp.Fam.{w} k} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {e e' : X ⟶ Z}
    {a : e ⟶ f ≫ g} {a' : e' ⟶ f' ≫ g'} (hf : f = f') (hg : g = g') (he : e = e')
    (ha : eqToHom he.symm ≫ a ≫ eqToHom (congrArg₂ (· ≫ ·) hf hg) = a') :
    (⟨X, Y, Z, f, g, e, a⟩ : Tri k) = ⟨X, Y, Z, f', g', e', a'⟩ := by
  subst hf hg he ha
  simp

/-! ### Isomorphisms between composites along chains -/

variable (D : OrderData k J)

/-- The isomorphism between the composites along two chains with the same ends. -/
def between {a b : J} (s t : Chain a b) : s.value D ⟶ t.value D :=
  Groupoid.inv (s.coh D) ≫ t.coh D

theorem coh_comp_between {a b : J} (s t : Chain a b) : s.coh D ≫ D.between s t = t.coh D := by
  rw [between, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

theorem between_eq {a b : J} {s t : Chain a b} {u : s.value D ⟶ t.value D}
    (h : s.coh D ≫ u = t.coh D) : D.between s t = u := by
  rw [between, ← h, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

theorem between_self {a b : J} (s : Chain a b) : D.between s s = 𝟙 _ :=
  D.between_eq (Category.comp_id _)

theorem between_comp {a b : J} (s t u : Chain a b) :
    D.between s t ≫ D.between t u = D.between s u :=
  (D.between_eq (by rw [← Category.assoc, coh_comp_between, coh_comp_between])).symm

theorem between_append {a b c : J} (s s' : Chain a b) (t t' : Chain b c) :
    D.between (s.append t) (s'.append t') =
      eqToHom (Chain.value_append D s t) ≫ hcomp (D.between s s') (D.between t t') ≫
        eqToHom (Chain.value_append D s' t').symm := by
  refine D.between_eq ?_
  have h : (s'.append t').coh D =
      D.cell s'.le t'.le ≫ hcomp (s'.coh D) (t'.coh D) ≫
        eqToHom (Chain.value_append D s' t').symm := by
    rw [← reassoc_of% (Chain.coh_append D s' t'), eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← Category.assoc, Chain.coh_append, h, Category.assoc, ← Category.assoc (hcomp _ _),
    ← hcomp_comp, coh_comp_between, coh_comp_between]

/-! ### From data to simplicial functors -/

variable [Finite J]

/-- The chain of the elements of a path. -/
def chainOf {i j : SimplicialThickening J} (p : i ⟶ j) : Chain i.as j.as :=
  (Chain.exists_set_eq (SimplicialThickening.Path.le p) p.I (Set.toFinite _) p.left p.right
    p.left_le p.le_right).choose

theorem set_chainOf {i j : SimplicialThickening J} (p : i ⟶ j) : (chainOf p).set = p.I :=
  (Chain.exists_set_eq (SimplicialThickening.Path.le p) p.I (Set.toFinite _) p.left p.right
    p.left_le p.le_right).choose_spec

theorem chainOf_eq {i j : SimplicialThickening J} (p : i ⟶ j) (s : Chain i.as j.as)
    (h : s.set = p.I) : chainOf p = s :=
  Chain.eq_of_set_eq _ _ ((set_chainOf p).trans h.symm)

theorem chainOf_comp {i j l : SimplicialThickening J} (p : i ⟶ j) (q : j ⟶ l) :
    chainOf (p ≫ q) = (chainOf p).append (chainOf q) :=
  chainOf_eq _ _ (by rw [Chain.set_append, set_chainOf, set_chainOf]; rfl)

theorem chainOf_id (i : SimplicialThickening J) : chainOf (𝟙 i) = Chain.nil i.as :=
  chainOf_eq _ _ rfl

omit [Finite J] in
theorem between_congr {a b : J} {s s' t t' : Chain a b} (hs : s = s') (ht : t = t') :
    D.between s t = eqToHom (congrArg (Chain.value D) hs) ≫ D.between s' t' ≫
      eqToHom (congrArg (Chain.value D) ht).symm := by
  subst hs ht
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

/-- The functor from the paths from `i` to `j` to the morphisms of families: composites along
paths and the isomorphisms between them. -/
def pathFunctor (i j : SimplicialThickening J) : (i ⟶ j) ⥤ (D.obj i.as ⟶ D.obj j.as) where
  obj p := (chainOf p).value D
  map {p q} _ := D.between (chainOf p) (chainOf q)
  map_id _ := D.between_self _
  map_comp _ _ := (D.between_comp _ _ _).symm

theorem pathFunctor_id_obj (i : SimplicialThickening J) :
    (D.pathFunctor i i).obj (𝟙 i) = 𝟙 (D.obj i.as) :=
  congrArg (Chain.value D) (chainOf_id i)

theorem pathFunctor_comp_obj {i j l : SimplicialThickening J} (p : i ⟶ j) (q : j ⟶ l) :
    (D.pathFunctor i l).obj (p ≫ q) =
      (D.pathFunctor i j).obj p ≫ (D.pathFunctor j l).obj q :=
  (congrArg (Chain.value D) (chainOf_comp p q)).trans (Chain.value_append D _ _)

theorem pathFunctor_comp_map {i j l : SimplicialThickening J} {p p' : i ⟶ j} {q q' : j ⟶ l}
    (u : p ⟶ p') (v : q ⟶ q') (uv : p ≫ q ⟶ p' ≫ q') :
    (D.pathFunctor i l).map uv = eqToHom (D.pathFunctor_comp_obj p q) ≫
      hcomp ((D.pathFunctor i j).map u) ((D.pathFunctor j l).map v) ≫
        eqToHom (D.pathFunctor_comp_obj p' q').symm := by
  change D.between _ _ = _
  rw [D.between_congr (chainOf_comp p q) (chainOf_comp p' q'), between_append]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

end OrderData

namespace OrderData

variable {k : Type w} [CommRing k] {J : Type (w + 1)} [LinearOrder J] [Finite J]

/-- The simplicial functor from the simplicial thickening of `J` of a diagram indexed by `J`. -/
def toFunctor (D : OrderData k J) :
    EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (PrOp.Fam.{w} k) where
  obj i := D.obj i.as
  map i j := nerveMap (D.pathFunctor i j)
  map_id i := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    refine CategoryTheory.Functor.ext (fun _ => D.pathFunctor_id_obj i) fun _ _ _ => ?_
    exact (D.between_self _).trans (id_eq_eqToHom_comp_id_comp _)
  map_comp i j l := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun st => ?_)
    obtain ⟨s, t⟩ := st
    exact CategoryTheory.Functor.ext (fun a => D.pathFunctor_comp_obj (s.obj a) (t.obj a))
      fun a b f => D.pathFunctor_comp_map (s.map f) (t.map f)
        ((SimplicialThickening.compFunctor i j l).map (X := (s.obj a, t.obj a))
          (Y := (s.obj b, t.obj b)) (s.map f, t.map f))

/-! ### From simplicial functors to data -/

variable (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (PrOp.Fam.{w} k))

/-- The functor of a simplicial functor on the paths from `i` to `j`. -/
def homFunctor (i j : SimplicialThickening J) : (i ⟶ j) ⥤ (S.obj i ⟶ S.obj j) :=
  (nerveFunctor.map_surjective (X := Cat.of (i ⟶ j)) (Y := Cat.of (S.obj i ⟶ S.obj j))
    (S.map i j)).choose.toFunctor

omit [Finite J] in
theorem nerveMap_homFunctor (i j : SimplicialThickening J) :
    nerveMap (homFunctor S i j) = S.map i j :=
  (nerveFunctor.map_surjective (X := Cat.of (i ⟶ j)) (Y := Cat.of (S.obj i ⟶ S.obj j))
    (S.map i j)).choose_spec

omit [Finite J] in
theorem homFunctor_id_obj (i : SimplicialThickening J) :
    (homFunctor S i i).obj (𝟙 i) = 𝟙 (S.obj i) := by
  have h := ConcreteCategory.congr_hom (congr_app (S.map_id i) (op ⦋0⦌))
    (show (𝟙_ SSet.{w + 1}).obj (op ⦋0⦌) from PUnit.unit)
  rw [← nerveMap_homFunctor S i i] at h
  exact congrArg (fun F : ComposableArrows (S.obj i ⟶ S.obj i) 0 => F.obj 0) h

omit [Finite J] in
theorem homFunctor_comp_obj {i j l : SimplicialThickening J} (p : i ⟶ j) (q : j ⟶ l) :
    (homFunctor S i l).obj (p ≫ q) = (homFunctor S i j).obj p ≫ (homFunctor S j l).obj q := by
  have h := ConcreteCategory.congr_hom (congr_app (S.map_comp i j l) (op ⦋0⦌))
    (show ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] l) : SSet.{w + 1}).obj (op ⦋0⦌) from
      (ComposableArrows.mk₀ p, ComposableArrows.mk₀ q))
  rw [← nerveMap_homFunctor S i j, ← nerveMap_homFunctor S j l, ← nerveMap_homFunctor S i l] at h
  exact congrArg (fun F : ComposableArrows (S.obj i ⟶ S.obj l) 0 => F.obj 0) h

omit [Finite J] in
theorem homFunctor_comp_map {i j l : SimplicialThickening J} {p p' : i ⟶ j} {q q' : j ⟶ l}
    (u : p ⟶ p') (v : q ⟶ q') (uv : p ≫ q ⟶ p' ≫ q') :
    (homFunctor S i l).map uv = eqToHom (homFunctor_comp_obj S p q) ≫
      hcomp ((homFunctor S i j).map u) ((homFunctor S j l).map v) ≫
        eqToHom (homFunctor_comp_obj S p' q').symm := by
  obtain rfl : uv = (SimplicialThickening.compFunctor i j l).map (X := (p, q)) (Y := (p', q'))
      (u, v) := by
    apply InducedCategory.hom_ext
    exact Subsingleton.elim _ _
  have h := ConcreteCategory.congr_hom (congr_app (S.map_comp i j l) (op ⦋1⦌))
    (show ((i ⟶[SSet] j) ⊗ (j ⟶[SSet] l) : SSet.{w + 1}).obj (op ⦋1⦌) from
      (ComposableArrows.mk₁ u, ComposableArrows.mk₁ v))
  rw [← nerveMap_homFunctor S i j, ← nerveMap_homFunctor S j l, ← nerveMap_homFunctor S i l] at h
  exact Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))

omit [Finite J] in
theorem hcomp_homFunctor_map {i j l : SimplicialThickening J} {p p' : i ⟶ j} {q q' : j ⟶ l}
    (u : p ⟶ p') (v : q ⟶ q') :
    hcomp ((homFunctor S i j).map u) ((homFunctor S j l).map v) =
      eqToHom (homFunctor_comp_obj S p q).symm ≫
        (homFunctor S i l).map (compHom u v) ≫ eqToHom (homFunctor_comp_obj S p' q') := by
  rw [homFunctor_comp_map S u v (compHom u v)]
  simp

omit [Finite J] in
theorem homFunctor_map_eq_eqToHom {i j : SimplicialThickening J} {p q : i ⟶ j} (u : p ⟶ q)
    (h : p = q) : (homFunctor S i j).map u = eqToHom (congrArg _ h) := by
  subst h
  rw [subsingleton_pathHom u (𝟙 p)]
  exact (homFunctor S i j).map_id p

omit [Finite J] in
/-- The isomorphisms of a simplicial functor at the maps between paths satisfy the equation of
four elements. -/
theorem homFunctor_cocycle {i j l m : SimplicialThickening J} {p₀₁ : i ⟶ j} {p₁₂ : j ⟶ l}
    {p₂₃ : l ⟶ m} {p₀₂ : i ⟶ l} {p₁₃ : j ⟶ m} {p₀₃ : i ⟶ m} (a : p₀₂ ⟶ p₀₁ ≫ p₁₂)
    (b : p₁₃ ⟶ p₁₂ ≫ p₂₃) (c : p₀₃ ⟶ p₀₂ ≫ p₂₃) (d : p₀₃ ⟶ p₀₁ ≫ p₁₃) :
    ((homFunctor S i m).map c ≫ eqToHom (homFunctor_comp_obj S _ _)) ≫
        whiskerRight ((homFunctor S i l).map a ≫ eqToHom (homFunctor_comp_obj S _ _))
          ((homFunctor S l m).obj p₂₃) =
      ((homFunctor S i m).map d ≫ eqToHom (homFunctor_comp_obj S _ _)) ≫
        whiskerLeft ((homFunctor S i j).obj p₀₁)
          ((homFunctor S j m).map b ≫ eqToHom (homFunctor_comp_obj S _ _)) := by
  rw [whiskerRight_comp_eqToHom, whiskerLeft_comp_eqToHom,
    ← (homFunctor S l m).map_id p₂₃, ← (homFunctor S i j).map_id p₀₁,
    hcomp_homFunctor_map, hcomp_homFunctor_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  have hp : (p₀₁ ≫ p₁₂) ≫ p₂₃ = p₀₁ ≫ p₁₂ ≫ p₂₃ := Category.assoc _ _ _
  rw [subsingleton_pathHom (c ≫ _)
    ((d ≫ compHom (𝟙 p₀₁) b) ≫ eqToHom hp.symm),
    Functor.map_comp_assoc, eqToHom_map, eqToHom_trans]

/-- The diagram of a simplicial functor. -/
@[implicit_reducible] def ofFunctor : OrderData k J where
  obj i := S.obj ⟨i⟩
  map {i j} h := (homFunctor S ⟨i⟩ ⟨j⟩).obj (edgePath i j h)
  cell {i j l} h h' := (homFunctor S ⟨i⟩ ⟨l⟩).map
      (pathHom (edgePath_subset_comp h h')) ≫
    eqToHom (homFunctor_comp_obj S _ _)
  map_refl i := (congrArg _ (CoherentNerve.edgePath_self i le_rfl)).trans (homFunctor_id_obj S ⟨i⟩)
  cell_refl_left {i j} h := by
    have e : edgePath i j h = edgePath i i le_rfl ≫ edgePath i j h := by
      rw [CoherentNerve.edgePath_self, Category.id_comp]
    rw [homFunctor_map_eq_eqToHom S _ e, eqToHom_trans]
  cell_refl_right {i j} h := by
    have e : edgePath i j h = edgePath i j h ≫ edgePath j j le_rfl := by
      rw [CoherentNerve.edgePath_self, Category.comp_id]
    rw [homFunctor_map_eq_eqToHom S _ e, eqToHom_trans]
  cocycle {i j l m} h₁ h₂ h₃ x := by
    have e := congrArg (fun q => cellApp q x) (homFunctor_cocycle S
      (pathHom (edgePath_subset_comp h₁ h₂)) (pathHom (edgePath_subset_comp h₂ h₃))
      (pathHom (edgePath_subset_comp (h₁.trans h₂) h₃))
      (pathHom (edgePath_subset_comp h₁ (h₂.trans h₃))))
    simp only [cellApp_comp, cellApp_whiskerRight, cellApp_whiskerLeft] at e ⊢
    exact e

/-! ### The two constructions are inverse -/


omit [Finite J] in
theorem homFunctor_eq_of_nerveMap {i j : SimplicialThickening J}
    (G : (i ⟶ j) ⥤ (S.obj i ⟶ S.obj j)) (h : nerveMap G = S.map i j) : homFunctor S i j = G := by
  have e : nerveFunctor.map (homFunctor S i j).toCatHom = nerveFunctor.map G.toCatHom :=
    (nerveMap_homFunctor S i j).trans h.symm
  exact congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective e)

omit [Finite J] in
theorem value_single (D : OrderData k J) {a b : J} (h : a < b) :
    (Chain.cons b h (Chain.nil b)).value D = D.map h.le :=
  Category.comp_id _

omit [Finite J] in
theorem coh_single (D : OrderData k J) {a b : J} (h : a < b) :
    (Chain.cons b h (Chain.nil b)).coh D = eqToHom (value_single D h).symm := by
  change D.cell h.le le_rfl ≫ whiskerLeft (D.map h.le) (eqToHom (D.map_refl b)) = _
  rw [D.cell_refl_right, PrOp.Fam.whiskerLeft, ← eqToHom_refl (D.map h.le) rfl, hcomp_eqToHom]
  exact eqToHom_trans _ _

theorem chainOf_edgePath {a b : J} (h : a < b) :
    chainOf (edgePath a b h.le) = Chain.cons b h (Chain.nil b) :=
  chainOf_eq _ _ rfl

theorem value_chainOf_edgePath (D : OrderData k J) {a b : J} (h : a ≤ b) :
    (chainOf (edgePath a b h)).value D = D.map h := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [chainOf_eq (edgePath a a h) (Chain.nil a) (by simp [Chain.set, edgePath])]
    exact (D.map_refl a).symm
  · rw [chainOf_edgePath hlt]
    exact value_single D hlt

theorem coh_chainOf_edgePath (D : OrderData k J) {a b : J} (h : a ≤ b) :
    (chainOf (edgePath a b h)).coh D = eqToHom (value_chainOf_edgePath D h).symm := by
  rcases h.eq_or_lt with rfl | hlt
  · have e : chainOf (edgePath a a h) = Chain.nil a :=
      chainOf_eq _ _ (by simp [Chain.set, edgePath])
    rw [coh_congr D e]
    exact eqToHom_trans _ _
  · rw [coh_congr D (chainOf_edgePath hlt), coh_single D hlt]
    exact eqToHom_trans _ _

/-- Reading the simplicial functor of a diagram gives back the diagram. -/
theorem ofFunctor_toFunctor (D : OrderData k J) : ofFunctor (toFunctor D) = D := by
  have hF : ∀ i j, homFunctor (toFunctor D) i j = D.pathFunctor i j := fun i j =>
    homFunctor_eq_of_nerveMap (toFunctor D) (D.pathFunctor i j) rfl
  have hmap : ∀ {i j : J} (h : i ≤ j), (ofFunctor (toFunctor D)).map h = D.map h := fun {i j} h =>
    (congrArg (fun G : (SimplicialThickening.mk i ⟶ ⟨j⟩) ⥤ (D.obj i ⟶ D.obj j) =>
      G.obj (edgePath i j h)) (hF ⟨i⟩ ⟨j⟩)).trans (value_chainOf_edgePath D h)
  refine ext_of_tri fun i j l hij hjl => tri_mk_eq (hmap hij) (hmap hjl) (hmap (hij.trans hjl)) ?_
  change eqToHom _ ≫ ((homFunctor (toFunctor D) ⟨i⟩ ⟨l⟩).map
    (pathHom (edgePath_subset_comp hij hjl)) ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Functor.congr_hom (hF ⟨i⟩ ⟨l⟩)]
  have hb : D.between (chainOf (edgePath i l (hij.trans hjl)))
      (chainOf (edgePath i j hij ≫ edgePath j l hjl)) =
      eqToHom (value_chainOf_edgePath D (hij.trans hjl)) ≫ D.cell hij hjl ≫
        eqToHom (((congrArg (Chain.value D) (chainOf_comp _ _)).trans (Chain.value_append D _ _)
          ).trans (congrArg₂ (· ≫ ·) (value_chainOf_edgePath D hij)
            (value_chainOf_edgePath D hjl))).symm := by
    refine D.between_eq ?_
    rw [coh_chainOf_edgePath, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      coh_congr D (chainOf_comp (edgePath i j hij) (edgePath j l hjl))]
    rw [← cancel_mono (eqToHom ((congrArg (Chain.value D) (chainOf_comp _ _)).trans
      (Chain.value_append D _ _))), Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans,
      Chain.coh_append, coh_chainOf_edgePath, coh_chainOf_edgePath, hcomp_eqToHom]
  change eqToHom _ ≫ ((eqToHom _ ≫ D.between _ _ ≫ eqToHom _) ≫ eqToHom _) ≫ eqToHom _ = _
  rw [hb]
  exact (eqToHom_sandwich _ _ _ _ _ _ _ _ rfl).trans (Category.comp_id _)

omit [Finite J] in
theorem homFunctor_obj_eq_value {a b : J} (s : Chain a b)
    (p : SimplicialThickening.mk a ⟶ ⟨b⟩) (hp : p.I = s.set) :
    (homFunctor S ⟨a⟩ ⟨b⟩).obj p = s.value (ofFunctor S) := by
  induction s with
  | nil a =>
    obtain rfl : p = 𝟙 _ := SimplicialThickening.Path.ext hp
    exact homFunctor_id_obj S ⟨a⟩
  | cons c h t ih =>
    rename_i a b
    have hp' : p = edgePath a c h.le ≫ chainPath t := by
      refine SimplicialThickening.Path.ext ?_
      rw [hp]
      exact (insert_set_eq t).symm
    subst hp'
    rw [homFunctor_comp_obj, ih _ rfl]
    rfl

omit [Finite J] in
theorem coh_ofFunctor {a b : J} (s : Chain a b)
    (p : SimplicialThickening.mk a ⟶ ⟨b⟩) (hp : p.I = s.set) (u : edgePath a b s.le ⟶ p) :
    s.coh (ofFunctor S) =
      (homFunctor S ⟨a⟩ ⟨b⟩).map u ≫ eqToHom (homFunctor_obj_eq_value S s p hp) := by
  induction s with
  | nil a =>
    obtain rfl : p = 𝟙 _ := SimplicialThickening.Path.ext hp
    rw [homFunctor_map_eq_eqToHom S u (CoherentNerve.edgePath_self a _), eqToHom_trans]
    rfl
  | cons c h t ih =>
    rename_i a b
    have hp' : p = edgePath a c h.le ≫ chainPath t := by
      refine SimplicialThickening.Path.ext ?_
      rw [hp]
      exact (insert_set_eq t).symm
    subst hp'
    let v : edgePath c b t.le ⟶ chainPath t :=
      pathHom (by rintro x (rfl | rfl); exacts [t.left_mem, t.right_mem])
    change ((homFunctor S ⟨a⟩ ⟨b⟩).map (pathHom (edgePath_subset_comp h.le t.le)) ≫
        eqToHom (homFunctor_comp_obj S _ _)) ≫
      whiskerLeft ((homFunctor S ⟨a⟩ ⟨c⟩).obj (edgePath a c h.le)) (t.coh (ofFunctor S)) = _
    rw [ih _ rfl v, whiskerLeft_comp_eqToHom, ← (homFunctor S ⟨a⟩ ⟨c⟩).map_id,
      hcomp_homFunctor_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    rw [← Functor.map_comp_assoc]
    rw [subsingleton_pathHom (_ ≫ compHom _ v) u]
    rfl

/-- The simplicial functor of the diagram of a simplicial functor is that functor. -/
theorem toFunctor_ofFunctor : toFunctor (ofFunctor S) = S := by
  refine EnrichedFunctor.ext SSet (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (nerveMap_homFunctor S i j))
  refine congrArg nerveMap (CategoryTheory.Functor.ext
    (fun p => (homFunctor_obj_eq_value S (chainOf p) p (set_chainOf p).symm).symm)
    fun p q f => ?_)
  change (ofFunctor S).between (chainOf p) (chainOf q) = _
  let u : edgePath i.as j.as (chainOf p).le ⟶ p :=
    pathHom (by rintro x (rfl | rfl); exacts [p.left, p.right])
  refine between_eq _ ?_
  rw [coh_ofFunctor S (chainOf p) p (set_chainOf p).symm u,
    coh_ofFunctor S (chainOf q) q (set_chainOf q).symm (u ≫ f)]
  rw [Functor.map_comp, Category.assoc]
  exact comp_eqToHom_comp_eqToHom _ _ _ _

/-! ### Monotone maps -/

variable {K : Type (w + 1)} [LinearOrder K] [Finite K]

/-- The restriction of a diagram along a monotone map. -/
@[implicit_reducible] def comap (D : OrderData k J) (f : K →o J) : OrderData k K where
  obj i := D.obj (f i)
  map h := D.map (f.monotone h)
  cell h h' := D.cell (f.monotone h) (f.monotone h')
  map_refl i := D.map_refl (f i)
  cell_refl_left h := D.cell_refl_left (f.monotone h)
  cell_refl_right h := D.cell_refl_right (f.monotone h)
  cocycle h₁ h₂ h₃ x := D.cocycle (f.monotone h₁) (f.monotone h₂) (f.monotone h₃) x

omit [Finite J] [Finite K] in
theorem image_edgePath (f : K →o J) {a b : K} (h : a ≤ b) :
    (SimplicialThickening.functorMap f ⟨a⟩ ⟨b⟩).obj (edgePath a b h) =
      edgePath (f a) (f b) (f.monotone h) :=
  SimplicialThickening.Path.ext (Set.image_pair _ _ _)

omit [Finite J] [Finite K] in
/-- Reading a simplicial functor commutes with monotone maps. -/
theorem ofFunctor_comp (f : K →o J) :
    ofFunctor ((SimplicialThickening.functor f).comp SSet S) = (ofFunctor S).comap f := by
  have hF : ∀ a b, homFunctor ((SimplicialThickening.functor f).comp SSet S) a b =
      SimplicialThickening.functorMap f a b ⋙ homFunctor S ⟨f a.as⟩ ⟨f b.as⟩ := fun a b => by
    refine homFunctor_eq_of_nerveMap _ _ ?_
    change _ = nerveMap (SimplicialThickening.functorMap f a b) ≫ S.map ⟨f a.as⟩ ⟨f b.as⟩
    rw [← nerveMap_homFunctor S ⟨f a.as⟩ ⟨f b.as⟩]
    rfl
  have hmap : ∀ {a b : K} (h : a ≤ b),
      (ofFunctor ((SimplicialThickening.functor f).comp SSet S)).map h =
        ((ofFunctor S).comap f).map h := fun {a b} h =>
    (Functor.congr_obj (hF ⟨a⟩ ⟨b⟩) (edgePath a b h)).trans
      (congrArg (homFunctor S ⟨f a⟩ ⟨f b⟩).obj (image_edgePath f h))
  refine ext_of_tri fun a b c hab hbc =>
    tri_mk_eq (hmap hab) (hmap hbc) (hmap (hab.trans hbc)) ?_
  change eqToHom _ ≫ ((homFunctor ((SimplicialThickening.functor f).comp SSet S) ⟨a⟩ ⟨c⟩).map
    (pathHom (edgePath_subset_comp hab hbc)) ≫ eqToHom _) ≫ eqToHom _ = _
  rw [Functor.congr_hom (hF ⟨a⟩ ⟨c⟩)]
  have hcomp' : (SimplicialThickening.functorMap f ⟨a⟩ ⟨c⟩).obj
      (edgePath a b hab ≫ edgePath b c hbc) =
        edgePath (f a) (f b) (f.monotone hab) ≫ edgePath (f b) (f c) (f.monotone hbc) :=
    SimplicialThickening.Path.ext
      (by change f '' ({a, b} ∪ {b, c}) = {f a, f b} ∪ {f b, f c}
          rw [Set.image_union, Set.image_pair, Set.image_pair])
  have hu : (SimplicialThickening.functorMap f ⟨a⟩ ⟨c⟩).map
      (pathHom (edgePath_subset_comp hab hbc)) =
        eqToHom (image_edgePath f (hab.trans hbc)) ≫
          pathHom (edgePath_subset_comp (f.monotone hab) (f.monotone hbc)) ≫
            eqToHom hcomp'.symm :=
    subsingleton_pathHom _ _
  change eqToHom _ ≫ ((eqToHom _ ≫ (homFunctor S ⟨f a⟩ ⟨f c⟩).map
    ((SimplicialThickening.functorMap f ⟨a⟩ ⟨c⟩).map (pathHom (edgePath_subset_comp hab hbc))) ≫
      eqToHom _) ≫ eqToHom _) ≫ eqToHom _ = _
  rw [hu, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact (eqToHom_sandwich_eqToHom _ _ _ _ _ _ _ _ rfl _).trans (Category.id_comp _)

/-- The simplicial functor of a restricted diagram is the restricted simplicial functor. -/
theorem toFunctor_comap (D : OrderData k J) (f : K →o J) :
    toFunctor (D.comap f) = (SimplicialThickening.functor f).comp SSet (toFunctor D) := by
  have h := toFunctor_ofFunctor ((SimplicialThickening.functor f).comp SSet (toFunctor D))
  rw [ofFunctor_comp (toFunctor D) f, ofFunctor_toFunctor] at h
  exact h

/-- The numbers of four vertices in increasing order. -/
theorem monotone_four {n : ℕ} {a b c d : Fin (n + 1)} (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    Monotone ![a, b, c, d] :=
  Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> assumption

end OrderData

end FactorizationHomology.Bridge

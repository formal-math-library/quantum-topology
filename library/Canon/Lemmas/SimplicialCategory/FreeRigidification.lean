import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# The free simplicial category on a simplicial set

For a simplicial set `X` this file builds a simplicial category `SSet.FreeRigid.Carrier X` with
a map `SSet.FreeRigid.unit X : X ⟶ SimplicialNerve (Carrier X)` that is initial among maps from
`X` to coherent nerves: every `φ : X ⟶ SimplicialNerve E` factors as the unit followed by the
nerve of a unique simplicial functor `SSet.FreeRigid.desc φ : Carrier X → E`
(`unitFunctor_comp_desc`, `desc_unique`).

The objects are the vertices of `X`. For each simplicial degree `n` the `n`-simplices of the
mapping spaces are the morphisms of a category presented by generators and relations: a
generator is an `m`-simplex `σ` of `X`, two vertices `i`, `j` of `[m]` and an `n`-simplex of the
mapping space from `i` to `j` of the simplicial thickening of `[m]`; the relations say that each
simplex gives a functor out of its thickening and that these functors are compatible with the
simplicial operators of `X`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

namespace SSet.FreeRigid

/-! ### The category of `n`-simplices of a simplicial category -/

section Level

/-- The objects of an `SSet`-enriched category `E`, to carry the category whose morphisms are the
`n`-simplices of the mapping spaces of `E`. -/
@[nolint unusedArguments]
def Lev (E : Type u) [EnrichedCategory SSet.{u} E] (_ : SimplexCategoryᵒᵖ) : Type u := E

variable {E : Type u} [EnrichedCategory SSet.{u} E] (n : SimplexCategoryᵒᵖ)

/-- An object of `E` as an object of the category of `n`-simplices. -/
@[implicit_reducible]
def Lev.of (a : E) : Lev E n := a

/-- The object of `E` under an object of the category of `n`-simplices. -/
@[implicit_reducible]
def Lev.as {n : SimplexCategoryᵒᵖ} (a : Lev E n) : E := a

instance : CategoryStruct (Lev E n) where
  Hom a b := (a.as ⟶[SSet.{u}] b.as).obj n
  id a := (eId SSet.{u} a.as).app n PUnit.unit
  comp {a b c} f g := (eComp SSet.{u} a.as b.as c.as).app n ⟨f, g⟩

instance : Category (Lev E n) where
  id_comp {a b} f := congrArg (fun φ => φ.app n f) (e_id_comp SSet.{u} a.as b.as)
  comp_id {a b} f := congrArg (fun φ => φ.app n f) (e_comp_id SSet.{u} a.as b.as)
  assoc {a b c d} f g h :=
    congrArg (fun φ => φ.app n ⟨f, ⟨g, h⟩⟩) (e_assoc SSet.{u} a.as b.as c.as d.as)

variable {n}

/-- The functor between the categories of simplices of `E` induced by a simplicial operator. -/
def Lev.push {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') : Lev E n ⥤ Lev E n' where
  obj a := Lev.of n' a.as
  map {a b} f := (a.as ⟶[SSet.{u}] b.as).map ψ f
  map_id a := (NatTrans.naturality_apply (eId SSet.{u} a.as) ψ PUnit.unit).symm
  map_comp {a b c} f g :=
    (NatTrans.naturality_apply (eComp SSet.{u} a.as b.as c.as) ψ ⟨f, g⟩).symm

variable {C : Type u} [EnrichedCategory SSet.{u} C]

/-- The action of an enriched functor on a `k`-simplex of a mapping space, as a morphism of the
category of `k`-simplices. -/
def levMap (F : EnrichedFunctor SSet.{u} C E) (k : SimplexCategoryᵒᵖ) {a b : C}
    (f : Lev.of k a ⟶ Lev.of k b) : Lev.of k (F.obj a) ⟶ Lev.of k (F.obj b) :=
  (F.map a b).app k f

/-- An enriched functor preserves the identities of the categories of simplices. -/
theorem levMap_id (F : EnrichedFunctor SSet.{u} C E) (k : SimplexCategoryᵒᵖ) (a : C) :
    levMap F k (𝟙 (Lev.of k a)) = 𝟙 (Lev.of k (F.obj a)) :=
  congrArg (fun φ => φ.app k PUnit.unit) (F.map_id a)

/-- An enriched functor preserves the composition of the categories of simplices. -/
theorem levMap_comp (F : EnrichedFunctor SSet.{u} C E) (k : SimplexCategoryᵒᵖ) {a b c : C}
    (f : Lev.of k a ⟶ Lev.of k b) (g : Lev.of k b ⟶ Lev.of k c) :
    levMap F k (f ≫ g) = levMap F k f ≫ levMap F k g :=
  congrArg (fun φ => φ.app k ⟨f, g⟩) (F.map_comp a b c)

/-- Equal enriched functors act in the same way on simplices of mapping spaces, up to the
transport along the equality of their values on objects. -/
theorem levMap_congr {F G : EnrichedFunctor SSet.{u} C E} (h : F = G) (k : SimplexCategoryᵒᵖ)
    {a b : C} (f : Lev.of k a ⟶ Lev.of k b) :
    levMap F k f = eqToHom (by rw [h]) ≫ levMap G k f ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The action of an enriched functor on simplices of mapping spaces commutes with the
simplicial operators. -/
theorem levMap_push (F : EnrichedFunctor SSet.{u} C E) {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k')
    {a b : C} (f : Lev.of k a ⟶ Lev.of k b) :
    levMap F k' ((Lev.push ψ).map f) = (Lev.push ψ).map (levMap F k f) :=
  NatTrans.naturality_apply (F.map a b) ψ f

/-- A simplicial operator carries a conjugate by transports to the conjugate by the
corresponding transports. -/
theorem push_eqToHom_conj {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') {a b a' b' : E} (ha : a = a')
    (hb : b' = b) (f : Lev.of k a' ⟶ Lev.of k b') :
    (Lev.push ψ).map (eqToHom (congrArg (Lev.of (E := E) k) ha) ≫ f ≫
        eqToHom (congrArg (Lev.of (E := E) k) hb)) =
      eqToHom (congrArg (Lev.of (E := E) k') ha) ≫ (Lev.push ψ).map f ≫
        eqToHom (congrArg (Lev.of (E := E) k') hb) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.comp_id _).symm

/-- The transport of a mapping space along equalities of its two objects acts on simplices as
the conjugation by the transports in the category of simplices. -/
theorem eqToHom_app_lev {a a' b b' : E} (ha : a = a') (hb : b = b')
    (h : (a ⟶[SSet.{u}] b) = (a' ⟶[SSet.{u}] b')) (k : SimplexCategoryᵒᵖ)
    (f : Lev.of k a ⟶ Lev.of k b) :
    (eqToHom h).app k f =
      eqToHom (congrArg (Lev.of (E := E) k) ha.symm) ≫ f ≫
        eqToHom (congrArg (Lev.of (E := E) k) hb) := by
  subst ha hb
  simp

end Level

/-! ### Transports in a category -/

/-- Two conjugates by transports compose to the conjugate of the composite. -/
theorem eqToHom_conj_comp {C : Type*} [Category C] {a b c a' b' c' : C} (ha : a = a')
    (hb : b = b') (hb' : b' = b) (hc : c' = c) (f : a' ⟶ b') (g : b' ⟶ c') :
    (eqToHom ha ≫ f ≫ eqToHom hb') ≫ (eqToHom hb ≫ g ≫ eqToHom hc) =
      eqToHom ha ≫ (f ≫ g) ≫ eqToHom hc := by
  subst ha hb hc
  simp

/-- A conjugate by transports followed by a second one, through a different middle object,
is the conjugate of the composite with the transports in the middle. -/
theorem eqToHom_conj_comp₂ {C : Type*} [Category C] {ax dx dy ay si sj az dz : C}
    (h1 : ax = dx) (h2 : dy = ay) (h3 : ay = si) (h4 : sj = az) (h5 : dy = si) (h6 : sj = dz)
    (h7 : dz = az) (f : dx ⟶ dy) (l : si ⟶ sj) :
    (eqToHom h1 ≫ f ≫ eqToHom h2) ≫ (eqToHom h3 ≫ l ≫ eqToHom h4) =
      eqToHom h1 ≫ (f ≫ eqToHom h5 ≫ l ≫ eqToHom h6) ≫ eqToHom h7 := by
  subst h1 h2 h3 h4 h7
  simp

/-- Conjugating by transports and then by the inverse transports gives the morphism back. -/
theorem eqToHom_conj_conj {C : Type*} [Category C] {a b a' b' : C} (ha : a = a') (hb : b = b')
    (f : a' ⟶ b') :
    eqToHom ha.symm ≫ (eqToHom ha ≫ f ≫ eqToHom hb.symm) ≫ eqToHom hb = f := by
  subst ha hb
  simp

/-! ### Generators and relations -/

/-- The simplicial thickening of `[m]`, in the universe `u`. -/
abbrev Thick (m : ℕ) : Type u := SimplicialThickening (ULift.{u} (Fin (m + 1)))

/-- The enriched functor between thickenings induced by a map of the simplex category. -/
abbrev thickMap {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    EnrichedFunctor SSet.{u} (Thick.{u} m') (Thick.{u} m) :=
  SimplicialThickening.functor θ.toOrderHom.uliftMap

variable (X : SSet.{u})

/-- The vertex of a simplex of `X` at an index. -/
def vtx {m : ℕ} (σ : X _⦋m⦌) (i : Thick.{u} m) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i.as.down).op σ

/-- A generator, at simplicial level `n`, of the free simplicial category on `X` from `x` to
`y`: a simplex `σ` of `X`, two of its vertices `i`, `j` sitting at `x` and `y`, and an
`n`-simplex of the mapping space of the thickening from `i` to `j`. -/
structure Gen (n : SimplexCategoryᵒᵖ) (x y : X _⦋0⦌) : Type u where
  /-- The dimension of the simplex. -/
  m : ℕ
  /-- The simplex of `X`. -/
  σ : X _⦋m⦌
  /-- The index of the source. -/
  i : Thick.{u} m
  /-- The index of the target. -/
  j : Thick.{u} m
  /-- The simplex of the mapping space of the thickening. -/
  p : (i ⟶[SSet.{u}] j).obj n
  /-- The source index sits at `x`. -/
  src : vtx X σ i = x
  /-- The target index sits at `y`. -/
  tgt : vtx X σ j = y

/-- The vertices of `X`, to carry the quiver of generators at level `n`. -/
@[nolint unusedArguments]
def GenOb (X : SSet.{u}) (_ : SimplexCategoryᵒᵖ) : Type u := X _⦋0⦌

instance (n : SimplexCategoryᵒᵖ) : Quiver (GenOb X n) := ⟨fun x y => Gen X n x y⟩

variable {X}

/-- A vertex of `X` as an object of the path category of the generators at level `n`. -/
@[implicit_reducible]
def pOb (n : SimplexCategoryᵒᵖ) (x : X _⦋0⦌) : Paths (GenOb X n) := x

/-- A generator as a morphism of the path category. -/
def Gen.hom {n : SimplexCategoryᵒᵖ} {x y : X _⦋0⦌} (g : Gen X n x y) : pOb n x ⟶ pOb n y :=
  (Paths.of (GenOb X n)).map g

/-- The functor out of the path category induced by a map of the generators sends a generator
to its image. -/
theorem Gen.lift_hom {C : Type*} [Category C] {k : SimplexCategoryᵒᵖ} (F : GenOb X k ⥤q C)
    {x y : X _⦋0⦌} (g : Gen X k x y) : (Paths.lift F).map g.hom = F.map g :=
  Paths.lift_toPath F g

variable (X)

/-- The relations of the free simplicial category on `X` at level `n`: composition and
identities inside one simplex, and compatibility with the simplicial operators of `X`. -/
inductive Rel (n : SimplexCategoryᵒᵖ) : HomRel (Paths (GenOb X n))
  | comp {m : ℕ} (σ : X _⦋m⦌) (i j k : Thick.{u} m) (p : (i ⟶[SSet.{u}] j).obj n)
      (q : (j ⟶[SSet.{u}] k).obj n) {x y z : X _⦋0⦌} (hx : vtx X σ i = x) (hy : vtx X σ j = y)
      (hz : vtx X σ k = z) :
      Rel n ((Gen.mk m σ i j p hx hy).hom ≫ (Gen.mk m σ j k q hy hz).hom)
        (Gen.mk m σ i k ((eComp SSet.{u} i j k).app n ⟨p, q⟩) hx hz).hom
  | id {m : ℕ} (σ : X _⦋m⦌) (i : Thick.{u} m) {x : X _⦋0⦌} (hx : vtx X σ i = x) :
      Rel n (Gen.mk m σ i i ((eId SSet.{u} i).app n PUnit.unit) hx hx).hom (𝟙 (pOb n x))
  | nat {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (σ : X _⦋m⦌) (i j : Thick.{u} m')
      (p : (i ⟶[SSet.{u}] j).obj n) {x y : X _⦋0⦌}
      (hx : vtx X (X.map θ.op σ) i = x) (hy : vtx X (X.map θ.op σ) j = y)
      (hx' : vtx X σ ((thickMap θ).obj i) = x) (hy' : vtx X σ ((thickMap θ).obj j) = y) :
      Rel n (Gen.mk m' (X.map θ.op σ) i j p hx hy).hom
        (Gen.mk m σ ((thickMap θ).obj i) ((thickMap θ).obj j)
          (((thickMap θ).map i j).app n p) hx' hy').hom

/-- The category of `n`-simplices of the free simplicial category on `X`. -/
abbrev LevelCat (n : SimplexCategoryᵒᵖ) : Type u := CategoryTheory.Quotient (Rel X n)

variable {X}

/-- A vertex of `X` as an object of the category of `n`-simplices. -/
abbrev LevelCat.ob (n : SimplexCategoryᵒᵖ) (x : X _⦋0⦌) : LevelCat X n := ⟨pOb n x⟩

/-- The class of a generator. -/
def Gen.cls {n : SimplexCategoryᵒᵖ} {x y : X _⦋0⦌} (g : Gen X n x y) :
    LevelCat.ob n x ⟶ LevelCat.ob n y :=
  (CategoryTheory.Quotient.functor (Rel X n)).map g.hom

/-- The classes of two composable generators in one simplex compose to the class of the
composite. -/
theorem Gen.cls_comp {n : SimplexCategoryᵒᵖ} {m : ℕ} (σ : X _⦋m⦌) (i j k : Thick.{u} m)
    (p : (i ⟶[SSet.{u}] j).obj n) (q : (j ⟶[SSet.{u}] k).obj n) {x y z : X _⦋0⦌}
    (hx : vtx X σ i = x) (hy : vtx X σ j = y) (hz : vtx X σ k = z) :
    (Gen.mk m σ i j p hx hy).cls ≫ (Gen.mk m σ j k q hy hz).cls =
      (Gen.mk m σ i k ((eComp SSet.{u} i j k).app n ⟨p, q⟩) hx hz).cls :=
  ((CategoryTheory.Quotient.functor (Rel X n)).map_comp _ _).symm.trans
    (CategoryTheory.Quotient.sound _ (Rel.comp σ i j k p q hx hy hz))

/-- The class of the generator of an identity of a thickening is an identity. -/
theorem Gen.cls_id {n : SimplexCategoryᵒᵖ} {m : ℕ} (σ : X _⦋m⦌) (i : Thick.{u} m)
    {x : X _⦋0⦌} (hx : vtx X σ i = x) :
    (Gen.mk m σ i i ((eId SSet.{u} i).app n PUnit.unit) hx hx).cls = 𝟙 (LevelCat.ob n x) :=
  (CategoryTheory.Quotient.sound _ (Rel.id σ i hx)).trans
    ((CategoryTheory.Quotient.functor (Rel X n)).map_id _)

/-- The class of a generator on a simplex `θ^* σ` is the class of its image on `σ`. -/
theorem Gen.cls_nat {n : SimplexCategoryᵒᵖ} {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (σ : X _⦋m⦌)
    (i j : Thick.{u} m') (p : (i ⟶[SSet.{u}] j).obj n) {x y : X _⦋0⦌}
    (hx : vtx X (X.map θ.op σ) i = x) (hy : vtx X (X.map θ.op σ) j = y)
    (hx' : vtx X σ ((thickMap θ).obj i) = x) (hy' : vtx X σ ((thickMap θ).obj j) = y) :
    (Gen.mk m' (X.map θ.op σ) i j p hx hy).cls =
      (Gen.mk m σ ((thickMap θ).obj i) ((thickMap θ).obj j)
        (((thickMap θ).map i j).app n p) hx' hy').cls :=
  CategoryTheory.Quotient.sound _ (Rel.nat θ σ i j p hx hy hx' hy')

/-- Induction on the morphisms of a category of simplices of the free simplicial category: they
are composites of classes of generators. -/
theorem LevelCat.hom_induction {n : SimplexCategoryᵒᵖ}
    {motive : ∀ {x y : X _⦋0⦌}, (LevelCat.ob n x ⟶ LevelCat.ob n y) → Prop}
    (id : ∀ x : X _⦋0⦌, motive (𝟙 (LevelCat.ob n x)))
    (comp : ∀ {x y z : X _⦋0⦌} (f : LevelCat.ob n x ⟶ LevelCat.ob n y) (g : Gen X n y z),
      motive f → motive (f ≫ g.cls))
    {x y : X _⦋0⦌} (f : LevelCat.ob n x ⟶ LevelCat.ob n y) : motive f := by
  have key : ∀ {a b : Paths (GenOb X n)} (w : a ⟶ b),
      motive (x := a) (y := b) ((CategoryTheory.Quotient.functor (Rel X n)).map w) := by
    intro a b w
    induction w using Paths.induction with
    | id => exact id _
    | comp p q hp =>
      rw [CategoryTheory.Functor.map_comp]
      exact comp _ q hp
  obtain ⟨w, rfl⟩ := (CategoryTheory.Quotient.functor (Rel X n)).map_surjective f
  exact key w

/-! ### The simplicial operators on the mapping spaces -/

/-- The image of a generator under a simplicial operator. -/
def Gen.push {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') {x y : X _⦋0⦌} (g : Gen X n x y) :
    Gen X n' x y :=
  ⟨g.m, g.σ, g.i, g.j, (g.i ⟶[SSet.{u}] g.j).map ψ g.p, g.src, g.tgt⟩

/-- The identity operator fixes the generators. -/
theorem Gen.push_id {n : SimplexCategoryᵒᵖ} {x y : X _⦋0⦌} (g : Gen X n x y) :
    g.push (𝟙 n) = g := by
  cases g
  simp [Gen.push]

/-- The action of the simplicial operators on the generators is compatible with composition. -/
theorem Gen.push_comp {n n' n'' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') (ψ' : n' ⟶ n'')
    {x y : X _⦋0⦌} (g : Gen X n x y) : g.push (ψ ≫ ψ') = (g.push ψ).push ψ' := by
  cases g
  simp [Gen.push]
  rfl

/-- The map from the generators at level `n` to the category at level `n'` given by a simplicial
operator. -/
def pushQ {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') : GenOb X n ⥤q LevelCat X n' where
  obj x := LevelCat.ob n' x
  map g := (Gen.push ψ g).cls

/-- The functor between the categories of simplices of the free simplicial category induced by
a simplicial operator. -/
def lvl {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') : LevelCat X n ⥤ LevelCat X n' :=
  CategoryTheory.Quotient.lift (Rel X n) (Paths.lift (pushQ ψ)) (by
    rintro x y f g h
    cases h with
    | comp σ i j k p q hx hy hz =>
      rw [CategoryTheory.Functor.map_comp]
      refine (Gen.cls_comp σ i j k _ _ hx hy hz).trans ?_
      exact congrArg (fun t => (Gen.mk _ σ i k t hx hz).cls)
        (NatTrans.naturality_apply (eComp SSet.{u} i j k) ψ ⟨p, q⟩).symm
    | id σ i hx =>
      rw [CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (Gen.cls_id σ i hx)
      exact congrArg (fun t => (Gen.mk _ σ i i t hx hx).cls)
        (NatTrans.naturality_apply (eId SSet.{u} i) ψ PUnit.unit)
    | nat θ σ i j p hx hy hx' hy' =>
      refine (Gen.cls_nat θ σ i j _ hx hy hx' hy').trans ?_
      exact congrArg (fun t => (Gen.mk _ σ _ _ t hx' hy').cls)
        (NatTrans.naturality_apply ((thickMap θ).map i j) ψ p).symm)

/-- The action of a simplicial operator on the simplices of a mapping space. -/
def lvlMap {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') {x y : X _⦋0⦌}
    (f : LevelCat.ob n x ⟶ LevelCat.ob n y) : LevelCat.ob n' x ⟶ LevelCat.ob n' y :=
  (lvl ψ).map f

/-- A simplicial operator preserves identities. -/
@[simp]
theorem lvlMap_id' {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') (x : X _⦋0⦌) :
    lvlMap ψ (𝟙 (LevelCat.ob n x)) = 𝟙 (LevelCat.ob n' x) :=
  (lvl ψ).map_id _

/-- A simplicial operator preserves composition. -/
@[simp]
theorem lvlMap_comp' {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') {x y z : X _⦋0⦌}
    (f : LevelCat.ob n x ⟶ LevelCat.ob n y) (g : LevelCat.ob n y ⟶ LevelCat.ob n z) :
    lvlMap ψ (f ≫ g) = lvlMap ψ f ≫ lvlMap ψ g :=
  (lvl ψ).map_comp f g

/-- A simplicial operator sends the class of a generator to the class of its image. -/
@[simp]
theorem lvlMap_cls {n n' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') {x y : X _⦋0⦌} (g : Gen X n x y) :
    lvlMap ψ g.cls = (g.push ψ).cls := rfl

/-- The identity operator acts as the identity on the simplices of a mapping space. -/
theorem lvlMap_id (n : SimplexCategoryᵒᵖ) {x y : X _⦋0⦌}
    (f : LevelCat.ob n x ⟶ LevelCat.ob n y) : lvlMap (𝟙 n) f = f := by
  induction f using LevelCat.hom_induction with
  | id x => exact lvlMap_id' _ _
  | comp f g hf => rw [lvlMap_comp', hf, lvlMap_cls, Gen.push_id]

/-- The action of the simplicial operators on a mapping space is compatible with
composition. -/
theorem lvlMap_comp {n n' n'' : SimplexCategoryᵒᵖ} (ψ : n ⟶ n') (ψ' : n' ⟶ n'') {x y : X _⦋0⦌}
    (f : LevelCat.ob n x ⟶ LevelCat.ob n y) :
    lvlMap (ψ ≫ ψ') f = lvlMap ψ' (lvlMap ψ f) := by
  induction f using LevelCat.hom_induction with
  | id x => rw [lvlMap_id', lvlMap_id', lvlMap_id']
  | comp f g hf =>
    rw [lvlMap_comp', lvlMap_comp', lvlMap_comp', hf, lvlMap_cls, lvlMap_cls, lvlMap_cls,
      Gen.push_comp]

/-- The mapping space of the free simplicial category on `X` between two vertices. -/
def homSSet (x y : X _⦋0⦌) : SSet.{u} where
  obj n := LevelCat.ob n x ⟶ LevelCat.ob n y
  map ψ := ↾fun f => lvlMap ψ f
  map_id n := by
    ext f
    exact lvlMap_id n f
  map_comp ψ ψ' := by
    ext f
    exact lvlMap_comp ψ ψ' f

/-! ### The simplicial category -/

/-- The objects of the free simplicial category on `X`: its vertices. -/
structure Ob (X : SSet.{u}) : Type u where
  /-- The vertex. -/
  v : X _⦋0⦌

/-- The identity of the free simplicial category, as a map of simplicial sets. -/
def idHom (x : X _⦋0⦌) : 𝟙_ SSet.{u} ⟶ homSSet x x where
  app n := ↾fun _ => 𝟙 (LevelCat.ob n x)
  naturality n n' ψ := by
    ext a
    exact (lvlMap_id' ψ x).symm

/-- The composition of the free simplicial category, as a map of simplicial sets. -/
def compHom (x y z : X _⦋0⦌) : homSSet x y ⊗ homSSet y z ⟶ homSSet x z where
  app n := ↾fun p => p.1 ≫ p.2
  naturality n n' ψ := by
    ext p
    exact (lvlMap_comp' ψ p.1 p.2).symm

instance : EnrichedCategory SSet.{u} (Ob X) where
  Hom x y := homSSet x.v y.v
  id x := idHom x.v
  comp x y z := compHom x.v y.v z.v
  id_comp x y := by
    ext n f
    exact Category.id_comp (obj := LevelCat X n) f
  comp_id x y := by
    ext n f
    exact Category.comp_id (obj := LevelCat X n) f
  assoc w x y z := by
    ext n f
    exact Category.assoc (obj := LevelCat X n) f.1 f.2.1 f.2.2

/-- The free simplicial category on `X`: the vertices of `X`, with the ordinary category
underlying the enrichment. -/
abbrev Carrier (X : SSet.{u}) : Type u := ForgetEnrichment SSet.{u} (Ob X)

/-- A vertex of `X` as an object of the free simplicial category. -/
abbrev Carrier.of (x : X _⦋0⦌) : Carrier X := ForgetEnrichment.of SSet.{u} (Ob.mk x)

/-- The vertex of `X` under an object of the free simplicial category. -/
def Carrier.vertex (a : Carrier X) : X _⦋0⦌ := (ForgetEnrichment.to SSet.{u} a).v

/-! ### The unit -/

/-- The vertices of `θ^* σ` are those of `σ` at the images of the indices. -/
theorem vtx_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (σ : X _⦋m⦌) (i : Thick.{u} m') :
    vtx X (X.map θ.op σ) i = vtx X σ ((thickMap θ).obj i) := by
  unfold vtx
  rw [← Functor.map_comp_apply, ← op_comp]
  rfl

/-- The only vertex of a vertex is itself. -/
theorem vtx_zero (x : X _⦋0⦌) (i : Thick.{u} 0) : vtx X x i = x := by
  unfold vtx
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ i.as.down = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  simp

/-- The simplicial functor from the thickening of `[m]` to the free simplicial category on `X`
given by an `m`-simplex of `X`. -/
def unitFunctor {m : ℕ} (σ : X _⦋m⦌) : EnrichedFunctor SSet.{u} (Thick.{u} m) (Carrier X) where
  obj i := Carrier.of (vtx X σ i)
  map i j :=
    { app n := ↾fun p => (Gen.mk m σ i j p rfl rfl).cls
      naturality n n' ψ := by
        ext p
        rfl }
  map_id i := by
    ext n a
    exact Gen.cls_id σ i rfl
  map_comp i j k := by
    ext n p
    exact (Gen.cls_comp σ i j k p.1 p.2 rfl rfl rfl).symm

/-- The transport of a mapping space of the free simplicial category along equalities of its
objects sends the class of a generator to the class of the same generator. -/
theorem eqToHom_app_cls {a a' b b' : Carrier X} (ha : a = a') (hb : b = b')
    (h : (a ⟶[SSet.{u}] b) = (a' ⟶[SSet.{u}] b')) {n : SimplexCategoryᵒᵖ} {m : ℕ} (σ : X _⦋m⦌)
    (i j : Thick.{u} m) (p : (i ⟶[SSet.{u}] j).obj n) (hx : vtx X σ i = a.vertex)
    (hy : vtx X σ j = b.vertex) :
    (eqToHom h).app n (Gen.mk m σ i j p hx hy).cls =
      (Gen.mk m σ i j p (hx.trans (congrArg Carrier.vertex ha))
        (hy.trans (congrArg Carrier.vertex hb))).cls := by
  subst ha hb
  rfl

/-- The simplicial functor of the simplex `θ^* σ` is that of `σ` restricted along `θ`. -/
theorem unitFunctor_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (σ : X _⦋m⦌) :
    unitFunctor (X.map θ.op σ) = (thickMap θ).comp SSet.{u} (unitFunctor σ) := by
  refine EnrichedFunctor.ext SSet.{u} (fun i => congrArg Carrier.of (vtx_map θ σ i)) fun i j => ?_
  ext n p
  refine (eqToHom_app_cls (congrArg Carrier.of (vtx_map θ σ i))
    (congrArg Carrier.of (vtx_map θ σ j)) _ (X.map θ.op σ) i j p rfl rfl).trans ?_
  exact Gen.cls_nat θ σ i j p _ _ rfl rfl

/-- The unit of the free simplicial category: a simplex of `X` gives a simplex of the coherent
nerve. -/
def unit (X : SSet.{u}) : X ⟶ SimplicialNerve (Carrier X) where
  app n := ↾fun σ => unitFunctor (m := n.unop.len) σ
  naturality n n' ψ := by
    ext σ
    exact unitFunctor_map ψ.unop σ

/-! ### The universal property -/

section Desc

variable {E : Type u} [Category.{u} E] [SimplicialCategory E] (φ : X ⟶ SimplicialNerve E)

/-- The simplicial functor out of the thickening of `[m]` given by the image of an `m`-simplex
of `X` in a coherent nerve. -/
def simplexFunctor {m : ℕ} (σ : X _⦋m⦌) : EnrichedFunctor SSet.{u} (Thick.{u} m) E :=
  φ.app (op ⦋m⦌) σ

/-- The simplicial functor of the simplex `θ^* σ` is that of `σ` restricted along `θ`. -/
theorem simplexFunctor_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (σ : X _⦋m⦌) :
    simplexFunctor φ (X.map θ.op σ) = (thickMap θ).comp SSet.{u} (simplexFunctor φ σ) :=
  NatTrans.naturality_apply φ θ.op σ

/-- The object of `E` at a vertex of `X`. -/
def descObj (x : X _⦋0⦌) : E := (simplexFunctor φ x).obj ⟨⟨0⟩⟩

/-- The object of `E` at a vertex of a simplex is the value of the simplicial functor of the
simplex at the index of the vertex. -/
theorem descObj_vtx {m : ℕ} (σ : X _⦋m⦌) (i : Thick.{u} m) :
    descObj φ (vtx X σ i) = (simplexFunctor φ σ).obj i := by
  unfold descObj vtx
  rw [simplexFunctor_map]
  rfl

/-- The image of a generator of the free simplicial category in the category of simplices of
`E`. -/
def descQ (k : SimplexCategoryᵒᵖ) : GenOb X k ⥤q Lev E k where
  obj x := Lev.of k (descObj φ x)
  map g :=
    eqToHom (congrArg (Lev.of (E := E) k)
        ((congrArg (descObj φ) g.src.symm).trans (descObj_vtx φ g.σ g.i))) ≫
      levMap (simplexFunctor φ g.σ) k (a := g.i) (b := g.j) g.p ≫
      eqToHom (congrArg (Lev.of (E := E) k)
        ((congrArg (descObj φ) g.tgt.symm).trans (descObj_vtx φ g.σ g.j)).symm)

/-- The image of a generator, spelled out. -/
theorem descQ_map_mk (k : SimplexCategoryᵒᵖ) {m : ℕ} (σ : X _⦋m⦌) (i j : Thick.{u} m)
    (p : (i ⟶[SSet.{u}] j).obj k) {x y : X _⦋0⦌} (hx : vtx X σ i = x) (hy : vtx X σ j = y) :
    (descQ φ k).map (Gen.mk m σ i j p hx hy) =
      eqToHom (congrArg (Lev.of (E := E) k)
          ((congrArg (descObj φ) hx.symm).trans (descObj_vtx φ σ i))) ≫
        levMap (simplexFunctor φ σ) k (a := i) (b := j) p ≫
        eqToHom (congrArg (Lev.of (E := E) k)
          ((congrArg (descObj φ) hy.symm).trans (descObj_vtx φ σ j)).symm) := rfl

/-- The functor from the category of `k`-simplices of the free simplicial category on `X` to
that of `E` induced by a map from `X` to the coherent nerve of `E`. -/
def descLvl (k : SimplexCategoryᵒᵖ) : LevelCat X k ⥤ Lev E k :=
  CategoryTheory.Quotient.lift (Rel X k) (Paths.lift (descQ φ k)) (by
    rintro x y f g h
    cases h with
    | comp σ i j l p q hx hy hz =>
      rw [CategoryTheory.Functor.map_comp, Gen.lift_hom, Gen.lift_hom, Gen.lift_hom,
        descQ_map_mk, descQ_map_mk, descQ_map_mk]
      change _ = _ ≫ levMap (simplexFunctor φ σ) k
        ((show Lev.of k i ⟶ Lev.of k j from p) ≫ (show Lev.of k j ⟶ Lev.of k l from q)) ≫ _
      rw [levMap_comp]
      exact eqToHom_conj_comp _ _ _ _ _ _
    | id σ i hx =>
      rw [Gen.lift_hom, descQ_map_mk]
      change _ ≫ levMap (simplexFunctor φ σ) k (𝟙 (Lev.of k i)) ≫ _ = _
      rw [levMap_id]
      simp
      rfl
    | nat θ σ i j p hx hy hx' hy' =>
      rw [Gen.lift_hom, Gen.lift_hom, descQ_map_mk, descQ_map_mk,
        levMap_congr (simplexFunctor_map φ θ σ) k]
      simp
      rfl)

/-- The action of the induced functors on a mapping space of the free simplicial category. -/
def descMap (k : SimplexCategoryᵒᵖ) {x y : X _⦋0⦌} (f : LevelCat.ob k x ⟶ LevelCat.ob k y) :
    Lev.of k (descObj φ x) ⟶ Lev.of k (descObj φ y) :=
  (descLvl φ k).map f

/-- The induced maps of mapping spaces preserve identities. -/
theorem descMap_id (k : SimplexCategoryᵒᵖ) (x : X _⦋0⦌) :
    descMap φ k (𝟙 (LevelCat.ob k x)) = 𝟙 (Lev.of k (descObj φ x)) :=
  (descLvl φ k).map_id _

/-- The induced maps of mapping spaces preserve composition. -/
theorem descMap_comp (k : SimplexCategoryᵒᵖ) {x y z : X _⦋0⦌}
    (f : LevelCat.ob k x ⟶ LevelCat.ob k y) (g : LevelCat.ob k y ⟶ LevelCat.ob k z) :
    descMap φ k (f ≫ g) = descMap φ k f ≫ descMap φ k g :=
  (descLvl φ k).map_comp f g

/-- The induced map of mapping spaces on the class of a generator: the simplicial functor of
its simplex, up to transport. -/
theorem descMap_cls (k : SimplexCategoryᵒᵖ) {m : ℕ} (σ : X _⦋m⦌) (i j : Thick.{u} m)
    (p : (i ⟶[SSet.{u}] j).obj k) {x y : X _⦋0⦌} (hx : vtx X σ i = x) (hy : vtx X σ j = y) :
    descMap φ k (Gen.mk m σ i j p hx hy).cls =
      eqToHom (congrArg (Lev.of (E := E) k)
          ((congrArg (descObj φ) hx.symm).trans (descObj_vtx φ σ i))) ≫
        levMap (simplexFunctor φ σ) k (a := i) (b := j) p ≫
        eqToHom (congrArg (Lev.of (E := E) k)
          ((congrArg (descObj φ) hy.symm).trans (descObj_vtx φ σ j)).symm) :=
  (Gen.lift_hom (descQ φ k) _).trans (descQ_map_mk φ k σ i j p hx hy)

/-- The induced maps of mapping spaces commute with the simplicial operators. -/
theorem descMap_lvlMap {k k' : SimplexCategoryᵒᵖ} (ψ : k ⟶ k') {x y : X _⦋0⦌}
    (f : LevelCat.ob k x ⟶ LevelCat.ob k y) :
    descMap φ k' (lvlMap ψ f) = (Lev.push ψ).map (descMap φ k f) := by
  induction f using LevelCat.hom_induction with
  | id x =>
    rw [lvlMap_id', descMap_id, descMap_id]
    exact ((Lev.push ψ).map_id _).symm
  | comp f g hf =>
    rw [lvlMap_comp', descMap_comp, descMap_comp, hf, lvlMap_cls]
    obtain ⟨m, σ, i, j, p, hx, hy⟩ := g
    rw [Gen.push, descMap_cls, descMap_cls, CategoryTheory.Functor.map_comp]
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (push_eqToHom_conj ψ
      ((congrArg (descObj φ) hx.symm).trans (descObj_vtx φ σ i))
      ((congrArg (descObj φ) hy.symm).trans (descObj_vtx φ σ j)).symm
      (levMap (simplexFunctor φ σ) k p)).symm
    rw [← levMap_push]
    rfl

/-- The simplicial functor out of the free simplicial category on `X` induced by a map from `X`
to the coherent nerve of `E`. -/
def desc : EnrichedFunctor SSet.{u} (Carrier X) E where
  obj a := descObj φ a.vertex
  map a b :=
    { app k := ↾fun f => descMap φ k (x := a.vertex) (y := b.vertex) f
      naturality k k' ψ := by
        ext f
        exact descMap_lvlMap φ ψ f }
  map_id a := by
    ext k u
    exact descMap_id φ k a.vertex
  map_comp a b c := by
    ext k f
    exact descMap_comp φ k f.1 f.2

/-- The induced simplicial functor restricts, along the functor of a simplex of `X`, to the
image of that simplex in the coherent nerve. -/
theorem unitFunctor_comp_desc {m : ℕ} (σ : X _⦋m⦌) :
    (unitFunctor σ).comp SSet.{u} (desc φ) = simplexFunctor φ σ := by
  refine EnrichedFunctor.ext SSet.{u} (fun i => descObj_vtx φ σ i) fun i j => ?_
  ext k p
  refine (eqToHom_app_lev (descObj_vtx φ σ i) (descObj_vtx φ σ j) _ k _).trans ?_
  refine (congrArg (fun t => eqToHom (congrArg (Lev.of (E := E) k) (descObj_vtx φ σ i).symm) ≫ t ≫
    eqToHom (congrArg (Lev.of (E := E) k) (descObj_vtx φ σ j)))
    (descMap_cls φ k σ i j p rfl rfl)).trans ?_
  simp
  rfl

/-- A simplicial functor that restricts to the images of the simplices of `X` acts on the
mapping spaces as the induced functor does, up to transport. -/
theorem levMap_eq_of_unit (F : EnrichedFunctor SSet.{u} (Carrier X) E)
    (hF : ∀ {m : ℕ} (σ : X _⦋m⦌), (unitFunctor σ).comp SSet.{u} F = simplexFunctor φ σ)
    (hobj : ∀ x : X _⦋0⦌, F.obj (Carrier.of x) = descObj φ x) (k : SimplexCategoryᵒᵖ)
    {x y : X _⦋0⦌} (f : LevelCat.ob k x ⟶ LevelCat.ob k y) :
    levMap F k (a := Carrier.of x) (b := Carrier.of y) f =
      eqToHom (congrArg (Lev.of (E := E) k) (hobj x)) ≫ descMap φ k f ≫
        eqToHom (congrArg (Lev.of (E := E) k) (hobj y).symm) := by
  induction f using LevelCat.hom_induction with
  | id x =>
    refine (levMap_id F k (Carrier.of x)).trans ?_
    rw [descMap_id]
    simp
  | comp f g hf =>
    refine (levMap_comp F k (a := Carrier.of _) (b := Carrier.of _) (c := Carrier.of _)
      f g.cls).trans ?_
    rw [hf, descMap_comp]
    obtain ⟨m, σ, i, j, p, hx, hy⟩ := g
    subst hx hy
    rw [descMap_cls]
    refine (congrArg (_ ≫ ·) (levMap_congr (hF σ) k (a := i) (b := j) p)).trans ?_
    exact eqToHom_conj_comp₂ _ _ _ _ _ _ _ _ _

/-- The induced simplicial functor is the only one that restricts to the images of the
simplices of `X`. -/
theorem desc_unique (F : EnrichedFunctor SSet.{u} (Carrier X) E)
    (hF : ∀ {m : ℕ} (σ : X _⦋m⦌), (unitFunctor σ).comp SSet.{u} F = simplexFunctor φ σ) :
    F = desc φ := by
  have hobj : ∀ x : X _⦋0⦌, F.obj (Carrier.of x) = descObj φ x := fun x => by
    have h := congrArg (fun G : EnrichedFunctor SSet.{u} (Thick.{u} 0) E => G.obj ⟨⟨0⟩⟩) (hF x)
    refine Eq.trans ?_ h
    exact congrArg (fun v => F.obj (Carrier.of v)) (vtx_zero x ⟨⟨0⟩⟩).symm
  refine EnrichedFunctor.ext SSet.{u} (fun a => hobj a.vertex) fun a b => ?_
  ext k f
  refine (eqToHom_app_lev (hobj a.vertex) (hobj b.vertex) _ k _).trans ?_
  refine (congrArg (fun t => eqToHom (congrArg (Lev.of (E := E) k) (hobj a.vertex).symm) ≫ t ≫
    eqToHom (congrArg (Lev.of (E := E) k) (hobj b.vertex)))
    (levMap_eq_of_unit φ F hF hobj k f)).trans ?_
  exact eqToHom_conj_conj _ _ _

end Desc

end SSet.FreeRigid

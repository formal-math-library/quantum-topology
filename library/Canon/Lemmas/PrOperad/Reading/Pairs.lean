/-
Pairs of readings and their products.
-/
import Canon.Lemmas.PrOperad.Reading.Tuples

/-!
# Products of readings

A functor of two variables that corresponds to the value at a morphism from two copies of an object
to the object multiplies readings that depend on different members.

* `IsOperadic.pair r s`: the reading with the components `r` and `s` in the frame of two copies.
* `IsOperadic.Product`: a multiplication, with `Product.mul r s` the product of two readings.
* `IsOperadic.Product.cellApp_cell_mul`: the isomorphism of a path of products.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam CellMap

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hC → Prop} {k : Type w} [CommRing k]
  {D : CellMap k (familyPart Q : SSet.{w + 2})} {M : C} {A : CategoryTheory.Pr.{w, w, w+1} k}

/-- Two readings depend on different members. -/
structure Apart {G : Frame D} {M' : C} {A' : CategoryTheory.Pr.{w, w, w+1} k}
    {a : MemberFrame D M A} {b : MemberFrame D M' A'} (r : G ⟶ a.frame) (s : G ⟶ b.frame) :
    Prop where
  hom : ∀ i, OperadicNerve.Fam.Hom.index r.hom i = some 0 →
    OperadicNerve.Fam.Hom.index s.hom i = some 0 → False
  read : ∀ i, Hom.index r.read i = some 0 → Hom.index s.read i = some 0 → False

section

variable {a : MemberFrame D M A} {G E : Frame D} {r s : G ⟶ a.frame}

theorem Apart.symm (hrs : Apart r s) : Apart s r :=
  ⟨fun i h h' => hrs.hom i h' h, fun i h h' => hrs.read i h' h⟩

/-- The isomorphism of a path after a reading. -/
theorem heq_cell_precomp (f : E ⟶ G) {r' s' : E ⟶ a.frame} (hr : f ≫ r = r') (hs : f ≫ s = s')
    (γ : Path r.hom s.hom) (γ' : Path r'.hom s'.hom) (hγ : ∀ t, γ' t = f.hom ≫ γ t)
    {x : E.fam.total} {y : G.fam.total} (hy : (Hom.functor f.read).obj x = y) :
    HEq (cellApp (Frame.cell r' s' γ') x 0) (cellApp (Frame.cell r s γ) y 0) := by
  subst hr hs hy
  have e : γ' = pathPrecomp (fullPart Q).continuous_comp f.hom γ rfl rfl := Path.ext (funext hγ)
  subst e
  exact heq_of_eq (congrFun ((congrArg (cellApp · x) (Frame.cell_precomp f γ)).trans
    (cellApp_whiskerLeft _ _ x)) 0)

end

namespace MemberFrame

variable (a : MemberFrame D M A)

/-- Two copies of a frame. -/
def two (j : Fin 2) : MemberFrame D M (![A, A] j) :=
  match j with
  | 0 => a
  | 1 => a

/-- Three copies of a frame. -/
def three (j : Fin 3) : MemberFrame D M (![A, A, A] j) :=
  match j with
  | 0 => a
  | 1 => a
  | 2 => a

end MemberFrame

namespace IsOperadic

variable (h : IsOperadic D) (a : MemberFrame D M A) (h₂ : Q (OperadicNerve.Fam.copies U hC 2 M))

/-- The frame of two copies of an object. -/
abbrev frame₂ : Frame D :=
  h.frame ⟨_, h₂⟩ a.two

variable {a} {G : Frame D}

/-- Two readings of the members of the frame of two copies. -/
def vec₂ (r s : G ⟶ a.frame) (j : Fin 2) : G ⟶ (a.two j).frame :=
  match j with
  | 0 => r
  | 1 => s

theorem isApart_vec₂ {r s : G ⟶ a.frame} (hrs : Apart r s) :
    IsApart (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) (vec₂ r s) where
  hom i j j' hj hj' := by
    fin_cases j <;> fin_cases j'
    · rfl
    · exact (hrs.hom i hj hj').elim
    · exact (hrs.hom i hj' hj).elim
    · rfl
  read i j j' hj hj' := by
    fin_cases j <;> fin_cases j'
    · rfl
    · exact (hrs.read i hj hj').elim
    · exact (hrs.read i hj' hj).elim
    · rfl

/-- The reading with two given components. -/
def pair (r s : G ⟶ a.frame) (hrs : Apart r s) : G ⟶ h.frame₂ a h₂ :=
  h.tuple (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) (vec₂ r s) (isApart_vec₂ h₂ hrs)

/-- The first projection. -/
def fst : h.frame₂ a h₂ ⟶ a.frame :=
  h.toMember (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) a.two 0

/-- The second projection. -/
def snd : h.frame₂ a h₂ ⟶ a.frame :=
  h.toMember (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) a.two 1

theorem pair_comp_fst (r s : G ⟶ a.frame) (hrs : Apart r s) :
    h.pair h₂ r s hrs ≫ h.fst h₂ = r :=
  h.tuple_comp_toMember (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) (vec₂ r s)
    (isApart_vec₂ h₂ hrs) 0

theorem pair_comp_snd (r s : G ⟶ a.frame) (hrs : Apart r s) :
    h.pair h₂ r s hrs ≫ h.snd h₂ = s :=
  h.tuple_comp_toMember (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) (vec₂ r s)
    (isApart_vec₂ h₂ hrs) 1

theorem hom_ext₂ {f g : G ⟶ h.frame₂ a h₂} (h₀ : f ≫ h.fst h₂ = g ≫ h.fst h₂)
    (h₁ : f ≫ h.snd h₂ = g ≫ h.snd h₂) : f = g :=
  h.hom_ext (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) fun j => by
    fin_cases j
    exacts [h₀, h₁]

theorem comp_pair {E : Frame D} (f : E ⟶ G) (r s : G ⟶ a.frame) (hrs : Apart r s)
    (hrs' : Apart (f ≫ r) (f ≫ s)) :
    f ≫ h.pair h₂ r s hrs = h.pair h₂ (f ≫ r) (f ≫ s) hrs' :=
  h.hom_ext₂ h₂
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (h.pair_comp_fst h₂ r s hrs)).trans
      (h.pair_comp_fst h₂ (f ≫ r) (f ≫ s) hrs').symm))
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (h.pair_comp_snd h₂ r s hrs)).trans
      (h.pair_comp_snd h₂ (f ≫ r) (f ≫ s) hrs').symm))

/-- Two paths between readings of members. -/
def path₂ {r s r' s' : G ⟶ a.frame} (γ : Path r.hom r'.hom) (δ : Path s.hom s'.hom) (j : Fin 2) :
    Path (vec₂ r s j).hom (vec₂ r' s' j).hom :=
  match j with
  | 0 => γ
  | 1 => δ

/-- The path of pairs with given components. -/
def pairPath {r s r' s' : G ⟶ a.frame} (hrs : Apart r s) (hrs' : Apart r' s')
    (γ : Path r.hom r'.hom) (δ : Path s.hom s'.hom) :
    Path (h.pair h₂ r s hrs).hom (h.pair h₂ r' s' hrs').hom :=
  OperadicNerve.Fam.Hom.tuplePath (Y := OperadicNerve.Fam.copies U hC 2 M) (path₂ γ δ)

theorem pairPath_comp_memberHom {r s r' s' : G ⟶ a.frame} (hrs : Apart r s) (hrs' : Apart r' s')
    (γ : Path r.hom r'.hom) (δ : Path s.hom s'.hom) (t : unitInterval) (j : Fin 2) :
    h.pairPath h₂ hrs hrs' γ δ t ≫
        OperadicNerve.Fam.memberHom (OperadicNerve.Fam.copies U hC 2 M) j = path₂ γ δ j t := by
  have e := fun j : Fin 2 => (OperadicNerve.Fam.Hom.index_eq_of_path (path₂ γ δ j) t 0).trans
    (congrArg _ (path₂ γ δ j).source)
  exact OperadicNerve.Fam.Hom.tuple_comp_memberHom (Y := OperadicNerve.Fam.copies U hC 2 M)
    (f := fun j => path₂ γ δ j t) (fun i j j' hj hj' => (isApart_vec₂ h₂ hrs).hom i j j'
      ((congrFun (e j) i).symm.trans hj) ((congrFun (e j') i).symm.trans hj')) j

omit h₂ in
/-- The projections of the frame of a family to different members are apart. -/
theorem apart_proj {X : {X : OperadicNerve.Fam U hC // Q X}}
    {B : Fin X.1.1 → CategoryTheory.Pr.{w, w, w+1} k} (A : ∀ j, MemberFrame D (X.1.2 j) (B j))
    {i j : Fin X.1.1} (hij : i ≠ j) : Apart (h.toMember A i) (h.toMember A j) where
  hom l hi hj := by
    have hi := (OperadicNerve.Fam.index_memberHom X.1 i l).symm.trans hi
    have hj := (OperadicNerve.Fam.index_memberHom X.1 j l).symm.trans hj
    split_ifs at hi hj with h₁ h₂
    exact hij (h₁.symm.trans h₂)
  read l hi hj := by
    have hi := (Hom.index_proj (of B) i l).symm.trans hi
    have hj := (Hom.index_proj (of B) j l).symm.trans hj
    split_ifs at hi hj with h₁ h₂
    exact hij (h₁.symm.trans h₂)

/-- The first component of the isomorphism of a path of pairs. -/
theorem cellApp_cell_zero {f g : G ⟶ h.frame₂ a h₂} {r s : G ⟶ a.frame} (ε : Path f.hom g.hom)
    (γ : Path r.hom s.hom) (hr : f ≫ h.fst h₂ = r) (hs : g ≫ h.fst h₂ = s)
    (hγ : ∀ t, ε t ≫ (h.fst (a := a) h₂).hom = γ t) (x : G.fam.total) :
    HEq (cellApp (Frame.cell f g ε) x (0 : Fin 2)) (cellApp (Frame.cell r s γ) x 0) := by
  subst hr hs
  refine heq_of_eq ((h.cellApp_cell (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) ε x 0).trans ?_)
  have e : pathPostcomp (fullPart Q).continuous_comp ε (h.fst (a := a) h₂).hom rfl rfl = γ :=
    Path.ext (funext hγ)
  rw [← e]
  rfl

/-- The second component of the isomorphism of a path of pairs. -/
theorem cellApp_cell_one {f g : G ⟶ h.frame₂ a h₂} {r s : G ⟶ a.frame} (ε : Path f.hom g.hom)
    (γ : Path r.hom s.hom) (hr : f ≫ h.snd h₂ = r) (hs : g ≫ h.snd h₂ = s)
    (hγ : ∀ t, ε t ≫ (h.snd (a := a) h₂).hom = γ t) (x : G.fam.total) :
    HEq (cellApp (Frame.cell f g ε) x (1 : Fin 2)) (cellApp (Frame.cell r s γ) x 0) := by
  subst hr hs
  refine heq_of_eq ((h.cellApp_cell (X := ⟨OperadicNerve.Fam.copies U hC 2 M, h₂⟩) ε x 1).trans ?_)
  have e : pathPostcomp (fullPart Q).continuous_comp ε (h.snd (a := a) h₂).hom rfl rfl = γ :=
    Path.ext (funext hγ)
  rw [← e]
  rfl

variable (a) in
/-- A multiplication: a functor of two variables that corresponds to the value at a morphism from
two copies of an object to the object. -/
structure Product (m : OperadicNerve.Fam.copies U hC 2 M ⟶ OperadicNerve.Fam.singleObj U hC M) where
  /-- The functor of two variables. -/
  tensor : A.carrier ⥤ A.carrier ⥤ A.carrier
  isMultilinear : IsCocontinuousMultilinear k (uncurry₂ tensor)
  /-- The correspondence. -/
  iso : (h.frame₂ a h₂).lift ≫ Hom.ofMulti (uncurry₂ tensor) isMultilinear ⟶
    readHom D (X := ⟨_, h₂⟩) (Y := ⟨_, a.mem⟩) m ≫ a.lift

namespace Product

variable {h h₂} {m : OperadicNerve.Fam.copies U hC 2 M ⟶ OperadicNerve.Fam.singleObj U hC M}
  (μ : h.Product a h₂ m)

/-- The reading of a multiplication. -/
def reading : h.frame₂ a h₂ ⟶ a.frame :=
  ⟨m, Hom.ofMulti (uncurry₂ μ.tensor) μ.isMultilinear, μ.iso⟩

/-- The product of two readings. -/
def mul (r s : G ⟶ a.frame) (hrs : Apart r s) : G ⟶ a.frame :=
  h.pair h₂ r s hrs ≫ μ.reading

/-- The path of products of given paths. -/
def mulPath {r s r' s' : G ⟶ a.frame} (hrs : Apart r s) (hrs' : Apart r' s')
    (γ : Path r.hom r'.hom) (δ : Path s.hom s'.hom) :
    Path (μ.mul r s hrs).hom (μ.mul r' s' hrs').hom :=
  pathPostcomp (fullPart Q).continuous_comp (h.pairPath h₂ hrs hrs' γ δ) m rfl rfl

theorem cellApp_cell_mul {r s r' s' : G ⟶ a.frame} (hrs : Apart r s) (hrs' : Apart r' s')
    (γ : Path r.hom r'.hom) (δ : Path s.hom s'.hom) (x : G.fam.total) :
    cellApp (Frame.cell (μ.mul r s hrs) (μ.mul r' s' hrs') (μ.mulPath hrs hrs' γ δ)) x 0 =
      (μ.tensor.map (cellApp (Frame.cell r r' γ) x 0)).app ((Hom.functor s.read).obj x 0) ≫
        (μ.tensor.obj ((Hom.functor r'.read).obj x 0)).map (cellApp (Frame.cell s s' δ) x 0) := by
  refine (congrFun ((congrArg (cellApp · x)
    (Frame.cell_postcomp μ.reading (h.pairPath h₂ hrs hrs' γ δ))).trans
      (cellApp_whiskerRight _ _ x)) 0).trans ?_
  have h₀ := eq_of_heq (h.cellApp_cell_zero h₂ (h.pairPath h₂ hrs hrs' γ δ) γ
    (h.pair_comp_fst h₂ r s hrs) (h.pair_comp_fst h₂ r' s' hrs')
    (fun t => h.pairPath_comp_memberHom h₂ hrs hrs' γ δ t 0) x)
  have h₁ := eq_of_heq (h.cellApp_cell_one h₂ (h.pairPath h₂ hrs hrs' γ δ) δ
    (h.pair_comp_snd h₂ r s hrs) (h.pair_comp_snd h₂ r' s' hrs')
    (fun t => h.pairPath_comp_memberHom h₂ hrs hrs' γ δ t 1) x)
  exact congrArg₂ (fun (u : (Hom.functor r.read).obj x 0 ⟶ (Hom.functor r'.read).obj x 0)
    (v : (Hom.functor s.read).obj x 0 ⟶ (Hom.functor s'.read).obj x 0) =>
      (μ.tensor.map u).app ((Hom.functor s.read).obj x 0) ≫
        (μ.tensor.obj ((Hom.functor r'.read).obj x 0)).map v) h₀ h₁

theorem comp_mul {E : Frame D} (f : E ⟶ G) (r s : G ⟶ a.frame) (hrs : Apart r s)
    (hrs' : Apart (f ≫ r) (f ≫ s)) :
    f ≫ μ.mul r s hrs = μ.mul (f ≫ r) (f ≫ s) hrs' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ.reading) (h.comp_pair h₂ f r s hrs hrs'))

theorem apart_mul {r s t : G ⟶ a.frame} (hrs : Apart r s) (hr : Apart r t) (hs : Apart s t) :
    Apart (μ.mul r s hrs) t where
  hom i hi ht := by
    obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.1
      ((OperadicNerve.Fam.Hom.index_comp (h.pair h₂ r s hrs).hom m i).symm.trans hi)
    have hl' := (OperadicNerve.Fam.Hom.index_tuple (isApart_vec₂ h₂ hrs).hom).1 hl
    obtain ⟨l, h2⟩ := l
    match l, h2, hl' with
    | 0, _, hl' => exact hr.hom i hl' ht
    | 1, _, hl' => exact hs.hom i hl' ht
  read i hi ht := by
    obtain ⟨l, hl, -⟩ := Option.bind_eq_some_iff.1
      ((Hom.index_comp (h.pair h₂ r s hrs).read μ.reading.read i).symm.trans hi)
    have hl' := (tupleIndex_eq_some_iff (Y := PrOp.Fam.pair A A) (isApart_vec₂ h₂ hrs).read).1 hl
    obtain ⟨l, h2⟩ := l
    match l, h2, hl' with
    | 0, _, hl' => exact hr.read i hl' ht
    | 1, _, hl' => exact hs.read i hl' ht

end Product

end IsOperadic

end FactorizationHomology.Bridge

end

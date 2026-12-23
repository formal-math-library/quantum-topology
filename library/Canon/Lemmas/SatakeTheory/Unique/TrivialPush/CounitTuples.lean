import Canon.Lemmas.LanglandsTheory.Sections.CounitTensor

/-!
# Tuples of counits

Let `F` be the functor on objects over `{*, 1}` that a map of categories of operators gives.  A
tuple of arrows from values of `F` *is a tuple of counits* if the tensor product of these arrows is
a counit: all other arrows from values of `F` to its target factor uniquely through it.  Then an
operation that merges a tuple is universal as soon as its image is compared with a universal one
along these arrows and a counit.

If the projection formula holds, this is so for tuples of isomorphisms and one counit.  Tuples of
counits for two maps give one for the composite, so several counits can be treated one by one.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main definitions and results

* `SatakeTheory.IsCounit`: counits at one object.
* `SatakeTheory.Merge`: operations that merge tuples, and `SatakeTheory.Merge.IsComparedWith`.
* `SatakeTheory.AreCounits`: tuples of counits.
* `SatakeTheory.AreCounits.isUniversalArrow`: universal merges.
* `SatakeTheory.areCounits_of_component`, `SatakeTheory.AreCounits.comp`: the criteria.
-/

universe w u u' u'' v v' v''

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators
open LanglandsTheory.Sections (isHomLift_of_component_comparison isUniversalArrow_of_counit_component)

noncomputable section

namespace SatakeTheory

section Counit

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b : C} {y : D}

/-- An arrow from a value of a functor is a counit if all others to its target factor uniquely
through it. -/
def IsCounit (c : F.obj a ⟶ y) : Prop :=
  ∀ b, Function.Bijective fun t : b ⟶ a => F.map t ≫ c

variable {F}

/-- An arrow between the sources of two counits to one object is invertible. -/
theorem IsCounit.isIso {c : F.obj a ⟶ y} (hc : IsCounit F c) {d : b ⟶ a}
    (hd : IsCounit F (F.map d ≫ c)) : IsIso d :=
  isIso_of_yoneda_map_bijective _ fun e => by
    refine (Function.Bijective.of_comp_iff' (hc e) _).1 ?_
    convert hd e using 2
    simp

/-- A counit after an isomorphism is a counit. -/
theorem IsCounit.map_comp {c : F.obj a ⟶ y} (hc : IsCounit F c) (d : b ⟶ a) [IsIso d] :
    IsCounit F (F.map d ≫ c) := fun e => by
  convert (hc e).comp (asIso d).homToEquiv.bijective using 2
  simp [Iso.homToEquiv]

/-- Counits for two functors give one for their composite. -/
theorem IsCounit.comp {B : Type*} [Category* B] {G : D ⥤ B} {c : F.obj a ⟶ y} {x : B}
    {c' : G.obj y ⟶ x} (hc : IsCounit F c) (hc' : IsCounit G c') :
    IsCounit (F ⋙ G) (G.map c ≫ c') := fun e =>
  (congrArg Function.Bijective (funext fun t => by simp)).mp ((hc' (F.obj e)).comp (hc e))

end Counit

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {E' : Type u'} [Category.{v'} E']
  {Q : E' ⥤ FinPtd.{w}} {n : ℕ}

variable (P) in
/-- An operation that merges a tuple of objects over `{*, 1}`. -/
structure Merge (z : Fin n → Colour P) (N : Colour P) where
  /-- The tuple. -/
  tuple : E
  /-- Its projections. -/
  proj : ∀ i, tuple ⟶ (z i).1
  isOperatorTuple : IsOperatorTuple P proj
  obj_tuple : P.obj tuple = FinPtd.of n
  /-- The operation. -/
  op : tuple ⟶ N.1
  selection_eq : selection op = eqToHom obj_tuple ≫ FinPtd.fold n

/-- Every tuple has a universal merge. -/
theorem exists_merge (hP : IsOperatorCategory P) (z : Fin n → Colour P) :
    ∃ (N : Colour P) (m : Merge P z N), IsUniversalArrow P m.op := by
  obtain ⟨y, π, hy, hπ⟩ := hP.exists_tuple (fun i => (z i).1) fun i => (z i).2
  exact ⟨liftColour hP y (eqToHom hy ≫ FinPtd.fold n), ⟨y, π, hπ, hy, liftOp hP _ _,
    selection_liftOp hP _ _⟩, isUniversalArrow_liftOp hP _ _⟩

variable {z : Fin n → Colour Q} {z' : Fin n → Colour P} {N : Colour Q} {M : Colour P}
  (R : OperatorMap Q P)

/-- The image of a merge is compared with another one along arrows between the members of their
tuples and between their targets. -/
def Merge.IsComparedWith (m : Merge Q z N) (m' : Merge P z' M) (c : ∀ i, R.colour (z i) ⟶ z' i)
    (c' : R.colour N ⟶ M) : Prop :=
  ∃ e : R.functor.obj m.tuple ⟶ m'.tuple,
    (∀ i, e ≫ m'.proj i = R.op (m.proj i) ≫ (c i).1) ∧ R.op m.op ≫ c'.1 = e ≫ m'.op

/-- The image of a universal merge is compared with every merge. -/
theorem Merge.exists_isComparedWith (hP : IsOperatorCategory P) {m : Merge Q z N}
    (hm : IsUniversalArrow Q m.op) (m' : Merge P z' M) (c : ∀ i, R.colour (z i) ⟶ z' i) :
    ∃ c' : R.colour N ⟶ M, m.IsComparedWith R m' c c' := by
  obtain ⟨e, he⟩ := exists_into_tuple hP m'.isOperatorTuple m'.obj_tuple
    (fun i => R.op (m.proj i) ≫ (c i).1) fun i j hij => by
      rw [selection_comp_colourHom, selection_comp_colourHom]
      refine disjoint_op R ?_
      rw [selection_proj m.isOperatorTuple m.obj_tuple,
        selection_proj m.isOperatorTuple m.obj_tuple]
      exact (disjoint_rho hij).comp _
  have h := isHomLift_of_component_comparison R m.isOperatorTuple m.obj_tuple m'.isOperatorTuple
    m'.obj_tuple e c he
  exact ⟨desc (R.preservesUniversal _ hm) (e ≫ m'.op) (by
    rw [selection_op, m.selection_eq, selection_comp, m'.selection_eq,
      IsHomLift.fac' P (𝟙 (FinPtd.of.{w} n)) e]
    simp), e, he, fac_desc⟩

variable (hQ : IsOperatorCategory Q) (hP : IsOperatorCategory P)

/-- Arrows from values of the functor on objects over `{*, 1}` are a tuple of counits if their
tensor product is a counit. -/
def AreCounits (c : ∀ i, R.colour (z i) ⟶ z' i) : Prop :=
  ∀ ⦃N : Colour Q⦄ ⦃M : Colour P⦄ (m : Merge Q z N) (m' : Merge P z' M) (c' : R.colour N ⟶ M),
    IsUniversalArrow Q m.op → IsUniversalArrow P m'.op → m.IsComparedWith R m' c c' →
      IsCounit (colourFunctor hQ hP R) (a := N) (y := M) c'

variable {R hQ hP}

/-- **Merges compared with universal ones** along a tuple of counits and a counit are universal. -/
theorem AreCounits.isUniversalArrow {c : ∀ i, R.colour (z i) ⟶ z' i} (hc : AreCounits R hQ hP c)
    {m : Merge Q z N} {m' : Merge P z' M} {c' : R.colour N ⟶ M} (hm' : IsUniversalArrow P m'.op)
    (h : m.IsComparedWith R m' c c') (hc' : IsCounit (colourFunctor hQ hP R) (a := N) (y := M) c') :
    IsUniversalArrow Q m.op := by
  obtain ⟨e, he, h⟩ := h
  let m₀ : Merge Q z (liftColour hQ m.tuple (eqToHom m.obj_tuple ≫ FinPtd.fold n)) :=
    { m with
      op := liftOp hQ _ _
      selection_eq := selection_liftOp hQ _ _ }
  have hm₀ : IsUniversalArrow Q m₀.op := isUniversalArrow_liftOp hQ _ _
  let d : _ ⟶ N := desc hm₀ m.op (m₀.selection_eq.trans m.selection_eq.symm)
  have hd : m₀.op ≫ d.1 = m.op := fac_desc
  have : IsIso d := hc'.isIso (hc m₀ m' _ hm₀ hm' ⟨e, he, by
    rw [← h, ← hd]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c'.1) (R.functor.map_comp _ _).symm)⟩)
  have : IsIso d.1 := Functor.Fiber.fiberInclusion.map_isIso d
  exact hd ▸ hm₀.comp (isUniversalArrow_of_isIso _)

/-- **Isomorphisms and one counit** are a tuple of counits if the projection formula holds. -/
theorem areCounits_of_component {n : ℕ} {z : Fin (n + 1) → Colour Q} {z' : Fin (n + 1) → Colour P}
    {Γ : Colours hP ⥤ Colours hQ} (adj : colourFunctor hQ hP R ⊣ Γ)
    (hproj : ∀ Z A, IsIso (adj.projectionMap Z A)) (c : ∀ i, R.colour (z i) ⟶ z' i)
    (i₀ : Fin (n + 1)) (hiso : ∀ i, i ≠ i₀ → IsIso (c i))
    (hc : IsCounit (colourFunctor hQ hP R) (a := z i₀) (y := z' i₀) (c i₀)) :
    AreCounits R hQ hP c := by
  intro N M m m' c' hm hm' ⟨e, he, h⟩
  let c₀ : (colourFunctor hQ hP R).obj (Γ.obj M) ⟶ M := adj.counit.app M
  have hc₀ : IsCounit (colourFunctor hQ hP R) c₀ := fun b => by
    convert (adj.homEquiv b M).symm.bijective using 1
    exact funext fun t => (adj.homEquiv_counit _ _ _).symm
  obtain ⟨d, rfl⟩ := (hc₀ N).2 c'
  have hθ : IsUniversalArrow Q (m.op ≫ d.1) := by
    refine isUniversalArrow_of_counit_component R hP hQ adj hproj m.isOperatorTuple m.obj_tuple
      m'.isOperatorTuple m'.obj_tuple e c he i₀ hiso hc (ψ := FinPtd.fold (n + 1)) (fun _ => rfl)
      (isHomLift_of_selection _ m.obj_tuple ((selection_comp_colourHom _ _).trans m.selection_eq))
      (isHomLift_of_selection _ m'.obj_tuple m'.selection_eq) hm' c₀ hc₀ ?_
    exact (congrArg (· ≫ c₀.1) (R.functor.map_comp _ _)).trans ((Category.assoc _ _ _).trans h)
  let i : N ≅ (Γ.obj M : Colour Q) := descIso hm hθ (selection_comp_colourHom m.op d).symm
  have hi : i.hom = d := colourHom_ext hm fac_descIso
  have : IsIso d := hi ▸ i.isIso_hom
  exact hc₀.map_comp d

/-- A functor applied to the sides of a square. -/
theorem map_comp_map_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b b' c : C}
    {u : a ⟶ b} {v : b ⟶ c} {u' : a ⟶ b'} {v' : b' ⟶ c} (h : u ≫ v = u' ≫ v') {x : D}
    (w : F.obj c ⟶ x) : F.map u ≫ F.map v ≫ w = F.map u' ≫ F.map v' ≫ w := by
  rw [← F.map_comp_assoc, h, F.map_comp_assoc]

/-- **Tuples of counits for two maps** give one for their composite. -/
theorem AreCounits.comp {E'' : Type u''} [Category.{v''} E''] {S : E'' ⥤ FinPtd.{w}}
    {hS : IsOperatorCategory S} {R₁ : OperatorMap Q S} {R₂ : OperatorMap S P}
    {y : Fin n → Colour S} {d : ∀ i, R₁.colour (z i) ⟶ y i} {b : ∀ i, R₂.colour (y i) ⟶ z' i}
    (hd : AreCounits R₁ hQ hS d) (hb : AreCounits R₂ hS hP b) :
    AreCounits (R₁.comp R₂) hQ hP fun i => (colourFunctor hS hP R₂).map (d i) ≫ b i := by
  intro N M m m' c' hm hm' ⟨e, he, h⟩
  obtain ⟨N₁, m₁, hm₁⟩ := exists_merge hS y
  obtain ⟨c₁, e₁, he₁, h₁⟩ := Merge.exists_isComparedWith R₁ hS hm m₁ d
  obtain ⟨c₂, e₂, he₂, h₂⟩ := Merge.exists_isComparedWith R₂ hP hm₁ m' b
  have hc := (hd m m₁ c₁ hm hm₁ ⟨e₁, he₁, h₁⟩).comp (hb m₁ m' c₂ hm₁ hm' ⟨e₂, he₂, h₂⟩)
  have hee : e = R₂.functor.map e₁ ≫ e₂ := m'.isOperatorTuple.hom_ext hP m'.obj_tuple fun i =>
    (he i).trans ((map_comp_map_comp_eq R₂.functor (he₁ i).symm (b i).1).trans
      ((congrArg (R₂.functor.map e₁ ≫ ·) (he₂ i).symm).trans (Category.assoc _ _ _).symm))
  have hc' : c' = (colourFunctor hS hP R₂).map c₁ ≫ c₂ :=
    colourHom_ext ((R₁.comp R₂).preservesUniversal _ hm) (h.trans ((congrArg (· ≫ m'.op) hee).trans
      ((Category.assoc _ _ _).trans ((congrArg (R₂.functor.map e₁ ≫ ·) h₂.symm).trans
        (map_comp_map_comp_eq R₂.functor h₁.symm c₂.1)))))
  exact hc' ▸ hc

/-- A merge of a tuple merges the isomorphic ones. -/
@[reducible]
def Merge.ofIso {y : Fin n → Colour P} {M : Colour P} (m : Merge P z' M) (i : ∀ j, z' j ≅ y j) :
    Merge P y M :=
  { m with
    proj := fun j => m.proj j ≫ (i j).hom.1
    isOperatorTuple := fun j => by
      have : IsIso (i j).hom.1 := Functor.Fiber.fiberInclusion.map_isIso (i j).hom
      refine ((m.isOperatorTuple.isUniversalArrow j).comp
        (isUniversalArrow_of_isIso _)).isStronglyCocartesian
          (isHomLift_of_selection _ m.obj_tuple ?_)
      rw [selection_comp_colourHom, selection_proj m.isOperatorTuple m.obj_tuple] }

/-- Tuples isomorphic to one of counits are such tuples. -/
theorem AreCounits.of_iso {c : ∀ i, R.colour (z i) ⟶ z' i} (hc : AreCounits R hQ hP c)
    {y : Fin n → Colour Q} {y' : Fin n → Colour P} (a : ∀ i, y i ≅ z i) (b : ∀ i, y' i ≅ z' i)
    {d : ∀ i, R.colour (y i) ⟶ y' i}
    (h : ∀ i, d i ≫ (b i).hom = (colourFunctor hQ hP R).map (a i).hom ≫ c i) :
    AreCounits R hQ hP d := by
  intro N M m m' c' hm hm' ⟨e, he, hθ⟩
  refine hc (m.ofIso a) (m'.ofIso b) c' hm hm' ⟨e, fun i => ?_, hθ⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (b i).hom.1) (he i)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (R.op (m.proj i) ≫ ·) (congrArg Subtype.val (h i))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (c i).1) (R.functor.map_comp _ _).symm)))))

/-- **Isomorphisms** are a tuple of counits for fully faithful functors. -/
theorem areCounits_of_isIso [(colourFunctor hQ hP R).Full] [(colourFunctor hQ hP R).Faithful]
    (c : ∀ i, R.colour (z i) ⟶ z' i) (hc : ∀ i, IsIso (c i)) : AreCounits R hQ hP c := by
  intro N M m m' c' hm hm' ⟨e, he, h⟩
  have hu : IsUniversalArrow P (e ≫ m'.op) := by
    refine IsUniversalArrow.comp (m'.isOperatorTuple.isUniversalArrow_of_components hP m'.obj_tuple
      e fun i => ?_) hm'
    have := hc i
    have : IsIso (c i).1 := Functor.Fiber.fiberInclusion.map_isIso (c i)
    rw [he]
    exact (R.preservesUniversal _ (m.isOperatorTuple.isUniversalArrow i)).comp
      (isUniversalArrow_of_isIso _)
  let i : R.colour N ≅ M := descIso (R.preservesUniversal _ hm) hu
    ((selection_comp_colourHom (R.op m.op) c').symm.trans (congrArg _ h))
  have hi : i.hom = c' := colourHom_ext (R.preservesUniversal _ hm) (fac_descIso.trans h.symm)
  have : IsIso (C := Colours hP) c' := hi ▸ i.isIso_hom
  exact fun b => (asIso (C := Colours hP) c').homToEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful (colourFunctor hQ hP R)).homEquiv.bijective

end SatakeTheory

end

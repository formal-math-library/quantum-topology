/-
The morphisms named by the triangles of a frame.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction
import Canon.Lemmas.TensorCat.Picard.Nerve.Boundary
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes
import Canon.Lemmas.TensorCat.Picard.Nerve.UnitEdge

/-!
# Classes of the triangles of a frame

Every object of a closed class is named by an object of a presenting categorical group `P`, so
every allowed composite is a morphism of `P`.

* `TensorCat.BimodClass.GroupPresentation.compositeClass`: the morphism of a composite.
* `TensorCat.BimodClass.SimplexFrame.Square`: the associativity square on a quadruple; it
  commutes exactly when an associativity isomorphism exists.
* `TensorCat.BimodClass.SimplexFrame.IsUnital`: the triangles with a repeated vertex are the
  canonical ones; then the squares with a repeated vertex commute.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory FinBimodCat

universe w t v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]

namespace GroupPresentation

variable (pres : S.GroupPresentation P)

/-- The object of `P` that names an object of the class. -/
def name (M : S.Obj) : P :=
  (pres.exists_obj M).choose

/-- The equivalence through which it names it. -/
def nameHom (M : S.Obj) : pres.named (pres.name M) ⟶ S.toBimod M :=
  (pres.exists_obj M).choose_spec.choose

theorem isEquiv_nameHom (M : S.Obj) : S.IsEquiv (pres.nameHom M) :=
  (pres.exists_obj M).choose_spec.choose_spec

variable {pres} {M N L : S.Obj}

variable (pres) in
/-- The morphism named by an allowed composite. -/
def compositeClass
    {c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)} (hc : S.IsComposite c) :
    pres.name M ⊗ pres.name N ⟶ pres.name L :=
  (exists_names hc (pres.isEquiv_nameHom M) (pres.isEquiv_nameHom N)
    (pres.isEquiv_nameHom L)).choose

theorem names_compositeClass
    {c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)} (hc : S.IsComposite c) :
    pres.Names c (pres.nameHom M) (pres.nameHom N) (pres.nameHom L)
      (pres.compositeClass hc) :=
  (exists_names hc (pres.isEquiv_nameHom M) (pres.isEquiv_nameHom N)
    (pres.isEquiv_nameHom L)).choose_spec

variable (pres) in
/-- Every morphism out of a product is named by an allowed composite. -/
theorem exists_compositeClass_eq
    (f : pres.name M ⊗ pres.name N ⟶ pres.name L) :
    ∃ (c : Composite (S.toBimod M) (S.toBimod N) (S.toBimod L)) (hc : S.IsComposite c),
      pres.compositeClass hc = f := by
  obtain ⟨c, hc, hn⟩ := exists_composite_names (pres.isEquiv_nameHom M)
    (pres.isEquiv_nameHom N) (pres.isEquiv_nameHom L) f
  exact ⟨c, hc, Names.unique (pres.isEquiv_nameHom L).2 (names_compositeClass hc) hn⟩

end GroupPresentation

namespace SimplexFrame

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

/-- All the composites of the frame are allowed. -/
def IsAllowed (x : SimplexFrame S ι) : Prop :=
  ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), S.IsComposite (x.triangle p q)

variable (x : SimplexFrame S ι) (hx : x.IsAllowed) (pres : S.GroupPresentation P)

/-- The morphism named by a triangle. -/
abbrev cls {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    pres.name (x.edge i j p) ⊗ pres.name (x.edge j l q) ⟶ pres.name (x.edge i l (p.trans q)) :=
  pres.compositeClass (hx p q)

/-- The associativity square on four vertices commutes. -/
def Square {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) : Prop :=
  x.cls hx pres p q ▷ pres.name (x.edge l m r) ≫ x.cls hx pres (p.trans q) r =
    (α_ _ _ _).hom ≫ pres.name (x.edge i j p) ◁ x.cls hx pres q r ≫
      x.cls hx pres p (q.trans r)

theorem nonempty_tetrahedron_iff {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    Nonempty (x.Tetrahedron p q r) ↔ x.Square hx pres p q r :=
  (GroupPresentation.nonempty_assocIso_iff (pres.isEquiv_nameHom _).2
    (GroupPresentation.names_compositeClass (hx p q))
    (GroupPresentation.names_compositeClass (hx (p.trans q) r))
    (GroupPresentation.names_compositeClass (hx q r))
    (GroupPresentation.names_compositeClass (hx p (q.trans r)))).trans ⟨Eq.symm, Eq.symm⟩

theorem square_of_pullback_eq {y : S.Simplex κ} {f : κ →o ι} (h : x.pullback f = y.toFrame)
    {i j l m : κ} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    x.Square hx pres (f.monotone p) (f.monotone q) (f.monotone r) := by
  have h' : Nonempty ((x.pullback f).Tetrahedron p q r) := by
    rw [h]
    exact ⟨y.tetrahedron p q r⟩
  exact (x.nonempty_tetrahedron_iff hx pres _ _ _).1 h'

variable [IsCategoricalGroup P]

/-- The identification of the object at a vertex with the unit. -/
def unitIso (a : ι) : pres.name (x.edge a a le_rfl) ≅ 𝟙_ P :=
  haveI := IsCategoricalGroup.isEquivalence_tensorRight (pres.name (x.edge a a le_rfl))
  (tensorRight (pres.name (x.edge a a le_rfl))).preimageIso
    (asIso (x.cls hx pres (le_refl a) le_rfl) ≪≫ (λ_ _).symm)

theorem unitEdgeLeft_unitIso (a : ι) :
    unitEdgeLeft (x.unitIso hx pres a) (pres.name (x.edge a a le_rfl)) =
      x.cls hx pres (le_refl a) le_rfl := by
  have := IsCategoricalGroup.isEquivalence_tensorRight (pres.name (x.edge a a le_rfl))
  change (tensorRight _).map ((tensorRight _).preimageIso _).hom ≫ _ = _
  rw [Functor.preimageIso_hom, Functor.map_preimage]
  simp

/-- The triangles with a repeated vertex name the canonical morphisms. -/
def IsUnital : Prop :=
  ∀ {a b : ι} (h : a ≤ b),
    x.cls hx pres le_rfl h = unitEdgeLeft (x.unitIso hx pres a) _ ∧
      x.cls hx pres h le_rfl = unitEdgeRight (x.unitIso hx pres b) _

theorem cls_eq_unitEdgeLeft {a b : ι} (h : a ≤ b)
    (hsq : x.Square hx pres (le_refl a) le_rfl h) :
    x.cls hx pres le_rfl h = unitEdgeLeft (x.unitIso hx pres a) _ := by
  refine eq_unitEdgeLeft _ _ ?_
  rw [x.unitEdgeLeft_unitIso hx pres a]
  exact hsq

theorem cls_eq_unitEdgeRight {a b : ι} (h : a ≤ b)
    (hsq : x.Square hx pres h (le_refl b) le_rfl) :
    x.cls hx pres h le_rfl = unitEdgeRight (x.unitIso hx pres b) _ := by
  refine eq_unitEdgeRight _ _ ?_
  rw [x.unitEdgeLeft_unitIso hx pres b]
  exact hsq

variable {x hx pres}

/-- In a unital frame every square with a repeated vertex commutes. -/
theorem IsUnital.square (hu : x.IsUnital hx pres) {i j l m : ι} (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) (h : i = j ∨ j = l ∨ l = m) : x.Square hx pres p q r := by
  unfold Square
  rcases h with rfl | rfl | rfl
  · rw [(hu q).1, (hu (q.trans r)).1]
    exact assoc_unitEdge_first _ _
  · rw [(hu p).2, (hu r).1]
    exact assoc_unitEdge_middle _ _
  · rw [(hu q).2, (hu (p.trans q)).2]
    exact assoc_unitEdge_last _ _

end SimplexFrame

end TensorCat.BimodClass
